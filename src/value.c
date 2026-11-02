#include <ctype.h>
#include <string.h>
#include <stdlib.h>
#include <assert.h>
#include <stdbool.h>
#include <inttypes.h>

#include <pcre2.h>
#include <xxhash.h>

#include "ty.h"
#include "dtoa.h"
#include "value.h"
#include "chrono.h"
#include "xd.h"
#include "dict.h"
#include "set.h"
#include "heap.h"
#include "blob.h"
#include "queue.h"
#include "tags.h"
#include "class.h"
#include "gc.h"
#include "vm.h"
#include "ast.h"
#include "compiler.h"
#include "parse.h"
#include "functions.h"
#include "types2.h"
#include "highlight.h"
#include "jit/lir.h"

static _Thread_local vec(Dict *) show_dicts;
static _Thread_local vec(Set *) show_sets;
static _Thread_local vec(Value *) show_tuples;
static _Thread_local vec(Array *) show_arrays;
static _Thread_local vec(Queue *) show_queues;

static void
append_decimal_integer(Ty *ty, byte_vector *buf, imax value)
{
        char storage[sizeof value * 3 + 2];
        char *p = storage + sizeof storage;
        bool negative = value < 0;
        umax magnitude = negative
                       ? (umax)(-(value + 1)) + 1
                       : (umax)value;

        do {
                *--p = '0' + magnitude % 10;
                magnitude /= 10;
        } while (magnitude != 0);

        if (negative) {
                *--p = '-';
        }
        svPn(*buf, p, storage + sizeof storage - p);
}

void
TyValueCleanup(void)
{
        xvF(show_dicts);
        xvF(show_sets);
        xvF(show_tuples);
        xvF(show_arrays);
        xvF(show_queues);
}

inline static void
MarkNext(Ty *ty, Value *v)
{
        GCMarkPush(ty, v);
}

enum {
        CYCLE_DEPTH = 64,
        CYCLE_CHUNK = 32
};

typedef struct {
        void const *a;
        void const *b;
} CyclePair;

typedef struct cycle_chunk CycleChunk;

struct cycle_chunk {
        CycleChunk *prev;
        u32         n;
        CyclePair   pairs[CYCLE_CHUNK];
};

typedef struct {
        u32         depth;
        u32         count;
        bool        tracking;
        bool        aborted;
        bool        used;
        bool        pending;
        CyclePair   parent;
        CycleChunk *top;
} Cycles;

static bool
TestEquality(Ty *ty, Value const *v1, Value const *v2, Cycles *cs);

static bool
EqContainers(Ty *ty, Value const *v1, Value const *v2, Cycles *cs);

static u64
HashImpl(Ty *ty, Value const *val, Cycles *cs);

static u64
HashContainer(Ty *ty, Value const *v, Cycles *cs);

static int
CompareImpl(Ty *ty, Value const *v1, Value const *v2, Cycles *cs);

static int
CmpContainers(Ty *ty, Value const *v1, Value const *v2, Cycles *cs);

#define CONTAINER_TYPES (                \
        (1ULL << VALUE_ARRAY)            \
      | (1ULL << VALUE_TUPLE)            \
      | (1ULL << VALUE_DICT)             \
      | (1ULL << VALUE_SET)              \
      | (1ULL << VALUE_QUEUE)            \
)

inline static bool
IsContainer(Value const *v)
{
        return (CONTAINER_TYPES >> (v->type & ~VALUE_TAGGED)) & 1;
}

inline static void const *
ContainerOf(Value const *v)
{
        switch (v->type & ~VALUE_TAGGED) {
        case VALUE_ARRAY:  return v->array;
        case VALUE_TUPLE:  return v->items;
        case VALUE_DICT:   return v->dict;
        case VALUE_SET:    return v->set;
        case VALUE_QUEUE:  return v->queue;
        default:           return NULL;
        }
}

inline static bool
CycleAbort(Cycles *cs)
{
        if (cs->aborted || cs->depth == CYCLE_DEPTH) {
                cs->aborted = true;
                return true;
        }

        return false;
}

inline static bool
EqX(Ty *ty, Value const *v1, Value const *v2, Cycles *cs)
{
        bool eq;

        if (!IsContainer(v1)) {
                return TestEquality(ty, v1, v2, cs);
        }

        if (cs->tracking) {
                return EqContainers(ty, v1, v2, cs);
        }

        if (CycleAbort(cs)) {
                return false;
        }

        cs->depth += 1;
        eq = TestEquality(ty, v1, v2, cs);
        cs->depth -= 1;

        return eq;
}

inline static u64
HashX(Ty *ty, Value const *v, Cycles *cs)
{
        u64 h;

        if (!IsContainer(v)) {
                return ((u64)v->tags) ^ HashImpl(ty, v, cs);
        }

        if (cs->tracking) {
                return HashContainer(ty, v, cs);
        }

        if (CycleAbort(cs)) {
                return 0;
        }

        cs->depth += 1;
        h = HashImpl(ty, v, cs);
        cs->depth -= 1;

        return ((u64)v->tags) ^ h;
}

inline static int
CmpX(Ty *ty, Value const *v1, Value const *v2, Cycles *cs)
{
        int c;

        if (!IsContainer(v1)) {
                return CompareImpl(ty, v1, v2, cs);
        }

        if (cs->tracking) {
                return CmpContainers(ty, v1, v2, cs);
        }

        if (CycleAbort(cs)) {
                return -1;
        }

        cs->depth += 1;
        c = CompareImpl(ty, v1, v2, cs);
        cs->depth -= 1;

        return c;
}

static void
CyclePush(Ty *ty, Cycles *cs, void const *a, void const *b)
{
        if (cs->top == NULL || cs->top->n == CYCLE_CHUNK) {
                CycleChunk *c = smA(sizeof *c);
                c->prev  = cs->top;
                c->n     = 0;
                cs->top  = c;
                cs->used = true;
        }

        cs->top->pairs[cs->top->n++] = (CyclePair) { .a = a, .b = b };
        cs->count += 1;
}

static void
CyclePop(Cycles *cs)
{
        cs->count -= 1;

        if (--cs->top->n == 0) {
                cs->top = cs->top->prev;
        }
}

static void
CycleFlush(Ty *ty, Cycles *cs)
{
        if (cs->pending) {
                cs->pending = false;
                CyclePush(ty, cs, cs->parent.a, cs->parent.b);
        }
}

static void
CycleEnter(Cycles *cs, void const *a, void const *b, u32 *n0)
{
        *n0         = cs->count;
        cs->parent  = (CyclePair) { .a = a, .b = b };
        cs->pending = true;
}

static void
CycleLeave(Cycles *cs, u32 n0)
{
        cs->pending = false;

        if (cs->count > n0) {
                CyclePop(cs);
        }
}

static void
CycleFind(Cycles const *cs, void const *a, void const *b, i64 *ia, i64 *ib)
{
        i64 i = cs->count;

        *ia = -1;
        *ib = -1;

        for (CycleChunk const *c = cs->top; c != NULL; c = c->prev) {
                for (u32 j = c->n; j > 0; --j) {
                        CyclePair const *p = &c->pairs[j - 1];
                        i -= 1;
                        if (*ia < 0 && p->a == a) {
                                *ia = i;
                        }
                        if (*ib < 0 && b != NULL && p->b == b) {
                                *ib = i;
                        }
                }
        }
}

static bool
EqCb(Ty *ty, Value const *v1, Value const *v2, void *cs)
{
        return EqX(ty, v1, v2, cs);
}

static u64
HashCb(Ty *ty, Value const *v, void *cs)
{
        return HashX(ty, v, cs);
}

static bool
arrays_equal(Ty *ty, Value const *v1, Value const *v2, Cycles *cs)
{
        if (v1->array == v2->array) {
                return true;
        }

        if (vN(*v1->array) != vN(*v2->array)) {
                return false;
        }

        usize n = vN(*v1->array);

        for (usize i = 0; i < n; ++i) {
                if (!EqX(ty, v_(*v1->array, i), v_(*v2->array, i), cs))  {
                        return false;
                }
        }

        return true;
}

typedef struct {
        i32 id;
        Value val;
} RecordItem;

typedef vec(RecordItem) RecordItems;

static int
itemcmp(const void *a, const void *b)
{
        RecordItem const *x = a;
        RecordItem const *y = b;

        return (x->id < y->id) ? -1
             : (x->id > y->id) ?  1
             :                    0
             ;
}

static bool
records_equal(Ty *ty, Value const *v1, Value const *v2, Cycles *cs)
{
        RecordItems xs_named = {0};
        RecordItems ys_named = {0};

        ValueVector xs_unnamed = {0};
        ValueVector ys_unnamed = {0};

        SCRATCH_SAVE();

        for (usize i = 0; i < v1->count; ++i) {
                if (LIKELY(v1->ids[i] != -1)) {
                        svP(xs_named, ((RecordItem) {
                                .id  = v1->ids[i],
                                .val = v1->items[i]
                        }));
                } else {
                        svP(xs_unnamed, v1->items[i]);
                }
        }

        for (usize i = 0; i < v2->count; ++i) {
                if (LIKELY(v2->ids[i] != -1)) {
                        svP(ys_named, ((RecordItem) {
                                .id  = v2->ids[i],
                                .val = v2->items[i]
                        }));
                } else {
                        svP(ys_unnamed, v2->items[i]);
                }
        }

        if (
                (vN(xs_named) != vN(ys_named))
             || (vN(xs_unnamed) != vN(ys_unnamed))
        ) {
                SCRATCH_RESTORE();
                return false;
        }

        qsort(vv(xs_named), vN(xs_named), sizeof (RecordItem), itemcmp);
        qsort(vv(ys_named), vN(ys_named), sizeof (RecordItem), itemcmp);

        for (usize i = 0; i < vN(xs_named); ++i) {
                if (v_(xs_named, i)->id != v_(ys_named, i)->id) {
                        SCRATCH_RESTORE();
                        return false;
                }
                if (!EqX(ty, &v_(xs_named, i)->val, &v_(ys_named, i)->val, cs)) {
                        SCRATCH_RESTORE();
                        return false;
                }
        }

        for (usize i = 0; i < vN(xs_unnamed); ++i) {
                if (!EqX(ty, v_(xs_unnamed, i), v_(ys_unnamed, i), cs)) {
                        SCRATCH_RESTORE();
                        return false;
                }
        }

        SCRATCH_RESTORE();

        return true;
}

static int
compare_records(Ty *ty, Value const *v1, Value const *v2, Cycles *cs)
{
        RecordItems xs = {0};
        RecordItems ys = {0};

        SCRATCH_SAVE();

        for (usize i = 0; i < v1->count; ++i) {
                if (LIKELY(v1->ids[i] != -1)) {
                        svP(xs, ((RecordItem) {
                                .id  = v1->ids[i],
                                .val = v1->items[i]
                        }));
                } else {
                        svP(xs, ((RecordItem) {
                                .id  = -1,
                                .val = v1->items[i]
                        }));
                }
        }

        for (usize i = 0; i < v2->count; ++i) {
                if (LIKELY(v2->ids[i] != -1)) {
                        svP(ys, ((RecordItem) {
                                .id  = v2->ids[i],
                                .val = v2->items[i]
                        }));
                } else {
                        svP(ys, ((RecordItem) {
                                .id  = -1,
                                .val = v2->items[i]
                        }));
                }
        }

        qsort(vv(xs), vN(xs), sizeof (RecordItem), itemcmp);
        qsort(vv(ys), vN(ys), sizeof (RecordItem), itemcmp);

        for (usize i = 0; i < vN(xs); ++i) {
                if (v_(xs, i)->id != v_(ys, i)->id) {
                        SCRATCH_RESTORE();
                        return (v_(xs, i)->id < v_(ys, i)->id) ? -1 : 1;
                }
                int cmp = CmpX(ty, &v_(xs, i)->val, &v_(ys, i)->val, cs);
                if (cmp != 0) {
                        SCRATCH_RESTORE();
                        return cmp;
                }
        }

        SCRATCH_RESTORE();

        return 0;
}

static bool
tuples_equal(Ty *ty, Value const *v1, Value const *v2, Cycles *cs)
{
        if (v1->items == v2->items)
                return true;

        if (v1->count != v2->count)
                return false;

        if (v1->ids != NULL && v2->ids != NULL) {
                return records_equal(ty, v1, v2, cs);
        }

        usize n = v1->count;

        for (usize i = 0; i < n; ++i) {
                if (!EqX(ty, &v1->items[i], &v2->items[i], cs)) {
                        return false;
                }
        }

        return true;
}

inline static u64
str_hash(char const *str, u32 len)
{
        return XXH3_64bits(str, len);
}

inline static u64
flt_hash(double _x)
{
        u64 x;
        memcpy(&x, &_x, sizeof x);
        return hash64(x);
}

inline static u64
ary_hash(Ty *ty, Value const *a, Cycles *cs)
{
        u64 hash = 7234782527432842341ULL;

        for (usize i = 0; i < vN(*a->array); ++i) {
                u64 x = HashX(ty, &a->array->items[i], cs);
                hash = HashCombine(hash, x);
        }

        return hash;
}

inline static u64
queue_hash(Ty *ty, Value const *v, Cycles *cs)
{
        Queue *q = v->queue;
        u64 h = 7234782527432842341ULL;
        usize n = _queue_count(q->head, q->tail, q->cap);

        for (usize i = 0; i < n; ++i) {
                u64 x = HashX(ty, &q->items[(q->head + i) % q->cap], cs);
                h = HashCombine(h, x);
        }

        return h;
}

inline static u64
tpl_hash(Ty *ty, Value const *t, Cycles *cs)
{
        u64 hash = 1127573292757587281ULL;

        for (int i = 0; i < t->count; ++i) {
                u64 x = HashX(ty, &t->items[i], cs);
                hash = HashCombine(hash, x);
                if (t->ids != NULL && t->ids[i] != -1) {
                        hash *= (t->ids[i] + 1);
                }
        }

        return hash;
}

inline static u64
obj_hash(Ty *ty, Value const *v)
{
        Value const *f = class_lookup_method_i(ty, v->class, NAMES._hash_);

        if (f != NULL) {
                Value hash = vm_call_method(ty, v, f, 0);
                if (hash.type != VALUE_INTEGER) {
                        zP(
                                "%s.__hash__() returned non-integer: %s",
                                class_name(ty, v->class),
                                VSC(v)
                        );
                }
                return (u64)hash.z;
        } else {
                return ptr_hash(v->object);
        }
}

inline static u64
HashNs(i128 ns)
{
        return hash64((u64)ns ^ hash64((u64)(ns >> 64)));
}

static u64
HashImpl(Ty *ty, Value const *val, Cycles *cs)
{
        switch (val->type & ~VALUE_TAGGED) {
        case VALUE_NIL:               return 0xDEADDEADDEADULL;
        case VALUE_BOOLEAN:           return val->boolean ? 0xABCULL : 0xDEFULL;
        case VALUE_STRING:            return XXH3_64bits(ss(*val), sN(*val));
        case VALUE_INTEGER:           return hash64(val->z);
        case VALUE_REAL:              return flt_hash(val->real);
        case VALUE_DURATION:          return HashNs(val->ns);
        case VALUE_TIMEDELTA:         return HashNs(val->ns);
        case VALUE_TIME:              return HashNs(val->ns) ^ hash64(~val->clk);
        case VALUE_ARRAY:             return ary_hash(ty, val, cs);
        case VALUE_QUEUE:             return queue_hash(ty, val, cs);
        case VALUE_TUPLE:             return tpl_hash(ty, val, cs);
        case VALUE_DICT:              return dict_hash_x(ty, val->dict, HashCb, cs);
        case VALUE_BLOB:              return XXH3_64bits(vv(*val->blob), vN(*val->blob));
        case VALUE_SET:               return set_hash(val->set);
        case VALUE_HEAP:              return ptr_hash(val->heap);
        case VALUE_GENERATOR:         return ptr_hash(val->gen);
        case VALUE_OBJECT:            return obj_hash(ty, val);
        case VALUE_METHOD:            return HashCombine(ptr_hash(val->method), ptr_hash(val->this));
        case VALUE_BUILTIN_METHOD:    return HashCombine(ptr_hash(val->builtin_method), ptr_hash(val->this));
        case VALUE_BUILTIN_FUNCTION:  return ptr_hash(val->builtin_function);
        case VALUE_BOUND_FUNCTION:
        case VALUE_FUNCTION:          return HashCombine(ptr_hash(val->info), ptr_hash(val->env));
        case VALUE_FOREIGN_FUNCTION:  return HashCombine(ptr_hash((void *)val->ff), ptr_hash(val->ffi));
        case VALUE_JIT_FUNCTION:      return ptr_hash(val->jit_code);
        case VALUE_REGEX:             return ptr_hash(val->regex);
        case VALUE_PTR:               return ptr_hash(val->ptr);
        case VALUE_TAG:               return (((u64)val->tag) * 517929173925273293ULL);
        case VALUE_CLASS:             return (((u64)val->class) * 817364735284283413ULL);
        default:                      zP("attempt to hash invalid value: %s", VSC(val));
        }
}

static u64
HashContainer(Ty *ty, Value const *v, Cycles *cs)
{
        void const *p = ContainerOf(v);
        i64 i;
        i64 _;
        u32 n0;
        u64 h;

        CycleFlush(ty, cs);
        CycleFind(cs, p, NULL, &i, &_);

        if (i >= 0) {
                return ((u64)v->tags) ^ hash64(0xC1C1EC1C1EC1C1EULL + (cs->count - i));
        }

        CycleEnter(cs, p, NULL, &n0);
        h = HashImpl(ty, v, cs);
        CycleLeave(cs, n0);

        return ((u64)v->tags) ^ h;
}

u64
value_hash(Ty *ty, Value const *val)
{
        Cycles cs = {0};
        u64 h;

        if (!IsContainer(val)) {
                return ((u64)val->tags) ^ HashImpl(ty, val, NULL);
        }

        h = HashX(ty, val, &cs);

        if (!cs.aborted) {
                return h;
        }

        SCRATCH_SAVE();

        cs = (Cycles) { .tracking = true };
        h  = HashX(ty, val, &cs);

        if (cs.used) {
                SCRATCH_RESTORE();
        }

        return h;
}

static noreturn void
uninit(Ty *ty, Symbol const *s)
{
        char const *why = CompilerComptimeUninit(ty, s);

        zP(
                "use of uninitialized variable %s%s%s%s (defined at %s%s%s:%s%d%s:%s%d%s)%s%s",
                TERM(1),
                TERM(93),
                s->identifier,
                TERM(0),
                TERM(34),
                s->mod->path,
                TERM(0),
                TERM(33),
                LocLine(s->loc) + 1,
                TERM(0),
                TERM(33),
                LocCol(s->loc) + 1,
                TERM(0),
                (why != NULL) ? " at compile time: " : "",
                (why != NULL) ? why : ""
        );
}

enum {
        SW_LIT     = 0x40,
        SW_POP_ARY,
        SW_POP_TPL,
        SW_POP_DCT,
        SW_POP_SET,
        SW_POP_VIS,
        SW_POP_QUE,
};

#define WLIT(s) svP(work, ((Value) {   \
        .type = SW_LIT,                \
        .ptr  = (void *)(s)            \
}))

#define WPOP(op) svP(work, ((Value) {  \
        .type = (op)                   \
}))

static char *
show_impl(
        Ty *ty,
        Value const *root,
        u32 flags
)
{
        bool color = !(flags & TY_SHOW_NOCOLOR);

        byte_vector buf  = {0};
        ValueVector work = {0};
        char        digits[41];

        svP(work, *root);

        while (vN(work) > 0) {
                Value v = vXx(work);

                switch (v.type) {
                case SW_LIT:
                {
                        char const *s = v.ptr;
                        svPn(buf, s, strlen(s));
                        continue;
                }
                case SW_POP_ARY: { vvX(show_arrays);   continue; }
                case SW_POP_TPL: { vvX(show_tuples);   continue; }
                case SW_POP_DCT: { vvX(show_dicts);    continue; }
                case SW_POP_SET: { vvX(show_sets);     continue; }
                case SW_POP_VIS: { vvX(ty->visiting);  continue; }
                case SW_POP_QUE: { vvX(show_queues);   continue; }
                }

                if (
                        (v.type & VALUE_TAGGED)
                     && (v.type & ~VALUE_TAGGED) != VALUE_TUPLE
                ) {
                        WLIT(tags_close(ty, v.tags, color));
                        svP(work, stripped(&v));
                        WLIT(tags_open(ty, v.tags, color));
                        continue;
                }

                switch (v.type & ~VALUE_TAGGED) {
                case VALUE_INTEGER:
                        if (color) {
                                sxdf(&buf, "%s%"PRIiMAX"%s", TERM(93), v.z, TERM(0));
                        } else {
                                append_decimal_integer(ty, &buf, v.z);
                        }
                        break;

                case VALUE_REAL:
                {
                        char *r = smA(512);
                        dtoa(v.real, r, 512);
                        if (color) {
                                sxdf(&buf, "%s%s%s", TERM(93), r, TERM(0));
                        } else {
                                sxdf(&buf, "%s", r);
                        }
                        break;
                }

                case VALUE_DURATION:
                case VALUE_TIMEDELTA:
                        if (color) {
                                sxdf(&buf, "%s%s%s", TERM(95), ChronoShowDuration(ty, v.ns), TERM(0));
                        } else {
                                sxdf(&buf, "%s", ChronoShowDuration(ty, v.ns));
                        }
                        break;

                case VALUE_TIME:
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%sTime(%s%s%s, %s%s%s)%s",
                                        TERM(93),
                                        TERM(96),
                                        ChronoClockName(v.clk) ?: sfmt("%"PRIi64, (i64)v.clk),
                                        TERM(93),
                                        TERM(95),
                                        ChronoDigits(digits, v.ns),
                                        TERM(93),
                                        TERM(0)
                                );
                        } else {
                                sxdf(
                                        &buf,
                                        "Time(%s, %s)",
                                        ChronoClockName(v.clk) ?: sfmt("%"PRIi64, (i64)v.clk),
                                        ChronoDigits(digits, v.ns)
                                );
                        }
                        break;

                case VALUE_STRING:
                {
                        highlight_string(
                                ty,
                                &buf,
                                BYTES((char const *)ss(v), sN(v)),
                                (LiteralStyle) {
                                        color ? TERM(92) : "",
                                        color ? TERM(95) : "",
                                        color ? TERM(91) : ""
                                }
                        );
                        if (color) {
                                svPn(buf, TERM(0), strlen(TERM(0)));
                        }
                        break;
                }

                case VALUE_BOOLEAN:
                {
                        char const *s = v.boolean ? "true" : "false";
                        if (color) {
                                sxdf(&buf, "%s%s%s", TERM(36), s, TERM(0));
                        } else {
                                sxdf(&buf, "%s", s);
                        }
                        break;
                }

                case VALUE_NIL:
                        if (color) {
                                sxdf(&buf, "%snil%s", TERM(95), TERM(0));
                        } else {
                                sxdf(&buf, "nil");
                        }
                        break;

                case VALUE_TYPE:
                {
                        int rows;
                        int columns;
                        bool sized = color && get_terminal_size(1, &rows, &columns);
                        char *s = t2_render(ty, as_type(&v), (T2Render) {
                                .color = color,
                                .width = sized ? (unsigned)columns : 0
                        });
                        svPn(buf, s, strlen(s));
                        ty_free(s);
                        break;
                }

                case VALUE_NAMESPACE:
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%s<ns %s'%s'%s>%s",
                                        TERM(93),
                                        TERM(95),
                                        v.namespace->fn->name,
                                        TERM(93),
                                        TERM(0)
                                );
                        } else {
                                sxdf(
                                        &buf,
                                        "<ns '%s'>",
                                        v.namespace->fn->name
                                );
                        }
                        break;

                case VALUE_MODULE:
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%s<module %s'%s'%s>%s",
                                        TERM(93),
                                        TERM(95),
                                        v.mod->name,
                                        TERM(93),
                                        TERM(0)
                                );
                        } else {
                                sxdf(
                                        &buf,
                                        "<module '%s'>",
                                        v.mod->name
                                );
                        }
                        break;

                case VALUE_ARRAY:
                {
                        for (int i = 0; i < vN(show_arrays); ++i) {
                                if (v__(show_arrays, i) == v.array) {
                                        sxdf(&buf, "[...]");
                                        goto Next;
                                }
                        }

                        xvP(show_arrays, v.array);

                        int n = vN(*v.array);

                        WPOP(SW_POP_ARY);
                        WLIT("]");

                        for (int i = n - 1; i >= 0; --i) {
                                svP(work, *v_(*v.array, i));
                                if (i > 0) {
                                        WLIT(", ");
                                }
                        }

                        WLIT("[");

                        break;
                }

                case VALUE_TUPLE:
                {
                        for (int i = 0; i < vN(show_tuples); ++i) {
                                if (v__(show_tuples, i) == v.items) {
                                        sxdf(&buf, "(...)");
                                        goto Next;
                                }
                        }

                        xvP(show_tuples, v.items);

                        bool tagged = (v.type & VALUE_TAGGED);

                        WPOP(SW_POP_TPL);

                        if (tagged) {
                                WLIT(tags_close(ty, v.tags, color));
                        } else {
                                WLIT(")");
                        }

                        for (int i = v.count - 1; i >= 0; --i) {
                                svP(work, v.items[i]);
                                if (v.ids != NULL && v.ids[i] != -1) {
                                        char const *name = M_NAME(v.ids[i]);
                                        if (color) {
                                                WLIT(sfmt(
                                                        "%s%s%s: ",
                                                        TERM(34),
                                                        name,
                                                        TERM(0)
                                                ));
                                        } else {
                                                WLIT(sfmt(
                                                        "%s: ",
                                                        name
                                                ));
                                        }
                                }
                                if (i > 0) {
                                        WLIT(", ");
                                }
                        }

                        if (tagged) {
                                WLIT(tags_open(ty, v.tags, color));
                        } else {
                                WLIT("(");
                        }

                        break;
                }

                case VALUE_DICT:
                {
                        for (int i = 0; i < vN(show_dicts); ++i) {
                                if (v__(show_dicts, i) == v.dict) {
                                        sxdf(&buf, "{...}");
                                        goto Next;
                                }
                        }

                        xvP(show_dicts, v.dict);

                        typedef struct { Value k, v; } KV;
                        vec(KV) items = {0};

                        dfor(v.dict, {
                                svP(items, ((KV){
                                        *key,
                                        *val
                                }));
                        });

                        int n = vN(items);

                        WPOP(SW_POP_DCT);
                        WLIT(color ? sfmt("%s}%s", TERM(94;1), TERM(0)) : "}");

                        for (int i = n - 1; i >= 0; --i) {
                                KV kv = v__(items, i);
                                if (kv.v.type != VALUE_NIL) {
                                        svP(work, kv.v);
                                        WLIT(": ");
                                }
                                svP(work, kv.k);
                                if (i > 0) {
                                        WLIT(", ");
                                }
                        }

                        WLIT(color ? sfmt("%s%%{%s", TERM(94;1), TERM(0)) : "%{");

                        break;
                }

                case VALUE_SET:
                {
                        for (int i = 0; i < vN(show_sets); ++i) {
                                if (v__(show_sets, i) == v.set) {
                                        sxdf(&buf, "%%[...]");
                                        goto Next;
                                }
                        }

                        xvP(show_sets, v.set);

                        WPOP(SW_POP_SET);
                        WLIT(color ? sfmt("%s]%s", TERM(94;1), TERM(0)) : "]");

                        for (SetItem *it = v.set->last; it != NULL; it = it->prev) {
                                svP(work, it->k);
                                if (it->prev != NULL) {
                                        WLIT(", ");
                                }
                        }

                        WLIT(color ? sfmt("%s%%[%s", TERM(94;1), TERM(0)) : "%[");

                        break;
                }

                case VALUE_REGEX:
                {
                        u32 bits = 0;
                        int  nf   = 0;
                        char flags[16] = {0};

                        pcre2_pattern_info(v.regex->pcre2, PCRE2_INFO_ALLOPTIONS, &bits);

                        if (bits & PCRE2_MULTILINE)         { flags[nf++] = 'm'; }
                        if (bits & PCRE2_DOTALL)            { flags[nf++] = 's'; }
                        if (bits & (PCRE2_UTF | PCRE2_MATCH_INVALID_UTF)) {
                                flags[nf++] = 'u';
                        }
                        if (bits & PCRE2_CASELESS)          { flags[nf++] = 'i'; }
                        if (bits & PCRE2_EXTENDED)          { flags[nf++] = 'x'; }
                        if (bits & PCRE2_ANCHORED)          { flags[nf++] = 'a'; }
                        if (bits & PCRE2_UNGREEDY)          { flags[nf++] = 'U'; }
                        if (bits & PCRE2_NEVER_UTF)         { flags[nf++] = '7'; }
                        flags[nf] = '\0';

                        bool vv = v.regex->detailed;
                        LiteralStyle style = {
                                .text    = color ? TERM(38;2;127;197;78) : "",
                                .escape  = color ? TERM(94) : "",
                                .invalid = color ? TERM(91) : ""
                        };

                        sxdf(&buf, "%s/", style.text);
                        highlight_regex(ty, &buf, v.regex, style);
                        sxdf(
                                &buf,
                                "%s/%s%s%s%s%s",
                                style.text,
                                color && vv ? TERM(93) : "",
                                &"v"[!vv],
                                color ? TERM(38;2;63;189;142) : "",
                                flags,
                                color ? TERM(0) : ""
                        );
                        break;
                }

                case VALUE_NATIVE_FUNCTION:
                case VALUE_FUNCTION:
                {
                        char const *cls  = class_name(ty, class_of(&v));
                        char const *name = name_of(&v);
                        char const *star = is_starred(&v) ? "*" : "";
                        char const *jit  = (jit_of(&v) != NULL && !jit_pending(jit_of(&v))) ? " [jit]" : "";

                        if (color) {
                                if (class_of(&v) == -1) {
                                        sxdf(
                                                &buf,
                                                "%s<func %s%s%s%s%s%s>%s",
                                                TERM(96),
                                                TERM(92),
                                                name,
                                                star,
                                                TERM(95),
                                                jit,
                                                TERM(96),
                                                TERM(0)
                                        );
                                } else {
                                        sxdf(
                                                &buf,
                                                "%s<func %s%s.%s%s%s%s%s>%s",
                                                TERM(96),
                                                TERM(92),
                                                cls,
                                                name,
                                                star,
                                                TERM(95),
                                                jit,
                                                TERM(96),
                                                TERM(0)
                                        );
                                }
                        } else {
                                if (class_of(&v) == -1) {
                                        sxdf(&buf, "<func %s%s>", name, star);
                                } else {
                                        sxdf(&buf, "<func %s.%s%s>", cls, name, star);
                                }
                        }
                        break;
                }

                case VALUE_BOUND_FUNCTION:
                {
                        char const *cls  = class_name(ty, class_of(&v));
                        char const *name = name_of(&v);
                        char const *star = is_starred(&v) ? "*" : "";

                        if (color) {
                                Value self = self_of(&v);
                                WLIT(sfmt(
                                        "%s>%s",
                                        TERM(96),
                                        TERM(0)
                                ));
                                svP(work, self);
                                WLIT(sfmt(
                                        "%s<func %s%s.%s%s %sbound to %s",
                                        TERM(96),
                                        TERM(92),
                                        cls,
                                        name,
                                        star,
                                        TERM(96),
                                        TERM(0)
                                ));
                        } else {
                                if (class_of(&v) == -1) {
                                        sxdf(&buf, "<func %s%s>", name, star);
                                } else {
                                        sxdf(&buf, "<func %s.%s%s>", cls, name, star);
                                }
                        }
                        break;
                }

                case VALUE_METHOD:
                        if (v.this == NULL) {
                                if (color) {
                                        sxdf(
                                                &buf,
                                                "%s<method %s'%s'%s>%s",
                                                TERM(96),
                                                TERM(92),
                                                name_of(v.method),
                                                TERM(96),
                                                TERM(0)
                                        );
                                } else {
                                        sxdf(
                                                &buf,
                                                "<method '%s' at %p>",
                                                M_NAME(v.name),
                                                (void *)v.method
                                        );
                                }
                        } else if (color) {
                                WLIT(sfmt(
                                        "%s>%s",
                                        TERM(96),
                                        TERM(0)
                                ));
                                svP(work, *v.this);
                                WLIT(sfmt(
                                        "%s<method %s'%s'%s bound to %s",
                                        TERM(96),
                                        TERM(92),
                                        name_of(v.method),
                                        TERM(96),
                                        TERM(0)
                                ));
                        } else {
                                WLIT(">");
                                svP(work, *v.this);
                                WLIT(sfmt(
                                        "<method '%s' bound to ",
                                        M_NAME(v.name)
                                ));
                        }
                        break;

                case VALUE_BUILTIN_METHOD:
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%s<bound builtin method %s'%s'%s>%s",
                                        TERM(96),
                                        TERM(92),
                                        M_NAME(v.name),
                                        TERM(96),
                                        TERM(0)
                                );
                        } else {
                                sxdf(
                                        &buf,
                                        "<bound builtin method '%s'>",
                                        M_NAME(v.name)
                                );
                        }
                        break;

                case VALUE_BUILTIN_FUNCTION:
                        if (v.name == -1) {
                                if (color) {
                                        sxdf(
                                                &buf,
                                                "%s<builtin>%s",
                                                TERM(96),
                                                TERM(0)
                                        );
                                } else {
                                        sxdf(&buf, "<builtin>");
                                }
                        } else if (v.module == NULL) {
                                if (color) {
                                        sxdf(
                                                &buf,
                                                "%s<builtin %s'%s'%s>%s",
                                                TERM(96),
                                                TERM(92),
                                                M_NAME(v.name),
                                                TERM(96),
                                                TERM(0)
                                        );
                                } else {
                                        sxdf(
                                                &buf,
                                                "<builtin %s>",
                                                M_NAME(v.name)
                                        );
                                }
                        } else {
                                if (color) {
                                        sxdf(
                                                &buf,
                                                "%s<builtin %s'%s::%s'%s>%s",
                                                TERM(96),
                                                TERM(92),
                                                v.module,
                                                M_NAME(v.name),
                                                TERM(96),
                                                TERM(0)
                                        );
                                } else {
                                        sxdf(
                                                &buf,
                                                "<builtin %s.%s>",
                                                v.module,
                                                M_NAME(v.name)
                                        );
                                }
                        }
                        break;

                case VALUE_JIT_FUNCTION:
                        sxdf(&buf, "<jit function %s>", v.jit_code->name);
                        break;

                case VALUE_FOREIGN_FUNCTION:
                        if (v.xinfo == NULL || v.xinfo->name == NULL) {
                                if (color) {
                                        sxdf(
                                                &buf,
                                                "%s<foreign function>%s",
                                                TERM(96),
                                                TERM(0)
                                        );
                                } else {
                                        sxdf(&buf, "<foreign func>");
                                }
                        } else {
                                if (color) {
                                        sxdf(
                                                &buf,
                                                "%s<foreign function %s'%s'%s>%s",
                                                TERM(96),
                                                TERM(92),
                                                v.xinfo->name,
                                                TERM(96),
                                                TERM(0)
                                        );
                                } else {
                                        sxdf(
                                                &buf,
                                                "<foreign func %s>",
                                                v.xinfo->name
                                        );
                                }
                        }
                        break;

                case VALUE_OPERATOR:
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%s<%soperator %s%s%s>%s",
                                        TERM(96),
                                        TERM(92),
                                        TERM(94),
                                        M_NAME(v.uop),
                                        TERM(96),
                                        TERM(0)
                                );
                        } else {
                                sxdf(
                                        &buf,
                                        "<operator %s>",
                                        M_NAME(v.uop)
                                );
                        }
                        break;

                case VALUE_CLASS:
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%s<%sclass %s%s%s>%s",
                                        TERM(96),
                                        TERM(92),
                                        TERM(94),
                                        class_name(ty, v.class),
                                        TERM(96),
                                        TERM(0)
                                );
                        } else {
                                sxdf(
                                        &buf,
                                        "<class %s>",
                                        class_name(ty, v.class)
                                );
                        }
                        break;

                case VALUE_TAG:
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%s%s%s",
                                        TERM(34),
                                        tags_name(ty, v.tag),
                                        TERM(0)
                                );
                        } else {
                                sxdf(
                                        &buf,
                                        "%s",
                                        tags_name(ty, v.tag)
                                );
                        }
                        break;

                case VALUE_BLOB:
                {
                        void *addr = (void *)v.blob;
                        usize size = vN(*v.blob);
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%s<blob at %s%p%s (%zu bytes)>%s",
                                        TERM(96),
                                        TERM(92),
                                        addr,
                                        TERM(96),
                                        size,
                                        TERM(0)
                                );
                        } else {
                                sxdf(&buf, "<blob at %p (%zu bytes)>", addr, size);
                        }
                        break;
                }

                case VALUE_HEAP:
                        WLIT(")");
                        svP(work, HEAP_VIEW(v.heap));
                        WLIT("Heap(");
                        break;

                case VALUE_QUEUE:
                {
                        Queue *q = v.queue;

                        for (int i = 0; i < vN(show_queues); ++i) {
                                if (v__(show_queues, i) == q) {
                                        sxdf(&buf, "Queue([...])");
                                        goto Next;
                                }
                        }

                        xvP(show_queues, q);

                        usize n = _queue_count(q->head, q->tail, q->cap);

                        WPOP(SW_POP_QUE);
                        WLIT("])");

                        for (int i = (int)n - 1; i >= 0; --i) {
                                svP(work, q->items[(q->head + i) % q->cap]);
                                if (i > 0) {
                                        WLIT(", ");
                                }
                        }

                        WLIT("Queue([");

                        break;
                }

                case VALUE_SHARED_QUEUE:
                {
                        SharedQueue *q = v.shared_queue;
                        usize n = shared_queue_count(q);
                        char const *name = q->work ? "WorkQueue" : "SharedQueue";
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%s<%s at %s%p%s (%zu items)>%s",
                                        TERM(96),
                                        name,
                                        TERM(92),
                                        (void *)q,
                                        TERM(96),
                                        n,
                                        TERM(0)
                                );
                        } else {
                                sxdf(&buf, "<%s at %p (%zu items)>", name, (void *)q, n);
                        }
                        break;
                }

                case VALUE_PTR:
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%s<ptr:%s%s%p%s%s>%s",
                                        TERM(32),
                                        TERM(1),
                                        TERM(92),
                                        v.ptr,
                                        TERM(0),
                                        TERM(32),
                                        TERM(0)
                                );
                        } else {
                                sxdf(&buf, "<ptr:%p>", v.ptr);
                        }
                        break;

                case VALUE_GENERATOR:
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%s<generator at %s%p%s>%s",
                                        TERM(96),
                                        TERM(92),
                                        v.gen,
                                        TERM(96),
                                        TERM(0)
                                );
                        } else {
                                sxdf(&buf, "<generator at %p>", v.gen);
                        }
                        break;

                case VALUE_THREAD:
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%s<thread %"PRIu64">%s",
                                        TERM(33),
                                        v.thread->i,
                                        TERM(0)
                                );
                        } else {
                                sxdf(
                                        &buf,
                                        "<thread %"PRIu64">",
                                        v.thread->i
                                );
                        }
                        break;

                case VALUE_SENTINEL:
                        sxdf(&buf, "<sentinel>");
                        break;

                case VALUE_REF:
                        sxdf(&buf, "<reference to %p>", v.ptr);
                        break;

                case VALUE_NONE:
                        sxdf(&buf, "<none>");
                        break;

                case VALUE_TRACE:
                        if (color) {
                                sxdf(
                                        &buf,
                                        "%s<stack trace %s(%zu frames)%s>%s",
                                        TERM(38;2;49;161;173),
                                        TERM(34),
                                        vN(*(ThrowCtx *)v.ptr),
                                        TERM(38;2;49;161;173),
                                        TERM(0)
                                );
                        } else {
                                byte_vector tmp = {0};
                                svR(tmp, 2048 * 2048);
                                char *s = FormatTrace(ty, v.ptr, &tmp);
                                u32 len = strlen(s);
                                if (s != NULL) {
                                        svPn(buf, s, len);
                                }
                        }
                        break;

                case VALUE_INDEX:
                        sxdf(
                                &buf,
                                "<index: (%"PRIiMAX", %jd, %d)>",
                                v.i,
                                v.off,
                                v.nt
                        );
                        break;

                case VALUE_OBJECT:
                {
                        Value *fp = NULL;

                        if (flags & TY_SHOW_BASIC) {
                                goto BasicObject;
                        }

                        for (int i = 0; i < vN(ty->visiting); ++i) {
                                if (*v_(ty->visiting, i) == v.object) {
                                        goto BasicObject;
                                }
                        }

                        i32 meth = (flags & TY_SHOW_REPR) ? NAMES._repr_ : NAMES._str_;

                        if (color) {
#ifdef TY_NO_LOG
                                fp = class_lookup_method_i(ty, v.class, meth);
#endif
                        } else {
                                fp = class_lookup_method_i(ty, v.class, meth);
                        }

                        if (fp != NULL) {
                                xvP(ty->visiting, v.object);
                                Value self = stripped(&v);
                                Value str = vm_call_method(ty, &self, fp, 0);
                                vvX(ty->visiting);
                                if (str.type != VALUE_STRING) {
                                        goto BasicObject;
                                }
                                svPn(buf, ss(str), sN(str));
                        } else {
BasicObject:
                                if (color) {
                                        sxdf(
                                                &buf,
                                                "%s<%s%s%s%s%s"
                                                " object at %s%p%s>%s",
                                                TERM(96),
                                                TERM(34),
                                                class_name(ty, v.class),
                                                TERM(91;1),
                                                v.object->dynamic ? "*" : "",
                                                TERM(96),
                                                TERM(94),
                                                (void *)v.object,
                                                TERM(96),
                                                TERM(0)
                                        );
                                } else {
                                        sxdf(
                                                &buf,
                                                "<%s object at %p>",
                                                class_name(ty, v.class),
                                                (void *)v.object
                                        );
                                }
                        }
                        break;
                }

                case VALUE_ZERO:
                        sxdf(&buf, "<zero>");
                        break;

                case VALUE_UNINITIALIZED:
                        uninit(ty, v.sym);
                        break;

                default:
                        if (color) {
                                sxdf(&buf, "%s<??>%s", TERM(91;1), TERM(0));
                        } else {
                                sxdf(&buf, "<??>");
                        }
                        break;
                }

Next:
                continue;
        }

        svP(buf, '\0');
        vXx(buf);

        if (flags & TY_SHOW_ABBREV) {
                int keep = term_fit_cols(vv(buf), vN(buf), 80);
                if (keep < vN(buf)) {
                        return sfmt(
                                "%.*s%s...%s",
                                keep,
                                vv(buf),
                                TERM(90),
                                TERM(0)
                        );
                }
        }

        return vv(buf);
}

#undef WLIT
#undef WPOP

char *
value_show_color(Ty *ty, Value const *v, u32 flags)
{
        char *str;

        WITH_SCRATCH {
                str = S2(show_impl(ty, v, flags));
        }

        return str;
}

char *
value_show(Ty *ty, Value const *v, u32 flags)
{
        char *str;

        flags |= TY_SHOW_NOCOLOR;

        WITH_SCRATCH {
                str = S2(show_impl(ty, v, flags));
        }

        return str;
}

char *
value_show_scratch(Ty *ty, Value const *v, u32 flags)
{
        return show_impl(ty, v, flags);
}

Value
value_vshow_color(Ty *ty, Value const *v, u32 flags)
{
        Value str;

        WITH_SCRATCH {
                str = vSsz(show_impl(ty, v, flags));
        }

        return str;
}

Value
value_vshow(Ty *ty, Value const *v, u32 flags)
{
        Value str;

        flags |= TY_SHOW_NOCOLOR;

        WITH_SCRATCH {
                str = vSsz(show_impl(ty, v, flags));
        }

        return str;
}

inline static int
check_cmp_result(Ty *ty, Value const *v1, Value const *v2, Value v)
{
        if (v.type == VALUE_NONE) {
                zP(
                        "attempt to compare incomparable values\n"
                        FMT_MORE " %sleft%s: %s"
                        FMT_MORE "%sright%s: %s\n",
                        TERM(95), TERM(0),
                        SHOW(v1),
                        TERM(95), TERM(0),
                        SHOW(v2)
                );
        }

        if (v.type != VALUE_INTEGER) {
                zP(
                        "non-integer returned by user-defined <=> operator\n"
                        FMT_MORE "  %sleft%s: %s"
                        FMT_MORE " %sright%s: %s"
                        FMT_MORE "%sresult%s: %s\n",
                        TERM(95), TERM(0),
                        SHOW(v1),
                        TERM(95), TERM(0),
                        SHOW(v2),
                        TERM(95), TERM(0),
                        SHOW(&v)
                );
        }

        return v.z;
}

static int
CompareImpl(Ty *ty, Value const *v1, Value const *v2, Cycles *cs)
{
        int c;

        switch (PACK_TYPES(v1->type & ~VALUE_TAGGED, v2->type & ~VALUE_TAGGED)) {
        case PAIR_OF(VALUE_INTEGER):
                return (v1->z < v2->z) ? -1 : (v1->z != v2->z);

        case PAIR_OF(VALUE_REAL):
                return (v1->real < v2->real) ? -1 : (v1->real != v2->real);

        case PACK_TYPES(VALUE_REAL, VALUE_INTEGER):
                return (v1->real < v2->z) ? -1 : (v1->real != v2->z);

        case PACK_TYPES(VALUE_INTEGER, VALUE_REAL):
                return (v1->z < v2->real) ? -1 : (v1->z != v2->real);

        case PAIR_OF(VALUE_DURATION):
        case PAIR_OF(VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_DURATION, VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_TIMEDELTA, VALUE_DURATION):
                return (v1->ns < v2->ns) ? -1 : (v1->ns != v2->ns);

        case PAIR_OF(VALUE_TIME):
                if (v1->clk != v2->clk) {
                        zP("cannot compare times from different clocks: %s and %s", VSC(v1), VSC(v2));
                }
                return (v1->ns < v2->ns) ? -1 : (v1->ns != v2->ns);

        case PAIR_OF(VALUE_STRING):
                c = memcmp(ss(*v1), ss(*v2), min(sN(*v1), sN(*v2)));
                return (c != 0) ? c : (int)((isize)sN(*v1) - (isize)sN(*v2));

        case PAIR_OF(VALUE_PTR):
                return ((uptr)v1->ptr < (uptr)v2->ptr)
                     ? -1
                     :  ((uptr)v1->ptr != (uptr)v2->ptr)
                     ;

        case PAIR_OF(VALUE_ARRAY):
                for (int i = 0; i < v1->array->count && i < v2->array->count; ++i) {
                        int o = CmpX(ty, &v1->array->items[i], &v2->array->items[i], cs);
                        if (o != 0)
                                return o;
                }
                return ((ptrdiff_t)v1->array->count) - ((ptrdiff_t)v2->array->count);

        case PAIR_OF(VALUE_TUPLE):
                if (v1->items == v2->items) {
                        return 0;
                }
                if (v1->ids != NULL && v2->ids != NULL) {
                        return compare_records(ty, v1, v2, cs);
                }
                for (int i = 0; i < v1->count && i < v2->count; ++i) {
                        int o = CmpX(ty, &v1->items[i], &v2->items[i], cs);
                        if (o != 0) {
                                return o;
                        }
                }
                return ((int)v1->count) - ((int)v2->count);
        }

        return check_cmp_result(ty, v1, v2, vm_try_2op(ty, OP_CMP, v1, v2));
}

static int
CmpContainers(Ty *ty, Value const *v1, Value const *v2, Cycles *cs)
{
        void const *a = ContainerOf(v1);
        void const *b = ContainerOf(v2);
        i64 ia;
        i64 ib;
        u32 n0;
        int c;

        if (a == NULL || b == NULL || a == b) {
                return CompareImpl(ty, v1, v2, cs);
        }


        CycleFlush(ty, cs);
        CycleFind(cs, a, b, &ia, &ib);

        if (ia >= 0 || ib >= 0) {
                return (ia < ib) ? -1 : (ia != ib);
        }

        CycleEnter(cs, a, b, &n0);
        c = CompareImpl(ty, v1, v2, cs);
        CycleLeave(cs, n0);

        return c;
}

int
value_compare(Ty *ty, Value const *v1, Value const *v2)
{
        Cycles cs = {0};
        int c;

        if (!IsContainer(v1) || !IsContainer(v2)) {
                return CompareImpl(ty, v1, v2, NULL);
        }

        c = CmpX(ty, v1, v2, &cs);

        if (!cs.aborted) {
                return c;
        }

        SCRATCH_SAVE();

        cs = (Cycles) { .tracking = true };
        c  = CmpX(ty, v1, v2, &cs);

        if (cs.used) {
                SCRATCH_RESTORE();
        }

        return c;
}

bool
value_apply_predicate(Ty *ty, Value *p, Value *v)
{
        Value b;
        char err[256];

        switch (p->type) {
        case VALUE_REGEX:
        {
                if (UNLIKELY(v->type != VALUE_STRING)) {
                        zP("regex applied as predicate to non-string: %s", VSC(v));
                }

                int rc = pcre2_match(
                        p->regex->pcre2,
                        (PCRE2_SPTR)ss(*v),
                        sN(*v),
                        0,
                        0,
                        ty->pcre2.match,
                        ty->pcre2.ctx
                );

                if (UNLIKELY(rc < PCRE2_ERROR_NOMATCH)) {
                        pcre2_get_error_message(rc, (u8 *)err, sizeof err);
                        zP("predicate(): PCRE2 error: %s", err);
                }

                return (rc != PCRE2_ERROR_NOMATCH);
        }

        case VALUE_TAG:
                return (tags_first(ty, v->tags) == p->tag);

        case VALUE_CLASS:
                return (v->type == VALUE_OBJECT) && (v->class == p->class);

        default:
                b = vm_call1(ty, p, v);
                return value_truthy(ty, &b);
        }
}

static bool
TestEquality(Ty *ty, Value const *v1, Value const *v2, Cycles *cs)
{
        if (v1->tags != v2->tags) {
                return false;
        }

        int t0 = (v1->type & ~VALUE_TAGGED);
        int t1 = (v2->type & ~VALUE_TAGGED);

        switch (PACK_TYPES(t0, t1)) {
        case PAIR_OF(VALUE_INTEGER):
                return (v1->z == v2->z);

        case PAIR_OF(VALUE_DURATION):
        case PAIR_OF(VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_DURATION, VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_TIMEDELTA, VALUE_DURATION):
                return (v1->ns == v2->ns);

        case PAIR_OF(VALUE_TIME):
                return (v1->ns == v2->ns) && (v1->clk == v2->clk);

        case PAIR_OF(VALUE_STRING):
                return (sN(*v1) == sN(*v2))
                    && (memcmp(ss(*v1), ss(*v2), sN(*v1)) == 0);

        case PAIR_OF(VALUE_BOOLEAN):
                return (v1->boolean == v2->boolean);

        case PAIR_OF(VALUE_ARRAY):
                return arrays_equal(ty, v1, v2, cs);

        case PAIR_OF(VALUE_TUPLE):
                return tuples_equal(ty, v1, v2, cs);

        case PAIR_OF(VALUE_DICT):
                return dict_equal_x(ty, v1->dict, v2->dict, EqCb, cs);

        case PAIR_OF(VALUE_SET):
                return set_equal_x(ty, v1->set, v2->set, EqCb, cs);

        case PAIR_OF(VALUE_HEAP):
                return (v1->heap == v2->heap);

        case PAIR_OF(VALUE_CLASS):
                return (v1->class == v2->class);

        case PAIR_OF(VALUE_TAG):
                return (v1->tag == v2->tag);

        case PAIR_OF(VALUE_TYPE):
                return (v1->z == v2->z);

        case PAIR_OF(VALUE_PTR):
                return (v1->ptr == v2->ptr);

        case PAIR_OF(VALUE_BLOB):
                return (v1->blob == v2->blob)
                    || (
                               (vN(*v1->blob) == vN(*v2->blob))
                            && (
                                       (vN(*v1->blob) == 0)
                                    || (memcmp(vv(*v1->blob), vv(*v2->blob), vN(*v1->blob)) == 0)
                               )
                       );

        case PAIR_OF(VALUE_QUEUE):
        {
                Queue *q1 = v1->queue;
                Queue *q2 = v2->queue;
                if (q1 == q2) return true;
                usize n1 = _queue_count(q1->head, q1->tail, q1->cap);
                usize n2 = _queue_count(q2->head, q2->tail, q2->cap);
                if (n1 != n2) return false;
                for (usize i = 0; i < n1; ++i) {
                        Value a = q1->items[(q1->head + i) % q1->cap];
                        Value b = q2->items[(q2->head + i) % q2->cap];
                        if (!EqX(ty, &a, &b, cs)) {
                                return false;
                        }
                }
                return true;
        }

        case PAIR_OF(VALUE_SHARED_QUEUE):
                return (v1->shared_queue == v2->shared_queue);

        case PAIR_OF(VALUE_FUNCTION):
                return (v1->info == v2->info);

        case PAIR_OF(VALUE_JIT_FUNCTION):
                return (v1->jit_code == v2->jit_code);

        case PAIR_OF(VALUE_BUILTIN_FUNCTION):
                return (v1->builtin_function == v2->builtin_function);

        case PAIR_OF(VALUE_BUILTIN_METHOD):
                return (v1->builtin_method == v2->builtin_method)
                    && (v1->this == v2->this);

        case PAIR_OF(VALUE_GENERATOR):
                return (v1->gen == v2->gen);

        case PAIR_OF(VALUE_REGEX):
                return v1->regex == v2->regex;

        case PAIR_OF(VALUE_REAL):
                return v1->real == v2->real;

        case PAIR_OF(VALUE_NIL):
                return true;

        case PAIR_OF(VALUE_OBJECT):
                if (v1->object == v2->object) {
                        return true;
                }
                break;
        }

        if ((t0 == VALUE_NIL) || (t1 == VALUE_NIL)) {
                return false;
        }

        Value v = vm_try_2op(ty, OP_EQL, v1, v2);

        if (v.type != VALUE_NONE) {
                return v_truthy(&v);
        }

        v = vm_try_2op(ty, OP_CMP, v1, v2);

        if (v.type == VALUE_NONE) {
                return false;
        }

        return check_cmp_result(ty, v1, v2, v) == 0;
}

static bool
EqContainers(Ty *ty, Value const *v1, Value const *v2, Cycles *cs)
{
        void const *a = ContainerOf(v1);
        void const *b = ContainerOf(v2);
        i64 ia;
        i64 ib;
        u32 n0;
        bool eq;

        if (a == NULL || b == NULL || a == b) {
                return TestEquality(ty, v1, v2, cs);
        }


        CycleFlush(ty, cs);
        CycleFind(cs, a, b, &ia, &ib);

        if (ia >= 0 || ib >= 0) {
                return (ia == ib) && (v1->tags == v2->tags);
        }

        CycleEnter(cs, a, b, &n0);
        eq = TestEquality(ty, v1, v2, cs);
        CycleLeave(cs, n0);

        return eq;
}

bool
value_test_equality(Ty *ty, Value const *v1, Value const *v2)
{
        Cycles cs = {0};
        bool eq;

        if (!IsContainer(v1) || !IsContainer(v2)) {
                return TestEquality(ty, v1, v2, NULL);
        }

        eq = EqX(ty, v1, v2, &cs);

        if (!cs.aborted) {
                return eq;
        }

        SCRATCH_SAVE();

        cs = (Cycles) { .tracking = true };
        eq = EqX(ty, v1, v2, &cs);

        if (cs.used) {
                SCRATCH_RESTORE();
        }

        return eq;
}

inline static void
value_array_mark(Ty *ty, struct array *a)
{
        if (UNLIKELY(ALLOC_OF(a)->type == GC_HEAP)) {
                heap_mark(ty, (Heap *)a);
                return;
        }

        if (!CLAIM(a)) {
                return;
        }

        GCMarkOwned(ty, a, a->items);

#if defined(TY_TRACE_GC)
        if (a->items != NULL) {
                ADD_REACHED(ALLOC_OF(a->items)->size);
        }
#endif

        for (int i = 0; i < a->count; ++i) {
                MarkNext(ty, &a->items[i]);
        }
}

inline static void
trace_values(Ty *ty, Value *xs, usize n, char const *lo, char const *hi)
{
        usize i = (lo > (char const *)xs) ? (usize)(lo - (char const *)xs) / sizeof (Value) : 0;
        usize j = (hi > (char const *)xs) ? ((usize)(hi - (char const *)xs) + sizeof (Value) - 1) / sizeof (Value) : 0;

        for (j = min(j, n); i < j; ++i) {
                MarkNext(ty, &xs[i]);
        }
}

inline static void
mark_tuple(Ty *ty, Value const *v)
{
        if (v->items == NULL || !CLAIM(v->items)) {
                return;
        }

        for (int i = 0; i < v->count; ++i) {
                MarkNext(ty, &v->items[i]);
        }

        if (v->ids != NULL) {
                MARK(v->ids);
        }
}

inline static void
trace_thread(Ty *ty, Thread *t);

static void
trace_generator(Ty *ty, Generator *gen);

static void
trace_code(Ty *ty, LirCode *code);

inline static void
mark_thread(Ty *ty, Value const *v)
{
        if (MARKED(v->thread)) return;

        MARK(v->thread);
        trace_thread(ty, v->thread);
}

inline static void
trace_thread(Ty *ty, Thread *t)
{
        MarkNext(ty, &t->v);

        if (t->ctx != NULL) {
                for (Value *p = t->ctx; p->type != VALUE_NONE; ++p) {
                        MarkNext(ty, p);
                }
        }
}

inline static void
mark_string(Ty *ty, Value const *v)
{
        if (!v->ro && v->str0 != NULL) {
                MARK(v->str0);
        }
}

inline static void
mark_generator(Ty *ty, Value const *v)
{
        if (MARKED(v->gen)) {
                return;
        }

        MARK(v->gen);
        trace_generator(ty, v->gen);
}

static void
trace_generator(Ty *ty, Generator *gen)
{
        MarkNext(ty, &gen->f);

        co_state *st = gen->st;
        if (st == NULL) {
                return;
        }

        for (int i = 0; i < vN(st->stack); ++i) {
                MarkNext(ty, v_(st->stack, i));
        }

        for (int i = 0; i < vN(st->frames); ++i) {
                MarkNext(ty, &v_(st->frames, i)->f);
        }

        for (int i = 0; i < vN(st->targets); ++i) {
                Target *target = v_(st->targets, i);
                if (target->gc != NULL) {
                        MARK(target->gc);
                }
        }

        for (int i = 0; i < vN(st->try_stack); ++i) {
                struct try *t = v__(st->try_stack, i);
                for (int i = 0; i < vN(t->defer); ++i) {
                        MarkNext(ty, v_(t->defer, i));
                }
        }

        for (int i = 0; i < vN(st->to_drop); ++i) {
                MarkNext(ty, v_(st->to_drop, i));
        }

        for (int i = 0; i < vN(st->gc_roots); ++i) {
                MarkNext(ty, v_(st->gc_roots, i));
        }

        MarkNext(ty, &st->ctx);
}

inline static void
mark_function(Ty *ty, Value const *v)
{
        int n = v->info[FUN_INFO_CAPTURES]
              + ((v->type & ~VALUE_TAGGED) == VALUE_BOUND_FUNCTION);

        if (from_eval(v)) {
                MARK(v->info);
                lir_code_mark(ty, jit_code_of(v));
        }

        if (has_meta(v)) {
                Value *meta = meta_of(ty, v);
                if (!MARKED(meta)) {
                        MARK(meta);
                        MarkNext(ty, meta);
                }
        }

        if (v->xinfo != NULL) {
                MARK(v->xinfo);
        }

        if (n == 0 || MARKED(v->env)) {
                return;
        }

        MARK(v->env);

        for (int i = 0; i < n; ++i) {
                if (v->env[i] != NULL) {
                        MARK(v->env[i]);
                        MarkNext(ty, v->env[i]);
                }
        }
}

inline static void
mark_method(Ty *ty, Value const *v)
{
        MARK(v->this);
        MarkNext(ty, v->this);
}

inline static bool
sweeping(Ty const *ty)
{
        return ty->group->GCPhase == GC_PHASE_SWEEP;
}

static void
mark_lir(Ty *ty, Lir *L)
{
        if (!MARKED(L)) {
                MARK(L);
                lir_mark(ty, L);
        }
}

LirCode *
lir_code_adopt(Ty *ty, LirCode *code)
{
        LirCode *owned = gc_alloc_object_unchecked(ty, sizeof *owned, GC_JIT_CODE);

        *owned = *code;
        owned->gc_owned = true;
        xmF(code);

        if (sweeping(ty)) {
                lir_code_mark(ty, owned);
        }

        return owned;
}

Lir *
lir_adopt(Ty *ty, Lir *L)
{
        Lir *owned = gc_alloc_object_unchecked(ty, sizeof *owned, GC_LIR);

        *owned = *L;
        xmF(L);

        if (sweeping(ty)) {
                MARK(owned);
                lir_mark(ty, owned);
        }

        return owned;
}

void
lir_mark(Ty *ty, Lir *L)
{
        vfor(L->roots, value_mark(ty, it));

        for (u32 pc = 0; pc < vN(L->insts); ++pc) {
                LirInst const *in = v_(L->insts, pc);
                for (u32 i = 0; i < in->nargs; ++i) {
                        if (in->args[i].kind == LO_CODE) {
                                lir_code_mark(ty, in->args[i].code);
                        }
                }
        }
}

void
lir_code_mark(Ty *ty, LirCode *code)
{
        if (code == NULL || (code->gc_owned && MARKED(code))) {
                return;
        }

        if (code->gc_owned) {
                MARK(code);
        }

        trace_code(ty, code);
}

static void
trace_code(Ty *ty, LirCode *code)
{
        for (u32 i = 0; i < code->nroots; ++i) {
                value_mark(ty, &code->roots[i]);
        }

        lir_code_mark(ty, code->entry_code);
        lir_code_mark(ty, code->previous);

        if (code->lir != NULL) {
                lir_mark(ty, code->lir);
        }
}

inline static void
mark_pointer(Ty *ty, Value const *v)
{
        if (v->gcptr != NULL) {
                if (v->extra == &LirRefRoot && !GCRegistered(ty, v->gcptr)) {
                        return;
                }
                switch (ALLOC_OF(v->gcptr)->type) {
                case GC_ARRAY: value_array_mark(ty, v->gcptr); return;
                case GC_OBJECT: object_mark(ty, v->gcptr); return;
                case GC_DICT: dict_mark(ty, v->gcptr); return;
                case GC_SET: set_mark(ty, v->gcptr); return;
                case GC_HEAP: heap_mark(ty, v->gcptr); return;
                case GC_QUEUE: queue_mark(ty, v->gcptr); return;
                case GC_SHARED_QUEUE: shared_queue_mark(ty, v->gcptr); return;
                case GC_TUPLE: {
                        Value tuple = TUPLE(v->gcptr, NULL, ALLOC_OF(v->gcptr)->size / sizeof (Value));
                        mark_tuple(ty, &tuple);
                        return;
                }
                case GC_GENERATOR: {
                        Value gen = GENERATOR(v->gcptr);
                        mark_generator(ty, &gen);
                        return;
                }
                case GC_THREAD: {
                        Value thread = THREAD(v->gcptr);
                        mark_thread(ty, &thread);
                        return;
                }
                case GC_LIR: mark_lir(ty, v->gcptr); return;
                case GC_JIT_CODE: lir_code_mark(ty, v->gcptr); return;
                default: break;
                }
                MARK(v->gcptr);
                switch (ALLOC_OF(v->gcptr)->type) {
                case GC_VALUE:
                        MarkNext(ty, (Value *)v->gcptr);
                        break;

                case GC_FFI_AUTO:
                        MarkNext(ty, &((Value *)v->gcptr)[0]);
                        MarkNext(ty, &((Value *)v->gcptr)[1]);
                        break;
                }
        }
}

inline static void
mark_trace(Ty *ty, ThrowCtx *ctx)
{
        if (MARKED(ctx)) {
                return;
        }

        MARK(ctx);

        if (DetailedExceptions) {
                for (int i = 0; i < vN(*ctx); ++i) {
                        ValueVector *locals = v_(ctx->locals, i);
                        vfor(*locals, MarkNext(ty, it));
                }
        }
}

static inline void
_value_mark_xd(Ty *ty, Value const *v)
{
        void *arena = (v->src == 0) ? NULL : source_arena(ty, v->src);
        if (arena != NULL) {
                Expr const *src = source_lookup(ty, v->src);
                MARK(arena);
                if (src->mod != NULL) {
                        MarkArena(ty, &src->mod->arena);
                }
        }

#ifndef TY_RELEASE
        static _Thread_local int d;

        GC_STOP();
        //GCLOG("Marking: %s", SHOW(v, BASIC));
        GC_RESUME();

        ++d;
#endif

        switch (v->type & ~VALUE_TAGGED) {
        case VALUE_METHOD:           if (!MARKED(v->this)) { mark_method(ty, v); }                     break;
        case VALUE_BUILTIN_METHOD:   if (!MARKED(v->this)) { MARK(v->this); MarkNext(ty, v->this); }   break;
        case VALUE_FOREIGN_FUNCTION:
                if (v->xinfo != NULL) {
                        MARK(v->xinfo);
                        Value *owner = v->xinfo->cif_owner;
                        if (owner != NULL && !MARKED(owner)) {
                                MARK(owner);
                                MarkNext(ty, owner);
                        }
                }
                break;
        case VALUE_JIT_FUNCTION:
                lir_code_mark(ty, v->jit_code);
                if (v->xinfo != NULL) {
                        MARK(v->xinfo);
                }
                break;
        case VALUE_ARRAY:            value_array_mark(ty, v->array);                                   break;
        case VALUE_TUPLE:            mark_tuple(ty, v);                                                break;
        case VALUE_DICT:             dict_mark(ty, v->dict);                                           break;
        case VALUE_SET:              set_mark(ty, v->set);                                             break;
        case VALUE_HEAP:             heap_mark(ty, v->heap);                                           break;
        case VALUE_NATIVE_FUNCTION:
        case VALUE_BOUND_FUNCTION:
        case VALUE_FUNCTION:         mark_function(ty, v);                                             break;
        case VALUE_GENERATOR:        mark_generator(ty, v);                                            break;
        case VALUE_THREAD:           mark_thread(ty, v);                                               break;
        case VALUE_STRING:           mark_string(ty, v);                                               break;
        case VALUE_OBJECT:           object_mark(ty, v->object);                                       break;
        case VALUE_REF:              MARK(v->ref); MarkNext(ty, v->ref);                               break;
        case VALUE_BLOB:             MARK(v->blob); GCMarkOwned(ty, v->blob, v->blob->items);          break;
        case VALUE_QUEUE:            queue_mark(ty, v->queue);                                         break;
        case VALUE_SHARED_QUEUE:     shared_queue_mark(ty, v->shared_queue);                           break;
        case VALUE_PTR:              mark_pointer(ty, v);                                              break;
        case VALUE_MODULE:           MarkArena(ty, &v->mod->arena);                                    break;
        case VALUE_TRACE:            mark_trace(ty, v->ptr);                                           break;
        case VALUE_REGEX:            if (v->regex->gc) MARK(v->regex);                                 break;
        default:                                                                                       break;
        }

#ifndef TY_RELEASE
        --d;
#endif
}

enum { MARK_AHEAD = 8, MARK_CHUNK = 1024 };

inline static void
scan_slice(Ty *ty, void *p, Value *xs, usize lo, usize n)
{
        usize hi = min(n, lo + MARK_CHUNK);

        for (usize k = n; lo == 0 && k > MARK_CHUNK; k -= MARK_CHUNK) {
                xvP(ty->marking, ((GCWork) { .p = (uptr)p | 1, .lo = (k - 1) / MARK_CHUNK * MARK_CHUNK }));
        }

        for (usize i = lo; i < hi; ++i) {
                GCMarkPush(ty, &xs[i]);
        }
}

static void
scan_grey(Ty *ty, void *p, usize lo)
{
        Array *a = p;

        switch (ALLOC_OF(p)->type) {
        case GC_OBJECT:
                object_trace(ty, p);
                break;

        case GC_ARRAY:
                if (lo == 0) {
                        GCMarkOwned(ty, a, a->items);
                }
                scan_slice(ty, p, a->items, lo, a->count);
                break;

        case GC_TUPLE:
                scan_slice(ty, p, p, lo, ALLOC_OF(p)->size / sizeof (Value));
                break;

        case GC_HEAP:  heap_trace(ty, p);  break;
        case GC_DICT:  dict_trace(ty, p);  break;
        case GC_SET:   set_trace(ty, p);   break;
        case GC_QUEUE: queue_trace(ty, p); break;
        }
}

inline static bool
helper_safe(Value const *v)
{
        if (v->src != 0) {
                return false;
        }

        switch (v->type & ~VALUE_TAGGED) {
        case VALUE_FUNCTION:
        case VALUE_BOUND_FUNCTION:
        case VALUE_NATIVE_FUNCTION:
                return !from_eval(v);

        case VALUE_METHOD:
        case VALUE_BUILTIN_METHOD:
        case VALUE_REF:
        case VALUE_BLOB:
                return true;

        default:
                return false;
        }
}

static void
mark_drain(Ty *ty)
{
        GCWork ring[MARK_AHEAD];
        u32    head = 0;
        u32    n    = 0;
        u32    tick = 0;

        for (;;) {
                while (n < MARK_AHEAD && vN(ty->marking) > 0) {
                        GCWork w = vXx(ty->marking);
                        if ((w.p & 1) == 0 && ty->gc_helper != NULL && !helper_safe((Value *)w.p)) {
                                xvP(*ty->gc_helper, w);
                        } else if ((w.p & 1) == 0) {
                                _value_mark_xd(ty, (Value *)w.p);
                        } else {
                                __builtin_prefetch(ALLOC_OF(w.p & ~(uptr)1));
                                ring[(head + n++) % MARK_AHEAD] = w;
                        }
                }

                if (n == 0) {
                        break;
                }

                GCWork w = ring[head];

                head  = (head + 1) % MARK_AHEAD;
                n    -= 1;

                scan_grey(ty, (void *)(w.p & ~(uptr)1), w.lo);

                if (
                        (UNLIKELY(GCShareWanted) && (++tick % 64) == 0)
                     || (UNLIKELY(ty->gc_helper != NULL) && (vN(ty->marking) > GC_MARK_DEEP))
                ) {
                        GCShare(ty);
                }
        }
}

void
_value_mark(Ty *ty, Value const *v)
{
        enum : u64 { FAST = GC_INERT_VALUES | GC_GREY_VALUES | (1ULL << VALUE_STRING) };

        RESET_REACHED();

        if ((v->src != 0) || !((FAST >> (v->type & 63)) & 1)) {
                _value_mark_xd(ty, v);
        } else {
                GCMarkPush(ty, (Value *)v);
        }

        if (vN(ty->marking) > 0) {
                mark_drain(ty);
        }
}

inline static bool
live_key(Value const *k)
{
        return (k->type != VALUE_ZERO) && (k->type != VALUE_TOMBSTONE);
}

static void
trace_dict_items(Ty *ty, Dict *d, char const *lo, char const *hi)
{
        usize i = (lo > (char const *)d->items) ? (usize)(lo - (char const *)d->items) / sizeof (DictItem) : 0;

        for (; i < d->size && (char const *)&d->items[i] < hi; ++i) {
                if (live_key(&d->items[i].k)) {
                        MarkNext(ty, &d->items[i].k);
                        MarkNext(ty, &d->items[i].v);
                }
        }
}

static void
trace_set_items(Ty *ty, Set *s, char const *lo, char const *hi)
{
        usize i = (lo > (char const *)s->items) ? (usize)(lo - (char const *)s->items) / sizeof (SetItem) : 0;

        for (; i < s->size && (char const *)&s->items[i] < hi; ++i) {
                if (live_key(&s->items[i].k)) {
                        MarkNext(ty, &s->items[i].k);
                }
        }
}

static void
retrace_buffer(Ty *ty, Alloc *a, char const *lo, char const *hi)
{
        Alloc *o = GCBufferOwner(ty, a);

        if (o == NULL) {
                return;
        }

        Heap *h = (Heap *)o->data;

        switch (o->type) {
        case GC_ARRAY: trace_values(ty, (Value *)a->data, ((Array *)o->data)->count, lo, hi);  break;
        case GC_HEAP:  trace_values(ty, h->xs.items, h->xs.count, lo, hi);                    break;
        case GC_DICT:  trace_dict_items(ty, (Dict *)o->data, lo, hi);                        break;
        case GC_SET:   trace_set_items(ty, (Set *)o->data, lo, hi);                          break;
        case GC_QUEUE: queue_trace(ty, (Queue *)o->data);                                    break;
        }
}

inline static bool
old_buffer(Ty *ty, void const *buf)
{
        return (buf != NULL) && InGCBlocks(ALLOC_OF(buf)) && MARKED(buf);
}

static void
retrace_owner(Ty *ty, Alloc *a)
{
        void       *p   = a->data;
        Dict       *d   = p;
        Heap       *h   = p;
        void const *buf = (a->type == GC_ARRAY) ? (void const *)((Array *)p)->items
                        : (a->type == GC_HEAP)  ? (void const *)h->xs.items
                        : (a->type == GC_DICT)  ? (void const *)d->items
                        :                         (void const *)((Set *)p)->items;

        if (!old_buffer(ty, buf)) {
                switch (a->type) {
                case GC_ARRAY:
                        GCMarkOwned(ty, p, buf);
                        trace_values(ty, ((Array *)p)->items, ((Array *)p)->count, NULL, (char *)-1);
                        break;
                case GC_HEAP: heap_trace(ty, p); break;
                case GC_DICT: dict_trace(ty, p); break;
                case GC_SET:  set_trace(ty, p);  break;
                }
                return;
        }

        GCMarkOwned(ty, p, buf);

        switch (a->type) {
        case GC_HEAP:
                trace_values(ty, &h->order.by, 2, NULL, (char *)-1);
                break;

        case GC_DICT:
                MarkNext(ty, &d->dflt);
                break;
        }
}

void
GCRetrace(Ty *ty, Alloc *a, char const *lo, char const *hi)
{
        void  *p = a->data;
        Value *v = p;

        switch (a->type) {
        case GC_TUPLE:         trace_values(ty, v, a->size / sizeof (Value), lo, hi);  break;
        case GC_VALUE:         trace_values(ty, v, 1, lo, hi);                         break;
        case GC_OBJECT:        object_trace(ty, p);                                    break;
        case GC_ARRAY:
        case GC_HEAP:
        case GC_DICT:
        case GC_SET:           retrace_owner(ty, a);                                   break;
        case GC_QUEUE:         queue_trace(ty, p);                                     break;
        case GC_SHARED_QUEUE:  shared_queue_trace(ty, p);                              break;
        case GC_GENERATOR:     trace_generator(ty, p);                                 break;
        case GC_THREAD:        trace_thread(ty, p);                                    break;
        case GC_JIT_CODE:      trace_code(ty, p);                                      break;
        case GC_LIR:           lir_mark(ty, p);                                        break;
        case GC_FFI_AUTO:      trace_values(ty, v, 2, NULL, (char *)-1);               break;
        case GC_BUF_VALUES:
        case GC_BUF_DICT:
        case GC_BUF_SET:       retrace_buffer(ty, a, lo, hi);                          break;
        case GC_ENV:
                for (usize i = 0; i < a->size / sizeof (Value *); ++i) {
                        Value *cell = ((Value **)p)[i];
                        if (cell != NULL) {
                                MARK(cell);
                                MarkNext(ty, cell);
                        }
                }
                break;
        }
}

void
GCDrain(Ty *ty)
{
        mark_drain(ty);
}

Blob *
value_blob_new(Ty *ty)
{
        return mAo0(sizeof (Blob), GC_BLOB);
}

Value
value_tuple(Ty *ty, int n)
{
        Value *items = mAo(n * sizeof (Value), GC_TUPLE);

        for (int i = 0; i < n; ++i) {
                items[i] = NIL;
        }

        return TUPLE(items, NULL, n);
}

Value
value_record(Ty *ty, int n)
{
        Value *items = mAo(n * sizeof (Value), GC_TUPLE);
        i32   *ids   = uAo(n * sizeof (i32), GC_IDS);

        for (int i = 0; i < n; ++i) {
                items[i] = NIL;
                ids[i] = -1;
        }

        return TUPLE(items, ids, n);
}

Value
value_named_tuple(Ty *ty, char const *first, ...)
{
        va_list ap;
        va_start(ap, first);

        int n = 0;

        do {
                va_arg(ap, Value);
                n += 1;
        } while (va_arg(ap, char const *) != NULL);

        va_end(ap);

        Value *items = mAo(n * sizeof (Value), GC_TUPLE);
        i32   *ids   = uAo(n * sizeof (i32), GC_IDS);

        va_start(ap, first);

        ids[0] = (first[0] == '\0') ? -1 : M_ID(first);
        items[0] = va_arg(ap, Value);

        for (int i = 1; i < n; ++i) {
                char const *name = va_arg(ap, char *);
                items[i] = va_arg(ap, Value);
                ids[i] = (name[0] == '\0') ? -1 : M_ID(name);
        }

        va_end(ap);

        return TUPLE(items, ids, n);
}

Value *
tuple_get_i(Value const *tuple, int id)
{
        if (tuple->ids == NULL) {
                return NULL;
        }

        for (int i = 0; i < tuple->count; ++i) {
                if (tuple->ids[i] == id) {
                        return &tuple->items[i];
                }
        }

        return NULL;
}

Value *
tuple_get(Value const *tuple, char const *name)
{
        return tuple_get_i(tuple, M_ID(name));
}

void
value_array_extend(Ty *ty, Array *a, Array const *other)
{
        usize n = vN(*a) + vN(*other);

        if (n != 0) {
                vvR(*a, n);
        }

        vvPv(*a, *other);
}

int
tuple_get_completions(Ty *ty, Value const *v, char const *prefix, char **out, int max)
{
        int n = 0;
        int prefix_len = strlen(prefix);

        if (v->ids == NULL) return 0;

        for (int i = 0; i < v->count && n < max; ++i) {
                if (v->ids[i] == -1) continue;
                char const *name = M_NAME(v->ids[i]);
                if (strncmp(name, prefix, prefix_len) == 0) {
                        out[n++] = S2(name);
                }
        }

        return n;
}

Value
(NewInstance)(Ty *ty, int c, ...)
{
        Class *class = class_get(ty, c);
        Value object = RawObject(c);

        va_list ap;
        va_start(ap, c);

        int argc = 0;

        for (;; ++argc) {
                Value arg = va_arg(ap, Value);

                if (IsNone(arg)) {
                        break;
                }

                vmP(&arg);
        }

        if (!IsZero(class->init)) {
                (void)vm_call_method(ty, &object, &class->init, argc);
        }

        return object;
}

Value
TyPathValue(Ty *ty, char const *ctx, char const *name, Value v)
{
        Value const *f;
        Value path;

        switch (v.type) {
        case VALUE_STRING:
        case VALUE_BLOB:
        case VALUE_PTR:
                return v;

        case VALUE_OBJECT:
                f = class_lookup_method_i(ty, v.class, NAMES._path_);
                if (f == NULL) {
                        break;
                }

                path = vm_call_method(ty, &v, f, 0);

                switch (path.type) {
                case VALUE_STRING:
                case VALUE_BLOB:
                case VALUE_PTR:
                        return path;
                }

                zP(
                        "%s: %s.__path__() returned %s, expected (String | Blob | Ptr)",
                        ctx,
                        class_name(ty, v.class),
                        VSC(&path)
                );
        }

        zP("%s: expected `%s` :: PathLike but got: %s", ctx, name, VSC(&v));
}

Value
ConstructPrimitive(Ty *ty, int class_id, int argc, Value *kwargs)
{
        switch (class_id) {
        case CLASS_INT:
                return builtin_int(ty, argc, kwargs);

        case CLASS_FLOAT:
                return builtin_float(ty, argc, kwargs);

        case CLASS_STRING:
                return builtin_str(ty, argc, kwargs);

        case CLASS_BLOB:
                return builtin_blob(ty, argc, kwargs);

        case CLASS_ARRAY:
                return builtin_array(ty, argc, kwargs);

        case CLASS_DICT:
                return builtin_dict(ty, argc, kwargs);

        case CLASS_SET:
                return builtin_set(ty, argc, kwargs);

        case CLASS_HEAP:
                return builtin_heap(ty, argc, kwargs);

        case CLASS_TIME:
                return ChronoNewTime(ty, argc);

        case CLASS_DURATION:
                return ChronoNewDuration(ty, argc);

        case CLASS_TIMEDELTA:
                return ChronoNewTimeDelta(ty, argc);

        case CLASS_QUEUE:
                return builtin_queue(ty, argc, kwargs);

        case CLASS_SHARED_QUEUE:
                return builtin_shared_queue(ty, argc, kwargs);

        case CLASS_WORK_QUEUE:
                return builtin_work_queue(ty, argc, kwargs);

        case CLASS_REGEX:
                return builtin_regex(ty, argc, kwargs);

        case CLASS_REGEXV:
                return builtin_regexv(ty, argc, kwargs);

        case CLASS_OBJECT:
                return builtin_object(ty, argc, kwargs);

        case CLASS_TUPLE:
                return builtin_tuple(ty, argc, kwargs);

        case CLASS_MODULE:
                return builtin_ty_mod_load(ty, argc, kwargs);

        case CLASS_PTR:
        {
                ASSERT_ARGC("Ptr.init()", 1);
                return PTR((void *)(iptr)INT_ARG(0));
        }

        case CLASS_CLASS:
                zP("Class() is not implemented");

        case CLASS_TAG:
                zP("Tag() is not implemented");

        case CLASS_FUNCTION:
                zP("Function() is not implemented");

        case CLASS_GENERATOR:
                zP("Generator() is not implemented");

        default:
                zP("unknown primitive type: %s", class_name(ty, class_id));
        }

        UNREACHABLE();
}

Value
PrettySource(Ty *ty, Value const *v)
{
        Module *mod;
        isize start;
        isize end;

        Expr *expr;
        Stmt *stmt;

        switch (v->type) {
        case VALUE_METHOD:
                expr = expr_of(v->method);
                mod = expr->mod;
                start = expr->start.byte;
                end = expr->end.byte;
                break;

        case VALUE_FUNCTION:
        case VALUE_BOUND_FUNCTION:
        case VALUE_NATIVE_FUNCTION:
                expr = expr_of(v);
                mod = expr->mod;
                start = expr->start.byte;
                end = expr->end.byte;
                break;

        case VALUE_BUILTIN_FUNCTION:
        {
                char const *file;
                int line;
                char const *src = vm_builtin_source(v, &file, &line);
                return (src != NULL) ? vSsz(src) : NIL;
        }

        case VALUE_CLASS:
                stmt = class_get(ty, v->class)->def;
                mod = stmt->mod;
                start = stmt->start.byte;
                end = stmt->end.byte;
                break;

        default:
                return NIL;
        }

        if (mod == NULL || mod->source == NULL) {
                return NIL;
        }

        byte_vector buf = {0};

        while (start > 0 && mod->source[start - 1] != '\n') {
                --start;
        }

        if (ColorOutput) {
                TokenVector range = {0};
                TokenUnpackRange(&mod->tokens, start, end, &range);
                syntax_highlight(
                        ty,
                        &buf,
                        mod->source,
                        &range,
                        start,
                        end,
                        NULL,
                        NULL
                );
                xvF(range);
        } else {
                sxdf(&buf, "%.*s", (int)(end - start), mod->source + start);
        }

        if (vN(buf) == 0) {
                return NIL;
        }

        return vSs(vv(buf), vN(buf));
        
}

/* vim: set sts=8 sw=8 expandtab: */
