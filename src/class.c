#include <stdbool.h>
#include <string.h>

#include <string.h>

#include "value.h"
#include "alloc.h"
#include "log.h"
#include "xd.h"
#include "vec.h"
#include "itable.h"
#include "class.h"
#include "ty.h"
#include "jit/jit.h"
#include "vm.h"
#include "intern.h"
#include "dict.h"
#include "set.h"
#include "ty/thread.h"

static vec(Class *) classes;

_Atomic u32 ClassMethodEpoch;
static vec(Class *) traits;

inline static Class *
C(int i)
{
        return v__(classes, i);
}

inline static Class *
T(int i)
{
        return v__(traits, i);
}

static void
finalize(Ty *ty, Class *c);

static void
really_finalize(Ty *ty, Class *c);

static TySpinLock FinalizeLock = TY_MUTEX_INIT;
static _Thread_local int FinalizeDepth;

inline static void
FinalizeEnter(Ty *ty)
{
        if (FinalizeDepth++ == 0) {
                UnlockTy();
                TySpinLockLock(&FinalizeLock);
                LockTy();
        }
}

inline static void
FinalizeLeave(void)
{
        if (--FinalizeDepth == 0) {
                TySpinLockUnlock(&FinalizeLock);
        }
}

static char const *BuiltinClassNames[] = {
        [CLASS_ARRAY]           = "Array",
        [CLASS_BOOL]            = "Bool",
        [CLASS_BLOB]            = "Blob",
        [CLASS_CLASS]           = "Class",
        [CLASS_DICT]            = "Dict",
        [CLASS_SET]             = "Set",
        [CLASS_ERROR]           = "BaseException",
        [CLASS_RUNTIME_ERROR]   = "RuntimeError",
        [CLASS_COMPILE_ERROR]   = "CompileError",
        [CLASS_PARSE_ERROR]     = "ParseError",
        [CLASS_SYNTAX_ERROR]    = "SyntaxError",
        [CLASS_VALUE_ERROR]     = "ValueError",
        [CLASS_ASSERT_ERROR]    = "AssertionError",
        [CLASS_TIMEOUT_ERROR]   = "TimeoutError",
        [CLASS_CANCELED_ERROR]  = "CanceledError",
        [CLASS_OS_ERROR]        = "OSError",
        [CLASS_JSON_ERROR]      = "JSONError",
        [CLASS_FLOAT]           = "Float",
        [CLASS_FUNCTION]        = "Function",
        [CLASS_GENERATOR]       = "Generator",
        [CLASS_INT]             = "Int",
        [CLASS_INC_RANGE]       = "InclusiveRange",
        [CLASS_ITER]            = "Iter",
        [CLASS_ITERABLE]        = "Iterable",
        [CLASS_OBJECT]          = "Object",
        [CLASS_PTR]             = "Ptr",
        [CLASS_INTO_PTR]        = "IntoPtr",
        [CLASS_MODULE]          = "Module",
        [CLASS_QUEUE]           = "Queue",
        [CLASS_HEAP]            = "Heap",
        [CLASS_TIME]            = "Time",
        [CLASS_DURATION]        = "Duration",
        [CLASS_TIMEDELTA]       = "TimeDelta",
        [CLASS_RANGE]           = "Range",
        [CLASS_REGEX]           = "Regex",
        [CLASS_REGEXV]          = "RegexV",
        [CLASS_RE_MATCH]        = "RegexMatch",
        [CLASS_SHARED_QUEUE]    = "SharedQueue",
        [CLASS_WORK_QUEUE]      = "WorkQueue",
        [CLASS_STRING]          = "String",
        [CLASS_TAG]             = "Tag",
        [CLASS_TUPLE]           = "Tuple",
        [CLASS_TUPLE_SPEC]      = "TupleSpec"
};

static void
init(Ty *ty, Class *c, Stmt *def)
{
        c->name        = def->class->name;
        c->doc         = def->class->doc;
        c->def         = def;
        c->finalizer   = NONE;
        c->super       = (c->i != CLASS_OBJECT) ? C(CLASS_OBJECT) : NULL;
}

inline static void
MakeTrait(Ty *ty, Class *c)
{
        c->is_trait = true;
        c->ti = vN(traits);
        xvP(traits, c);
}

inline static bool
ClassImplementsTrait(Class const *c, int ti)
{
        for (;;) {
                if (vN(c->impls) > ti && v__(c->impls, ti)) {
                        return true;
                }
                if ((c = c->super) == NULL) {
                        return false;
                }
        }
}

Class *
class_get(Ty *ty, int class)
{
        return C(class);
}

Class *
class_new_empty(Ty *ty)
{
        Class *c = alloc0(sizeof *c);
        c->i = vN(classes);

        xvP(classes, c);

        if (c->i < CLASS_BUILTIN_END) {
                c->name = BuiltinClassNames[c->i];
                switch (c->i) {
                case CLASS_ITERABLE:
                case CLASS_ITER:
                case CLASS_INTO_PTR:
                        MakeTrait(ty, c);
                }
        }

        return c;
}

int
class_new(Ty *ty, Stmt *def)
{
        Class *c = class_new_empty(ty);
        init(ty, c, def);
        return c->i;
}

void
class_builtin(Ty *ty, int class, Stmt *s)
{
        Class *c = C(class);
        init(ty, c, s);
}

int
trait_new(Ty *ty, Stmt *def)
{
        int class = class_new(ty, def);
        MakeTrait(ty, C(class));
        return class;
}

int
class_get_super(Ty *ty, int class)
{
        Class *c = C(class);
        return (c->super == NULL) ? -1 : c->super->i;
}

void
class_set_super(Ty *ty, int class, int super)
{
        Class *c0 = C(class);
        Class *c1 = C(super);

        c0->super    = c1;
        c1->extended = true;

        if (!c0->is_trait || !c1->is_trait) {
                return;
        }

        for (int i = 0; i < vN(classes); ++i) {
                if (ClassImplementsTrait(v__(classes, i), c0->ti)) {
                        class_implement_trait(ty, v__(classes, i)->i, c1->i);
                }
        }
}

void
class_add_field(Ty *ty, Class *c, i32 id, Expr *type, Expr *dflt)
{
        itable_add(ty, &c->fields, id, TPTR(type, dflt));
}

void
class_add_s_field(Ty *ty, Class *c, i32 id, Expr *type, Expr *dflt)
{
        (void)type;
        (void)dflt;
        itable_add(ty, &c->s_fields, id, REF(NewZero(ty)));
        class_root_statics(ty, c);
}

inline static usize
ObjectSize(Class const *c)
{
        return sizeof (TyObject) + vN(c->fields.ids) * sizeof (Value);
}

static TyObject *
NewPristine(Class *c, void *mem)
{
        TyObject *obj = mem;

        obj->init      = false;
        obj->finalized = false;
        obj->class     = c;
        obj->dynamic   = NULL;
        obj->nslot     = vN(c->fields.ids);

        memcpy(obj->slots, LOTS_OF_NILS, obj->nslot * sizeof (Value));

        return obj;
}

static Value
InternedString(Bytes s)
{
        InternEntry *e = intern_get_n(&xD.strings, s.data, s.length);

        if (e->id < 0) {
                e = intern_put(e, (void *)(uptr)s.length);
        }

        return STRING_NOGC(e->name, s.length);
}

inline static bool
IsEmptyLiteral(Expr const *e)
{
        switch (e->type) {
        case EXPRESSION_ARRAY:
        case EXPRESSION_SET:   return vN(e->elements) == 0;
        case EXPRESSION_DICT:  return vN(e->keys) == 0 && DCX(e)->dflt == NULL;
        }

        return false;
}

bool
class_fold_field(Ty *ty, Expr const *dflt, Value *out)
{
        if (dflt == NULL) {
                return false;
        }

        if (IsEmptyLiteral(dflt)) {
                switch (dflt->type) {
                case EXPRESSION_ARRAY:  *out = ARRAY(NULL);  return true;
                case EXPRESSION_DICT:   *out = DICT(NULL);   return true;
                case EXPRESSION_SET:    *out = SET(NULL);    return true;
                }
        }

        switch (dflt->type) {
        case EXPRESSION_NIL:      *out = NIL;                           return true;
        case EXPRESSION_BOOLEAN:  *out = BOOLEAN(dflt->boolean);        return true;
        case EXPRESSION_INTEGER:  *out = INTEGER(dflt->integer);        return true;
        case EXPRESSION_REAL:     *out = REAL(dflt->real);              return true;
        case EXPRESSION_DURATION: *out = DURATION(dflt->ns);            return true;
        case EXPRESSION_STRING:   *out = InternedString(dflt->string);  return true;
        }

        return false;
}

inline static bool
IsPrefab(Value const *v)
{
        return (v->ptr == NULL)
            && (
                   (v->type == VALUE_ARRAY)
                || (v->type == VALUE_DICT)
                || (v->type == VALUE_SET)
               );
}

static TyObject *
NewProto(Ty *ty, Class *c)
{
        TyObject *proto = NewPristine(c, xmA(ObjectSize(c)));

        for (u32 i = 0; i < proto->nslot; ++i) {
                Value const *field = v_(c->fields.values, i);
                if (
                        (field->type == VALUE_PTR)
                     && class_fold_field(ty, field->ptr, &proto->slots[i])
                     && IsPrefab(&proto->slots[i])
                ) {
                        xvP(c->empty, i);
                }
        }

        return proto;
}

inline static void
Unpack(Ty *ty, Class const *c, TyObject *obj)
{
        for (u32 i = 0; i < vN(c->empty); ++i) {
                Value *v = &obj->slots[v__(c->empty, i)];
                switch (v->type) {
                case VALUE_ARRAY:  v->array = value_array_new_sized_unchecked(ty, 0);  break;
                case VALUE_DICT:   v->dict  = dict_xnew(ty);                           break;
                case VALUE_SET:    v->set   = set_xnew(ty);                            break;
                }
        }
}

TyObject *
class_new_instance(Ty *ty, int class)
{
        Class *c    = C(class);
        usize  size = ObjectSize(c);
        void  *mem  = mAo(size, GC_OBJECT);

        if (UNLIKELY(c->proto == NULL)) {
                return NewPristine(c, mem);
        }

        TyObject *obj = memcpy(mem, c->proto, size);

        if (vN(c->empty) > 0) {
                Unpack(ty, c, obj);
        }

        if (UNLIKELY(c->finalizer.type != VALUE_NONE)) {
                GCTrackFinalizable(ty, obj);
        }

        return obj;
}

Value *
class_ctor(Ty *ty, int class)
{
        Class *c = C(class);

        if (UNLIKELY(!c->really_final)) {
                FinalizeEnter(ty);
                if (!c->final) {
                        finalize(ty, c);
                }
                if (!c->really_final) {
                        really_finalize(ty, c);
                }
                FinalizeLeave();
        }

        return &c->init;
}

static vec(Class *) StaticRoots;
static TySpinLock   StaticLock = TY_MUTEX_INIT;

void
class_root_statics(Ty *ty, Class *c)
{
        if (c->rooted || vN(c->s_fields.values) == 0) {
                return;
        }

        TySpinLockLock(&StaticLock);
        if (!c->rooted) {
                c->rooted = true;
                xvP(StaticRoots, c);
        }
        TySpinLockUnlock(&StaticLock);
}

void
class_mark_statics(Ty *ty)
{
        TySpinLockLock(&StaticLock);
        for (usize i = 0; i < vN(StaticRoots); ++i) {
                Class *c = v__(StaticRoots, i);
                for (usize j = 0; j < vN(c->s_fields.values); ++j) {
                        GCMarkPush(ty, v_(c->s_fields.values, j));
                }
        }
        TySpinLockUnlock(&StaticLock);
}

char const *
class_name(Ty *ty, int class)
{
        return (class <= CLASS_TOP) ? "<top>" : C(class)->name;
}

void
class_add_static(Ty *ty, int class, char const *name, Value f)
{
        itable_put(ty, &C(class)->s_methods, name, f);
}

void
class_add_s_getter(Ty *ty, int class, char const *name, Value f)
{
        itable_put(ty, &C(class)->s_getters, name, f);
}

void
class_add_s_setter(Ty *ty, int class, char const *name, Value f)
{
        itable_put(ty, &C(class)->s_setters, name, f);
}

void
class_add_static_i(Ty *ty, int class, int id, Value f)
{
        itable_add(ty, &C(class)->s_methods, id, f);
}

void
class_add_method(Ty *ty, int class, char const *name, Value f)
{
        itable_put(ty, &C(class)->methods, name, f);
}

void
class_add_method_i(Ty *ty, int class, int id, Value f)
{
        itable_add(ty, &C(class)->methods, id, f);
}

void
class_add_getter(Ty *ty, int class, char const *name, Value f)
{
        itable_put(ty, &C(class)->getters, name, f);
}

void
class_add_getter_i(Ty *ty, int class, int id, Value f)
{
        itable_add(ty, &C(class)->getters, id, f);
}

void
class_add_setter(Ty *ty, int class, char const *name, Value f)
{
        itable_put(ty, &C(class)->setters, name, f);
}

void
class_add_setter_i(Ty *ty, int class, int id, Value f)
{
        itable_add(ty, &C(class)->setters, id, f);
}

Value *
class_lookup_field(Ty *ty, int class, int id)
{
        Class *c = C(class);
        Value *v = itable_lookup(ty, &c->s_fields, id);

        if (v == NULL) {
                return NULL;
        }

        if  (v->type != VALUE_REF) {
                return v;
        }

        return (v->ref->type != VALUE_ZERO) ? v->ref : NULL;
}

Value *
class_lookup_getter(Ty *ty, int class, char const *name, unsigned long h)
{
        InternEntry *e = intern(&xD.members, name);
        return class_lookup_getter_i(ty, class, e->id);
}

Value *
class_lookup_setter(Ty *ty, int class, char const *name, unsigned long h)
{
        InternEntry *e = intern(&xD.members, name);
        return class_lookup_setter_i(ty, class, e->id);
}

static bool log = true;
//#define pp(...)  log && printf("  " __VA_ARGS__)
#define pp(...)  0

inline static void
qput(Ty *ty, ClassVector *cq, u32 i, u32 *j, Class *c)
{
        u32 n = vC(*cq);
        u32 mask = n - 1;
        u32 j0 = (*j + n) & mask;

        pp("put pre:  i=%u j=%u n=%u j0=%u\n", i, *j, n, j0);

        if (++*j == 1 || j0 + 1 == n) {
                do svP(*cq, NULL); while (vN(*cq) != vC(*cq));
        }

        pp("put post: i=%u j=%u n=%zu j0=%u\n", i, *j, vC(*cq), j0);

        *v_(*cq, j0) = c;
}

inline static Class *
qget(Ty *ty, ClassVector *cq, u32 *i, u32 j)
{
        u32 n = vC(*cq);
        u32 mask = n - 1;
        u32 i0 = (*i + n) & mask;

        pp("get pre:  i=%u j=%u n=%u i0=%u\n", *i, j, n, i0);

        if (++*i > j) {
                return NULL;
        }

        return v__(*cq, i0);
}

typedef struct {
        bool s;
        i32 id;
        i32 target;
} PendingAlias;

typedef vec(PendingAlias) PendingAliasVec;

static i32
AliasMemberId(Class const *c, char const *name)
{
        char scratch[512];

        if (!IsPrivateMember(name)) {
                return M_ID(name);
        }

        ty_snprintf(scratch, sizeof scratch, "%s$%d", &name[1], c->i);

        return M_ID(scratch);
}

static bool
IsAliasId(i32Vector const *ids, i32 id)
{
        for (int i = 0; i < vN(*ids); ++i) {
                if (v__(*ids, i) == id) {
                        return true;
                }
        }

        return false;
}

static void
ClaimAliases(Ty *ty, Class *c0, Class const *c, PendingAliasVec *pending)
{
        if (c->def == NULL || c->def->type != STATEMENT_CLASS_DEFINITION) {
                return;
        }

        MethodAliasVec const *as = &c->def->class->aliases;

        for (int i = 0; i < vN(*as); ++i) {
                MethodAlias const *a = v_(*as, i);
                struct itable *t     = a->s ? &c0->s_methods : &c0->methods;
                i32 id               = AliasMemberId(c, a->name);
                Value *v             = itable_get(ty, t, id);

                if (v->type != VALUE_NIL) {
                        continue;
                }

                *v = ZERO;

                svP(
                        *pending,
                        ((PendingAlias) {
                                .s      = a->s,
                                .id     = id,
                                .target = AliasMemberId(c, a->target)
                        })
                );
        }
}

static void
CopyMethodsWeak(
        Ty *ty,
        struct itable *dst,
        struct itable const *src,
        i32Vector const *skip
)
{
        for (int i = 0; i < vN(src->ids); ++i) {
                i32 id = v__(src->ids, i);
                if (IsAliasId(skip, id)) {
                        continue;
                }
                Value *v = itable_get(ty, dst, id);
                if (v->type == VALUE_NIL) {
                        *v = v__(src->values, i);
                }
        }
}

static Value
ResolveAlias(
        Ty *ty,
        Class *c0,
        PendingAliasVec const *pending,
        PendingAlias const *p,
        int depth
)
{
        for (int i = 0; i < vN(*pending); ++i) {
                PendingAlias const *q = v_(*pending, i);
                if (q->s != p->s || q->id != p->target) {
                        continue;
                }
                if (depth >= vN(*pending)) {
                        return NIL;
                }
                return ResolveAlias(ty, c0, pending, q, depth + 1);
        }

        struct itable *t = p->s ? &c0->s_methods : &c0->methods;
        Value *v         = itable_lookup(ty, t, p->target);

        return (v == NULL) ? NIL : *v;
}

static void
ResolveAliases(Ty *ty, Class *c0, PendingAliasVec const *pending)
{
        for (int i = 0; i < vN(*pending); ++i) {
                PendingAlias const *p = v_(*pending, i);
                struct itable *t      = p->s ? &c0->s_methods : &c0->methods;
                i32Vector *ids        = p->s ? &c0->s_alias_ids : &c0->alias_ids;
                Value v               = ResolveAlias(ty, c0, pending, p, 0);

                xvP(*ids, p->id);

                if (v.type == VALUE_NIL) {
                        itable_remove(ty, t, p->id);
                } else {
                        *itable_get(ty, t, p->id) = v;
                }
        }
}

static void
class_resolve_all(Ty *ty, int class)
{
        Class *c  = C(class);
        Class *c0 = c;

        SCRATCH_SAVE();

        u32 i = 0;
        u32 j = 0;
        ClassVector sq = {0};
        PendingAliasVec pending = {0};

        do {
                if (c->super != NULL) {
                        qput(ty, &sq, i, &j, c->super);
                }
                for (u32 t = 0; t < vN(c->traits); ++t) {
                        qput(ty, &sq, i, &j, v__(c->traits, t));
                }
                ClaimAliases(ty, c0, c, &pending);
                if (c != c0) {
                        finalize(ty, c);
                        itable_copy_weak(ty, &c0->fields,    &c->fields);
                        CopyMethodsWeak(ty, &c0->methods, &c->methods, &c->alias_ids);
                        itable_copy_weak(ty, &c0->getters,   &c->getters);
                        itable_copy_weak(ty, &c0->setters,   &c->setters);
                        CopyMethodsWeak(ty, &c0->s_methods, &c->s_methods, &c->s_alias_ids);
                        itable_copy_weak(ty, &c0->s_getters, &c->s_getters);
                        itable_copy_weak(ty, &c0->s_setters, &c->s_setters);
                        itable_copy_weak(ty, &c0->s_fields,  &c->s_fields);
                        class_root_statics(ty, c);
                }
        } while ((c = qget(ty, &sq, &i, j)) != NULL);

        ResolveAliases(ty, c0, &pending);

        SCRATCH_RESTORE();
}

Value *
class_lookup_method(Ty *ty, int class, char const *name, unsigned long h)
{
        InternEntry *e = intern(&xD.members, name);
        return class_lookup_method_i(ty, class, e->id);
}

Value *
class_lookup_static(Ty *ty, int class, char const *name, unsigned long h)
{
        InternEntry *e = intern(&xD.members, name);
        return class_lookup_s_method_i(ty, class, e->id);
}

Value *
class_lookup_immediate_i(Ty *ty, int class, int id)
{
        return itable_lookup(ty, &C(class)->methods, id);
}

Value *
class_lookup_immediate(Ty *ty, int class, char const *name, unsigned long h)
{
        InternEntry *e = intern(&xD.members, name);
        return class_lookup_immediate_i(ty, class, e->id);
}

Value
class_get_finalizer(Ty *ty, int class)
{
      return C(class)->finalizer;
}

bool
class_is_trait(Ty *ty, int class)
{
        return C(class)->is_trait;
}

void
class_implement_trait(Ty *ty, int class, int trait)
{
        Class *restrict c = C(class);
        Class *restrict t = C(trait);

        while (vN(c->impls) <= t->ti) {
                xvP(c->impls, false);
        }

        if (!v__(c->impls, t->ti)) {
                xvP(c->traits, t);
                *v_(c->impls, t->ti) = true;
                if (t->super != NULL && t->super->is_trait) {
                        class_implement_trait(ty, c->i, t->super->i);
                }
        }
}

bool
class_is_subclass(Ty *ty, int sub, int super)
{
        if (
                (sub   == super)
             || (super == CLASS_TOP)
             || (sub   == CLASS_BOTTOM)
        ) {
                return true;
        }

        if (
                (sub   == CLASS_TOP)
             || (sub   == CLASS_NIL)
             || (super == CLASS_BOTTOM)
             || (super == CLASS_NIL)
        ) {
                return false;
        }

        Class *c = C(sub);
        Class *cc = C(super);

        if (!c->is_trait && cc->is_trait) {
                return ClassImplementsTrait(c, cc->ti);
        }

        for (;;) {
                if (c->super == cc) {
                        return true;
                }
                if ((c = c->super) == NULL) {
                        return false;
                }
        }
}

static int
completions(
        Ty *ty,
        int class,
        char const *prefix,
        ExprVec *out,
        int_vector *depths,
        int depth
)
{
        if (class < 0) {
                return 0;
        }

        Class *c = C(class);
        int n = vN(*out);
        int prefix_len = (prefix == NULL) ? 0 : strlen(prefix);

        for (int i = 0; i < vN(c->def->class->methods); ++i) {
                Expr *field = v__(c->def->class->methods, i);
                if (s_eq_n(field->fn->name, prefix, prefix_len)) {
                        xvP(*out, field);
                        xvP(*depths, depth);
                }
        }

        for (int i = 0; i < vN(c->def->class->getters); ++i) {
                Expr *field = v__(c->def->class->getters, i);
                if (s_eq_n(field->fn->name, prefix, prefix_len)) {
                        xvP(*out, field);
                        xvP(*depths, depth);
                }
        }

        for (int i = 0; i < vN(c->def->class->fields); ++i) {
                Expr *field = v__(c->def->class->fields, i);
                if (
                        (
                                (field->type == EXPRESSION_IDENTIFIER)
                             && s_eq_n(field->identifier, prefix, prefix_len)
                        )
                     || (
                                (field->type == EXPRESSION_EQ)
                             && s_eq_n(field->target->identifier, prefix, prefix_len)
                        )
                ) {
                        xvP(*out, field);
                        xvP(*depths, depth);
                }
        }

        if (c->super != NULL) {
                completions(ty, c->super->i, prefix, out, depths, depth + 1);
        }

        return (int)vN(*out) - n;
}

int
class_completions(
        Ty *ty,
        int class,
        char const *prefix,
        ExprVec *out,
        int_vector *depths
)
{
        return completions(ty, class, prefix, out, depths, 0);
}

struct itable *
class_methods(Ty *ty, int class)
{
        return &C(class)->methods;
}

struct itable *
class_static_methods(Ty *ty, int class)
{
        return &C(class)->s_methods;
}

struct itable *
class_getters(Ty *ty, int class)
{
        return &C(class)->getters;
}

struct itable *
class_setters(Ty *ty, int class)
{
        return &C(class)->setters;
}

char const *
class_doc(Ty *ty, int class)
{
        return C(class)->doc;
}

void
class_finalize_all(Ty *ty)
{
        class_finalize_from(ty, 0);
}

void
class_finalize_from(Ty *ty, int first)
{
        FinalizeEnter(ty);
        for (int i = 0; i < vN(classes); ++i) {
                Class *c = C(i);
                if  (c->final && !c->really_final && i >= first) {
                        really_finalize(ty, c);
                }
                if (!c->final) {
                        finalize(ty, c);
                }
        }
        FinalizeLeave();
}

Expr *
FieldIdentifier(Expr const *field)
{
        if (field == NULL) {
                return NULL;
        }

        if (field->type == EXPRESSION_IDENTIFIER) {
                return (Expr *)field;
        }

        if (
                (field->type == EXPRESSION_EQ)
             && (field->target->type == EXPRESSION_IDENTIFIER)
        ) {
                return field->target;
        }

        return NULL;
}

Expr *
FindMethodImmediate(ExprVec const *ms, char const *name)
{
        char const *dollar;

        for (int i = 0; i < vN(*ms); ++i) {
                if (s_eq(name, v__(*ms, i)->fn->name)) {
                        return v__(*ms, i);
                } else if (
                        (v__(*ms, i)->fn->name[0] == '_')
                     && ((dollar = strchr(name, '$')) != NULL)
                     && (strlen(v__(*ms, i)->fn->name + 1) == dollar - name)
                     && (memcmp(name, v__(*ms, i)->fn->name + 1, dollar - name) == 0)
                ) {
                        return v__(*ms, i);
                }
        }

        return NULL;
}

Expr *
FindGetter(Class const *c, char const *name)
{
        while (c != NULL && c->def != NULL) {
                Expr *m = FindMethodImmediate(&c->def->class->getters, name);
                if (m != NULL) {
                        return m;
                }
                for (int i = 0; i < vN(c->traits); ++i) {
                        m = FindGetter(v__(c->traits, i), name);
                        if (m != NULL) {
                                return m;
                        }
                }
                c = c->super;
        }

        return NULL;
}

Expr *
FindSetter(Class const *c, char const *name)
{
        while (c != NULL && c->def != NULL) {
                Expr *m = FindMethodImmediate(&c->def->class->setters, name);
                if (m != NULL) {
                        return m;
                }
                for (int i = 0; i < vN(c->traits); ++i) {
                        m = FindSetter(v__(c->traits, i), name);
                        if (m != NULL) {
                                return m;
                        }
                }
                c = c->super;
        }

        return NULL;
}

MethodAlias const *
FindAliasImmediate(Class const *c, char const *name, bool s)
{
        char const *dollar;

        if (
                (c == NULL)
             || (c->def == NULL)
             || (c->def->type != STATEMENT_CLASS_DEFINITION)
        ) {
                return NULL;
        }

        MethodAliasVec const *as = &c->def->class->aliases;

        for (int i = 0; i < vN(*as); ++i) {
                MethodAlias const *a = v_(*as, i);
                if (a->s != s) {
                        continue;
                }
                if (s_eq(name, a->name)) {
                        return a;
                }
                if (
                        (a->name[0] == '_')
                     && ((dollar = strchr(name, '$')) != NULL)
                     && (strlen(a->name + 1) == (usize)(dollar - name))
                     && (memcmp(name, a->name + 1, dollar - name) == 0)
                ) {
                        return a;
                }
        }

        return NULL;
}

static Expr *
FindMethodFrom(Class const *c0, Class const *c, char const *name, int depth)
{
        MethodAlias const *a;

        while (c != NULL && c->def != NULL) {
                Expr *m = FindMethodImmediate(&c->def->class->methods, name);
                if (m != NULL) {
                        return m;
                }
                if ((a = FindAliasImmediate(c, name, false)) != NULL) {
                        if (depth > 64) {
                                return NULL;
                        }
                        return IsPrivateMember(a->target)
                             ? FindMethodFrom(c, c, a->target, depth + 1)
                             : FindMethodFrom(c0, c0, a->target, depth + 1);
                }
                for (int i = 0; i < vN(c->traits); ++i) {
                        m = FindMethodFrom(c0, v__(c->traits, i), name, depth);
                        if (m != NULL) {
                                return m;
                        }
                }
                c = c->super;
        }

        return NULL;
}

Expr *
FindMethod(Class const *c, char const *name)
{
        return FindMethodFrom(c, c, name, 0);
}

static Expr *
FindStaticFrom(Class const *c0, Class const *c, char const *name, int depth)
{
        MethodAlias const *a;

        while (c != NULL && c->def != NULL) {
                Expr *m = FindMethodImmediate(&c->def->class->s_methods, name);
                if (m != NULL) {
                        return m;
                }
                if ((a = FindAliasImmediate(c, name, true)) != NULL) {
                        if (depth > 64) {
                                return NULL;
                        }
                        return IsPrivateMember(a->target)
                             ? FindStaticFrom(c, c, a->target, depth + 1)
                             : FindStaticFrom(c0, c0, a->target, depth + 1);
                }
                for (int i = 0; i < vN(c->traits); ++i) {
                        m = FindStaticFrom(c0, v__(c->traits, i), name, depth);
                        if (m != NULL) {
                                return m;
                        }
                }
                c = c->super;
        }

        return NULL;
}

Expr *
FindStatic(Class const *c, char const *name)
{
        return FindStaticFrom(c, c, name, 0);
}

Expr *
FindStaticGetter(Class const *c, char const *name)
{
        while (c != NULL && c->def != NULL) {
                Expr *m = FindMethodImmediate(&c->def->class->s_getters, name);
                if (m != NULL) {
                        return m;
                }
                for (int i = 0; i < vN(c->traits); ++i) {
                        m = FindStaticGetter(v__(c->traits, i), name);
                        if (m != NULL) {
                                return m;
                        }
                }
                c = c->super;
        }

        return NULL;
}

Expr *
FindStaticSetter(Class const *c, char const *name)
{
        while (c != NULL && c->def != NULL) {
                Expr *m = FindMethodImmediate(&c->def->class->s_setters, name);
                if (m != NULL) {
                        return m;
                }
                for (int i = 0; i < vN(c->traits); ++i) {
                        m = FindStaticSetter(v__(c->traits, i), name);
                        if (m != NULL) {
                                return m;
                        }
                }
                c = c->super;
        }

        return NULL;
}

Expr *
FindFieldImmediate(ExprVec const *fs, char const *name)
{
        for (int i = 0; i < vN(*fs); ++i) {
                Expr *field = v__(*fs, i);
                if (s_eq(FieldIdentifier(field)->identifier, name)) {
                        return field;
                }
        }

        return NULL;
}

Expr *
FindField(Class const *c, char const *name)
{
        while (c != NULL && c->def != NULL) {
                Expr *m = FindFieldImmediate(&c->def->class->fields, name);
                if (m != NULL) {
                        return m;
                }
                for (int i = 0; i < vN(c->traits); ++i) {
                        m = FindField(v__(c->traits, i), name);
                        if (m != NULL) {
                                return m;
                        }
                }
                c = c->super;
        }

        return NULL;
}

Expr *
FindStaticField(Class const *c, char const *name)
{
        while (c != NULL && c->def != NULL) {
                Expr *m = FindFieldImmediate(&c->def->class->s_fields, name);
                if (m != NULL) {
                        return m;
                }
                for (int i = 0; i < vN(c->traits); ++i) {
                        m = FindStaticField(v__(c->traits, i), name);
                        if (m != NULL) {
                                return m;
                        }
                }
                c = c->super;
        }

        return NULL;
}

inline static void
eliminate_refs(struct itable *t)
{
        for (u32 i = 0; i < vN(t->values); ++i) {
                Value *v = v_(t->values, i);
                if (v->type == VALUE_REF) {
                        *v = *v->ref;
                }
        }
}

inline static void
jit_methods(Ty *ty, struct itable *t)
{
        for (u32 i = 0; i < vN(t->values); ++i) {
                Value *v = v_(t->values, i);
                if ((v->type == VALUE_FUNCTION) && expr_of(v)->fn->must_jit) {
                        if (UNLIKELY(try_jit_now(ty, v) == NULL)) {
                                zP("failed to JIT compile function %s", SHOW(v));
                        }
                }
        }
}

static void
really_finalize(Ty *ty, Class *c)
{
        eliminate_refs(&c->s_fields);
        eliminate_refs(&c->s_methods);
        eliminate_refs(&c->s_getters);
        eliminate_refs(&c->s_setters);
        eliminate_refs(&c->methods);
        eliminate_refs(&c->getters);
        eliminate_refs(&c->setters);

        jit_methods(ty, &c->s_methods);
        jit_methods(ty, &c->s_getters);
        jit_methods(ty, &c->s_setters);
        jit_methods(ty, &c->methods);
        jit_methods(ty, &c->getters);
        jit_methods(ty, &c->setters);

        if (vN(c->offsets_r) > NAMES.init) {
                u16 off = v__(c->offsets_r, NAMES.init);
                if ((off >> OFF_SHIFT) == OFF_METHOD) {
                        c->init = v__(c->methods.values, off & OFF_MASK);
                }
        }

        if (vN(c->offsets_r) > NAMES._free_) {
                u16 off = v__(c->offsets_r, NAMES._free_);
                if ((off >> OFF_SHIFT) == OFF_METHOD) {
                        c->finalizer = v__(c->methods.values, off & OFF_MASK);
                }
        }

        c->proto = NewProto(ty, c);

        c->really_final = true;
}

static i16
decorated_slot(Class *c, Expr const *meth)
{
        for (int i = 0; i < vN(c->fields.values); ++i) {
                Value const *v = v_(c->fields.values, i);
                if ((v->type == VALUE_PTR) && (v->extra == meth)) {
                        return i;
                }
        }

        UNREACHABLE();
}

static void
cache_offsets(
        Ty *ty,
        Class *c,
        u16Vector *offsets,
        struct itable const *table,
        u8 type,
        Expr *(*find)(Class const *, char const *)
)
{
        for (int i = 0; i < vN(table->ids); ++i) {
                i32 id    = v__(table->ids, i);
                u16 off   = (u16)i;
                u16 flags = type;
                while (vN(*offsets) <= id) {
                        xvP(*offsets, OFF_NOT_FOUND);
                }
                if (find != NULL) {
                        Expr const *meth = (*find)(c, M_NAME(id));
                        if (meth != NULL && vN(meth->fn->decorators) > 0) {
                                flags |= OFF_DECORATED;
                                off = decorated_slot(c, meth);
                        }
                }
                *v_(*offsets, id) = (flags << OFF_SHIFT) | off;
        }
}

static void
finalize(Ty *ty, Class *c)
{
        if (c->final) {
                return;
        }

        class_resolve_all(ty, c->i);

        cache_offsets(ty, c, &c->offsets_r, &c->fields,  OFF_FIELD,  NULL);
        cache_offsets(ty, c, &c->offsets_r, &c->methods, OFF_METHOD, FindMethod);
        cache_offsets(ty, c, &c->offsets_r, &c->getters, OFF_GETTER, FindGetter);
        cache_offsets(ty, c, &c->offsets_w, &c->fields,  OFF_FIELD,  NULL);
        cache_offsets(ty, c, &c->offsets_w, &c->setters, OFF_SETTER, FindSetter);

        c->final = true;
}

void
class_refresh_offsets(Ty *ty, int class)
{
        Class *c = C(class);

        if (!c->final) {
                return;
        }

        cache_offsets(ty, c, &c->offsets_r, &c->fields,  OFF_FIELD,  NULL);
        cache_offsets(ty, c, &c->offsets_r, &c->methods, OFF_METHOD, FindMethod);
        cache_offsets(ty, c, &c->offsets_r, &c->getters, OFF_GETTER, FindGetter);
        cache_offsets(ty, c, &c->offsets_w, &c->fields,  OFF_FIELD,  NULL);
        cache_offsets(ty, c, &c->offsets_w, &c->setters, OFF_SETTER, FindSetter);

        atomic_fetch_add_explicit(&ClassMethodEpoch, 1, memory_order_release);
}

void
class_reset(Ty *ty)
{
        for (int i = 0; i < vN(classes); ++i) {
                xvF(v__(classes, i)->empty);
                xmF(v__(classes, i)->proto);
                xmF(v__(classes, i));
        }

        v0(classes);
        v0(traits);
}

int
class_count(Ty *ty)
{
        return vN(classes);
}

/* vim: set sts=8 sw=8 expandtab: */
