#ifndef OPERATORS_H_INCLUDED
#define OPERATORS_H_INCLUDED

#include <math.h>

#include <ffi.h>

#include "ty.h"
#include "dict.h"
#include "set.h"
#include "queue.h"
#include "str.h"
#include "value.h"
#include "xd.h"
#include "vm.h"
#include "chrono.h"

#define     look(i) (&STACK.items[STACK.count - 1] + i)
#define COMPLETE(x) do { Value x__ = x; STACK.items[--STACK.count - 1] = x__; return true; } while (0)

inline static bool
op_builtin_add(Ty *ty)
{
        Value const *left = look(-1);
        Value const *right = look(0);

        usize n;
        ffi_type *t;

        Value v;

        switch (PACK_TYPES(left->type, right->type)) {
        case PAIR_OF(VALUE_DURATION):
                COMPLETE(DURATION(ChronoAdd(ty, left->ns, right->ns)));

        case PAIR_OF(VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_DURATION,  VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_TIMEDELTA, VALUE_DURATION):
                COMPLETE(TIMEDELTA(ChronoAdd(ty, left->ns, right->ns)));

        case PACK_TYPES(VALUE_DURATION,  VALUE_TIME):
        case PACK_TYPES(VALUE_TIMEDELTA, VALUE_TIME):
                SWAP(Value const *, left, right);
        case PACK_TYPES(VALUE_TIME, VALUE_DURATION):
        case PACK_TYPES(VALUE_TIME, VALUE_TIMEDELTA):
                COMPLETE(TIME(ChronoAdd(ty, left->ns, right->ns), left->clk));

        case PAIR_OF(VALUE_INTEGER):
                COMPLETE(INTEGER(left->z + right->z));

        case PAIR_OF(VALUE_REAL):
                COMPLETE(REAL(left->real + right->real));

        case PAIR_OF(VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->boolean + right->boolean));

        case PACK_TYPES(VALUE_REAL, VALUE_INTEGER):
                COMPLETE(REAL(left->real + right->z));

        case PACK_TYPES(VALUE_INTEGER, VALUE_REAL):
                COMPLETE(REAL(left->z + right->real));

        case PACK_TYPES(VALUE_INTEGER, VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->z + right->boolean));

        case PACK_TYPES(VALUE_BOOLEAN, VALUE_INTEGER):
                COMPLETE(INTEGER(left->boolean + right->z));

        case PAIR_OF(VALUE_STRING):
        {
                if  (sN(*left) == 0) COMPLETE(*right);
                if (sN(*right) == 0) COMPLETE(*left);

                n = sN(*left) + sN(*right);
                v = STRING(value_string_alloc(ty, n), n);

                memcpy(
                        (void *)ss(v),
                        ss(*left),
                        sN(*left)
                );

                memcpy(
                        (void *)(ss(v) + sN(*left)),
                        ss(*right),
                        sN(*right)
                );

                COMPLETE(v);
        }

        case PACK_TYPES(VALUE_STRING, VALUE_INTEGER):
                COMPLETE(OffsetString(left, right->z));

        case PACK_TYPES(VALUE_STRING, VALUE_BOOLEAN):
                COMPLETE(OffsetString(left, right->boolean));

        case PACK_TYPES(VALUE_INTEGER, VALUE_PTR):
                SWAP(Value const *, left, right);
        case PACK_TYPES(VALUE_PTR, VALUE_INTEGER):
                t = (left->extra == NULL) ? &ffi_type_uint8 : left->extra;
                COMPLETE(TPTR(left->extra, (char *)left->ptr + right->z * t->size));

        case PAIR_OF(VALUE_ARRAY):
        {
                if  (vN(*left->array) == 0) COMPLETE(ARRAY(ArrayClone(ty, right->array)));
                if (vN(*right->array) == 0) COMPLETE(ARRAY(ArrayClone(ty, left->array)));

                n = vN(*left->array) + vN(*right->array);

                v = ARRAY(vAn(n));
                v.array->count = n;

                memcpy(
                        vv(*v.array),
                        vv(*left->array),
                        vN(*left->array) * sizeof (Value)
                );

                memcpy(
                        vv(*v.array) + vN(*left->array),
                        vv(*right->array),
                        vN(*right->array) * sizeof (Value)
                );

                COMPLETE(v);
        }

        case PAIR_OF(VALUE_BLOB):
        {
                Blob *b = value_blob_new(ty);
                uvPn(*b, vv(*left->blob), vN(*left->blob));
                uvPn(*b, vv(*right->blob), vN(*right->blob));
                COMPLETE(BLOB(b));
        }

        case PAIR_OF(VALUE_QUEUE):
        case PACK_TYPES(VALUE_QUEUE, VALUE_ARRAY):
        {
                Queue *q = QueueClone(ty, left->queue);
                NOGC(q);
                queue_extend(ty, q, *right);
                OKGC(q);
                COMPLETE(QUEUE(q));
        }

        case PAIR_OF(VALUE_DICT):
        {
                Dict *new = DictClone(ty, left->dict);
                NOGC(new);

                DictUpdate(ty, new, right->dict);

                OKGC(new);

                COMPLETE(DICT(new));
        }
        }

        return false;
}

inline static bool
op_builtin_mul(Ty *ty)
{
        Value const *left = look(-1);
        Value const *right = look(0);

        Value v;

        switch (PACK_TYPES(left->type, right->type)) {
        case PACK_TYPES(VALUE_INTEGER, VALUE_DURATION):
        case PACK_TYPES(VALUE_INTEGER, VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_REAL,    VALUE_DURATION):
        case PACK_TYPES(VALUE_REAL,    VALUE_TIMEDELTA):
                SWAP(Value const *, left, right);
        case PACK_TYPES(VALUE_DURATION,  VALUE_INTEGER):
        case PACK_TYPES(VALUE_TIMEDELTA, VALUE_INTEGER):
        case PACK_TYPES(VALUE_DURATION,  VALUE_REAL):
        case PACK_TYPES(VALUE_TIMEDELTA, VALUE_REAL):
                COMPLETE(ChronoScaled(left, ChronoScale(ty, left->ns, right)));

        case PAIR_OF(VALUE_INTEGER):
                COMPLETE(INTEGER(left->z * right->z));

        case PAIR_OF(VALUE_REAL):
                COMPLETE(REAL(left->real * right->real));

        case PAIR_OF(VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->boolean * right->boolean));

        case PACK_TYPES(VALUE_REAL, VALUE_INTEGER):
                COMPLETE(REAL(left->real * right->z));

        case PACK_TYPES(VALUE_INTEGER, VALUE_REAL):
                COMPLETE(REAL(left->z * right->real));

        case PACK_TYPES(VALUE_BOOLEAN, VALUE_INTEGER):
                COMPLETE(INTEGER(left->boolean * right->z));

        case PACK_TYPES(VALUE_INTEGER, VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->z * right->boolean));

        case PACK_TYPES(VALUE_BOOLEAN, VALUE_REAL):
                COMPLETE(REAL(left->boolean * right->real));

        case PACK_TYPES(VALUE_REAL, VALUE_BOOLEAN):
                COMPLETE(REAL(left->real * right->boolean));

        case PACK_TYPES(VALUE_STRING, VALUE_INTEGER):
        {
                if (right->z <= 0) {
                        COMPLETE(STRING_EMPTY);
                }

                usize m = sN(*left);
                usize n = m * right->z;
                u8   *s = (u8 *)value_string_alloc(ty, n);

                if (m == 1) {
                        memset(s, ss(*left)[0], n);
                } else if (m > 0) {
                        memcpy(s, ss(*left), m);
                        for (usize k = m; k < n; k *= 2) {
                                memcpy(s + k, s, min(k, n - k));
                        }
                }

                COMPLETE(STRING(s, n));
        }

        case PACK_TYPES(VALUE_STRING, VALUE_BOOLEAN):
                COMPLETE(right->boolean ? *left : STRING_EMPTY);


        case PAIR_OF(VALUE_ARRAY):
                v = ARRAY(vAn(vN(*left->array) * vN(*right->array)));
                gP(&v);
                for (int i = 0; i < vN(*left->array); ++i) {
                        for (int j = 0; j < vN(*right->array); ++j) {
                                vPx(
                                        *v.array,
                                        PAIR(
                                                v__(*left->array, i),
                                                v__(*right->array, j)
                                        )
                                );
                        }
                }
                gX();
                COMPLETE(v);

        case PACK_TYPES(VALUE_ARRAY, VALUE_INTEGER):
        {
                if (right->z <= 0) {
                        COMPLETE(ARRAY(vAn(0)));
                }
                v = ARRAY(vAn(vN(*left->array) * right->z));
                vN(*v.array) = vN(*left->array) * right->z;
                for (int i = 0; i < right->z; ++i) {
                        memcpy(
                                v.array->items + i * left->array->count,
                                left->array->items,
                                left->array->count * sizeof (Value)
                        );
                }

                COMPLETE(v);
        }

        case PACK_TYPES(VALUE_ARRAY, VALUE_BOOLEAN):
                if (right->boolean) {
                        COMPLETE(ARRAY(ArrayClone(ty, left->array)));
                } else {
                        COMPLETE(ARRAY(vAn(0)));
                }
        }

        return false;
}

inline static bool
op_builtin_div(Ty *ty)
{
        Value const *left = look(-1);
        Value const *right = look(0);

        switch (PACK_TYPES(left->type, right->type)) {
        case PACK_TYPES(VALUE_DURATION,  VALUE_INTEGER):
        case PACK_TYPES(VALUE_TIMEDELTA, VALUE_INTEGER):
        case PACK_TYPES(VALUE_DURATION,  VALUE_REAL):
        case PACK_TYPES(VALUE_TIMEDELTA, VALUE_REAL):
                COMPLETE(ChronoScaled(left, ChronoDivide(ty, left->ns, right)));

        case PAIR_OF(VALUE_DURATION):
        case PAIR_OF(VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_DURATION,  VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_TIMEDELTA, VALUE_DURATION):
                if (right->ns == 0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(REAL((double)left->ns / (double)right->ns));

        case PAIR_OF(VALUE_INTEGER):
                if (right->z == 0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(INTEGER(IntDiv(left->z, right->z)));

        case PAIR_OF(VALUE_REAL):
                if (right->real == 0.0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(REAL(left->real / right->real));

        case PACK_TYPES(VALUE_REAL, VALUE_INTEGER):
                if (right->z == 0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(REAL(left->real / right->z));

        case PACK_TYPES(VALUE_INTEGER, VALUE_REAL):
                if (right->real == 0.0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(REAL(left->z / right->real));

        case PACK_TYPES(VALUE_BOOLEAN, VALUE_REAL):
                if (right->real == 0.0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(REAL(left->boolean / right->real));
        }

        return false;
}

inline static bool
op_builtin_sub(Ty *ty)
{
        Value const *left = look(-1);
        Value const *right = look(0);

        Value v;
        ffi_type *t;

        switch (PACK_TYPES(left->type, right->type)) {
        case PAIR_OF(VALUE_DURATION):
        case PAIR_OF(VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_DURATION,  VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_TIMEDELTA, VALUE_DURATION):
                COMPLETE(TIMEDELTA(ChronoSub(ty, left->ns, right->ns)));

        case PACK_TYPES(VALUE_TIME, VALUE_DURATION):
        case PACK_TYPES(VALUE_TIME, VALUE_TIMEDELTA):
                COMPLETE(TIME(ChronoSub(ty, left->ns, right->ns), left->clk));

        case PAIR_OF(VALUE_TIME):
                COMPLETE(TIMEDELTA(ChronoSpan(ty, left, right)));

        case PAIR_OF(VALUE_INTEGER):
                COMPLETE(INTEGER(left->z - right->z));

        case PAIR_OF(VALUE_REAL):
                COMPLETE(REAL(left->real - right->real));

        case PAIR_OF(VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->boolean - (int)right->boolean));

        case PACK_TYPES(VALUE_REAL, VALUE_INTEGER):
                COMPLETE(REAL(left->real - right->z));

        case PACK_TYPES(VALUE_INTEGER, VALUE_REAL):
                COMPLETE(REAL(left->z - right->real));

        case PACK_TYPES(VALUE_BOOLEAN, VALUE_INTEGER):
                COMPLETE(INTEGER(left->boolean - right->z));

        case PACK_TYPES(VALUE_INTEGER, VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->z - right->boolean));

        case PACK_TYPES(VALUE_STRING, VALUE_INTEGER):
                COMPLETE(OffsetString(left, -right->z));

        case PACK_TYPES(VALUE_STRING, VALUE_BOOLEAN):
                COMPLETE(OffsetString(left, -(int)right->boolean));

        case PACK_TYPES(VALUE_PTR, VALUE_INTEGER):
                t = (left->extra == NULL) ? &ffi_type_uint8 : left->extra;
                COMPLETE(TPTR(left->extra, ((char *)left->ptr) - right->z * t->size));

        case PACK_TYPES(VALUE_PTR, VALUE_BOOLEAN):
                t = (left->extra == NULL) ? &ffi_type_uint8 : left->extra;
                COMPLETE(TPTR(left->extra, ((char *)left->ptr) - right->boolean * t->size));

        case PACK_TYPES(VALUE_PTR, VALUE_PTR):
                if (left->extra != right->extra) {
                        zP("attempt to subtract pointers of different types");
                }
                t = (left->extra == NULL) ? &ffi_type_uint8 : left->extra;
                COMPLETE(INTEGER(((char *)left->ptr - (char *)right->ptr) / t->size));

        case PAIR_OF(VALUE_DICT):
        {
                Value new = DICT(DictClone(ty, left->dict));
                NOGC(new.dict);

                vm_push(ty, right);
                dict_subtract(ty, &new, 1, NULL);
                vm_pop(ty);

                OKGC(new.dict);

                COMPLETE(new);
        }

        case PAIR_OF(VALUE_SET):
                COMPLETE(SET(SetSubtract(ty, left->set, right->set)));

        case PACK_TYPES(VALUE_DICT, VALUE_SET):
        {
                Dict *new = DictClone(ty, left->dict);
                NOGC(new);
                DictDropKeys(ty, new, right->set);
                OKGC(new);
                COMPLETE(DICT(new));
        }
        }

        return false;
}

inline static bool
op_builtin_mod(Ty *ty)
{
        Value const *left = look(-1);
        Value const *right = look(0);

        switch (PACK_TYPES(left->type, right->type)) {
        case PAIR_OF(VALUE_DURATION):
                if (right->ns == 0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(DURATION(left->ns % right->ns));

        case PAIR_OF(VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_DURATION,  VALUE_TIMEDELTA):
        case PACK_TYPES(VALUE_TIMEDELTA, VALUE_DURATION):
                if (right->ns == 0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(TIMEDELTA(ChronoMod(left->ns, right->ns)));

        case PACK_TYPES(VALUE_INTEGER, VALUE_INTEGER):
                if (right->z == 0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(INTEGER(IntMod(left->z, right->z)));

        case PACK_TYPES(VALUE_REAL, VALUE_INTEGER):
                if (right->z == 0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(REAL(fmod(left->real, right->z)));

        case PACK_TYPES(VALUE_INTEGER, VALUE_REAL):
                if (right->real == 0.0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(REAL(fmod(left->z, right->real)));

        case PACK_TYPES(VALUE_REAL, VALUE_REAL):
                if (right->real == 0.0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(REAL(fmod(left->real, right->real)));
        }

        return false;
}

inline static bool
op_builtin_divmod(Ty *ty)
{
        Value const *left = look(-1);
        Value const *right = look(0);

        switch (PACK_TYPES(left->type, right->type)) {
        case PAIR_OF(VALUE_INTEGER):
                if (right->z == 0) {
                        ZeroDividePanic(ty);
                }
                COMPLETE(PAIR(INTEGER(IntDiv(left->z, right->z)), INTEGER(IntMod(left->z, right->z))));
        }

        return false;
}

inline static bool
op_builtin_and(Ty *ty)
{
        Value const *left = look(-1);
        Value const *right = look(0);

        switch (PACK_TYPES(left->type, right->type)) {
        case PAIR_OF(VALUE_INTEGER):
                COMPLETE(INTEGER(left->z & right->z));

        case PAIR_OF(VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->boolean & right->boolean));

        case PACK_TYPES(VALUE_INTEGER, VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->z & right->boolean));

        case PACK_TYPES(VALUE_BOOLEAN, VALUE_INTEGER):
                COMPLETE(INTEGER(left->boolean & right->z));

        case PAIR_OF(VALUE_SET):
                COMPLETE(SET(SetIntersect(ty, left->set, right->set)));

        case PACK_TYPES(VALUE_DICT, VALUE_SET):
        {
                Dict *new = DictClone(ty, left->dict);
                NOGC(new);
                DictKeepKeys(ty, new, right->set);
                OKGC(new);
                COMPLETE(DICT(new));
        }
        }

        return false;
}

inline static bool
op_builtin_or(Ty *ty)
{
        Value const *left = look(-1);
        Value const *right = look(0);

        switch (PACK_TYPES(left->type, right->type)) {
        case PAIR_OF(VALUE_INTEGER):
                COMPLETE(INTEGER(left->z | right->z));

        case PAIR_OF(VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->boolean | right->boolean));

        case PACK_TYPES(VALUE_INTEGER, VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->z | right->boolean));

        case PACK_TYPES(VALUE_BOOLEAN, VALUE_INTEGER):
                COMPLETE(INTEGER(left->boolean | right->z));

        case PAIR_OF(VALUE_SET):
                COMPLETE(SET(SetUnion(ty, left->set, right->set)));
        }

        return false;
}

inline static bool
op_builtin_xor(Ty *ty)
{
        Value const *left = look(-1);
        Value const *right = look(0);

        switch (PACK_TYPES(left->type, right->type)) {
        case PAIR_OF(VALUE_INTEGER):
                COMPLETE(INTEGER(left->z ^ right->z));

        case PAIR_OF(VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->boolean ^ right->boolean));

        case PACK_TYPES(VALUE_INTEGER, VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->z ^ right->boolean));

        case PACK_TYPES(VALUE_BOOLEAN, VALUE_INTEGER):
                COMPLETE(INTEGER(left->boolean ^ right->z));

        case PAIR_OF(VALUE_SET):
                COMPLETE(SET(SetSymDiff(ty, left->set, right->set)));
        }

        return false;
}

inline static bool
op_builtin_shl(Ty *ty)
{
        Value const *left = look(-1);
        Value const *right = look(0);

        if (left->type == VALUE_SET) {
                set_add(ty, left->set, *right);
                COMPLETE(*left);
        }

        switch (PACK_TYPES(left->type, right->type)) {
        case PAIR_OF(VALUE_INTEGER):
                COMPLETE(INTEGER(IntShl(left->z, right->z)));

        case PACK_TYPES(VALUE_INTEGER, VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->z << right->boolean));
        }

        return false;
}

inline static bool
op_builtin_shr(Ty *ty)
{
        Value const *left = look(-1);
        Value const *right = look(0);

        switch (PACK_TYPES(left->type, right->type)) {
        case PAIR_OF(VALUE_INTEGER):
                COMPLETE(INTEGER(IntShr(left->z, right->z)));

        case PACK_TYPES(VALUE_INTEGER, VALUE_BOOLEAN):
                COMPLETE(INTEGER(left->z >> right->boolean));
        }

        return false;
}

void
op_add(int op, int t1, int t2, int ref, Expr *fun);

usize
op_definition_count(int op);

Expr *
op_definition(int op, usize i);

int
op_dispatch(Ty *ty, int op, int t1, int t2);

extern _Atomic u32 OperatorEpoch;

usize
op_count(void);

bool
op_definition_spec(int op, usize i, i32 *t1, i32 *t2, i32 *ref, Expr **expr);

Expr *
op_fun_info(int op, int t1, int t2);

void
op_dump(int op);

void
op_reset(void);


#endif
