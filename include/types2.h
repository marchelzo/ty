#ifndef T2_H_INCLUDED
#define T2_H_INCLUDED

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "types2_core.h"

typedef struct t2_checker T2Checker;

typedef enum t2_checkpoint {
        T2_CHECKPOINT_DECLARATION,
        T2_CHECKPOINT_CLASS_OPERATOR_DECLARATION,
        T2_CHECKPOINT_STATEMENT,
        T2_CHECKPOINT_CLASS_OPERATOR,
        T2_CHECKPOINT_COUNT
} T2Checkpoint;

extern u32 TYPES_OFF;

#define WITH_TYPES_OFF                                  \
        for (                                           \
                u32 _ctx_cond = (++TYPES_OFF, 1);       \
                _ctx_cond;                              \
                --_ctx_cond, --TYPES_OFF                \
        )

enum {
        T2_TAG_SYMBOL_BASE    = UINT64_C(1) << 32,
        T2_OPAQUE_SYMBOL_BASE = UINT64_C(1) << 33
};

inline static u64
t2_class_symbol(int class_id)
{
        return (u64)class_id + 1;
}

inline static u64
t2_tag_symbol(int tag_id)
{
        return T2_TAG_SYMBOL_BASE + (u64)tag_id;
}

inline static int
t2_symbol_class(u64 symbol)
{
        return (symbol == 0 || symbol >= T2_TAG_SYMBOL_BASE)
             ? -1
             : (int)(symbol - 1);
}

inline static u64
t2_opaque_symbol(i32 symbol)
{
        return T2_OPAQUE_SYMBOL_BASE + (u64)symbol;
}

inline static int
t2_symbol_tag(u64 symbol)
{
        return (symbol < T2_TAG_SYMBOL_BASE || symbol >= T2_OPAQUE_SYMBOL_BASE)
             ? -1
             : (int)(symbol - T2_TAG_SYMBOL_BASE);
}

inline static i32
t2_symbol_opaque(u64 symbol)
{
        return (symbol < T2_OPAQUE_SYMBOL_BASE)
             ? -1
             : (i32)(symbol - T2_OPAQUE_SYMBOL_BASE);
}

T2Checker *
t2_checker_begin(Ty *ty, Module const *module);

void
t2_checker_observe(
        Ty *ty,
        T2Checker *checker,
        Stmt const *stmt,
        T2Checkpoint checkpoint,
        usize index
);

bool
t2_checker_will_restore(T2Checker const *checker);

void
t2_checker_finish(Ty *ty, T2Checker *checker);

void
t2_checker_abort(T2Checker *checker);

T2Type
t2_opaque_type(Symbol const *symbol, char const *name);

T2Universe *
t2_global_universe(void);

T2Type
t2_object_type(Ty *ty, Class *class);

T2Type
t2_class_template(Ty *ty, Class *class);

T2Type
t2_class_parameter(Ty *ty, Class *class, usize index);

T2Type
t2_class_type(Ty *ty, Class *class);

T2Type
t2_class_instance(Ty *ty, int class_id, T2Type const *arguments, usize count);

T2Type
t2_tag_instance(Ty *ty, int tag_id, T2Type payload);

void
t2_check_expression(Ty *ty, Expr *expression);

T2Type
t2_resolve(Ty *ty, Expr *type_expression);

void
t2_settle_declarations(Ty *ty);

T2Type
t2_type_constant(Ty *ty, Symbol const *symbol);

void
t2_register_type_function(Ty *ty, Symbol const *symbol);

T2Type
t2_infer(Ty *ty, Expr *expression);

T2Type
t2_resolve_in_class(Ty *ty, Class *class, Expr *type_expression);

bool
t2_check(Ty *ty, T2Type type, Value const *value);

typedef struct t2_render {
        bool color;
        unsigned width;
        unsigned column;
        unsigned hang;
} T2Render;

char *
t2_render(Ty *ty, T2Type type, T2Render render);

char *
t2_show(Ty *ty, T2Type type);

T2Type
t2_relaxed(Ty *ty, T2Type type);

Value
t2_to_ty(Ty *ty, T2Type type);

Value
t2_to_ast(Ty *ty, T2Type type);

T2Type
t2_from_ty(Ty *ty, Value const *value);

Class *
t2_class_of(Ty *ty, T2Type type);

bool
t2_is_nil(T2Type type);

bool
t2_is_callable(T2Type type);

T2Type
t2_callable_result_type(T2Type type);

T2Type
t2_substitute(T2Type type, u32 const *ids, T2Type const *replacements, usize count);

T2Type
t2_member_type(Ty *ty, T2Type receiver, T2Type member);

Expr const *
t2_find_member(Ty *ty, T2Type type, char const *name);

void
t2_completions(Ty *ty, T2Type type, char const *prefix, void *out);

#endif

/* vim: set sts=8 sw=8 expandtab: */
