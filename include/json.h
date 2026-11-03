#ifndef JSON_H_INCLUDED
#define JSON_H_INCLUDED

#include "ty.h"

typedef struct {
        i128 unit;
        i8   frac;
        bool nan;
        bool sort;
        bool comments;
        bool trailing;
        Value *_kwargs;
} JsonOpts;

Value
json_parse(Ty *ty, Value const *input, JsonOpts const *opts);

Value
json_parse_xD(Ty *ty, Value const *input, JsonOpts const *opts);

Value
json_parse_typed(Ty *ty, T2Type t0, Value const *input, JsonOpts const *opts);

Value
json_encode(Ty *ty, Value const *v, JsonOpts const *opts);

bool
json_dump(Ty *ty, Value const  *v, byte_vector *out);

#endif
