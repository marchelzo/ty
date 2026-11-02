#ifndef TZ_H_INCLUDED
#define TZ_H_INCLUDED

#include "ty.h"

enum {
        TZ_COMPATIBLE,
        TZ_EARLIER,
        TZ_LATER,
        TZ_REJECT
};

enum {
        TZ_EXACT,
        TZ_GAP,
        TZ_FOLD
};

typedef struct {
        i32  offset;
        bool dst;
        char abbrev[23];
} TzLocal;

typedef struct tz_zone TzZone;

TzZone const *
TzFind(char const *name, usize n);

TzZone const *
TzSystem(void);

TzZone const *
TzUtc(void);

char const *
TzName(TzZone const *z);

TzLocal const *
TzAt(TzZone const *z, i64 sec);

int
TzResolve(TzZone const *z, i64 wall, int prefer, i32 const *hint, i64 *out);

int
TzOffset(char const *s, usize n, i32 *out);

#endif
