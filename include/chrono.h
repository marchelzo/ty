#ifndef CHRONO_H_INCLUDED
#define CHRONO_H_INCLUDED

#include <time.h>

#include "ty.h"

enum : i64 {
        TY_NS = 1,
        TY_US = 1000 * TY_NS,
        TY_MS = 1000 * TY_US,
        TY_S  = 1000 * TY_MS,
        TY_M  =   60 * TY_S,
        TY_H  =   60 * TY_M,
        TY_D  =   24 * TY_H
};

typedef enum {
        CHRONO_OK,
        CHRONO_OVERFLOW,
        CHRONO_ZERO,
        CHRONO_BAD
} ChronoStatus;

[[gnu::always_inline]]
static inline bool
IsDelta(Value v)
{
        return (v.type == VALUE_DURATION || v.type == VALUE_TIMEDELTA);
}

inline static bool
IsWallClock(i64 clk)
{
        switch (clk) {
        case CLOCK_REALTIME:
#ifdef CLOCK_REALTIME_COARSE
        case CLOCK_REALTIME_COARSE:
#endif
#ifdef CLOCK_TAI
        case CLOCK_TAI:
#endif
                return true;
        }

        return false;
}

noreturn void
ChronoOverflow(Ty *ty);

i64
ChronoNow(Ty *ty, i64 clk);

char const *
ChronoClockName(i64 clk);

isize
ChronoUnit(char const *s, char const *end, i64 *unit);

char const *
ChronoShowDuration(Ty *ty, i64 ns);

void
ChronoStrftime(Ty *ty, byte_vector *buf, char const *s, usize n, i64 ns, i64 clk);

bool
ChronoFormat(Ty *ty, byte_vector *buf, Value const *v, char const *s, usize n);

ChronoStatus
ChronoLiteral(bool real, double x, i64 k, i64 unit, i64 *ns);

ChronoStatus
ChronoParse(char const *s, usize n, bool sign, i64 *ns);

ChronoStatus
ChronoTryScale(i64 ns, Value const *k, i64 *out);

ChronoStatus
ChronoTryDivide(i64 ns, Value const *k, i64 *out);

i64
ChronoScale(Ty *ty, i64 ns, Value const *k);

i64
ChronoDivide(Ty *ty, i64 ns, Value const *k);

i64
ChronoSpan(Ty *ty, Value const *a, Value const *b);

i64
ChronoTimeout(Ty *ty, char const *ctx, Value const *v);

i64
ChronoDeadline(Ty *ty, char const *ctx, Value const *v, i64 clk);

i64
ChronoInstant(Ty *ty, char const *ctx, Value const *v, i64 clk);

TyDeadline
ChronoWait(Ty *ty, char const *ctx, Value const *v);

i64
ChronoDuration(Ty *ty, char const *ctx, Value const *v);

Value
ChronoNewTime(Ty *ty, int argc);

Value
ChronoNewDuration(Ty *ty, int argc);

Value
ChronoNewTimeDelta(Ty *ty, int argc);

struct timespec
ChronoTimespec(i64 ns);

inline static i64
ChronoAdd(Ty *ty, i64 a, i64 b)
{
        i64 c;

        if (__builtin_add_overflow(a, b, &c)) {
                ChronoOverflow(ty);
        }

        return c;
}

inline static i64
ChronoSub(Ty *ty, i64 a, i64 b)
{
        i64 c;

        if (__builtin_sub_overflow(a, b, &c)) {
                ChronoOverflow(ty);
        }

        return c;
}

inline static i64
ChronoSeconds(Ty *ty, i64 sec)
{
        i64 ns;

        if (__builtin_mul_overflow(sec, TY_S, &ns)) {
                ChronoOverflow(ty);
        }

        return ns;
}

inline static i64
ChronoMsCeil(i64 ns)
{
        return (ns < 0) ? -1 : (ns / TY_MS) + (ns % TY_MS != 0);
}

#define TIMEOUT_NS_ARG(i)    ChronoTimeout(ty, _name__, &ARG(i))
#define TIMEOUT_MS_ARG(i)    ChronoMsCeil(TIMEOUT_NS_ARG(i))
#define DURATION_NS_ARG(i)   ChronoDuration(ty, _name__, &ARG(i))
#define INSTANT_ARG(i, clk)  ChronoInstant(ty, _name__, &ARG(i), (clk))
#define DEADLINE_ARG(i)      ChronoWait(ty, _name__, &ARG(i))
#define DEADLINE_OPT(i)      ((argc > (i)) ? DEADLINE_ARG(i) : TY_FOREVER)

#endif
