#ifndef CHRONO_H_INCLUDED
#define CHRONO_H_INCLUDED

#include <time.h>

#include "ty.h"

#if defined(__linux__)
 #define TY_CHRONO_CLOCKS                   \
         X(CLOCK_REALTIME,           true ) \
         X(CLOCK_REALTIME_COARSE,    true ) \
         X(CLOCK_MONOTONIC,          false) \
         X(CLOCK_MONOTONIC_COARSE,   false) \
         X(CLOCK_MONOTONIC_RAW,      false) \
         X(CLOCK_BOOTTIME,           false) \
         X(CLOCK_TAI,                true ) \
         X(CLOCK_THREAD_CPUTIME_ID,  false) \
         X(CLOCK_PROCESS_CPUTIME_ID, false)
#elif defined(__APPLE__)
 #define TY_CHRONO_CLOCKS                   \
         X(CLOCK_REALTIME,           true ) \
         X(CLOCK_MONOTONIC,          false) \
         X(CLOCK_MONOTONIC_RAW,      false) \
         X(CLOCK_MONOTONIC_APPROX,   false) \
         X(CLOCK_UPTIME_RAW,         false) \
         X(CLOCK_UPTIME_APPROX,      false) \
         X(CLOCK_THREAD_CPUTIME_ID,  false) \
         X(CLOCK_PROCESS_CPUTIME_ID, false)
#else
 #define TY_CHRONO_CLOCKS                   \
         X(CLOCK_REALTIME,           true ) \
         X(CLOCK_MONOTONIC,          false) \
         X(CLOCK_THREAD_CPUTIME_ID,  false) \
         X(CLOCK_PROCESS_CPUTIME_ID, false)
#endif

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
#define X(c, w) case c: return w;
        switch (clk) { TY_CHRONO_CLOCKS }
#undef X
        return false;
}

noreturn void
ChronoOverflow(Ty *ty);

i128
ChronoNow(Ty *ty, i64 clk);

char const *
ChronoClockName(i64 clk);

char const *
ChronoDigits(char out[static 41], i128 n);

isize
ChronoUnit(char const *s, char const *end, i64 *unit);

char const *
ChronoShowDuration(Ty *ty, i128 ns);

void
ChronoStrftime(Ty *ty, byte_vector *buf, char const *s, usize n, i128 ns, i64 clk);

bool
ChronoFormat(Ty *ty, byte_vector *buf, Value const *v, char const *s, usize n);

ChronoStatus
ChronoLiteral(bool real, double x, i64 k, i64 unit, i128 *ns);

ChronoStatus
ChronoParse(char const *s, usize n, bool sign, i128 *ns);

ChronoStatus
ChronoTryScale(i128 ns, Value const *k, i128 *out);

ChronoStatus
ChronoTryDivide(i128 ns, Value const *k, i128 *out);

i128
ChronoScale(Ty *ty, i128 ns, Value const *k);

i128
ChronoDivide(Ty *ty, i128 ns, Value const *k);

i128
ChronoSpan(Ty *ty, Value const *a, Value const *b);

i64
ChronoTimeout(Ty *ty, char const *ctx, Value const *v);

i64
ChronoDeadline(Ty *ty, char const *ctx, Value const *v, i64 clk);

i128
ChronoInstant(Ty *ty, char const *ctx, Value const *v, i64 clk);

TyDeadline
ChronoWait(Ty *ty, char const *ctx, Value const *v);

i64
ChronoDuration(Ty *ty, char const *ctx, Value const *v);

i64
ChronoInt(Ty *ty, i128 ns);

Value
ChronoNewTime(Ty *ty, int argc);

Value
ChronoNewDuration(Ty *ty, int argc);

Value
ChronoNewTimeDelta(Ty *ty, int argc);

struct timespec
ChronoTimespec(i128 ns);

inline static i128
ChronoFromTimespec(struct timespec ts)
{
        return (i128)ts.tv_sec * TY_S + ts.tv_nsec;
}

inline static i128
ChronoSeconds(i64 sec)
{
        return (i128)sec * TY_S;
}

inline static i64
ChronoClamp(i128 ns)
{
        return (ns > INT64_MAX) ? INT64_MAX
             : (ns < INT64_MIN) ? INT64_MIN
             :                    (i64)ns;
}

inline static i128
ChronoNonneg(i128 ns)
{
        return (ns < 0) ? 0 : ns;
}

inline static i128
ChronoAdd(Ty *ty, i128 a, i128 b)
{
        i128 c;

        if (__builtin_add_overflow(a, b, &c)) {
                ChronoOverflow(ty);
        }

        return c;
}

inline static i128
ChronoSub(Ty *ty, i128 a, i128 b)
{
        i128 c;

        if (__builtin_sub_overflow(a, b, &c)) {
                ChronoOverflow(ty);
        }

        return c;
}

inline static i128
ChronoMod(i128 a, i128 b)
{
        return (b == -1) ? 0 : a % b;
}

inline static i64
ChronoMsCeil(i128 ns)
{
        return (ns < 0) ? -1 : ChronoClamp((ns / TY_MS) + (ns % TY_MS != 0));
}

#define TIMEOUT_NS_ARG(i)    ChronoTimeout(ty, _name__, &ARG(i))
#define TIMEOUT_MS_ARG(i)    ChronoMsCeil(TIMEOUT_NS_ARG(i))
#define DURATION_NS_ARG(i)   ChronoDuration(ty, _name__, &ARG(i))
#define INSTANT_ARG(i, clk)  ChronoInstant(ty, _name__, &ARG(i), (clk))
#define DEADLINE_ARG(i)      ChronoWait(ty, _name__, &ARG(i))
#define DEADLINE_OPT(i)      ((argc > (i)) ? DEADLINE_ARG(i) : TY_FOREVER)

#endif
