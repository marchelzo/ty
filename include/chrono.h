#ifndef CHRONO_H_INCLUDED
#define CHRONO_H_INCLUDED

#include <time.h>

#include "ty.h"
#include "tz.h"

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

inline static Value
ChronoScaled(Value const *d, i128 ns)
{
        return (d->type == VALUE_DURATION && ns >= 0) ? DURATION(ns)
             :                                          TIMEDELTA(ns);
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

enum {
        CIVIL_DATE = 1 << 0,
        CIVIL_TIME = 1 << 1,
        CIVIL_ZONE = 1 << 2
};

typedef struct {
        u8             has;
        int            month;
        int            day;
        int            hour;
        int            minute;
        int            second;
        i32            nsec;
        i64            days;
        i64            year;
        i128           instant;
        TzZone const  *zone;
        TzLocal const *local;
} Civil;

enum {
        PARSED_YEAR     = 1 << 0,
        PARSED_MONTH    = 1 << 1,
        PARSED_DAY      = 1 << 2,
        PARSED_YDAY     = 1 << 3,
        PARSED_ISO_YEAR = 1 << 4,
        PARSED_ISO_WEEK = 1 << 5,
        PARSED_WDAY     = 1 << 6,
        PARSED_HOUR     = 1 << 7,
        PARSED_HOUR12   = 1 << 8,
        PARSED_PM       = 1 << 9,
        PARSED_MINUTE   = 1 << 10,
        PARSED_SECOND   = 1 << 11,
        PARSED_NSEC     = 1 << 12,
        PARSED_EPOCH    = 1 << 13,
        PARSED_OFFSET   = 1 << 14,
        PARSED_ABBREV   = 1 << 15,
        PARSED_ZONE     = 1 << 16
};

typedef struct {
        u32         has;
        bool        pm;
        int         month;
        int         day;
        int         yday;
        int         iso_week;
        int         wday;
        int         hour;
        int         minute;
        int         second;
        i32         nsec;
        i32         offset;
        i64         year;
        i64         iso_year;
        i64         epoch;
        char        abbrev[8];
        char const *zone;
        usize       zone_n;
} CivilParse;

noreturn void
ChronoValueError(Ty *ty, char const *fmt, ...);

i64
ChronoEpochSeconds(i128 ns);

void
ChronoCivilDate(Civil *c, i64 days);

void
ChronoCivilClock(Civil *c, i64 ns);

void
ChronoCivilAt(Civil *c, i128 ns, TzZone const *zone);

bool
ChronoFormatCivil(byte_vector *buf, char const *s, usize n, Civil const *c, char *err, usize en);

bool
ChronoFormatSpec(byte_vector *buf, char const *s, usize n, Civil const *c, char *err, usize en);

bool
ChronoFormat(Ty *ty, byte_vector *buf, Value const *v, char const *s, usize n, TzZone const *zone, char *err, usize en);

bool
ChronoStrptime(char const *s, usize n, char const *f, usize fn, CivilParse *p, char *err, usize en);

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

inline static i64
ChronoFloorDiv(i64 n, i64 d)
{
        i64 q = n / d;
        return q - ((q * d) > n);
}

inline static i64
ChronoFloorMod(i64 n, i64 d)
{
        return n - ChronoFloorDiv(n, d) * d;
}

inline static bool
ChronoLeap(i64 y)
{
        return (y % 4 == 0) && ((y % 100 != 0) || (y % 400 == 0));
}

inline static int
ChronoMonthLength(i64 y, int m)
{
        return (m == 2)                                 ? 28 + ChronoLeap(y)
             : (m == 4 || m == 6 || m == 9 || m == 11) ? 30
             :                                           31;
}

inline static i64
ChronoDays(i64 y, int m, int d)
{
        i64 const yy  = y - (m <= 2);
        i64 const era = ChronoFloorDiv(yy, 400);
        i64 const yoe = yy - era * 400;
        i64 const doy = (153 * ((m + 9) % 12) + 2) / 5 + d - 1;

        return era * 146097 + yoe * 365 + yoe / 4 - yoe / 100 + doy - 719468;
}

inline static void
ChronoCivil(i64 days, i64 *y, int *m, int *d)
{
        i64 const z   = days + 719468;
        i64 const era = ChronoFloorDiv(z, 146097);
        i64 const doe = z - era * 146097;
        i64 const yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
        i64 const doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
        i64 const mp  = (5 * doy + 2) / 153;

        *m = (int)((mp + 2) % 12 + 1);
        *d = (int)(doy - (153 * mp + 2) / 5 + 1);
        *y = yoe + era * 400 + (*m <= 2);
}

#define TIMEOUT_NS_ARG(i)    ChronoTimeout(ty, _name__, &ARG(i))
#define TIMEOUT_MS_ARG(i)    ChronoMsCeil(TIMEOUT_NS_ARG(i))
#define DURATION_NS_ARG(i)   ChronoDuration(ty, _name__, &ARG(i))
#define INSTANT_ARG(i, clk)  ChronoInstant(ty, _name__, &ARG(i), (clk))
#define DEADLINE_ARG(i)      ChronoWait(ty, _name__, &ARG(i))
#define DEADLINE_OPT(i)      ((argc > (i)) ? DEADLINE_ARG(i) : TY_FOREVER)

#endif
