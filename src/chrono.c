#include <ctype.h>
#include <errno.h>
#include <math.h>
#include <string.h>
#include <time.h>

#include "ty.h"
#include "chrono.h"
#include "lex.h"
#include "value.h"
#include "vm.h"
#include "xd.h"

static struct {
        i64         u;
        char const *s;
        int         digits;
} const Units[] = {
        { TY_D,  "d",  3 },
        { TY_H,  "h",  3 },
        { TY_M,  "m",  3 },
        { TY_S,  "s",  9 },
        { TY_MS, "ms", 6 },
        { TY_US, "us", 3 },
        { TY_NS, "ns", 0 }
};

noreturn void
ChronoOverflow(Ty *ty)
{
        zP("time arithmetic overflowed the 128-bit nanosecond range");
}

i128
ChronoNow(Ty *ty, i64 clk)
{
        struct timespec t;

        if (clock_gettime((clockid_t)clk, &t) != 0) {
                zP("clock_gettime(%s): %s", ChronoClockName(clk), strerror(errno));
        }

        return ChronoFromTimespec(t);
}

char const *
ChronoClockName(i64 clk)
{
        switch (clk) {
#define X(c, w) case c: return #c;
        TY_CHRONO_CLOCKS
        }
#undef X
        return NULL;
}

static char *
Digits(char *end, u128 n)
{
        *end = '\0';

        do {
                *--end = '0' + (n % 10);
                n     /= 10;
        } while (n != 0);

        return end;
}

static u128
Magnitude(i128 ns)
{
        return (ns < 0) ? -(u128)ns : (u128)ns;
}

char const *
ChronoDigits(char out[static 41], i128 n)
{
        char *s = Digits(out + 40, Magnitude(n));

        if (n < 0) {
                *--s = '-';
        }

        return s;
}

isize
ChronoUnit(char const *s, char const *end, i64 *unit)
{
        for (int i = 0; i < countof(Units); ++i) {
                usize n = strlen(Units[i].s);
                if (
                        (s + n <= end)
                     && (memcmp(s, Units[i].s, n) == 0)
                     && (
                                (s + n == end)
                             || !(isalnum((u8)s[n]) || s[n] == '_')
                        )
                ) {
                        *unit = Units[i].u;
                        return n;
                }
        }

        return 0;
}

static void
ShowFraction(Ty *ty, byte_vector *buf, u64 frac, u64 u, int digits)
{
        char out[16];
        u64 scale = 1;

        for (int i = 0; i < digits; ++i) {
                scale *= 10;
        }

        frac = frac * scale / u;

        while (digits > 0 && frac % 10 == 0) {
                frac   /= 10;
                digits -= 1;
        }

        if (digits > 0) {
                ty_snprintf(out, sizeof out, ".%0*"PRIu64, digits, frac);
                svPn(*buf, out, strlen(out));
        }
}

char const *
ChronoShowDuration(Ty *ty, i128 ns)
{
        char out[41];
        u128 n = Magnitude(ns);

        if (n == 0) {
                return "0s";
        }

        byte_vector buf = {0};

        if (ns < 0) {
                svP(buf, '-');
        }

        for (int i = 0; i < countof(Units); ++i) {
                u64 u = Units[i].u;
                if (
                        (n >= u)
                     && (u < TY_M || n % (u / 1000) == 0)
                ) {
                        char const *whole = Digits(out + 40, n / u);
                        svPn(buf, whole, strlen(whole));
                        ShowFraction(ty, &buf, (u64)(n % u), u, Units[i].digits);
                        svPn(buf, Units[i].s, strlen(Units[i].s));
                        svP(buf, '\0');
                        return vv(buf);
                }
        }

        UNREACHABLE();
}

static char const *
UnitName(i64 u)
{
        for (int i = 0; i < countof(Units); ++i) {
                if (Units[i].u == u) {
                        return Units[i].s;
                }
        }

        return "ns";
}

static i64
UnitFor(u128 n)
{
        for (int i = 0; i < countof(Units); ++i) {
                if (n >= (u128)Units[i].u) {
                        return Units[i].u;
                }
        }

        return TY_S;
}

static void
ShowScaled(Ty *ty, byte_vector *buf, i128 ns, i64 u, int prec, bool point)
{
        char        out[41];
        u128        n     = Magnitude(ns);
        int         p     = (prec < 0) ? 9 : min(prec, 18);
        u64         k     = 1;
        u128        whole = n / (u64)u;
        u64         frac;
        char const *digits;

        for (int i = 0; i < p; ++i) {
                k *= 10;
        }

        frac = (u64)(((n % (u64)u) * k * 2 + (u64)u) / ((u128)u * 2));

        if (frac == k) {
                whole += 1;
                frac   = 0;
        }

        while (prec < 0 && p > 0 && frac % 10 == 0) {
                frac /= 10;
                p    -= 1;
        }

        if (ns < 0 && (whole != 0 || frac != 0)) {
                svP(*buf, '-');
        }

        digits = Digits(out + 40, whole);
        svPn(*buf, digits, strlen(digits));

        if (p > 0) {
                ty_snprintf(out, sizeof out, ".%0*"PRIu64, p, frac);
                svPn(*buf, out, strlen(out));
        } else if (point && prec < 0) {
                svPn(*buf, ".0", 2);
        }

        for (int i = 18; i < prec; ++i) {
                svP(*buf, '0');
        }
}

void
ChronoStrftime(Ty *ty, byte_vector *buf, char const *s, usize n, i128 ns, i64 clk)
{
        byte_vector     f   = {0};
        struct tm       tm  = {0};
        struct timespec ts  = ChronoTimespec(ns);
        struct tm      *ok  = IsWallClock(clk) ? localtime_r(&ts.tv_sec, &tm)
                                               : gmtime_r(&ts.tv_sec, &tm);
        char            digits[41];
        char           *out = TY_TMP();
        usize           r;

        if (ok == NULL) {
                zP("strftime(): %ss is out of range", ChronoDigits(digits, ns / TY_S));
        }

        ty_snprintf(digits, sizeof digits, "%09ld", (long)ts.tv_nsec);

        for (usize i = 0; i < n; ++i) {
                usize j = i + 1;
                int   w = 0;

                if (s[i] != '%') {
                        svP(f, s[i]);
                        continue;
                }

                while (j < n && isdigit((u8)s[j])) {
                        w  = 10 * min(w, 99) + (s[j] - '0');
                        j += 1;
                }

                if (j < n && s[j] == 'N') {
                        svPn(f, digits, (w == 0 || w > 9) ? 9 : w);
                        i = j;
                } else if (j < n) {
                        svPn(f, s + i, j - i + 1);
                        i = j;
                } else {
                        svPn(f, s + i, j - i);
                        i = j - 1;
                }
        }

        svP(f, '\0');

        r = strftime(out, TY_TMP_N, vv(f), &tm);

        svPn(*buf, out, r);
}

void
ChronoShowText(Ty *ty, byte_vector *buf, i128 ns, i64 clk)
{
        static char const DateFormat[] = "%a %b %e %I:%M:%S %p %Z %Y";

        if (IsWallClock(clk)) {
                ChronoStrftime(ty, buf, DateFormat, sizeof DateFormat - 1, ns, clk);
        } else {
                ShowScaled(ty, buf, ns, TY_S, -1, true);
        }
}

static int
FormatPrecision(char const **s, char const *end)
{
        int p = 0;

        if (*s == end || **s != '.') {
                return -1;
        }

        *s += 1;

        if (*s == end || !isdigit((u8)**s)) {
                return -2;
        }

        while (*s < end && isdigit((u8)**s)) {
                p   = 10 * min(p, 99) + (**s - '0');
                *s += 1;
        }

        return p;
}

bool
ChronoFormat(Ty *ty, byte_vector *buf, Value const *v, char const *s, usize n)
{
        char const *end  = s + n;
        u128        abs  = Magnitude(v->ns);
        i64         unit = 0;
        int         prec;

        if (v->type == VALUE_TIME && memchr(s, '%', n) != NULL) {
                ChronoStrftime(ty, buf, s, n, v->ns, v->clk);
                return true;
        }

        prec = FormatPrecision(&s, end);

        if (prec == -2) {
                return false;
        }

        if (v->type == VALUE_TIME) {
                if (s != end) {
                        return false;
                }
                if (prec == -1) {
                        ChronoShowText(ty, buf, v->ns, v->clk);
                } else {
                        ShowScaled(ty, buf, v->ns, TY_S, prec, true);
                }
                return true;
        }

        if (s != end && ChronoUnit(s, end, &unit) != end - s) {
                return false;
        }

        if (unit == 0 && prec == -1) {
                char const *dur = ChronoShowDuration(ty, v->ns);
                svPn(*buf, dur, strlen(dur));
                return true;
        }

        unit = (unit != 0) ? unit : UnitFor(abs);

        ShowScaled(ty, buf, v->ns, unit, prec, false);
        svPn(*buf, UnitName(unit), strlen(UnitName(unit)));

        return true;
}

static ChronoStatus
Fits(double x, i128 *out)
{
        if (!(x >= -0x1p127 && x < 0x1p127)) {
                return CHRONO_OVERFLOW;
        }

        *out = (i128)x;

        return CHRONO_OK;
}

ChronoStatus
ChronoLiteral(bool real, double x, i64 k, i64 unit, i128 *ns)
{
        if (real) {
                return (x >= 0.0) ? Fits(round(x * (double)unit), ns) : CHRONO_OVERFLOW;
        }

        if (k < 0) {
                return CHRONO_OVERFLOW;
        }

        *ns = (i128)k * unit;

        return CHRONO_OK;
}

ChronoStatus
ChronoParse(char const *s, usize n, bool sign, i128 *ns)
{
        NumLit      lit;
        bool        neg = sign && (n > 0) && (s[0] == '-');
        char const *p   = s + neg;

        if (!isdigit((u8)*p)) {
                return CHRONO_BAD;
        }

        ScanNumber(p, s + n, true, &lit);

        if (lit.err == NUM_DURATION_RANGE) {
                return CHRONO_OVERFLOW;
        }

        if (
                (lit.err != NUM_OK)
             || !lit.duration
             || (p + lit.n != s + n)
        ) {
                return CHRONO_BAD;
        }

        *ns = neg ? -lit.ns : lit.ns;

        return CHRONO_OK;
}

ChronoStatus
ChronoTryScale(i128 ns, Value const *k, i128 *out)
{
        switch (k->type) {
        case VALUE_INTEGER:
                return __builtin_mul_overflow(ns, k->z, out) ? CHRONO_OVERFLOW : CHRONO_OK;

        case VALUE_REAL:
                return Fits(round((double)ns * k->real), out);

        default:
                return CHRONO_BAD;
        }
}

ChronoStatus
ChronoTryDivide(i128 ns, Value const *k, i128 *out)
{
        switch (k->type) {
        case VALUE_INTEGER:
                if (k->z == 0) {
                        return CHRONO_ZERO;
                }
                if (k->z == -1 && ns == I128_MIN) {
                        return CHRONO_OVERFLOW;
                }
                *out = ns / k->z;
                return CHRONO_OK;

        case VALUE_REAL:
                return (k->real == 0.0) ? CHRONO_ZERO : Fits(round((double)ns / k->real), out);

        default:
                return CHRONO_BAD;
        }
}

static i128
Settle(Ty *ty, ChronoStatus st, i128 ns, char const *verb, Value const *k)
{
        switch (st) {
        case CHRONO_OK:       return ns;
        case CHRONO_OVERFLOW: ChronoOverflow(ty);
        case CHRONO_ZERO:     ZeroDividePanic(ty);
        default:              zP("cannot %s a time interval by %s", verb, VSC(k));
        }
}

i128
ChronoScale(Ty *ty, i128 ns, Value const *k)
{
        i128         r  = 0;
        ChronoStatus st = ChronoTryScale(ns, k, &r);

        return Settle(ty, st, r, "scale", k);
}

i128
ChronoDivide(Ty *ty, i128 ns, Value const *k)
{
        i128         r  = 0;
        ChronoStatus st = ChronoTryDivide(ns, k, &r);

        return Settle(ty, st, r, "divide", k);
}

i128
ChronoSpan(Ty *ty, Value const *a, Value const *b)
{
        if (a->clk != b->clk) {
                zP(
                        "cannot relate times from different clocks: %s and %s",
                        VSC(a),
                        VSC(b)
                );
        }

        return ChronoSub(ty, a->ns, b->ns);
}

i64
ChronoTimeout(Ty *ty, char const *ctx, Value const *v)
{
        switch (v->type) {
        case VALUE_NONE:
        case VALUE_NIL:
                return -1;

        case VALUE_DURATION:
                return ChronoClamp(v->ns);

        case VALUE_TIME:
                return ChronoClamp(ChronoNonneg(ChronoSub(ty, v->ns, ChronoNow(ty, v->clk))));

        default:
                zP("%s: expected a Duration or a Time but got %s", ctx, VSC(v));
        }
}

i64
ChronoDeadline(Ty *ty, char const *ctx, Value const *v, i64 clk)
{
        switch (v->type) {
        case VALUE_NONE:
        case VALUE_NIL:
                return -1;

        case VALUE_TIME:
                if (v->clk == clk) {
                        return ChronoClamp(v->ns);
                }
        case VALUE_DURATION:
                return ChronoClamp(ChronoNow(ty, clk) + ChronoTimeout(ty, ctx, v));

        default:
                zP("%s: expected a Duration or a Time but got %s", ctx, VSC(v));
        }
}

static TyDeadline
WaitUntil(i64 clk, i128 at)
{
        return (at > INT64_MAX) ? TY_FOREVER
             :                    (TyDeadline) { clk, TyInstantFromNs(ChronoClamp(at)) };
}

TyDeadline
ChronoWait(Ty *ty, char const *ctx, Value const *v)
{
        switch (v->type) {
        case VALUE_NONE:
        case VALUE_NIL:
                return TY_FOREVER;

        case VALUE_TIME:
                return WaitUntil(v->clk, v->ns);

        case VALUE_DURATION:
                return WaitUntil(TY_WAIT_CLOCK, ChronoNow(ty, TY_WAIT_CLOCK) + v->ns);

        default:
                zP("%s: expected a Duration or a Time but got %s", ctx, VSC(v));
        }
}

i128
ChronoInstant(Ty *ty, char const *ctx, Value const *v, i64 clk)
{
        if (v->type != VALUE_TIME) {
                zP("%s: expected a Time but got %s", ctx, VSC(v));
        }

        if (v->clk != clk) {
                zP(
                        "%s: expected a Time from %s but got %s",
                        ctx,
                        ChronoClockName(clk),
                        VSC(v)
                );
        }

        return v->ns;
}

i64
ChronoDuration(Ty *ty, char const *ctx, Value const *v)
{
        if (v->type != VALUE_DURATION) {
                zP("%s: expected a Duration but got %s", ctx, VSC(v));
        }

        return ChronoClamp(v->ns);
}

i64
ChronoInt(Ty *ty, i128 ns)
{
        char digits[41];

        if (ns != ChronoClamp(ns)) {
                zP("%sns does not fit in an Int", ChronoDigits(digits, ns));
        }

        return (i64)ns;
}

static noreturn void
BadText(Ty *ty, char const *ctx, char const *why, Value const *s)
{
        char  msg[256];
        Value exc;

        ty_snprintf(msg, sizeof msg, "%s: %s: '%.*s'", ctx, why, (int)min(sN(*s), 128), ss(*s));

        exc = NewInstance(CLASS_VALUE_ERROR, vSsz(msg));
        vmE(&exc);
}

static i128
ParseText(Ty *ty, char const *ctx, Value const *s, bool sign)
{
        i128 ns;

        switch (ChronoParse(TY_TMP_C_STR(*s), sN(*s), sign, &ns)) {
        case CHRONO_OK:       return ns;
        case CHRONO_OVERFLOW: BadText(ty, ctx, "out of range", s);
        default:              BadText(ty, ctx, "not a duration literal", s);
        }
}

static i128
FromSeconds(Ty *ty, double secs)
{
        i128 ns;

        if (Fits(secs * TY_S, &ns) != CHRONO_OK) {
                ChronoOverflow(ty);
        }

        return ns;
}

Value
ChronoNewDuration(Ty *ty, int argc)
{
        ASSERT_ARGC("Duration()", 1);

        Value x = ARGx(0, VALUE_REAL, VALUE_INTEGER, VALUE_STRING);
        i128 ns;

        switch (x.type) {
        case VALUE_REAL:    ns = FromSeconds(ty, x.real);           break;
        case VALUE_INTEGER: ns = x.z;                               break;
        case VALUE_STRING:  ns = ParseText(ty, _name__, &x, false); break;
        default: UNREACHABLE();
        }

        if (ns < 0) {
                bP("negative duration: %s", SHOW(&x, REPR));
        }

        return DURATION(ns);
}

Value
ChronoNewTimeDelta(Ty *ty, int argc)
{
        ASSERT_ARGC("TimeDelta()", 1);

        Value x = ARGx(0, VALUE_REAL, VALUE_INTEGER, VALUE_STRING);
        i128 ns;

        switch (x.type) {
        case VALUE_REAL:    ns = FromSeconds(ty, x.real);          break;
        case VALUE_INTEGER: ns = x.z;                              break;
        case VALUE_STRING:  ns = ParseText(ty, _name__, &x, true); break;
        default: UNREACHABLE();
        }

        return TIMEDELTA(ns);
}

Value
ChronoNewTime(Ty *ty, int argc)
{
        ASSERT_ARGC("Time()", 2);

        i64 clk = INT_ARG(0);
        Value t = ARGx(1, VALUE_INTEGER, VALUE_REAL);

        i128 ns = (t.type == VALUE_INTEGER) ? t.z : FromSeconds(ty, t.real);

        return TIME(ns, clk);
}

struct timespec
ChronoTimespec(i128 ns)
{
        i128 sec  = ns / TY_S;
        i64  nsec = ns % TY_S;

        if (nsec < 0) {
                sec  -= 1;
                nsec += TY_S;
        }

        return (sec > INT64_MAX) ? (struct timespec) { .tv_sec = INT64_MAX,   .tv_nsec = TY_S - 1 }
             : (sec < INT64_MIN) ? (struct timespec) { .tv_sec = INT64_MIN,   .tv_nsec = 0        }
             :                     (struct timespec) { .tv_sec = (time_t)sec, .tv_nsec = nsec     };
}
