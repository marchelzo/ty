#include <ctype.h>
#include <errno.h>
#include <math.h>
#include <stdarg.h>
#include <string.h>
#include <time.h>

#include "ty.h"
#include "chrono.h"
#include "tz.h"
#include "lex.h"
#include "value.h"
#include "vm.h"
#include "xd.h"

static struct {
        i64         u;
        char const *s;
        int         digits;
        char const *word;
} const Units[] = {
        { TY_D,  "d",  3, "day"         },
        { TY_H,  "h",  3, "hour"        },
        { TY_M,  "m",  3, "minute"      },
        { TY_S,  "s",  9, "second"      },
        { TY_MS, "ms", 6, "millisecond" },
        { TY_US, "us", 3, "microsecond" },
        { TY_NS, "ns", 0, "nanosecond"  }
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
ShowScaled(byte_vector *buf, i128 ns, i64 u, int prec, bool point)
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
                xvP(*buf, '-');
        }

        digits = Digits(out + 40, whole);
        xvPn(*buf, digits, strlen(digits));

        if (p > 0) {
                ty_snprintf(out, sizeof out, ".%0*"PRIu64, p, frac);
                xvPn(*buf, out, strlen(out));
        } else if (point && prec < 0) {
                xvPn(*buf, ".0", 2);
        }

        for (int i = 18; i < prec; ++i) {
                xvP(*buf, '0');
        }
}

static char const *const Months[] = {
        "January", "February", "March",     "April",   "May",      "June",
        "July",    "August",   "September", "October", "November", "December"
};

static char const *const Weekdays[] = {
        "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"
};

static struct {
        char        c;
        char const *s;
} const Composites[] = {
        { 'F', "%+Y-%m-%d"               },
        { 'T', "%H:%M:%S"                },
        { 'D', "%m/%d/%y"                },
        { 'R', "%H:%M"                   },
        { 'r', "%I:%M:%S %p"             },
        { 'c', "%a %b %e %H:%M:%S %Y"    },
        { 'x', "%m/%d/%y"                },
        { 'X', "%H:%M:%S"                },
        { '+', "%a %b %e %H:%M:%S %Z %Y" }
};

static struct {
        char const *name;
        i32         offset;
} const Rfc2822[] = {
        { "UT",  0      }, { "UTC", 0      }, { "GMT", 0      }, { "Z",   0      },
        { "EST", -18000 }, { "EDT", -14400 }, { "CST", -21600 }, { "CDT", -18000 },
        { "MST", -25200 }, { "MDT", -21600 }, { "PST", -28800 }, { "PDT", -25200 }
};

static char const DateFormat[] = "%a %b %e %I:%M:%S %p %Z %Y";

static char const *
Composite(char c)
{
        for (int i = 0; i < countof(Composites); ++i) {
                if (Composites[i].c == c) {
                        return Composites[i].s;
                }
        }

        return NULL;
}

static int
Weekday(i64 days)
{
        return (int)ChronoFloorMod(days + 3, 7) + 1;
}

static int
YearDay(Civil const *c)
{
        return (int)(c->days - ChronoDays(c->year, 1, 1)) + 1;
}

static int
IsoWeek(i64 days, i64 *year)
{
        i64 const thursday = days + 4 - Weekday(days);
        int       m;
        int       d;

        ChronoCivil(thursday, year, &m, &d);

        return (int)((thursday - ChronoDays(*year, 1, 1)) / 7 + 1);
}

void
ChronoCivilDate(Civil *c, i64 days)
{
        c->has  |= CIVIL_DATE;
        c->days  = days;

        ChronoCivil(days, &c->year, &c->month, &c->day);
}

void
ChronoCivilClock(Civil *c, i64 ns)
{
        c->has    |= CIVIL_TIME;
        c->hour    = (int)(ns / TY_H);
        c->minute  = (int)(ns / TY_M % 60);
        c->second  = (int)(ns / TY_S % 60);
        c->nsec    = (i32)(ns % TY_S);
}

i64
ChronoEpochSeconds(i128 ns)
{
        i128 const lim = (i128)1 << 55;
        i128 const sec = ns / TY_S - (ns % TY_S < 0);

        return (i64)((sec > lim) ? lim : (sec < -lim) ? -lim : sec);
}

void
ChronoCivilAt(Civil *c, i128 ns, TzZone const *zone)
{
        i64 const      sec   = ChronoEpochSeconds(ns);
        TzLocal const *local = TzAt(zone, sec);
        i64 const      wall  = sec + local->offset;

        c->has     = CIVIL_ZONE;
        c->instant = ns;
        c->zone    = zone;
        c->local   = local;

        ChronoCivilDate(c, ChronoFloorDiv(wall, 86400));
        ChronoCivilClock(c, ChronoFloorMod(wall, 86400) * TY_S + (i64)(ns - (i128)sec * TY_S));
}

typedef struct fmt Fmt;

typedef bool Conversion(Fmt *f, char flag, bool dot, int width, int colons, char conv);

struct fmt {
        byte_vector *buf;
        Civil const *c;
        Conversion  *put;
        u128         n;
        u8           units;
        bool         neg;
        bool         shape;
        char        *err;
        usize        en;
};

static bool
Walk(Fmt *f, char const *s, usize n);

static bool
Missing(Fmt *f, char conv, u8 part)
{
        ty_snprintf(
                f->err,
                f->en,
                "%s%c needs a %s",
                f->shape ? "" : "%",
                conv,
                (part == CIVIL_DATE) ? "date"
              : (part == CIVIL_TIME) ? "time of day"
              :                        "time zone"
        );

        return false;
}

static void
PutNumber(Fmt *f, i128 n, int width, char pad, bool expanded)
{
        char        out[41];
        char const *digits = Digits(out + 40, Magnitude(n));
        int         k      = (int)strlen(digits);

        if (expanded && (n < 0 || n > 9999)) {
                xvP(*f->buf, (n < 0) ? '-' : '+');
                width = max(width, 6);
        } else if (n < 0) {
                xvP(*f->buf, '-');
        }

        for (int i = k; pad != '\0' && i < width; ++i) {
                xvP(*f->buf, pad);
        }

        xvPn(*f->buf, digits, k);
}

static void
PutText(Fmt *f, char const *s, usize n, bool upper, int width)
{

        for (int i = (int)n; i < width; ++i) {
                xvP(*f->buf, ' ');
        }

        for (usize i = 0; i < n; ++i) {
                xvP(*f->buf, upper ? toupper((u8)s[i]) : s[i]);
        }
}

static void
PutFraction(Fmt *f, i64 nsec, char conv, bool dot, int width)
{
        char digits[16];
        int  k  = (width > 0) ? min(width, 9) : 9;

        ty_snprintf(digits, sizeof digits, "%09d", (int)nsec);

        while (conv == 'f' && width < 0 && k > 0 && digits[k - 1] == '0') {
                k -= 1;
        }

        if (dot && k > 0) {
                xvP(*f->buf, '.');
        }

        if (k > 0) {
                xvPn(*f->buf, digits, k);
        } else if (!dot) {
                xvP(*f->buf, '0');
        }
}

static int
OffsetText(char out[static 16], i32 off, int colons)
{
        i32 const   a   = (off < 0) ? -off : off;
        int const   m   = a / 60 % 60;
        int const   s   = a % 60;
        char const *sep = (colons > 0) ? ":" : "";
        int         k   = ty_snprintf(out, 16, "%c%02d", (off < 0) ? '-' : '+', a / 3600);

        if (colons != 3 || m != 0 || s != 0) {
                k += ty_snprintf(out + k, 16 - k, "%s%02d", sep, m);
        }

        if (colons == 2 || s != 0) {
                k += ty_snprintf(out + k, 16 - k, "%s%02d", sep, s);
        }

        return k;
}

static bool
Directive(Fmt *f, char flag, bool dot, int width, int colons, char conv)
{
        Civil const *c    = f->c;
        char const  *text = NULL;
        usize        tn   = 0;
        char         tmp[48];
        i64          n    = 0;
        int          w    = 2;
        char         pad  = '0';
        i64          iso;

        if ((text = Composite(conv)) != NULL) {
                return Walk(f, text, strlen(text));
        }

        if (strchr("YCyGgmdejuwVUWaAbhB", conv) != NULL && !(c->has & CIVIL_DATE)) {
                return Missing(f, conv, CIVIL_DATE);
        }

        if (strchr("HkIlMSNfpP", conv) != NULL && !(c->has & CIVIL_TIME)) {
                return Missing(f, conv, CIVIL_TIME);
        }

        if (strchr("sZQz", conv) != NULL && !(c->has & CIVIL_ZONE)) {
                return Missing(f, conv, CIVIL_ZONE);
        }

        switch (conv) {
        case 'Y': n = c->year;                                        w = 4;     break;
        case 'C': n = ChronoFloorDiv(c->year, 100);                              break;
        case 'y': n = ChronoFloorMod(c->year, 100);                              break;
        case 'G': IsoWeek(c->days, &n);                               w = 4;     break;
        case 'g': IsoWeek(c->days, &iso); n = ChronoFloorMod(iso, 100);          break;
        case 'V': n = IsoWeek(c->days, &iso);                                    break;
        case 'm': n = c->month;                                                  break;
        case 'd': n = c->day;                                                    break;
        case 'e': n = c->day;                                         pad = ' '; break;
        case 'j': n = YearDay(c);                                     w = 3;     break;
        case 'u': n = Weekday(c->days);                               w = 1;     break;
        case 'w': n = Weekday(c->days) % 7;                           w = 1;     break;
        case 'U': n = (YearDay(c) + 6 - Weekday(c->days) % 7) / 7;               break;
        case 'W': n = (YearDay(c) + 6 - (Weekday(c->days) + 6) % 7) / 7;         break;
        case 'H': n = c->hour;                                                   break;
        case 'k': n = c->hour;                                        pad = ' '; break;
        case 'I': n = (c->hour + 11) % 12 + 1;                                   break;
        case 'l': n = (c->hour + 11) % 12 + 1;                        pad = ' '; break;
        case 'M': n = c->minute;                                                 break;
        case 'S': n = c->second;                                                 break;

        case 'N':
        case 'f':
                PutFraction(f, c->nsec, conv, dot, width);
                return true;

        case 's':
                text = ChronoDigits(tmp, ChronoEpochSeconds(c->instant));
                tn   = strlen(text);
                break;

        case 'a': text = Weekdays[Weekday(c->days) - 1]; tn = 3;                    break;
        case 'A': text = Weekdays[Weekday(c->days) - 1]; tn = strlen(text);         break;
        case 'b':
        case 'h': text = Months[c->month - 1];           tn = 3;                    break;
        case 'B': text = Months[c->month - 1];           tn = strlen(text);         break;
        case 'p': text = (c->hour < 12) ? "AM" : "PM";   tn = 2;                    break;
        case 'P': text = (c->hour < 12) ? "am" : "pm";   tn = 2;                    break;
        case 'Z': text = c->local->abbrev;               tn = strlen(text);         break;
        case 'n': text = "\n";                           tn = 1;                    break;
        case 't': text = "\t";                           tn = 1;                    break;
        case '%': text = "%";                            tn = 1;                    break;

        case 'z':
                text = (flag == '#' && c->local->offset == 0) ? "Z" : tmp;
                tn   = (text != tmp) ? 1 : (usize)OffsetText(tmp, c->local->offset, colons);
                break;

        case 'Q':
                text = (c->zone != NULL) ? TzName(c->zone) : tmp;
                tn   = (c->zone != NULL) ? strlen(text) : (usize)OffsetText(tmp, c->local->offset, 1);
                break;

        default:
                ty_snprintf(f->err, f->en, "unknown format directive: %s%c", f->shape ? "" : "%", conv);
                return false;
        }

        if (text != NULL) {
                PutText(f, text, tn, flag == '^', width);
                return true;
        }

        pad = (flag == '-') ? '\0'
            : (flag == '_') ? ' '
            : (flag == '0') ? '0'
            :                 pad;

        PutNumber(f, n, (width >= 0) ? width : w, pad, flag == '+');

        return true;
}

static void
Emit(Fmt *f, char const *s, usize n)
{
        if (f->buf != NULL) {
                xvPn(*f->buf, s, n);
        }
}

static bool
Walk(Fmt *f, char const *s, usize n)
{
        char const *end = s + n;

        while (s < end) {
                if (*s != '%') {
                        Emit(f, s++, 1);
                        continue;
                }

                char const *start  = s++;
                char        flag   = (s < end && *s != '\0' && strchr("-_0^+#", *s) != NULL) ? *s++ : '\0';
                bool        dot    = (s < end && *s == '.');
                int         width  = -1;
                int         colons = 0;

                s += dot;

                while (s < end && isdigit((u8)*s)) {
                        width = 10 * max(width, 0) + (*s++ - '0');
                        width = min(width, 256);
                }

                while (s < end && *s == ':' && colons < 3) {
                        colons += 1;
                        s      += 1;
                }

                if (s == end) {
                        Emit(f, start, end - start);
                        break;
                }

                if (!f->put(f, flag, dot, width, colons, *s++)) {
                        return false;
                }
        }

        return true;
}

static bool
CivilWalk(byte_vector *buf, char const *s, usize n, Civil const *c, bool shape, char *err, usize en)
{
        Fmt f = { .buf = buf, .c = c, .put = Directive, .shape = shape, .err = err, .en = en };

        return Walk(&f, s, n);
}

bool
ChronoFormatCivil(byte_vector *buf, char const *s, usize n, Civil const *c, char *err, usize en)
{
        return CivilWalk(buf, s, n, c, false, err, en);
}

static char const Numeric[] = "YCyGgmdejuwVUWHkIlMSs";

static struct {
        char c;
        i64  u;
        int  w;
} const Fields[] = {
        { 'd', TY_D, 1 },
        { 'H', TY_H, 2 },
        { 'M', TY_M, 2 },
        { 'S', TY_S, 2 }
};

static int
FieldOf(char conv)
{
        for (int i = 0; i < countof(Fields); ++i) {
                if (Fields[i].c == conv) {
                        return i;
                }
        }

        return -1;
}

static u128
FieldValue(Fmt const *f, int i)
{
        u128 v = f->n / (u64)Fields[i].u;

        for (int j = i - 1; j >= 0; --j) {
                if (f->units & (1u << j)) {
                        return v % (u64)(Fields[j].u / Fields[i].u);
                }
        }

        return v;
}

static void
Sign(Fmt *f)
{
        if (f->neg) {
                Emit(f, "-", 1);
                f->neg = false;
        }
}

static int
PutPoint(Fmt *f, u64 frac, u64 u, int digits, bool trim)
{
        char out[24];
        u64  scale = 1;

        digits = min(digits, 18);

        for (int i = 0; i < digits; ++i) {
                scale *= 10;
        }

        frac = (u64)((u128)frac * scale / u);

        while (trim && digits > 0 && frac % 10 == 0) {
                frac   /= 10;
                digits -= 1;
        }

        if (digits > 0) {
                Emit(f, out, ty_snprintf(out, sizeof out, ".%0*"PRIu64, digits, frac));
        }

        return digits;
}

static void
PutDecimal(Fmt *f, u128 whole, u64 frac, u64 u, int digits, char const *unit)
{
        char        out[41];
        char const *s = Digits(out + 40, whole);

        Emit(f, s, strlen(s));
        PutPoint(f, frac, u, digits, true);
        Emit(f, unit, strlen(unit));
}

static int
Lead(u128 n)
{
        int i = 0;

        while (i + 1 < countof(Units) && n < (u128)Units[i].u) {
                i += 1;
        }

        return i;
}

static u128
Rounded(u128 n, int last, int prec)
{
        u128 g = (u128)Units[last].u;

        for (int k = 0; k < prec && Units[last].u <= TY_S && g % 10 == 0; ++k) {
                g /= 10;
        }

        return (n + g / 2) / g * g;
}

static void
PutPart(Fmt *f, int i, u128 whole, u64 frac, int digits, bool trim, bool words, bool sep)
{
        char        out[41];
        char const *s = Digits(out + 40, whole);
        int         k;

        if (sep && words) {
                Emit(f, ", ", 2);
        }

        Emit(f, s, strlen(s));

        k = PutPoint(f, frac, Units[i].u, digits, trim);

        if (!words) {
                Emit(f, Units[i].s, strlen(Units[i].s));
                return;
        }

        Emit(f, " ", 1);
        Emit(f, Units[i].word, strlen(Units[i].word));

        if (whole != 1 || k > 0) {
                Emit(f, "s", 1);
        }
}

static void
PutParts(Fmt *f, int prec, int count, bool words)
{
        int const  lead = Lead(f->n);
        int const  last = (lead > 3)  ? lead
                        : (count > 0) ? min(lead + count - 1, 3)
                        :               3;
        bool const trim = (prec < 0);
        u128       n    = (prec < 0 && count <= 0) ? f->n : Rounded(f->n, last, prec);
        int        i    = Lead(n);
        bool       sep  = false;

        if (n == 0) {
                Emit(f, words ? "0 seconds" : "0s", words ? 9 : 2);
                return;
        }

        Sign(f);

        if (i > 3) {
                PutPart(f, i, n / (u64)Units[i].u, (u64)(n % (u64)Units[i].u), trim ? Units[i].digits : prec, trim, words, false);
                return;
        }

        for (; i < 3 && i <= last; ++i) {
                if (n >= (u128)Units[i].u) {
                        PutPart(f, i, n / (u64)Units[i].u, 0, 0, true, words, sep);
                        n  %= (u64)Units[i].u;
                        sep = true;
                }
        }

        if (last >= 3 && n != 0) {
                PutPart(f, 3, n / TY_S, (u64)(n % TY_S), trim ? 9 : prec, trim, words, sep);
        }
}

static bool
Named(char const *s, char const *end, char const *name, int *count)
{
        usize const k = strlen(name);

        if ((usize)(end - s) < k || memcmp(s, name, k) != 0) {
                return false;
        }

        *count = 0;

        for (s += k; s < end; ++s) {
                if (!isdigit((u8)*s)) {
                        return false;
                }
                *count = 10 * min(*count, 999) + (*s - '0');
        }

        return true;
}

static bool
Probe(Fmt *f, char flag, bool dot, int width, int colons, char conv)
{
        int const i = FieldOf(conv);

        if (i >= 0) {
                f->units |= 1u << i;
        }

        if (conv == 'T' || conv == 'R') {
                return Walk(f, Composite(conv), strlen(Composite(conv)));
        }

        return true;
}

static bool
SpanDirective(Fmt *f, char flag, bool dot, int width, int colons, char conv)
{
        int const i   = FieldOf(conv);
        char      pad = (flag == '-') ? '\0'
                      : (flag == '_') ? ' '
                      :                 '0';

        switch (conv) {
        case 'n': Emit(f, "\n", 1); return true;
        case 't': Emit(f, "\t", 1); return true;
        case '%': Emit(f, "%",  1); return true;

        case 'T':
        case 'R':
                return Walk(f, Composite(conv), strlen(Composite(conv)));

        case 'N':
        case 'f':
                Sign(f);
                PutFraction(f, (i64)(f->n % TY_S), conv, dot, width);
                return true;

        case 'c':
                PutParts(f, dot ? width : -1, dot ? -1 : width, false);
                return true;

        case 'd':
        case 'H':
        case 'M':
        case 'S':
                Sign(f);
                PutNumber(f, FieldValue(f, i), (width >= 0 && !dot) ? width : Fields[i].w, pad, false);
                if (dot) {
                        PutPoint(f, (u64)(f->n % (u64)Fields[i].u), Fields[i].u, (width >= 0) ? width : 9, width < 0);
                }
                return true;

        default:
                ty_snprintf(f->err, f->en, "%s%c is not a duration directive", f->shape ? "" : "%", conv);
                return false;
        }
}

static void
PutIso(Fmt *f)
{
        u128 const n = f->n % TY_D;

        Sign(f);
        Emit(f, "P", 1);

        if (f->n >= TY_D) {
                PutDecimal(f, f->n / TY_D, 0, 1, 0, "D");
        }

        if (n == 0 && f->n != 0) {
                return;
        }

        Emit(f, "T", 1);

        if (n >= TY_H) {
                PutDecimal(f, n / TY_H, 0, 1, 0, "H");
        }

        if (n % TY_H >= TY_M) {
                PutDecimal(f, n % TY_H / TY_M, 0, 1, 0, "M");
        }

        if (n % TY_M != 0 || n == 0) {
                PutDecimal(f, n % TY_M / TY_S, (u64)(n % TY_S), TY_S, 9, "S");
        }
}

static void
PutAgo(Fmt *f, i128 d, int count)
{
        if (Magnitude(d) < TY_S) {
                Emit(f, "now", 3);
                return;
        }

        if (d < 0) {
                Emit(f, "in ", 3);
        }

        f->n = Magnitude(d);

        PutParts(f, -1, (count > 0) ? count : 2, false);

        if (d > 0) {
                Emit(f, " ago", 4);
        }
}

static bool
Span(Fmt *f, char const *s, usize n)
{
        byte_vector *buf = f->buf;

        f->buf = NULL;
        f->put = Probe;

        Walk(f, s, n);

        f->buf = buf;
        f->put = SpanDirective;

        return Walk(f, s, n);
}

static bool
Shape(byte_vector *out, char const *s, usize n, char *err, usize en)
{
        char const *end = s + n;
        char        tmp[32];

        while (s < end) {
                char const *p = s + 1;

                if (*s == '.' && p < end && (*p == 'f' || *p == 'N')) {
                        char const *q = p;
                        while (q < end && *q == *p) {
                                q += 1;
                        }
                        xvPn(*out, tmp, (q - p > 1) ? ty_snprintf(tmp, sizeof tmp, "%%.%d%c", (int)(q - p), *p)
                                                    : ty_snprintf(tmp, sizeof tmp, "%%.%c", *p));
                        s = q;
                        continue;
                }

                if (*s == '.' && p < end && isdigit((u8)*p)) {
                        char const *q = p;
                        while (q < end && isdigit((u8)*q)) {
                                q += 1;
                        }
                        if (q + 1 < end && *q == 'c' && isdigit((u8)q[1])) {
                                ty_snprintf(err, en, "c takes .N or a count, not both");
                                return false;
                        }
                        if (q < end && isalpha((u8)*q) && q - p < 4) {
                                bool const num = (strchr(Numeric, *q) != NULL);
                                xvPn(*out, tmp, ty_snprintf(tmp, sizeof tmp, "%%%s.%.*s%c", num ? "-" : "", (int)(q - p), p, *q));
                                s = q + 1;
                                continue;
                        }
                }

                if (!isalpha((u8)*s)) {
                        xvP(*out, *s++);
                        continue;
                }

                char const *q = s;
                int         k;

                while (q < end && *q == *s) {
                        q += 1;
                }

                k = (int)(q - s);

                if (*s == 'c' && k == 1 && q < end && isdigit((u8)*q)) {
                        char const *c = q;
                        while (q < end && isdigit((u8)*q)) {
                                q += 1;
                        }
                        xvPn(*out, tmp, ty_snprintf(tmp, sizeof tmp, "%%%.*sc", (int)min(q - c, 3), c));
                } else if (*s == 'z' && k <= 4) {
                        xvPn(*out, tmp, ty_snprintf(tmp, sizeof tmp, "%%%.*sz", k - 1, ":::"));
                } else if (strchr(Numeric, *s) != NULL) {
                        xvPn(*out, tmp, (k == 1) ? ty_snprintf(tmp, sizeof tmp, "%%-%c", *s)
                                                 : ty_snprintf(tmp, sizeof tmp, "%%0%d%c", (int)min(k, 256), *s));
                } else if (*s == 'f' || *s == 'N') {
                        xvPn(*out, tmp, (k == 1) ? ty_snprintf(tmp, sizeof tmp, "%%%c", *s)
                                                 : ty_snprintf(tmp, sizeof tmp, "%%%d%c", (int)min(k, 256), *s));
                } else if (k == 1) {
                        xvPn(*out, tmp, ty_snprintf(tmp, sizeof tmp, "%%%c", *s));
                } else {
                        ty_snprintf(err, en, "'%.*s': %c can't be repeated", k, s, *s);
                        return false;
                }

                s = q;
        }

        return true;
}

static bool
Is(char const *s, usize n, char const *name)
{
        return (strlen(name) == n) && (memcmp(s, name, n) == 0);
}

static struct {
        char const *name;
        char const *spec;
} const Presets[] = {
        { "date",     "%F"                 },
        { "time",     "%T"                 },
        { "datetime", "%F %T"              },
        { "email",    "%a, %d %b %Y %T %z" },
        { "unix",     "%s"                 }
};

static char const *
IsoSpec(u8 has)
{
        return (has & CIVIL_ZONE)                                  ? "%FT%T%.f%#:z"
             : ((has & (CIVIL_DATE | CIVIL_TIME)) == CIVIL_DATE)   ? "%F"
             : ((has & (CIVIL_DATE | CIVIL_TIME)) == CIVIL_TIME)   ? "%T%.f"
             :                                                       "%FT%T%.f";
}

bool
ChronoFormatSpec(byte_vector *buf, char const *s, usize n, Civil const *c, char *err, usize en)
{
        static char const http[] = "%a, %d %b %Y %T GMT";
        byte_vector       shape  = {0};
        Civil             utc    = {0};
        bool              ok;

        if (Is(s, n, "iso")) {
                return CivilWalk(buf, IsoSpec(c->has), strlen(IsoSpec(c->has)), c, false, err, en);
        }

        if (Is(s, n, "http") && !(c->has & CIVIL_ZONE)) {
                ty_snprintf(err, en, "http needs a time zone");
                return false;
        }

        if (Is(s, n, "http")) {
                ChronoCivilAt(&utc, c->instant, TzUtc());
                return CivilWalk(buf, http, sizeof http - 1, &utc, false, err, en);
        }

        for (int i = 0; i < countof(Presets); ++i) {
                if (Is(s, n, Presets[i].name)) {
                        return CivilWalk(buf, Presets[i].spec, strlen(Presets[i].spec), c, false, err, en);
                }
        }

        if (memchr(s, '%', n) != NULL) {
                return CivilWalk(buf, s, n, c, false, err, en);
        }

        ok = Shape(&shape, s, n, err, en)
          && CivilWalk(buf, vv(shape), vN(shape), c, true, err, en);

        xvF(shape);

        return ok;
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

static int
ZoneSuffix(char const *s, usize *n, TzZone const **zone)
{
        char const *at = NULL;

        for (usize i = 0; i < *n; ++i) {
                at = (s[i] == '@') ? s + i : at;
        }

        if (at == NULL || at + 1 == s + *n) {
                return 0;
        }

        for (char const *p = at + 1; p < s + *n; ++p) {
                if (!isalnum((u8)*p) && strchr("_/+:-", *p) == NULL) {
                        return 0;
                }
        }

        *zone = Is(at + 1, s + *n - at - 1, "local") ? TzSystem() : TzFind(at + 1, s + *n - at - 1);
        *n    = at - s;

        return (*zone != NULL) ? 1 : -1;
}

static bool
FormatTime(Ty *ty, byte_vector *buf, Value const *v, char const *s, usize n, TzZone const *zone, char *err, usize en)
{
        char const *p  = s;
        usize const n0 = n;
        Civil       c  = {0};
        int         prec;

        if (ZoneSuffix(s, &n, &zone) < 0) {
                ty_snprintf(err, en, "unknown time zone: '%.*s'", (int)(n0 - n - 1), s + n + 1);
                return false;
        }

        ChronoCivilAt(&c, v->ns, !IsWallClock(v->clk) ? TzUtc() : (zone != NULL) ? zone : TzSystem());

        if (Named(s, s + n, "ago", &prec)) {
                PutAgo(&(Fmt) { .buf = buf }, ChronoNow(ty, v->clk) - v->ns, prec);
                return true;
        }

        prec = FormatPrecision(&p, s + n);

        if (prec != -2 && p == s + n && prec == -1 && IsWallClock(v->clk)) {
                return CivilWalk(buf, DateFormat, sizeof DateFormat - 1, &c, false, err, en);
        }

        if (prec != -2 && p == s + n) {
                ShowScaled(buf, v->ns, TY_S, prec, true);
                return true;
        }

        return ChronoFormatSpec(buf, s, n, &c, err, en);
}

static bool
FormatSpan(Ty *ty, byte_vector *buf, Value const *v, char const *s, usize n, char *err, usize en)
{
        char const *p     = s;
        char const *end   = s + n;
        i64         unit  = 0;
        int         prec  = FormatPrecision(&p, end);
        int         count = 0;
        byte_vector shape = {0};
        Fmt         f     = { .buf = buf, .n = Magnitude(v->ns), .neg = (v->ns < 0), .err = err, .en = en };
        bool        ok;

        if (Is(s, n, "iso")) {
                PutIso(&f);
                return true;
        }

        if (prec != -2 && Named(p, end, "words", &count)) {
                PutParts(&f, prec, count, true);
                return true;
        }

        if (prec != -2 && (p == end || ChronoUnit(p, end, &unit) == end - p)) {
                goto Units;
        }

        if (memchr(s, '%', n) != NULL) {
                return Span(&f, s, n);
        }

        f.shape = true;
        ok      = Shape(&shape, s, n, err, en) && Span(&f, vv(shape), vN(shape));

        xvF(shape);

        return ok;

Units:
        if (unit == 0 && prec == -1) {
                char const *dur = ChronoShowDuration(ty, v->ns);
                xvPn(*buf, dur, strlen(dur));
                return true;
        }

        unit = (unit != 0) ? unit : UnitFor(f.n);

        ShowScaled(buf, v->ns, unit, prec, false);
        xvPn(*buf, UnitName(unit), strlen(UnitName(unit)));

        return true;
}

bool
ChronoFormat(Ty *ty, byte_vector *buf, Value const *v, char const *s, usize n, TzZone const *zone, char *err, usize en)
{
        return (v->type == VALUE_TIME) ? FormatTime(ty, buf, v, s, n, zone, err, en)
             :                           FormatSpan(ty, buf, v, s, n, err, en);
}

typedef struct {
        char const *s;
        char const *end;
        CivilParse *p;
        char       *err;
        usize       en;
} Scan;

static bool
SameText(char const *a, char const *b, usize n)
{
        for (usize i = 0; i < n; ++i) {
                if (tolower((u8)a[i]) != tolower((u8)b[i])) {
                        return false;
                }
        }

        return true;
}

static bool
ScanDigits(Scan *x, int lo, int hi, i64 *out)
{
        char const *p = x->s;
        i64         n = 0;

        while (p < x->end && p - x->s < hi && isdigit((u8)*p)) {
                n = 10 * n + (*p++ - '0');
        }

        if (p - x->s < lo) {
                return false;
        }

        x->s = p;
        *out = n;

        return true;
}

static bool
Int(Scan *x, int lo, int hi, u32 flag, int *out)
{
        i64 n;

        if (!ScanDigits(x, lo, hi, &n)) {
                return false;
        }

        x->p->has |= flag;
        *out       = (int)n;

        return true;
}

static bool
Year(Scan *x, u32 flag, i64 *out)
{
        bool const signed_ = (x->s < x->end) && (*x->s == '+' || *x->s == '-');
        bool const neg     = signed_ && (*x->s == '-');
        i64        n;

        x->s += signed_;

        if (!ScanDigits(x, 4, signed_ ? 6 : 4, &n)) {
                return false;
        }

        x->p->has |= flag;
        *out       = neg ? -n : n;

        return true;
}

static bool
Literal(Scan *x, char c)
{
        if (x->s < x->end && *x->s == c) {
                x->s += 1;
                return true;
        }

        return false;
}

static void
Spaces(Scan *x)
{
        while (x->s < x->end && isspace((u8)*x->s)) {
                x->s += 1;
        }
}

static bool
Name(Scan *x, char const *const *names, int count, int *out)
{
        usize const left = x->end - x->s;

        for (int full = 1; full >= 0; --full) {
                for (int i = 0; i < count; ++i) {
                        usize const n = full ? strlen(names[i]) : 3;
                        if (n <= left && SameText(x->s, names[i], n)) {
                                x->s += n;
                                *out  = i + 1;
                                return true;
                        }
                }
        }

        return false;
}

static bool
Fraction(Scan *x)
{
        char const *start = x->s;
        i64         n;

        if (!ScanDigits(x, 1, 9, &n)) {
                return false;
        }

        for (isize k = x->s - start; k < 9; ++k) {
                n *= 10;
        }

        while (x->s < x->end && isdigit((u8)*x->s)) {
                x->s += 1;
        }

        x->p->has  |= PARSED_NSEC;
        x->p->nsec  = (i32)n;

        return true;
}

static bool
Offset(Scan *x)
{
        CivilParse *p = x->p;
        int         k;

        if (x->s < x->end && (*x->s == 'Z' || *x->s == 'z')) {
                x->s      += 1;
                p->has    |= PARSED_OFFSET | PARSED_ABBREV;
                p->offset  = 0;
                memcpy(p->abbrev, "Z", 2);
                return true;
        }

        if ((k = TzOffset(x->s, x->end - x->s, &p->offset)) == 0) {
                return false;
        }

        x->s   += k;
        p->has |= PARSED_OFFSET;

        return true;
}

static bool
Abbreviation(Scan *x)
{
        CivilParse *p = x->p;
        char const *a = x->s;

        while (x->s < x->end && x->s - a < 5 && isalpha((u8)*x->s)) {
                x->s += 1;
        }

        usize const n = x->s - a;

        for (int i = 0; n > 0 && i < countof(Rfc2822); ++i) {
                if (strlen(Rfc2822[i].name) == n && SameText(a, Rfc2822[i].name, n)) {
                        p->has    |= PARSED_OFFSET | PARSED_ABBREV;
                        p->offset  = Rfc2822[i].offset;
                        memcpy(p->abbrev, Rfc2822[i].name, n + 1);
                        return true;
                }
        }

        if (n > 0) {
                ty_snprintf(x->err, x->en, "ambiguous time zone abbreviation '%.*s'", (int)n, a);
        }

        return false;
}

static bool
ZoneId(Scan *x)
{
        CivilParse *p = x->p;
        char const *a = x->s;
        i32         off;
        int         k;

        if ((k = TzOffset(a, x->end - a, &off)) > 0) {
                x->s += k;
        } else {
                while (
                        (x->s < x->end)
                     && (isalnum((u8)*x->s) || strchr("_/+-", *x->s) != NULL)
                     && *x->s != '\0'
                ) {
                        x->s += 1;
                }
        }

        if (x->s == a || !(isalpha((u8)*a) || *a == '+' || *a == '-')) {
                return false;
        }

        p->has    |= PARSED_ZONE;
        p->zone    = a;
        p->zone_n  = x->s - a;

        return true;
}

static bool
Meridiem(Scan *x)
{
        CivilParse *p = x->p;
        char const  c = (x->s < x->end) ? tolower((u8)*x->s) : '\0';

        if (c != 'a' && c != 'p') {
                return false;
        }

        x->s += 1;
        Literal(x, '.');

        if (x->s == x->end || tolower((u8)*x->s) != 'm') {
                return false;
        }

        x->s += 1;
        Literal(x, '.');

        p->has |= PARSED_PM;
        p->pm   = (c == 'p');

        return true;
}

static bool
Epoch(Scan *x)
{
        CivilParse *p   = x->p;
        bool const  neg = Literal(x, '-');

        if (!neg) {
                Literal(x, '+');
        }

        if (!ScanDigits(x, 1, 18, &p->epoch)) {
                return false;
        }

        p->epoch = neg ? -p->epoch : p->epoch;
        p->has  |= PARSED_EPOCH;

        return true;
}

static bool
Pattern(Scan *x, char const *f, char const *fend);

static bool
Field(Scan *x, bool dot, char conv)
{
        CivilParse *p = x->p;
        char const *composite;
        int         n;

        if ((composite = Composite(conv)) != NULL) {
                return Pattern(x, composite, composite + strlen(composite));
        }

        switch (conv) {
        case 'Y': return Year(x, PARSED_YEAR, &p->year);
        case 'G': return Year(x, PARSED_ISO_YEAR, &p->iso_year);
        case 'm': return Int(x, 1, 2, PARSED_MONTH,    &p->month);
        case 'd': return Int(x, 1, 2, PARSED_DAY,      &p->day);
        case 'j': return Int(x, 1, 3, PARSED_YDAY,     &p->yday);
        case 'V': return Int(x, 1, 2, PARSED_ISO_WEEK, &p->iso_week);
        case 'H': return Int(x, 1, 2, PARSED_HOUR,     &p->hour);
        case 'I': return Int(x, 1, 2, PARSED_HOUR12,   &p->hour);
        case 'M': return Int(x, 1, 2, PARSED_MINUTE,   &p->minute);
        case 'S': return Int(x, 1, 2, PARSED_SECOND,   &p->second);
        case 'e': Literal(x, ' '); return Int(x, 1, 2, PARSED_DAY,    &p->day);
        case 'k': Literal(x, ' '); return Int(x, 1, 2, PARSED_HOUR,   &p->hour);
        case 'l': Literal(x, ' '); return Int(x, 1, 2, PARSED_HOUR12, &p->hour);

        case 'y':
                if (!Int(x, 2, 2, PARSED_YEAR, &n)) {
                        return false;
                }
                p->year = n + ((n < 69) ? 2000 : 1900);
                return true;

        case 'u':
                return Int(x, 1, 1, PARSED_WDAY, &p->wday) && p->wday >= 1 && p->wday <= 7;

        case 'w':
                if (!Int(x, 1, 1, PARSED_WDAY, &p->wday) || p->wday > 6) {
                        return false;
                }
                p->wday += (p->wday == 0) * 7;
                return true;

        case 'N':
        case 'f':
                if (dot && !Literal(x, '.')) {
                        return true;
                }
                return Fraction(x);

        case 's':
                return Epoch(x);

        case 'a':
        case 'A':
                p->has |= PARSED_WDAY;
                return Name(x, Weekdays, countof(Weekdays), &p->wday);

        case 'b':
        case 'h':
        case 'B':
                p->has |= PARSED_MONTH;
                return Name(x, Months, countof(Months), &p->month);

        case 'p':
        case 'P': return Meridiem(x);
        case 'z': return Offset(x);
        case 'Z': return Abbreviation(x);
        case 'Q': return ZoneId(x);
        case 'n':
        case 't': Spaces(x); return true;
        case '%': return Literal(x, '%');

        default:
                ty_snprintf(x->err, x->en, "%%%c cannot be parsed", conv);
                return false;
        }
}

static bool
Pattern(Scan *x, char const *f, char const *fend)
{
        while (f < fend) {
                if (isspace((u8)*f)) {
                        while (f < fend && isspace((u8)*f)) {
                                f += 1;
                        }
                        Spaces(x);
                        continue;
                }

                if (*f != '%') {
                        if (!Literal(x, *f++)) {
                                return false;
                        }
                        continue;
                }

                f += 1;
                f += (f < fend && *f != '\0' && strchr("-_0^+", *f) != NULL);

                bool const dot = (f < fend && *f == '.');

                f += dot;

                while (f < fend && (isdigit((u8)*f) || *f == ':')) {
                        f += 1;
                }

                if (f == fend || !Field(x, dot, *f++)) {
                        return false;
                }
        }

        return true;
}

static bool
IsoClock(Scan *x)
{
        CivilParse *p = x->p;

        if (
                !Int(x, 2, 2, PARSED_HOUR, &p->hour)
             || !Literal(x, ':')
             || !Int(x, 2, 2, PARSED_MINUTE, &p->minute)
        ) {
                return false;
        }

        if (Literal(x, ':')) {
                if (!Int(x, 2, 2, PARSED_SECOND, &p->second)) {
                        return false;
                }
                if ((Literal(x, '.') || Literal(x, ',')) && !Fraction(x)) {
                        return false;
                }
        }

        return true;
}

static bool
Iso(Scan *x)
{
        CivilParse *p = x->p;
        char const *s = x->s;
        isize const n = x->end - s;

        bool const date = (n >= 5 && (s[0] == '+' || s[0] == '-'))
                       || (n >= 5 && isdigit((u8)s[0]) && s[4] == '-');

        if (date) {
                if (
                        !Year(x, PARSED_YEAR, &p->year)
                     || !Literal(x, '-')
                     || !Int(x, 2, 2, PARSED_MONTH, &p->month)
                     || !Literal(x, '-')
                     || !Int(x, 2, 2, PARSED_DAY, &p->day)
                ) {
                        return false;
                }
                if (
                        (Literal(x, 'T') || Literal(x, 't') || Literal(x, ' '))
                     && !IsoClock(x)
                ) {
                        return false;
                }
        } else {
                if (!Literal(x, 'T')) {
                        Literal(x, 't');
                }
                if (!IsoClock(x)) {
                        return false;
                }
        }

        if (x->s < x->end && *x->s != '[' && !Offset(x)) {
                return false;
        }

        while (Literal(x, '[')) {
                Literal(x, '!');
                char const *a = x->s;
                char const *b = memchr(a, ']', x->end - a);
                if (b == NULL || b == a) {
                        return false;
                }
                if (!(p->has & PARSED_ZONE) && memchr(a, '=', b - a) == NULL) {
                        p->has    |= PARSED_ZONE;
                        p->zone    = a;
                        p->zone_n  = b - a;
                }
                x->s = b + 1;
        }

        return true;
}

static bool
Invalid(Scan *x, char const *what, i64 v, int lo, int hi)
{
        ty_snprintf(x->err, x->en, "%s must be in %d..%d, got %"PRIi64, what, lo, hi, v);
        return false;
}

static bool
SettleParse(Scan *x)
{
        CivilParse *p = x->p;
        i64         days;
        int         n;

        if (p->has & PARSED_HOUR12) {
                if (p->hour < 1 || p->hour > 12) {
                        return Invalid(x, "hour", p->hour, 1, 12);
                }
                p->hour = p->hour % 12 + ((p->has & PARSED_PM) && p->pm) * 12;
                p->has |= PARSED_HOUR;
        }

        if (p->has & PARSED_EPOCH) {
                i64 const wall = p->epoch + ((p->has & PARSED_OFFSET) ? p->offset : 0);
                ChronoCivil(ChronoFloorDiv(wall, 86400), &p->year, &p->month, &p->day);
                n          = (int)ChronoFloorMod(wall, 86400);
                p->hour    = n / 3600;
                p->minute  = n / 60 % 60;
                p->second  = n % 60;
                p->has    |= PARSED_YEAR | PARSED_MONTH | PARSED_DAY | PARSED_HOUR | PARSED_MINUTE | PARSED_SECOND;
                if (!(p->has & PARSED_OFFSET)) {
                        p->has    |= PARSED_OFFSET | PARSED_ABBREV;
                        p->offset  = 0;
                        memcpy(p->abbrev, "UTC", 4);
                }
        } else if ((p->has & PARSED_ISO_YEAR) && (p->has & PARSED_ISO_WEEK)) {
                i64 year;
                int const wday  = (p->has & PARSED_WDAY) ? p->wday : 1;
                int const weeks = IsoWeek(ChronoDays(p->iso_year, 12, 28), &year);
                if (p->iso_week < 1 || p->iso_week > weeks) {
                        return Invalid(x, "ISO week", p->iso_week, 1, weeks);
                }
                days = ChronoDays(p->iso_year, 1, 4);
                days += (p->iso_week - 1) * 7 + wday - Weekday(days);
                ChronoCivil(days, &p->year, &p->month, &p->day);
                p->has |= PARSED_YEAR | PARSED_MONTH | PARSED_DAY;
        } else if ((p->has & PARSED_YEAR) && (p->has & PARSED_YDAY) && !(p->has & PARSED_DAY)) {
                n = 365 + ChronoLeap(p->year);
                if (p->yday < 1 || p->yday > n) {
                        return Invalid(x, "day of year", p->yday, 1, n);
                }
                ChronoCivil(ChronoDays(p->year, 1, 1) + p->yday - 1, &p->year, &p->month, &p->day);
                p->has |= PARSED_MONTH | PARSED_DAY;
        }

        if ((p->has & PARSED_MONTH) && (p->month < 1 || p->month > 12)) {
                return Invalid(x, "month", p->month, 1, 12);
        }

        if ((p->has & PARSED_YEAR) && (p->has & PARSED_MONTH) && (p->has & PARSED_DAY)) {
                n = ChronoMonthLength(p->year, p->month);
                if (p->day < 1 || p->day > n) {
                        return Invalid(x, "day", p->day, 1, n);
                }
                days = ChronoDays(p->year, p->month, p->day);
                if ((p->has & PARSED_WDAY) && p->wday != Weekday(days)) {
                        ty_snprintf(
                                x->err,
                                x->en,
                                "%04"PRIi64"-%02d-%02d is a %s, not a %s",
                                p->year,
                                p->month,
                                p->day,
                                Weekdays[Weekday(days) - 1],
                                Weekdays[p->wday - 1]
                        );
                        return false;
                }
                p->wday  = Weekday(days);
                p->yday  = (int)(days - ChronoDays(p->year, 1, 1)) + 1;
                p->has  |= PARSED_WDAY | PARSED_YDAY;
        }

        if ((p->has & PARSED_HOUR) && p->hour > 23) {
                return Invalid(x, "hour", p->hour, 0, 23);
        }

        if ((p->has & PARSED_MINUTE) && p->minute > 59) {
                return Invalid(x, "minute", p->minute, 0, 59);
        }

        if ((p->has & PARSED_SECOND) && p->second > 60) {
                return Invalid(x, "second", p->second, 0, 60);
        }

        return true;
}

bool
ChronoStrptime(char const *s, usize n, char const *f, usize fn, CivilParse *p, char *err, usize en)
{
        Scan x = { s, s + n, p, err, en };

        *p     = (CivilParse) {0};
        err[0] = '\0';

        if (f == NULL) {
                if (!Iso(&x) || x.s != x.end) {
                        return false;
                }
        } else {
                Spaces(&x);
                if (!Pattern(&x, f, f + fn)) {
                        return false;
                }
                Spaces(&x);
                if (x.s != x.end) {
                        return false;
                }
        }

        return SettleParse(&x);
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

noreturn void
ChronoValueError(Ty *ty, char const *fmt, ...)
{
        char    msg[512];
        va_list ap;
        Value   exc;

        va_start(ap, fmt);
        ty_vsnprintf(msg, sizeof msg, fmt, ap);
        va_end(ap);

        exc = NewInstance(CLASS_VALUE_ERROR, vSsz(msg));
        vmE(&exc);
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
