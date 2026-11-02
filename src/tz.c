#include <ctype.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>

#include "ty.h"
#include "chrono.h"
#include "tz.h"
#include "xd.h"
#include "ty/thread.h"

typedef struct {
        char kind;
        int  month;
        int  week;
        int  weekday;
        int  day;
        i32  secs;
} TzRule;

typedef struct {
        TzLocal std;
        TzLocal dst;
        bool    daylight;
        TzRule  start;
        TzRule  end;
} TzPosix;

struct tz_zone {
        char const    *name;
        i64           *times;
        u8            *kinds;
        TzLocal       *types;
        u32            n;
        u32            ntypes;
        bool           footer;
        TzPosix        posix;
};

typedef struct {
        char const   *key;
        usize         n;
        TzZone const *zone;
} TzKey;

static TzLocal const UtcLocal = { .offset = 0, .dst = false, .abbrev = "UTC" };

static TzZone const Utc = {
        .name   = "UTC",
        .types  = (TzLocal *)&UtcLocal,
        .ntypes = 1
};

static char const *const Roots[] = {
        "/usr/share/zoneinfo/",
        "/usr/share/lib/zoneinfo/",
        "/var/db/timezone/zoneinfo/"
};

static char const *const UtcAliases[] = {
        "UT", "UCT", "GMT", "Zulu", "Etc/UTC", "Etc/UCT", "Etc/GMT", "Etc/Zulu"
};

static TyMutex                Lock = TY_MUTEX_INIT;
static vec(TzKey *)           Keys;
static TyOnce                 SystemOnce = TY_ONCE_INIT;
static TzZone const          *System;
static _Thread_local TzKey   *Recent[4];
static _Thread_local unsigned RecentNext;

static char *
Copy(char const *s, usize n)
{
        char *out = xmA(n + 1);
        memcpy(out, s, n);
        out[n] = '\0';
        return out;
}

static u32
Be32(u8 const *p)
{
        return ((u32)p[0] << 24) | ((u32)p[1] << 16) | ((u32)p[2] << 8) | p[3];
}

static i64
Be64(u8 const *p)
{
        return (i64)(((u64)Be32(p) << 32) | Be32(p + 4));
}

static bool
Number(char const **s, char const *end, int max, int *out)
{
        char const *p = *s;
        int         x = 0;

        while (p < end && isdigit((u8)*p) && x <= max) {
                x = 10 * x + (*p++ - '0');
        }

        if (p == *s || x > max) {
                return false;
        }

        *s   = p;
        *out = x;

        return true;
}

static bool
Hms(char const **s, char const *end, int hmax, i32 *out)
{
        char const *p    = *s;
        int         sign = 1;
        int         h;
        int         m    = 0;
        int         sec  = 0;

        if (p < end && (*p == '+' || *p == '-')) {
                sign = (*p++ == '-') ? -1 : 1;
        }

        if (!Number(&p, end, hmax, &h)) {
                return false;
        }

        if (p < end && *p == ':' && (++p, !Number(&p, end, 59, &m))) {
                return false;
        }

        if (p < end && *p == ':' && (++p, !Number(&p, end, 59, &sec))) {
                return false;
        }

        *s   = p;
        *out = sign * (h * 3600 + m * 60 + sec);

        return true;
}

static bool
Abbrev(char const **s, char const *end, TzLocal *out)
{
        char const *p = *s;
        char const *a;
        char const *b;

        if (p < end && *p == '<') {
                a = ++p;
                while (p < end && *p != '>') {
                        p += 1;
                }
                if (p == end) {
                        return false;
                }
                b = p++;
        } else {
                a = p;
                while (p < end && isalpha((u8)*p)) {
                        p += 1;
                }
                b = p;
        }

        if (b - a < 3 || b - a >= (isize)sizeof out->abbrev) {
                return false;
        }

        memcpy(out->abbrev, a, b - a);
        out->abbrev[b - a] = '\0';
        *s = p;

        return true;
}

static bool
Rule(char const **s, char const *end, TzRule *r)
{
        char const *p = *s;

        r->secs = 7200;

        if (p < end && *p == 'M') {
                p += 1;
                r->kind = 'M';
                if (
                        !Number(&p, end, 12, &r->month) || p == end || *p++ != '.'
                     || !Number(&p, end, 5,  &r->week)  || p == end || *p++ != '.'
                     || !Number(&p, end, 6,  &r->weekday)
                     || r->month < 1
                     || r->week < 1
                ) {
                        return false;
                }
        } else if (p < end && *p == 'J') {
                p += 1;
                r->kind = 'J';
                if (!Number(&p, end, 365, &r->day) || r->day < 1) {
                        return false;
                }
        } else {
                r->kind = 'D';
                if (!Number(&p, end, 365, &r->day)) {
                        return false;
                }
        }

        if (p < end && *p == '/' && (++p, !Hms(&p, end, 167, &r->secs))) {
                return false;
        }

        *s = p;

        return true;
}

static bool
Posix(char const *s, char const *end, TzPosix *out)
{
        TzPosix p = {0};
        i32     off;

        if (!Abbrev(&s, end, &p.std) || !Hms(&s, end, 24, &off)) {
                return false;
        }

        p.std.offset = -off;

        if (s == end) {
                *out = p;
                return true;
        }

        if (!Abbrev(&s, end, &p.dst)) {
                return false;
        }

        p.daylight   = true;
        p.dst.dst    = true;
        p.dst.offset = p.std.offset + 3600;

        if (s < end && *s != ',') {
                if (!Hms(&s, end, 24, &off)) {
                        return false;
                }
                p.dst.offset = -off;
        }

        if (s == end) {
                p.start = (TzRule) { .kind = 'M', .month = 3,  .week = 2, .weekday = 0, .secs = 7200 };
                p.end   = (TzRule) { .kind = 'M', .month = 11, .week = 1, .weekday = 0, .secs = 7200 };
                *out = p;
                return true;
        }

        if (
                *s++ != ',' || !Rule(&s, end, &p.start)
             || s == end    || *s++ != ',' || !Rule(&s, end, &p.end)
             || s != end
        ) {
                return false;
        }

        *out = p;

        return true;
}

static i64
RuleWall(TzRule const *r, i64 y)
{
        i64 const jan1 = ChronoDays(y, 1, 1);
        i64       day;

        switch (r->kind) {
        case 'M':
                day = ChronoDays(y, r->month, 1);
                day += ChronoFloorMod(r->weekday - ChronoFloorMod(day + 4, 7), 7) + (r->week - 1) * 7;
                if (day >= ChronoDays(y, r->month, 1) + ChronoMonthLength(y, r->month)) {
                        day -= 7;
                }
                break;

        case 'J':
                day = jan1 + r->day - 1 + (ChronoLeap(y) && r->day >= 60);
                break;

        default:
                day = jan1 + r->day;
                break;
        }

        return day * 86400 + r->secs;
}

static TzLocal const *
PosixAt(TzPosix const *p, i64 sec)
{
        i64 y;
        int m;
        int d;

        if (!p->daylight) {
                return &p->std;
        }

        ChronoCivil(ChronoFloorDiv(sec, 86400), &y, &m, &d);

        i64 const a  = RuleWall(&p->start, y) - p->std.offset;
        i64 const b  = RuleWall(&p->end,   y) - p->dst.offset;
        bool const on = (a < b) ? (a <= sec && sec < b) : (sec >= a || sec < b);

        return on ? &p->dst : &p->std;
}

TzLocal const *
TzAt(TzZone const *z, i64 sec)
{
        u32 lo = 0;
        u32 hi = z->n;

        if (z->footer && (z->n == 0 || sec >= z->times[z->n - 1])) {
                return PosixAt(&z->posix, sec);
        }

        while (lo < hi) {
                u32 mid = lo + (hi - lo) / 2;
                if (z->times[mid] <= sec) {
                        lo = mid + 1;
                } else {
                        hi = mid;
                }
        }

        return (lo == 0) ? &z->types[0] : &z->types[z->kinds[lo - 1]];
}

static TzZone *
Fixed(char const *name, i32 offset, char const *abbrev)
{
        TzZone  *z = xmA(sizeof *z);
        TzLocal *l = xmA(sizeof *l);

        *l = (TzLocal) { .offset = offset };
        ty_snprintf(l->abbrev, sizeof l->abbrev, "%s", abbrev);

        *z = (TzZone) { .name = name, .types = l, .ntypes = 1 };

        return z;
}

static TzZone *
FromPosix(char const *name, TzPosix const *p)
{
        TzZone *z = xmA(sizeof *z);

        *z = (TzZone) {
                .name   = name,
                .ntypes = 1,
                .footer = true,
                .posix  = *p
        };

        z->types = &z->posix.std;

        return z;
}

static bool
Header(u8 const *p, usize n, u32 c[6])
{
        if (n < 44 || memcmp(p, "TZif", 4) != 0) {
                return false;
        }

        for (int i = 0; i < 6; ++i) {
                c[i] = Be32(p + 20 + 4 * i);
        }

        return true;
}

static TzZone *
Tzif(char const *name, u8 const *p, usize size)
{
        u32   c[6];
        usize at = 0;
        int   w  = 4;

        if (!Header(p, size, c)) {
                return NULL;
        }

        if (p[4] >= '2') {
                at = 44 + 5 * (usize)c[3] + 6 * (usize)c[4] + c[5] + 8 * (usize)c[2] + c[1] + c[0];
                if (at >= size || !Header(p + at, size - at, c)) {
                        return NULL;
                }
                w = 8;
        }

        u32 const n     = c[3];
        u32 const nt    = c[4];
        u32 const nc    = c[5];
        usize const tms = at + 44;
        usize const kds = tms + (usize)w * n;
        usize const tps = kds + n;
        usize const chs = tps + 6 * (usize)nt;
        usize const end = chs + nc + (usize)(w + 4) * c[2] + c[1] + c[0];

        if (nt == 0 || end > size) {
                return NULL;
        }

        TzZone *z = xmA(sizeof *z);

        *z = (TzZone) {
                .name   = name,
                .times  = xtA(i64, n + 1),
                .kinds  = xtA(u8, n + 1),
                .types  = xtA(TzLocal, nt),
                .n      = n,
                .ntypes = nt
        };

        for (u32 i = 0; i < n; ++i) {
                z->times[i] = (w == 8) ? Be64(p + tms + 8 * i) : (i32)Be32(p + tms + 4 * i);
                z->kinds[i] = (p[kds + i] < nt) ? p[kds + i] : 0;
        }

        for (u32 i = 0; i < nt; ++i) {
                u8 const *t  = p + tps + 6 * i;
                usize     ai = (t[5] < nc) ? t[5] : nc;
                usize     an = strnlen((char const *)p + chs + ai, nc - ai);

                z->types[i] = (TzLocal) { .offset = (i32)Be32(t), .dst = (t[4] != 0) };
                memcpy(z->types[i].abbrev, p + chs + ai, min(an, sizeof z->types[i].abbrev - 1));
        }

        if (w == 8 && end + 1 < size && p[end] == '\n') {
                char const *s = (char const *)p + end + 1;
                char const *e = memchr(s, '\n', size - end - 1);
                z->footer = (e != NULL) && (e > s) && Posix(s, e, &z->posix);
        }

        return z;
}

static TzZone *
File(char const *name, char const *path)
{
#ifdef _WIN32
        (void)name;
        (void)path;
        return NULL;
#else
        byte_vector buf = {0};
        TzZone     *z   = NULL;

        if (xslurp(path, &buf)) {
                z = Tzif(name, (u8 const *)vv(buf), vN(buf));
        }

        xvF(buf);

        return z;
#endif
}

static bool
TzdbName(char const *s, usize n)
{
        if (n == 0 || n > 128 || s[0] == '/' || s[0] == '.') {
                return false;
        }

        for (usize i = 0; i < n; ++i) {
                u8 const c = s[i];
                if (!(isalnum(c) || c == '/' || c == '_' || c == '-' || c == '+' || c == '.')) {
                        return false;
                }
                if (c == '.' && (i + 1 == n || s[i + 1] == '.' || s[i + 1] == '/' || s[i - 1] == '/')) {
                        return false;
                }
        }

        return true;
}

static TzZone *
Tzdb(char const *name, usize n)
{
        char path[PATH_MAX];

        if (!TzdbName(name, n)) {
                return NULL;
        }

        for (int i = 0; i < countof(Roots); ++i) {
                int k = ty_snprintf(path, sizeof path, "%s%.*s", Roots[i], (int)n, name);
                if (k > 0 && k < (int)sizeof path) {
                        TzZone *z = File(Copy(name, n), path);
                        if (z != NULL) {
                                return z;
                        }
                }
        }

        return NULL;
}

static bool
Pair(char const *p, char const *end, int *out)
{
        if (end - p < 2 || !isdigit((u8)p[0]) || !isdigit((u8)p[1])) {
                return false;
        }

        *out = (p[0] - '0') * 10 + (p[1] - '0');

        return true;
}

int
TzOffset(char const *s, usize n, i32 *out)
{
        char const *end = s + n;
        char const *p   = s + 3;
        int         h;
        int         m   = 0;
        int         sec = 0;

        if (n < 3 || (*s != '+' && *s != '-') || !Pair(s + 1, end, &h)) {
                return 0;
        }

        bool const colon = (p < end && *p == ':');

        if (Pair(p + colon, end, &m)) {
                p += colon + 2;
                if ((p < end && *p == ':') == colon && Pair(p + colon, end, &sec)) {
                        p += colon + 2;
                }
        }

        if (h > 23 || m > 59 || sec > 59) {
                return 0;
        }

        *out = ((*s == '-') ? -1 : 1) * (h * 3600 + m * 60 + sec);

        return (int)(p - s);
}

static TzZone const *
Load(char const *name, usize n)
{
        TzPosix p;
        i32     off;
        char    canon[16];

        if ((n == 3 && memcmp(name, "UTC", 3) == 0) || (n == 1 && *name == 'Z')) {
                return &Utc;
        }

        if (n > 0 && TzOffset(name, n, &off) == (int)n) {
                i32 const a = (off < 0) ? -off : off;
                ty_snprintf(
                        canon,
                        sizeof canon,
                        (a % 60 != 0) ? "%c%02d:%02d:%02d" : "%c%02d:%02d",
                        (off < 0) ? '-' : '+',
                        a / 3600,
                        a / 60 % 60,
                        a % 60
                );
                char *c = Copy(canon, strlen(canon));
                return Fixed(c, off, c);
        }

        TzZone const *z = Tzdb(name, n);

        if (z == NULL && Posix(name, name + n, &p)) {
                z = FromPosix(Copy(name, n), &p);
        }

        for (int i = 0; z == NULL && i < countof(UtcAliases); ++i) {
                if (strlen(UtcAliases[i]) == n && memcmp(UtcAliases[i], name, n) == 0) {
                        z = Fixed(Copy(name, n), 0, "UTC");
                }
        }

        return z;
}

static TzKey *
Remember(char const *name, usize n, TzZone const *z)
{
        TzKey *k = xmA(sizeof *k);

        *k = (TzKey) { .key = Copy(name, n), .n = n, .zone = z };
        xvP(Keys, k);

        return k;
}

static TzKey *
Lookup(char const *name, usize n)
{
        for (u32 i = 0; i < vN(Keys); ++i) {
                TzKey *k = v__(Keys, i);
                if (k->n == n && memcmp(k->key, name, n) == 0) {
                        return k;
                }
        }

        return NULL;
}

TzZone const *
TzFind(char const *name, usize n)
{
        TzKey *k;

        if (n == 0) {
                return NULL;
        }

        for (int i = 0; i < countof(Recent); ++i) {
                k = Recent[i];
                if (k != NULL && k->n == n && memcmp(k->key, name, n) == 0) {
                        return k->zone;
                }
        }

        TyMutexLock(&Lock);

        k = Lookup(name, n);

        if (k == NULL) {
                TzZone const *z = Load(name, n);
                k = (z != NULL) ? Remember(name, n, z) : NULL;
        }

        TyMutexUnlock(&Lock);

        if (k == NULL) {
                return NULL;
        }

        Recent[RecentNext++ % countof(Recent)] = k;

        return k->zone;
}

static TzZone const *
SystemFile(char const *path)
{
#ifdef _WIN32
        (void)path;
        return NULL;
#else
        char          real[PATH_MAX];
        char const   *name = "localtime";
        char const   *tail;
        TzZone const *z;

        if (realpath(path, real) != NULL && (tail = strstr(real, "/zoneinfo/")) != NULL) {
                name = tail + 10;
                if ((z = TzFind(name, strlen(name))) != NULL) {
                        return z;
                }
        }

        TyMutexLock(&Lock);

        TzKey *k = Lookup(name, strlen(name));

        if (k == NULL && (z = File(Copy(name, strlen(name)), path)) != NULL) {
                k = Remember(name, strlen(name), z);
        }

        TyMutexUnlock(&Lock);

        return (k != NULL) ? k->zone : NULL;
#endif
}

static void
FindSystem(void)
{
        char const *tz = getenv("TZ");

        if (tz == NULL) {
                System = SystemFile("/etc/localtime");
        } else {
                tz += (*tz == ':');
                System = (*tz == '\0') ? &Utc
                       : (*tz == '/')  ? SystemFile(tz)
                       :                 TzFind(tz, strlen(tz));
        }

        if (System == NULL) {
                System = &Utc;
        }
}

TzZone const *
TzSystem(void)
{
        TyOnceRun(&SystemOnce, FindSystem);
        return System;
}

TzZone const *
TzUtc(void)
{
        return &Utc;
}

char const *
TzName(TzZone const *z)
{
        return z->name;
}

int
TzResolve(TzZone const *z, i64 wall, int prefer, i32 const *hint, i64 *out)
{
        if (hint != NULL && TzAt(z, wall - *hint)->offset == *hint) {
                *out = wall - *hint;
                return TZ_EXACT;
        }

        i32 const before = TzAt(z, wall - 86400)->offset;
        i32 const after  = TzAt(z, wall + 86400)->offset;
        bool const fit0  = (TzAt(z, wall - before)->offset == before);
        bool const fit1  = (TzAt(z, wall - after)->offset  == after);
        i64 const  lo    = wall - max(before, after);
        i64 const  hi    = wall - min(before, after);

        if (before == after || fit0 != fit1) {
                *out = (fit1 && !fit0) ? wall - after : wall - before;
                return TZ_EXACT;
        }

        if (fit0) {
                *out = (prefer == TZ_LATER) ? hi : lo;
                return TZ_FOLD;
        }

        *out = (prefer == TZ_EARLIER) ? lo : hi;

        return TZ_GAP;
}
