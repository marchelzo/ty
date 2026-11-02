#include <stdio.h>
#include <stddef.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>
#include <ctype.h>
#include <errno.h>
#include <sys/types.h>
#include <sys/stat.h>
#include "polyfill_unistd.h"
#include <fcntl.h>
#include <limits.h>

#ifdef __APPLE__
#include <libproc.h>
#endif

#if defined(__FreeBSD__)
#include <sys/sysctl.h>
#endif

#ifdef _WIN32
 #include <windows.h>
 #include <shlwapi.h>
#else
 #include <libgen.h>
 #include <sys/mman.h>
 #include <sys/ioctl.h>
#endif

#if !defined(S_ISREG) && defined(S_IFMT) && defined(S_IFREG)
 #define S_ISREG(m) (((m) & S_IFMT) == S_IFREG)
 #define S_ISLNK(m) 0
#endif

#define FFC_IMPL

#include "panic.h"
#include "alloc.h"
#include "xd.h"
#include "dtoa.h"
#include "vec.h"
#include "value.h"

char *
sclone(Ty *ty, char const *s)
{
        size_t n = strlen(s);
        char *new = mA(n + 1);
        memcpy(new, s, n + 1);
        return new;
}

char *
sclonea(Ty *ty, char const *s)
{
        size_t n = strlen(s);
        char *new = amA(n + 1);
        memcpy(new, s, n + 1);
        return new;
}

typedef void *Grow(Ty *ty, void *p, usize n, usize m);
typedef isize Read(void *src, void *p, usize n);

enum {
        MAP_MIN = 1 << 16
};

static void *
HeapGrow(Ty *ty, void *p, usize n, usize m)
{
        return mrealloc(p, n);
}

static void *
ArenaGrow(Ty *ty, void *p, usize n, usize m)
{
        return Resize(p, n, m);
}

static void *
ScratchGrow(Ty *ty, void *p, usize n, usize m)
{
        return resize_scratch(p, n, m);
}

inline static void
reserve(Ty *ty, byte_vector *v, usize n, Grow *grow)
{
        if (vC(*v) < n) {
                v->items    = grow(ty, vv(*v), n, vN(*v));
                v->capacity = n;
        }
}

static isize
fdread(void *src, void *p, usize n)
{
        for (;;) {
                isize ret = read(*(int *)src, p, n);
                if (ret >= 0 || errno != EINTR) {
                        return ret;
                }
        }
}

static isize
fileread(void *src, void *p, usize n)
{
        usize r = fread(p, 1, n, src);
        return (r == 0 && ferror(src)) ? -1 : (isize)r;
}

static bool
drain(Ty *ty, byte_vector *out, Grow *grow, Read *rd, void *src)
{
        for (isize r;; out->count += r) {
                if (vN(*out) == vC(*out)) {
                        reserve(ty, out, zmaxu(2 * vC(*out), 4096), grow);
                }

                switch (r = rd(src, vZ(*out), vC(*out) - vN(*out))) {
                case -1: return false;
                case  0: return true;
                }
        }
}

#ifndef _WIN32
static void
fdmap(int fd, byte_vector *out, off_t off, usize n)
{
        off_t base = off & -(off_t)sysconf(_SC_PAGESIZE);
        usize skip = off - base;
        int flags  = MAP_PRIVATE;

#ifdef MAP_POPULATE
        flags |= MAP_POPULATE;
#endif

        char *p = mmap(NULL, skip + n, PROT_READ, flags, fd, base);
        if (p == MAP_FAILED) {
                return;
        }

        memcpy(vZ(*out), p + skip, n);
        munmap(p, skip + n);

        out->count += n;
        lseek(fd, off + n, SEEK_SET);
}
#endif

static bool
fdslurp_into(Ty *ty, int fd, byte_vector *out, Grow *grow)
{
        struct stat st;
        off_t off = lseek(fd, 0, SEEK_CUR);

        if (
                (off >= 0)
             && (fstat(fd, &st) == 0)
             && S_ISREG(st.st_mode)
             && (st.st_size > off)
        ) {
                usize n = st.st_size - off;
                reserve(ty, out, vN(*out) + n + 1, grow);
#ifndef _WIN32
                if (n >= MAP_MIN) {
                        fdmap(fd, out, off, n);
                }
#endif
        }

        return drain(ty, out, grow, fdread, &fd);
}

static char *
fdslurp_padded(Ty *ty, int fd, usize *n, Grow *grow)
{
        byte_vector s = {0};

        reserve(ty, &s, 1, grow);
        vPx(s, '\0');

        if (!fdslurp_into(ty, fd, &s, grow)) {
                if (grow == HeapGrow) {
                        xvF(s);
                }
                return NULL;
        }

        reserve(ty, &s, vN(s) + 1, grow);
        vPx(s, '\0');

        if (n != NULL) {
                *n = vN(s) - 2;
        }

        return vv(s) + 1;
}

bool
xfdslurp(int fd, byte_vector *out)
{
        return fdslurp_into(NULL, fd, out, HeapGrow);
}

bool
xfslurp(FILE *f, byte_vector *out)
{
        return drain(NULL, out, HeapGrow, fileread, f);
}

char *
fdslurp(int fd, usize *n)
{
        return fdslurp_padded(NULL, fd, n, HeapGrow);
}

char *
afdslurp(Ty *ty, int fd, usize *n)
{
        return fdslurp_padded(ty, fd, n, ArenaGrow);
}

char *
sfdslurp(Ty *ty, int fd, usize *n)
{
        return fdslurp_padded(ty, fd, n, ScratchGrow);
}

bool
get_directory_where_chad_looks_for_runtime_dependencies(char *buffer)
{
#if defined(__APPLE__)
        pid_t pid = getpid();
        char path[PROC_PIDPATHINFO_MAXSIZE];

        if (proc_pidpath(pid, path, sizeof path) <= 0) {
                return false;
        }

        return dirname_r(path, buffer) != NULL;
#elif defined(__linux__)
        char path[PATH_MAX + 1], *dir;
        isize len = readlink("/proc/self/exe", path, PATH_MAX);
        if (len <= 0)
                return false;
        path[len] = '\0';
        if ((dir = dirname(path)) == NULL)
                return false;
        strcpy(buffer, dir);
        return true;
#elif defined(_WIN32)
        DWORD len = GetModuleFileName(NULL, buffer, MAX_PATH);
        if (len == 0)
                return false;
        buffer[len] = '\0';
        PathRemoveFileSpecA(buffer);
        return true;
#elif defined(__FreeBSD__)
        int mib[4] = { CTL_KERN, KERN_PROC, KERN_PROC_PATHNAME, -1 };
        size_t len = PATH_MAX;
        return (sysctl(mib, 4, buffer, &len, NULL, 0) == 0);
#else
        return false;
#endif
}

char *
directory_of(char const *path, char *buf)
{
#if defined(__linux__) || defined(__FreeBSD__)
        strcpy(buf, path);
        return dirname(buf);
#elif defined(_WIN32)
        strcpy(buf, path);
        PathRemoveFileSpecA(buf);
        return buf;
#elif defined(__APPLE__)
        return dirname_r(path, buf);
#else
#error "directory_of() is not implemented for this platform"
#endif
}

bool
executable_path(char *out, usize cap)
{
#if defined(__APPLE__)
        if (cap < PROC_PIDPATHINFO_MAXSIZE) {
                char path[PROC_PIDPATHINFO_MAXSIZE];
                if (proc_pidpath(getpid(), path, sizeof path) <= 0) {
                        return false;
                }
                if (strlen(path) >= cap) {
                        return false;
                }
                strcpy(out, path);
                return true;
        }
        return proc_pidpath(getpid(), out, cap) > 0;
#elif defined(__linux__)
        isize len = readlink("/proc/self/exe", out, cap - 1);
        if (len <= 0) {
                return false;
        }
        out[len] = '\0';
        return true;
#elif defined(_WIN32)
        DWORD len = GetModuleFileName(NULL, out, cap);
        return (len != 0) && (len < cap);
#elif defined(__FreeBSD__)
        int mib[4] = { CTL_KERN, KERN_PROC, KERN_PROC_PATHNAME, -1 };
        size_t len = cap;
        return sysctl(mib, 4, out, &len, NULL, 0) == 0;
#else
        return false;
#endif
}

Value
this_executable(Ty *ty)
{
        char path[4096];

        if (!executable_path(path, sizeof path)) {
                return NIL;
        }

        return vSsz(path);
}

bool
get_terminal_size(int fd, int *rows, int *cols)
{
#ifdef _WIN32
        HANDLE hConsole = GetStdHandle(STD_OUTPUT_HANDLE);
        if (hConsole == INVALID_HANDLE_VALUE) {
                return false;
        }
        CONSOLE_SCREEN_BUFFER_INFO csbi;
        if (!GetConsoleScreenBufferInfo(hConsole, &csbi)) {
                return false;
        }

        *rows = csbi.srWindow.Bottom - csbi.srWindow.Top + 1;
        *cols = csbi.srWindow.Right - csbi.srWindow.Left + 1;

        return true;
#else
        bool open_dev_tty = (fd == -1);

        if (open_dev_tty) {
                fd = open("/dev/tty", O_RDONLY | O_CLOEXEC);
                if (fd == -1) {
                        return false;
                }
        }

        struct winsize ws;

        if (ioctl(fd, TIOCGWINSZ, &ws) == -1) {
                if (open_dev_tty) {
                        close(fd);
                }
                return false;
        }

        if (open_dev_tty) {
                close(fd);
        }

        *rows = ws.ws_row;
        *cols = ws.ws_col;

        return true;
#endif
}

int
vdump(byte_vector *b, char const *fmt, va_list ap)
{
        va_list ap_;

        for (;;) {
                int avail = b->capacity - b->count;
                int need;

                if (avail == 0) {
                        xvR(*b, max(b->capacity * 2, 256));
                        continue;
                }

                va_copy(ap_, ap);
                need = ty_vsnprintf(b->items + b->count, avail, fmt, ap_);
                va_end(ap_);

                if (1 + need >= avail) {
                        xvR(*b, max(b->capacity * 2, 256));
                        continue;
                }

                b->count += need;
                vvL(*b)[1] = '\0';

                return need;
        }
}

int
dump(byte_vector *b, char const *fmt, ...)
{
        va_list ap;

        for (;;) {
                isize avail = b->capacity - b->count;
                isize need;

                if (avail == 0) {
                        xvR(*b, max(b->capacity * 2, 256));
                        continue;
                }

                va_start(ap, fmt);
                need = ty_vsnprintf(b->items + b->count, avail, fmt, ap);
                va_end(ap);

                if (1 + need >= avail) {
                        xvR(*b, max(b->capacity * 2, 256));
                        continue;
                }

                b->count += need;
                vvL(*b)[1] = '\0';

                return need;
        }
}

int
avdump(Ty *ty, byte_vector *str, char const *fmt, va_list ap)
{
        va_list ap_;

        for (;;) {
                isize avail = vC(*str) - vN(*str);
                isize need;

                if (avail == 0) {
                        avR(*str, max(vC(*str) * 2, 256));
                        continue;
                }

                va_copy(ap_, ap);
                need = ty_vsnprintf(vZ(*str), avail, fmt, ap_);
                va_end(ap_);

                if (1 + need >= avail) {
                        avR(*str, max(vC(*str) * 2, 256));
                        continue;
                }

                str->count += need;
                *vZ(*str) = '\0';

                return need;
        }
}

int
(adump)(Ty *ty, byte_vector *str, char const *fmt, ...)
{
        int bytes;
        va_list ap;

        va_start(ap, fmt);
        bytes = avdump(ty, str, fmt, ap);
        va_end(ap);

        return bytes;
}

int
scvdump(Ty *ty, byte_vector *str, char const *fmt, va_list ap)
{
        va_list ap_;

        for (;;) {
                isize avail = vC(*str) - vN(*str);
                isize need;

                if (avail == 0) {
                        svR(*str, max(vC(*str) * 2, 256));
                        continue;
                }

                va_copy(ap_, ap);
                need = ty_vsnprintf(vZ(*str), avail, fmt, ap_);
                va_end(ap_);

                if (1 + need >= avail) {
                        svR(*str, max(vC(*str) * 2, 256));
                        continue;
                }

                str->count += need;
                *vZ(*str) = '\0';

                return need;
        }
}

int
(sxdf)(Ty *ty, byte_vector *str, char const *fmt, ...)
{
        isize bytes;
        va_list ap;

        va_start(ap, fmt);
        bytes = scvdump(ty, str, fmt, ap);
        va_end(ap);

        return bytes;
}

char *
(sfmt)(Ty *ty, char const *fmt, ...)
{
        byte_vector buf = {0};
        va_list ap;

        va_start(ap, fmt);
        scvdump(ty, &buf, fmt, ap);
        va_end(ap);

        return vv(buf);
}

char *
(sdtoa)(Ty *ty, double x)
{
        char *buf = smA(512);
        dtoa(x, buf, 512);
        return buf;
}

const char *
(ifmt)(char const *fmt, ...)
{
        char const *str;
        byte_vector buf = {0};
        va_list ap;

        va_start(ap, fmt);
        vdump(&buf, fmt, ap);
        va_end(ap);
        str = intern(&xD.members, vv(buf))->name;
        xvF(buf);

        return str;
}

char *
xfmt(char const *fmt, ...)
{
        byte_vector buf = {0};
        va_list ap;

        va_start(ap, fmt);
        vdump(&buf, fmt, ap);
        va_end(ap);

        return vv(buf);
}

char *
(afmt)(Ty *ty, char const *fmt, ...)
{
        char *str;
        byte_vector buf = {0};
        va_list ap;

        SCRATCH_SAVE();
        va_start(ap, fmt);
        scvdump(ty, &buf, fmt, ap);
        str = sclonea(ty, v_(buf, 0));
        va_end(ap);
        SCRATCH_RESTORE();

        return str;
}

int
fspec_parse(char const **s, char const *end, struct fspec *out)
{
        int w = 0;
        int p = 0;

        out->alt     = false;
        out->blank   = false;
        out->justify = 1;
        out->sep     = false;
        out->sign    = false;
        out->xsep    = '\0';

        m0(out->fill);

        for (;;) {
                if (*out->fill == '\0') {
                        int bytes = term_fit_cols(*s, end - *s, 1);
                        if (UNLIKELY((end - *s) > 1 && (bytes == 0))) {
                                bytes = term_fit_cols(*s, end - *s, 2);
                        }
                        if (
                                   (*s + bytes < end)
                                && contains("<^>", (*s)[bytes])
                        ) {
                                memcpy(out->fill, *s, min(sizeof out->fill - 1, bytes));
                                *s += bytes;
                                continue;
                        }
                }

                switch (**s) {
                case '+':  out->sign    = true;    break;
                case '#':  out->alt     = true;    break;
                case '\'': out->sep     = true;    break;
                case ' ':  out->blank   = true;    break;
                case '-':  out->justify = -1;      break;
                case '<':  out->justify = -1;      break;
                case '^':  out->justify =  0;      break;
                case '>':  out->justify =  1;      break;
                case '0':  strcpy(out->fill, "0"); break;
                default:   goto FlagsComplete;
                }

                *s += 1;
        }

FlagsComplete:
        if (*out->fill == '\0') {
                strcpy(out->fill, " ");
        }

        if (*s < end && **s == '*') {
                if (w + 1 >= sizeof out->width) {
                        return -1;
                }
                out->width[w++] = *(*s)++;
        } else while (*s < end && isdigit(**s)) {
                if (w + 1 >= sizeof out->width) {
                        return -1;
                }
                out->width[w++] = *(*s)++;
        }

        if (*s < end && **s == '.') {
                if (p + 1 >= sizeof out->prec) {
                        return -1;
                }

                out->prec[p++] = *(*s)++;

                while (*s < end && **s == ' ') {
                        ++*s;
                }

                if (*s < end && **s == '*') {
                        if (p + 1 >= sizeof out->prec) {
                                return -1;
                        }
                        out->prec[p++] = *(*s)++;
                } else while (*s < end && isdigit(**s)) {
                        if (p + 1 >= sizeof out->prec) {
                                return -1;
                        }
                        out->prec[p++] = *(*s)++;
                }
        }

        if (*s < end && contains(" _,'", **s)) {
                out->xsep = *(*s)++;
        }

        while (*s < end && **s == ' ') {
                ++*s;
        }

        out->width[w] = '\0';
        out->prec[p]  = '\0';

        return (*s < end) ? *(*s)++ : '\0';
}

FspecPad
fspec_pad(char const *text, isize tlen, struct fspec const *spec)
{
        FspecPad r = {
                .left    = 0,
                .right   = 0,
                .lspace  = 0,
                .rspace  = 0,
                .fill    = spec->fill,
                .fill_sz = strlen(spec->fill)
        };

        if (r.fill_sz <= 0) {
                r.fill    = " ";
                r.fill_sz = 1;
        }

        if (!*spec->width) {
                return r;
        }

        int goal = atoi(spec->width);
        int curr = term_width(text, tlen);
        int pad  = max(0, goal - curr);

        switch (spec->justify) {
        case  1: r.left  = pad;                             break;
        case  0: r.left  = pad / 2; r.right = pad - r.left; break;
        case -1: r.right = pad;                             break;
        }

        int fw = term_width(r.fill, r.fill_sz);

        if (fw < 1) {
                r.fill    = " ";
                r.fill_sz = 1;
        } else if (fw > 1) {
                r.lspace = r.left  % fw;
                r.rspace = r.right % fw;
                r.left  /= fw;
                r.right /= fw;
        }

        return r;
}

/* vim: set sw=8 sts=8 expandtab: */
