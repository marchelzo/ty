#include <ctype.h>
#include <setjmp.h>
#include <stdarg.h>
#include <stdint.h>
#include <string.h>
#include <stdbool.h>
#include <stdnoreturn.h>
#include <assert.h>
#include <errno.h>
#include <math.h>

#include <pcre2.h>
#include <utf8proc.h>
#include <xxhash.h>

#include "vec.h"
#include "token.h"
#include "value.h"
#include "lex.h"
#include "chrono.h"
#include "compiler.h"

bool
lex_is_operator(char const *id)
{
        if ((strcmp(id, "#") == 0) || (strcmp(id, "in") == 0)) {
                return true;
        }

        for (int i = 0; id[i] != '\0'; ++i) {
                if (!contains(OperatorCharset, id[i])) {
                        return false;
                }
        }

        return true;
}

static Token
dotoken(Ty *ty, int ctx);

enum {
        MAX_OP_LEN = 8,
};

static Location Start;

static jmp_buf jb;
static char const *LexErrorMessage;

LexState *lxst;
static LexState state;

#define SRC (state.start + state.loc.byte)
#define END state.end

typedef struct {
        char const *s;
        u32         n;
        u32         h;
} Ident;

static Ident *Idents;
static usize  IdentCap;
static usize  IdentCount;

static void
grow_idents(void)
{
        usize  cap = (IdentCap == 0) ? 4096 : 2 * IdentCap;
        Ident *new = calloc(cap, sizeof *new);

        if (UNLIKELY(new == NULL)) {
                panic("out of memory: identifier table");
        }

        for (usize i = 0; i < IdentCap; ++i) {
                if (Idents[i].s == NULL) {
                        continue;
                }
                usize j = Idents[i].h & (cap - 1);
                while (new[j].s != NULL) {
                        j = (j + 1) & (cap - 1);
                }
                new[j] = Idents[i];
        }

        free(Idents);

        Idents   = new;
        IdentCap = cap;
}

static char *
ident(Ty *ty, char const *s, usize n)
{
        if (ty->arena.gc && !ty->arena.immortal) {
                char *w = amA(n + 1);
                memcpy(w, s, n);
                w[n] = '\0';
                return w;
        }

        if (2 * (IdentCount + 1) > IdentCap) {
                grow_idents();
        }

        u32   h = (u32)XXH3_64bits(s, n);
        usize i = h & (IdentCap - 1);

        for (; Idents[i].s != NULL; i = (i + 1) & (IdentCap - 1)) {
                if (Idents[i].h == h && Idents[i].n == n && memcmp(Idents[i].s, s, n) == 0) {
                        return (char *)Idents[i].s;
                }
        }

        char *w = malloc(n + 1);
        if (UNLIKELY(w == NULL)) {
                panic("out of memory: identifier table");
        }

        memcpy(w, s, n);
        w[n] = '\0';

        Idents[i]   = (Ident) { .s = w, .n = (u32)n, .h = h };
        IdentCount += 1;

        return w;
}

inline static char *
idkeep(Ty *ty, byte_vector *v)
{
        char *s = (vN(*v) == 0) ? NULL : ident(ty, vv(*v), vN(*v) - 1);

        xvF(*v);
        v00(*v);

        return s;
}

inline static char *
keep(Ty *ty, byte_vector *v, usize off)
{
        char *s = (vv(*v) == NULL) ? NULL : memcpy(amA(vN(*v) - off), vv(*v) + off, vN(*v) - off);

        xvF(*v);
        v00(*v);

        return s;
}

inline static unsigned char
C(int n)
{
        return (SRC + n < END) ? SRC[n] : '\0';
}

noreturn static void
error(Ty *ty, char const *fmt, ...)
{
        va_list ap;
        byte_vector msg = {0};

        va_start(ap, fmt);
        vdump(&msg, fmt, ap);
        va_end(ap);

        LexErrorMessage = sclonea(ty, vv(msg));

        xvF(msg);

        longjmp(jb, 1);
}

static Token
mktoken(Ty *ty, int type)
{
        return (Token) {
                .type  = type,
                .start = Start,
                .end   = state.loc,
                .ctx   = state.ctx,
                .nl    = (state.need_nl || type == TOKEN_NEWLINE)
        };
}

inline static Token
mkid(Ty *ty, char *id, char *module, bool raw)
{
        return (Token) {
                .type       = TOKEN_IDENTIFIER,
                .identifier = id,
                .module     = module,
                .start      = Start,
                .end        = state.loc,
                .nl         = state.need_nl,
                .ctx        = state.ctx,
                .raw        = raw
        };
}

inline static Token
mkstring(Ty *ty, char const *string, usize length)
{
        return (Token) {
                .type   = TOKEN_STRING,
                .string = BYTES(string, length),
                .start  = Start,
                .end    = state.loc,
                .nl     = state.need_nl,
                .ctx    = state.ctx
        };
}

static Token
mkregex(Ty *ty, char const *pat, int flags, bool detailed, bool speculative)
{
        int err;
        usize offset;
        char err_buf[256];

        pcre2_code *re = pcre2_compile(
                (PCRE2_SPTR)pat,
                PCRE2_ZERO_TERMINATED,
                flags,
                &err,
                &offset,
                NULL
        );

        if (re == NULL) {
                if (speculative) {
                        return mktoken(ty, TOKEN_ERROR);
                }
                pcre2_get_error_message(err, (u8 *)err_buf, sizeof err_buf);
                error(
                        ty,
                        "error compiling regular expression: %s/%s/%s at position %zu: %s",
                        TERM(36),
                        pat,
                        TERM(39),
                        offset,
                        err_buf
                );
        }

        err = pcre2_jit_compile(re, PCRE2_JIT_COMPLETE);
        if (err < 0) {
                pcre2_get_error_message(err, (u8 *)err_buf, sizeof err_buf);
                error(
                        ty,
                        "error JIT-compiling regular expression: %s/%s/%s: %s",
                        TERM(36),
                        pat,
                        TERM(39),
                        err_buf
                );
        }

        Regex *r = amA(sizeof *r);
        r->pattern = pat;
        r->pcre2 = re;
        r->gc = false;
        r->detailed = detailed;

        pcre2_pattern_info(re, PCRE2_INFO_CAPTURECOUNT, &r->ncap);

        return (Token) {
                .type  = TOKEN_REGEX,
                .regex = r,
                .start = Start,
                .end   = state.loc,
                .ctx   = state.ctx
        };
}

static Token
mkreal(Ty *ty, double real)
{
        return (Token) {
                .type  = TOKEN_REAL,
                .real  = real,
                .start = Start,
                .end   = state.loc,
                .nl    = state.need_nl,
                .ctx   = state.ctx
        };
}

static Token
mkinteger(Ty *ty, intmax_t k)
{
        return (Token) {
                .type    = TOKEN_INTEGER,
                .integer = k,
                .start   = Start,
                .end     = state.loc,
                .nl      = state.need_nl,
                .ctx     = state.ctx
        };
}

static Token
mkduration(Ty *ty, i128 ns)
{
        return (Token) {
                .type    = TOKEN_DURATION,
                .ns      = ns,
                .start   = Start,
                .end     = state.loc,
                .nl      = state.need_nl,
                .ctx     = state.ctx
        };
}

static Token
mkkw(Ty *ty, int kw)
{
        return (Token) {
                .type = TOKEN_KEYWORD,
                .keyword = kw,
                .start = Start,
                .end = state.loc,
                .nl = state.need_nl,
                .ctx = state.ctx
        };
}

static unsigned char
nextchar(Ty *ty)
{
        // TODO: Column address should probably just be codepoint offset
#if 0
        if (n < 0) {
                error(
                        ty,
                        "source is not valid UTF-8: "
                        "decoding failed at byte offset %jd: "
                        "%#hhx %#hhx",
                        SRC - state.start,

                );
        }
#endif
        unsigned char c = C(0);

        switch (c) {
        case '\0':
                return '\0';

        case '\n':
                state.blank_line = true;
                break;

        case '\t':
        case ' ':
                break;

        default:
                state.blank_line = false;
        }

        state.loc.byte += 1;

        return c;
}

inline static bool
starts_id(int c)
{
        return (c > 0xC0)
            || xisalpha(c)
            || (c == '_')
            || (c == '`');
}

inline static int
_count(Ty *ty, int i)
{
        int n = 0;

        while (C(i + n) == '_') {
                n += 1;
        }

        return n;
}

static bool
haveid(Ty *ty)
{
        return starts_id(C(0))
            || (C(0) == ':' && C(1) == ':' && starts_id(C(2)))
            || (C(0) == '$' && xisdigit(C(1 + _count(ty, 1))));
}

static bool
at_line_start(Ty *ty)
{
        char const *p = SRC;

        while (p > state.start && (p[-1] == ' ' || p[-1] == '\t')) {
                p -= 1;
        }

        return (p == state.start) || (p[-1] == '\n');
}

static bool
skipspace(Ty *ty)
{
        bool nl = false;

        int n = 0;
        while (xisspace(C(n))) {
                nl |= (C(n) == '\n');
                n += 1;
        }

        while (n --> 0) {
                nextchar(ty);
        }

        nl &= state.need_nl;
        state.need_nl &= !nl;

        Start = state.loc;

        return nl;
}

inline static bool
idchar(int c)
{
        return (c & 0x80) || xisalnum(c) || (c == '_');
}

static Token
lexplainword(Ty *ty, isize n)
{
        bool kw_ok = (state.ctx != LEX_MEMBER);
        char kw[32];
        char *w;

        if (kw_ok && n < (isize)sizeof kw) {
                memcpy(kw, SRC, n);
                kw[n] = '\0';

                int keyword = keyword_get_number(kw);
                if (keyword != -1) {
                        state.loc.byte   += n;
                        state.blank_line  = false;
                        state.need_nl    |= (
                                (keyword == KEYWORD_OPERATOR)
                             || (keyword == KEYWORD_NAMESPACE)
                        );
                        return mkkw(ty, keyword);
                }
        }

        w = ident(ty, SRC, n);

        state.loc.byte   += n;
        state.blank_line  = false;

        return mkid(ty, w, NULL, false);
}

/* lexes an identifier or a keyword */
static Token
lexword(Ty *ty)
{
        isize n = 0;

        while (
                idchar(C(n))
             || ((n > 0) && (C(n) == '-') && idchar(C(n + 1)))
        ) {
                n += 1;
        }

        if (
                (n > 0)
             && (C(0) != '$')
             && (C(0) != '`')
             && !((C(n) == ':') && (C(n + 1) == ':'))
        ) {
                if ((C(n) == '!') || (C(n) == '?')) {
                        n += 1;
                }
                return lexplainword(ty, n);
        }

        byte_vector module = {0};
        byte_vector word   = {0};

        bool kw_ok      = (state.ctx != LEX_MEMBER);
        bool raw        = false;
        bool has_module = false;

        for (;;) {
                if (C(0) == '$') {
                        xvP(word, nextchar(ty));

                        while (C(0) == '_') {
                                xvP(word, nextchar(ty));
                        }

                        while (xisdigit(C(0))) {
                                xvP(word, nextchar(ty));
                        }

                        continue;
                }

                if (C(0) == '`') {
                        raw = true;

                        nextchar(ty);

                        while (C(0) != '`') {
                                if (C(0) == '\0') {
                                        error(ty, "unterminated raw identifier");
                                }

                                xvP(word, nextchar(ty));
                        }

                        nextchar(ty);
                }

                for (;;) {
                        if (
                                idchar(C(0))
                             || ((vN(word) > 0) && (C(0) == '-') && idchar(C(1)))
                        ) {
                                xvP(word, nextchar(ty));
                        } else {
                                break;
                        }
                }

                if (C(0) == ':' && C(1) == ':' && ++has_module) {
                        nextchar(ty);
                        nextchar(ty);

                        if (module.count != 0) {
                                xvP(module, '/');
                        }

                        if (vN(word) > 0) {
                                xvPn(module, word.items, word.count);
                        }

                        v0(word);

                        if (!haveid(ty)) {
                                error(
                                        ty,
                                        "expected name after %s'::'%s in identifier",
                                        TERM(36),
                                        TERM(39)
                                );
                        }
                } else {
                        break;
                }
        }

        /*
         * Identifiers are allowed to end in '?' or '!'. e.g., [1, 2, 3].map!(a -> a + 1)
         */
        if (C(0) == '!' || C(0) == '?') {
                xvP(word, nextchar(ty));
        }

        if (has_module) {
                xvP(module, '\0');
        }

        xvP(word, '\0');

        int keyword;
        if (!raw && kw_ok && (keyword = keyword_get_number(vv(word))) != -1) {
                state.need_nl |= (
                        (keyword == KEYWORD_OPERATOR)
                     || (keyword == KEYWORD_NAMESPACE)
                );
                xvF(word);
                xvF(module);
                return mkkw(ty, keyword);
        }

        char *w = idkeep(ty, &word);
        char *m = idkeep(ty, &module);

        return mkid(ty, w, m, raw);
}

static Token
lexname(Ty *ty)
{
        static char const *STOP = " \t\r\n({[";

        bool raw = false;
        byte_vector name = {0};
        xvP(name, nextchar(ty));

        if (v_L(name) == '`') {
                vvX(name);
                raw = true;
        }

        bool special_ok = raw || contains(MethodNameChars, v_L(name));

        for (u8 c; strchr(STOP, (c = C(0))) == NULL; nextchar(ty)) {
                if (c == ':') {
                        if (C(1) == ':') {
                                xvP(name, c);
                                xvP(name, nextchar(ty));
                                continue;
                        } else if (!contains(OperatorCharset, C(1))) {
                                break;
                        }
                }

                if ((c == '*' || c == '=') && !special_ok) {
                        break;
                }

                special_ok &= contains(MethodNameChars, c);

                if (c != '`') {
                        xvP(name, c);
                }
        }

        xvP(name, '\0');

        return mkid(ty, keep(ty, &name, 0), NULL, raw);
}

static bool
end_of_docstring(Ty *ty, char c, int ndelim)
{
        for (int i = 0; i < ndelim; ++i) {
                if (C(i) != c) {
                        return false;
                }
        }

        return true;
}

static bool
eat_line_ending(Ty *ty)
{
        if (C(0) == '\n') {
                nextchar(ty);
                return true;
        }

        if (C(0) == '\r' && C(1) == '\n') {
                nextchar(ty);
                nextchar(ty);
                return true;
        }

        return false;
}

static Token
lexdocstring(Ty *ty)
{
        vec(char *) lines = {0};
        vec(char) line    = {0};

        int ndelim = 0;
        while (C(0) == '\'') {
                nextchar(ty);
                ndelim += 1;
        }

        eat_line_ending(ty);

        while (!end_of_docstring(ty, '\'', ndelim) && C(0) != '\0') {
                if (eat_line_ending(ty)) {
                        xvP(line, '\0');
                        xvP(lines, vv(line));
                        v00(line);
                } else {
                        xvP(line, nextchar(ty));
                }
        }

        if (!end_of_docstring(ty, '\'', ndelim)) {
                error(ty, "unterminated docstring starting on line %d", LocLine(Start) + 1);
        }

        // The only characters on this line before the docstring terminator should be whitespace
        for (usize i = 0; i < vN(line); ++i) {
                if (!xisspace(v__(line, i))) {
                        error(ty, "illegal docstring terminator on line %d", LocLine(state.loc) + 1);
                }
        }

        while (ndelim --> 0) {
                nextchar(ty);
        }

        int nstrip = vN(line);
        byte_vector s = {0};

        for (usize i = 0; i < vN(lines); ++i) {
                int off = 0;
                while (off < nstrip && xisspace(v__(lines, i)[off])) {
                        off += 1;
                }
                while (v__(lines, i)[off] != '\0') {
                        xvP(s, v__(lines, i)[off++]);
                }
                if (i + 1 != vN(lines)) {
                        xvP(s, '\n');
                }
        }

        xvP(s, '\0');

        for (usize i = 0; i < vN(lines); ++i) {
                ty_free(v__(lines, i));
        }

        xvF(lines);
        xvF(line);

        usize n = vN(s) - 1;

        return mkstring(ty, keep(ty, &s, 0), n);
}

inline static bool
readhex(Ty *ty, int ndigits, u64 *k);

static void
lex_code_escape(Ty *ty, byte_vector *str)
{
        int c = C(0);

        nextchar(ty);

        if (c == '0') {
                xvP(*str, '\0');
                return;
        }

        if (c == 'x') {
                u64 b;
                if (!readhex(ty, 2, &b)) {
                        error(ty, "invalid hexadecimal byte value in string: \\x%.2s", SRC);
                }
                xvP(*str, b);
                return;
        }

        int ndigits = (c == 'u') ? 4 : 8;
        u64 cp;

        if (!readhex(ty, ndigits, &cp)) {
                error(ty, "expected %d hexadecimal digits after \\%c in string", ndigits, c);
        }

        if (!utf8proc_codepoint_valid(cp)) {
                error(ty, "invalid Unicode codepoint in string: %u", cp);
        }

        unsigned char bytes[4];
        int n = utf8proc_encode_char(cp, bytes);
        xvPn(*str, (char *)bytes, max(n, 0));
}

static void
check_escape(Ty *ty, char const *allowed)
{
        int c = C(0);

        if (strchr(allowed, c) != NULL) {
                return;
        }

        if (c > ' ' && c < 0x7f) {
                error(
                        ty,
                        "unknown escape \\%c in string: write \\\\%c for a backslash followed by %c, or use a regex literal such as /\\%c/",
                        c, c, c, c
                );
        }

        error(ty, "unknown escape sequence in string: write \\\\ for a literal backslash");
}

static Token
lexrawstr(Ty *ty)
{
        byte_vector str = {0};

        // '
        nextchar(ty);

        while (C(0) != '\'') {
                switch (C(0)) {
                case '\0':
                Unterminated:
                        error(ty, "unterminated string literal starting on line %d", LocLine(Start) + 1);
                case '\\':
                        nextchar(ty);
                        switch (C(0)) {
                        case '\0':
                                goto Unterminated;
                        case 'a':
                                nextchar(ty);
                                xvP(str, '\a');
                                continue;
                        case 'b':
                                nextchar(ty);
                                xvP(str, '\b');
                                continue;
                        case 'f':
                                nextchar(ty);
                                xvP(str, '\f');
                                continue;
                        case 'v':
                                nextchar(ty);
                                xvP(str, '\v');
                                continue;
                        case 'n':
                                nextchar(ty);
                                xvP(str, '\n');
                                continue;
                        case 'r':
                                nextchar(ty);
                                xvP(str, '\r');
                                continue;
                        case 't':
                                nextchar(ty);
                                xvP(str, '\t');
                                continue;
                        case '0':
                        case 'x':
                        case 'u':
                        case 'U':
                                lex_code_escape(ty, &str);
                                continue;
                        default:
                                check_escape(ty, "\\'\"{}/");
                        }
                        //------- FALLTHROUGH -------
                default:
                           xvP(str, nextchar(ty));
                }
        }

        // '
        nextchar(ty);

        xvP(str, '\0');

        usize n = vN(str) - 1;
        return mkstring(ty, keep(ty, &str, 0), n);
}

inline static bool
readhex(Ty *ty, int ndigits, u64 *k)
{
        char b[32];

        for (int i = 0; i < ndigits; ++i) {
                if (!xisxdigit(C(i))) {
                        return false;
                } else  {
                        b[i] = C(i);
                }
        }

        b[ndigits] = '\0';

        if (sscanf(b, "%"PRIx64, k) != 1) {
                return false;
        }

        while (ndigits --> 0) {
                nextchar(ty);
        }

        return true;
}

static Token
lex_ss_string(Ty *ty, usize indent, bool first, char const *limit)
{
        byte_vector str = {0};
        bool doc = (state.ctx == LEX_DOC);

        if (first && SRC != limit) {
                eat_line_ending(ty);
        }

        for (;;) {
                if (limit != NULL && SRC >= limit) {
                        goto Done;
                }

                if (doc && (first || LocCol(state.loc) == 0)) {
                        usize n = 0;
                        while (
                                (n < indent)
                             && (SRC != limit)
                             && (C(0) != '\n')
                             && (C(0) != '\r' || C(1) != '\n')
                             && xisspace(C(0))
                        ) {
                                nextchar(ty);
                                n += 1;
                        }
                        first = false;
                }

                if (limit != NULL && SRC >= limit) {
                        goto Done;
                }

                if (doc && eat_line_ending(ty)) {
                        xvP(str, '\n');
                        continue;
                }

                switch (C(0)) {
                case '\0':
                        goto Unterminated;

                case '"':
                        if (doc && !end_of_docstring(ty, '"', state.quotes)) {
                                xvP(str, nextchar(ty));
                                continue;
                        }
                        goto Done;

                case '[':
                        if (state.ctx != LEX_XFMT) {
                                break;
                        }
                case '{':
                case '}':
                        goto Done;

                case '\\':
                        nextchar(ty);
                        switch (C(0)) {
                        case '\0':
                                goto Unterminated;

                        case 'a':
                                nextchar(ty);
                                xvP(str, '\a');
                                continue;
                        case 'b':
                                nextchar(ty);
                                xvP(str, '\b');
                                continue;
                        case 'f':
                                nextchar(ty);
                                xvP(str, '\f');
                                continue;
                        case 'v':
                                nextchar(ty);
                                xvP(str, '\v');
                                continue;
                        case 'n':
                                nextchar(ty);
                                xvP(str, '\n');
                                continue;

                        case 'r':
                                nextchar(ty);
                                xvP(str, '\r');
                                continue;

                        case 't':
                                nextchar(ty);
                                xvP(str, '\t');
                                continue;

                        case '0':
                        case 'x':
                        case 'u':
                        case 'U':
                                lex_code_escape(ty, &str);
                                continue;

                        case '>':
                                nextchar(ty);

                                while (
                                        (vN(str) > 0)
                                     && ((v_L(str) == ' ') || (v_L(str) == '\t'))
                                ) {
                                        vvX(str);
                                }

                                continue;

                        case '<':
                                nextchar(ty);
                                nextchar(ty);
                                continue;

                        default:
                                check_escape(ty, "\\'\"{}/[]");
                        }
                }

                xvP(str, nextchar(ty));
        }

Done:
        xvP(str, '\0');
        usize n = vN(str) - 1;
        return mkstring(ty, keep(ty, &str, 0), n);

Unterminated:
        error(
                ty,
                "unterminated %s starting on line %d",
                doc ? "docstring" : "string literal",
                LocLine(Start) + 1
        );
}

static Token
lex_tyx(Ty *ty)
{
        static struct {
                char const *key;
                char val;
        } entities[] = {
                {"amp",  '&' },
                {"lt",   '<' },
                {"gt",   '>' },
                {"quot", '"' },
                {"apos", '\''}
        };

        byte_vector text = {0};

        char const *semi;
        char *end;
        long rune;
        int  len;
        u8   buf[8];

        char const *s = SRC;
        bool have_nl  = false;

        while (xisspace(*s)) {
                have_nl |= (*s++ == '\n');
        }

        if (s[0] == '/' && s[1] == '>') {
                skipspace(ty);
                nextchar(ty);
                nextchar(ty);
                return mktoken(ty, '/>');
        }

        if (have_nl || s[0] == '>') {
                skipspace(ty);
        }

        if (C(0) == '<' && C(1) == '/') {
                nextchar(ty);
                nextchar(ty);
                return mktoken(ty, '</');
        }

        if (contains("{}<>", C(0))) {
                return mktoken(ty, nextchar(ty));
        }

        for (;;) {
                switch (C(0)) {
                case '\0':
                        goto Unterminated;

                case '&':
                {
                        char const *p = SRC + 1;
                        bool matched  = false;
                        if (p < END && *p == '#') {
                                char const *digits = p + 1;
                                p = digits;
                                while (p < END && (p - SRC) <= 31 && *p >= '0' && *p <= '9') {
                                        ++p;
                                }
                                if (p > digits && p < END && *p == ';') {
                                        rune = strtol(digits, &end, 10);
                                        if (!utf8proc_codepoint_valid(rune)) {
                                                error(ty, "invalid codepoint in tyx literal: %04lx", rune);
                                        }
                                        len = utf8proc_encode_char(rune, buf);
                                        xvPn(text, (char *)buf, len);
                                        semi = p;
                                        matched = true;
                                }
                        } else {
                                while (
                                        p < END
                                     && (p - SRC) <= 31
                                     && (
                                                (*p >= 'a' && *p <= 'z')
                                             || (*p >= 'A' && *p <= 'Z')
                                             || (*p >= '0' && *p <= '9')
                                        )
                                ) {
                                        ++p;
                                }
                                if (p > SRC + 1 && p < END && *p == ';') {
                                        end = NULL;
                                        for (int i = 0; i < countof(entities); ++i) {
                                                if (
                                                        (strlen(entities[i].key) == (usize)(p - (SRC + 1)))
                                                     && (strncmp(SRC + 1, entities[i].key, p - (SRC + 1)) == 0)
                                                ) {
                                                        end = &entities[i].val;
                                                        break;
                                                }
                                        }
                                        if (end != NULL) {
                                                xvP(text, *end);
                                                semi = p;
                                                matched = true;
                                        }
                                }
                        }
                        if (matched) {
                                while (SRC <= semi) {
                                        nextchar(ty);
                                }
                        } else {
                                xvP(text, nextchar(ty));
                        }
                        break;
                }

                case '<':
                case '{':
                case '}':
                        xvP(text, '\0');
                        usize n = vN(text) - 1;
                        return mkstring(ty, keep(ty, &text, 0), n);

                default:
                        if (xisspace(C(0))) {
                                while (xisspace(C(0))) {
                                        nextchar(ty);
                                }
                                xvP(text, ' ');
                        } else {
                                xvP(text, nextchar(ty));
                        }
                }
        }

Unterminated:
        error(
                ty,
                "unterminated tyx literal starting on line %d",
                LocLine(Start) + 1
        );
}

static Token
lexregex(Ty *ty, bool strict, bool speculative)
{
        byte_vector pat = {0};
        char const *s = SRC;

        while (s < END && *++s != '/') switch (*s) {
        case '\0':
                goto Unterminated;

        case '$':
                if (s + 1 < END && s[1] == '{') {
                        nextchar(ty);
                        return mktoken(ty, TOKEN_DYN_REGEX);
                } else {
                        xvP(pat, *s);
                }
                break;

        case '\\':
                if (s + 1 == END || s[1] == '\0') {
                        goto Unterminated;
                }
                if (*++s != '/') {
                        xvP(pat, '\\');
                }

        default:
                xvP(pat, *s);
        }

        while (SRC != s) {
                nextchar(ty);
        }
        nextchar(ty);

        u32  flags    = 0;
        bool detailed = false;

        while (xisalpha(C(0))) {
                switch (C(0)) {
                case 'a': flags |= PCRE2_ANCHORED;          break;
                case 'i': flags |= PCRE2_CASELESS;          break;
                case 'm': flags |= PCRE2_MULTILINE;         break;
                case 's': flags |= PCRE2_DOTALL;            break;
                case 'U': flags |= PCRE2_UNGREEDY;          break;
                case 'x': flags |= PCRE2_EXTENDED;          break;
                case 'v': detailed = true;                  break;

                case 'u':
                        if (!(flags & PCRE2_UTF))
                                flags |= (PCRE2_UTF | PCRE2_UCP);
                        else
                                flags |= PCRE2_MATCH_INVALID_UTF;
                        break;

                default:  goto BadFlags;
                }
                nextchar(ty);
        }

        xvP(pat, '\0');

        return mkregex(ty, keep(ty, &pat, 0), flags, detailed, speculative);

Unterminated:
        xvF(pat);
        if (!strict) {
                return mktoken(ty, TOKEN_UNTERMINATED_REGEX);
        }
        error(ty, "unterminated regex literal");

BadFlags:
        xvF(pat);
        if (!strict) {
                return mktoken(ty, TOKEN_INVALID_REGEX_FLAGS);
        }
        error(ty, "invalid regex flags: the flags are a, i, m, s, U, x, u and v; there is no g, since sub, matches and split already act on every match");
}

static Token
lex_re(Ty *ty)
{
        if (C(0) == '/') {
                nextchar(ty);
                byte_vector flags = {0};
                while (xisalpha(C(0))) {
                        switch (C(0)) {
                        case 'i': case 'u': case 'm': case 'x': case 'v':
                                xvP(flags, C(0));
                                nextchar(ty);
                                break;
                        default:
                                error(ty, "invalid regex flags");
                        }
                }
                xvP(flags, '\0');
                Token t = mktoken(ty, TOKEN_DYN_REGEX);
                usize n = vN(flags) - 1;
                t.string = BYTES(keep(ty, &flags, 0), n);
                return t;
        }

        if (C(0) == '$' && C(1) == '{') {
                return mktoken(ty, '$');
        }

        byte_vector pat = {0};
        char const *s = SRC - 1;

        while (*++s != '/') switch (*s) {
        case '\0':
                goto Unterminated;

        case '$':
                if (s + 1 < END && s[1] == '{') {
                        goto Stop;
                } else {
                        xvP(pat, *s);
                }
                break;

        case '\\':
                if (s + 1 == END || s[1] == '\0') {
                        goto Unterminated;
                }
                if (*++s != '/') {
                        xvP(pat, '\\');
                }

        default:
                xvP(pat, *s);
        }

Stop:
        while (SRC != s) {
                nextchar(ty);
        }

        xvP(pat, '\0');

        usize n = vN(pat) - 1;
        return mkstring(ty, keep(ty, &pat, 0), n);

Unterminated:
        error(ty, "unterminated regex literal");
}

void
ScanNumber(char const *s, char const *end, bool float_ok, NumLit *out)
{
        char        num[128];
        char       *q;
        char const *p      = s;
        int         n      = 0;
        bool        prefix = (p[0] == '0') && (p[1] == 'b' || p[1] == 'o' || p[1] == 'x');
        int         base   = (p[0] != '0') ? 10
                           : (p[1] == 'b') ? 2
                           : (p[1] == 'x') ? 16
                           :                 8;
        i64         unit;
        isize       w;

        *out = (NumLit) { .err = NUM_OK };

        p += prefix ? 2 : 0;

        char const *digits = p;

        for (;; ++p) {
                if (n == sizeof num - 1) {
                        out->err = NUM_TOO_LONG;
                        out->n   = p - s;
                        return;
                }
                if (
                        (xisdigit(*p) && (*p - '0') < base)
                     || (base == 16 && xisxdigit(*p))
                ) {
                        num[n++] = *p;
                } else if (*p != '_') {
                        break;
                }
        }

        num[n] = '\0';
        errno  = 0;
        out->k = strtoull(num, NULL, base);

        if (errno != 0) {
                out->err    = NUM_ERRNO;
                out->errnum = errno;
                return;
        }

        if (
                float_ok && (
                        (*p == 'e')
                     || (*p == 'E')
                     || (
                                (*p == '.')
                             && !xisalpha(p[1])
                             && (p[1] != '_')
                             && (p[1] != '.')
                        )
                )
        ) {
                errno     = 0;
                out->x    = ty_strtod(digits, &q, end - digits);
                out->real = true;
                out->k    = 0;
                p         = q;
                if (errno != 0) {
                        out->err    = NUM_ERRNO;
                        out->errnum = errno;
                        return;
                }
        } else if (*p == 'r') {
                out->n = p - s;
                if (
                        (out->k < INT_MIN)
                     || (out->k > INT_MAX)
                     || ((out->k = strtoull(p + 1, &q, (base = out->k))), errno != 0)
                ) {
                        out->err = NUM_BAD_BASE;
                        return;
                }
                out->n = q - s;
                return;
        }

        w = (base == 10 || out->k == 0) ? ChronoUnit(p, end, &unit) : 0;

        if (w == 0) {
                out->err = xisalnum(*p) ? NUM_TRAILING : NUM_OK;
                out->n   = p - s;
                return;
        }

        if (ChronoLiteral(out->real, out->x, out->k, unit, &out->ns) != CHRONO_OK) {
                out->err = NUM_DURATION_RANGE;
                return;
        }

        out->duration = true;
        out->n        = (p + w) - s;
}

static Token
lexnum(Ty *ty, bool float_ok)
{
        NumLit      lit;
        char const *err;

        ScanNumber(SRC, END, float_ok, &lit);

        switch (lit.err) {
        case NUM_OK:
                break;

        case NUM_TOO_LONG:
                error(ty, "invalid numeric literal: %.*s", (int)lit.n, SRC);

        case NUM_ERRNO:
                err = strerror(lit.errnum);
                error(ty, "invalid numeric literal: %c%s", xtolower(err[0]), err + 1);

        case NUM_BAD_BASE:
                error(
                        ty,
                        "invalid base %s%.*s%s used in integer literal",
                        TERM(36),
                        (int)lit.n,
                        SRC,
                        TERM(39)
                );

        case NUM_TRAILING:
                error(
                        ty,
                        "trailing character after numeric literal: %s'%c'%s",
                        TERM(36),
                        SRC[lit.n],
                        TERM(39)
                );

        case NUM_DURATION_RANGE:
                error(ty, "duration literal is out of range");
        }

        for (isize i = 0; i < lit.n; ++i) {
                nextchar(ty);
        }

        return lit.duration ? mkduration(ty, lit.ns)
             : lit.real     ? mkreal(ty, lit.x)
             :                mkinteger(ty, lit.k);
}

static Token
lexop(Ty *ty)
{
        char op[MAX_OP_LEN + 1] = {0};
        usize i = 0;

        bool touching_id = idchar(C(-1))
                        || (C(-1) == '?')
                        || (C(-1) == '!');

        while (
                contains(OperatorCharset, C(0))
             || (
                        (C(0) == ':')
                     && (
                                (C(-1) != '*')
                             || (i > 1)
                             || (contains(OperatorCharset, C(1)) && (C(1) != '-'))
                        )
                )
        ) {
                /* Special case to make dict literals less annoying (e.g. apply(f, kwargs=%{}) */
                if (C(0) == '%' && C(1) == '{' && i != 0) {
                        break;
                }

                /* Another one: --@i should decrement @i, not apply --@ to i */
                if (i > 0 && C(0) == '@' && idchar(C(1))) {
                        break;
                }

                /* Don't consume $$ (template hole marker) as part of an operator */
                if (C(0) == '$' && C(1) == '$' && i > 0) {
                        break;
                }

                if (i == 1 && op[0] == '!' && C(0) == '.') {
                        break;
                }

                if (
                        (i == 2)
                     && (op[0] == '-')
                     && (op[1] == '>')
                     && contains("!#&*-", C(0))
                ) {
                        break;
                }

                /* Another one :^) We want a=#self to mean a = #self, not a #= self...
                 * This comes up primarily with default function arguments.
                 */
                if (
                        touching_id
                     && (i == 1)
                     && (C(-1) == '=')
                     && ((C(0) != '=') || contains(OperatorCharset, C(1)))
                ) {
                        return mktoken(ty, '=');
                }

                if (i == MAX_OP_LEN) {
                        error(
                                ty,
                                "operator exceeds allowed length: %s'%s...'%s",
                                TERM(36),
                                op,
                                TERM(39)
                        );
                } else {
                        op[i++] = nextchar(ty);
                }
        }

        int type = optoken_get_type(op, i);

        if (
                (type < 0)
             || (s_eq(op, ".")  && xisspace(C(-2)) && xisspace(C(0)))
             || (s_eq(op, "@")  && xisspace(C(-2)) && xisspace(C(0)))
             || (s_eq(op, ".?") && xisspace(C(-3)) && xisspace(C(0)))
        ) {
                Token t = mktoken(ty, TOKEN_USER_OP);
                t.identifier = sclonea(ty, op);
                t.tag = TT_OPERATOR;
                return t;
        }

        return mktoken(ty, type);
}

inline static isize
nextlinecomment(void)
{
        isize n = 0;

        if (C(n++) != '\n') {
                return -1;
        }

        while (C(n) == ' ' || C(n) == '\t') {
                n += 1;
        }

        if (C(n) != '/' || C(n + 1) != '/' || C(n + 2) != '/') {
                return -1;
        }

        return n;
}

static Token
lexlinecomment(Ty *ty)
{
        byte_vector comment = {0};
        bool        multi   = false;

        for (;;) {
                /* /// */
                nextchar(ty);
                nextchar(ty);
                nextchar(ty);

                if (C(0) == ' ') {
                        nextchar(ty);
                }

                while (C(0) != '\n' && C(0) != '\0') {
                        xvP(comment, nextchar(ty));
                }

                while (vN(comment) > 0 && v_L(comment) == ' ') {
                        vvX(comment);
                }

                isize skip = nextlinecomment();
                if (skip < 0) {
                        break;
                }

                while (skip-- > 0) {
                        nextchar(ty);
                }

                xvP(comment, '\n');
                multi = true;
        }

        xvP(comment, '\0');

        usize skip = 0;
        if (!multi) {
                while (xisspace(v__(comment, skip))) {
                        skip += 1;
                }
        }

        Token t = mktoken(ty, TOKEN_COMMENT);
        t.comment = keep(ty, &comment, skip);

        Start = state.loc;

        return t;
}

inline static void
skiplinecomment(Ty *ty)
{
        while (C(0) != '\n' && C(0) != '\0') {
                nextchar(ty);
        }
}

static Token
lexcomment(Ty *ty)
{
        // /**
        nextchar(ty);
        nextchar(ty);
        nextchar(ty);

        int level = 1;
        byte_vector comment = {0};

        while (C(0) != '\0' && level != 0) {
                if (C(0) == '/' && C(1) == '*') {
                        level += 1;
                } else if (C(0) == '*' && C(1) == '/') {
                        level -= 1;
                }
                if (level != 0) {
                        xvP(comment, C(0));
                }
                nextchar(ty);
        }

        if (level != 0) {
                error(ty, "unterminated comment");
        }

        xvP(comment, '\0');

        // /
        nextchar(ty);

        Token t = mktoken(ty, TOKEN_COMMENT);
        t.comment = keep(ty, &comment, 0);

        Start = state.loc;

        return t;
}

static void
skipcomment(Ty *ty)
{
        // /**
        nextchar(ty);
        nextchar(ty);

        int level = 1;

        while (C(0) != '\0' && level != 0) {
                if (C(0) == '/' && C(1) == '*') {
                        level += 1;
                } else if (C(0) == '*' && C(1) == '/') {
                        level -= 1;
                }
                nextchar(ty);
        }

        if (level != 0) {
                error(ty, "unterminated comment");
        }

        // /
        nextchar(ty);
}

static Token
saferegex(Ty *ty, bool defer_error)
{
        LexState save = state;
        Token t = lexregex(ty, false, !defer_error);
        if (
                (t.type != TOKEN_REGEX)
             || ((!LocSameLine(t.start, t.end)) && (t.regex->pattern[0] == ' '))
        ) {
                state = save;
                if (t.type == TOKEN_REGEX) {
                        pcre2_code_free(t.regex->pcre2);
                        Release(ty, (char *)t.regex->pattern, strlen(t.regex->pattern) + 1);
                        Release(ty, (void *)t.regex, sizeof *t.regex);
                }
                if (defer_error) {
                        nextchar(ty);
                        return mktoken(ty, t.type);
                }
                return mktoken(ty, nextchar(ty));
        } else {
                return t;
        }
}

static Token
dotoken(Ty *ty, int ctx)
{
        Location start;

Begin:
        start = Start = state.loc;
        state.ctx = ctx;

        if (UNLIKELY(ctx != LEX_PREFIX && ctx != LEX_INFIX)) {
                if (ctx == LEX_FMT || ctx == LEX_XFMT || ctx == LEX_DOC) {
                        return lex_ss_string(ty, 0, false, NULL);
                }
                if (ctx == LEX_REGEX) {
                        return lex_re(ty);
                }
                if (ctx == LEX_TYX) {
                        return lex_tyx(ty);
                }
        }

        if (skipspace(ty)) {
                Start = start; // :^)
                return mktoken(ty, TOKEN_NEWLINE);
        }

        if (SRC >= END) {
                return (Token) {
                        .type = TOKEN_END,
                        .start = start,
                        .end = state.loc,
                        .ctx = state.ctx
                };
        }

        if (C(0) == '/' && C(1) == '*') {
                if (C(2) == '*') {
                        return lexcomment(ty);
                } else {
                        skipcomment(ty);
                        goto Begin;
                }
        } else if (C(0) == '/' && C(1) == '/') {
                if (C(2) == '/') {
                        return lexlinecomment(ty);
                } else {
                        skiplinecomment(ty);
                        goto Begin;
                }
        } else if (C(0) == '#' && C(1) == '|' && at_line_start(ty)) {
                nextchar(ty);
                nextchar(ty);
                state.need_nl = true;
                return mktoken(ty, TOKEN_DIRECTIVE);
        } else if (ctx == LEX_NAME) {
                return lexname(ty);
        } else if (state.in_pp && C(0) == '/') {
                return saferegex(ty, false);
        } else if (ctx == LEX_PREFIX && C(0) == '/') {
                return saferegex(ty, true);
        } else if (haveid(ty)) {
                return lexword(ty);
        } else if (C(0) == ':' && C(1) == ':' && !contains(OperatorCharset, C(2))) {
                nextchar(ty);
                nextchar(ty);
                return mktoken(ty, TOKEN_CHECK_MATCH);
        } else if (C(0) == ':' && !xisspace(C(-1))) {
                nextchar(ty);
                return mktoken(ty, ':');
        } else if (
                (C(0) == '.')
             && xisdigit(C(1))
             && (ctx == LEX_PREFIX)
             && !idchar(C(-1))
             && !contains(")]}'\"?!", C(-1))
        ) {
                return lexnum(ty, true);
        } else if (C(0) == '-' && C(1) == '>' && ctx == LEX_PREFIX) {
                nextchar(ty);
                nextchar(ty);
                return mktoken(ty, TOKEN_ARROW);
        } else if (C(0) == '-' && C(1) != '-' && ctx == LEX_PREFIX) {
                nextchar(ty);
                return mktoken(ty, TOKEN_MINUS);
        } else if (C(0) == '#' && ctx == LEX_PREFIX) {
                nextchar(ty);
                return mktoken(ty, '#');
        } else if (C(0) == '&' && ctx == LEX_PREFIX) {
                nextchar(ty);
                return mktoken(ty, '&');
        } else if (C(0) == '*' && ctx == LEX_PREFIX) {
                nextchar(ty);
                return mktoken(ty, TOKEN_STAR);
        } else if (C(0) == '!' && ctx == LEX_PREFIX) {
                nextchar(ty);
                return mktoken(ty, TOKEN_BANG);
        } else if (C(0) == '$' && C(1) == '$' && C(2) == '[') {
                nextchar(ty);
                nextchar(ty);
                nextchar(ty);
                return mktoken(ty, TOKEN_TEMPLATE_BEGIN);
        } else if (C(0) == '$' && C(1) == '$' && C(2) == ']') {
                nextchar(ty);
                nextchar(ty);
                nextchar(ty);
                return mktoken(ty, TOKEN_TEMPLATE_END);
        } else if (C(0) == '$' && C(1) == '$') {
                nextchar(ty);
                nextchar(ty);
                return mktoken(ty, '$$');
        } else if (C(0) == '?' && (C(1) == ':' || ctx == LEX_PREFIX)) {
                nextchar(ty);
                return mktoken(ty, TOKEN_QUESTION);
        } else if (C(0) == '$' && ctx == LEX_PREFIX) {
                nextchar(ty);
                return mktoken(ty, '$');
        } else if (C(0) == '%' && C(1) == '{') {
                nextchar(ty);
                nextchar(ty);
                return mktoken(ty, TOKEN_DICT_OPEN);
        } else if (C(0) == '%' && C(1) == '[' && ctx == LEX_PREFIX) {
                nextchar(ty);
                nextchar(ty);
                return mktoken(ty, TOKEN_SET_OPEN);
        } else if (
                contains(OperatorCharset, C(0))
             || (
                        (C(0) == ':')
                     && (
                                xisspace(C(-1))
                             || (
                                        contains(OperatorCharset, C(1))
                                     && (C(1) != '-')
                                     && (C(1) != '*')
                                     && (C(1) != '+')
                                     && (C(1) != '.')
                                     && (C(1) != '%')
                                )
                        )
                )
        ) {
                return lexop(ty);
        } else if (xisdigit(C(0))) {
                return lexnum(ty, ctx == LEX_PREFIX || state.in_pp);
        } else if (C(0) == '\'') {
                if (C(1) == '\'' && C(2) == '\'') {
                        return lexdocstring(ty);
                } else {
                        return lexrawstr(ty);
                }
        } else if (C(0) == '"') {
                int quotes = 1;
                if (C(1) == '"' && C(2) == '"') {
                        while (C(quotes) == '"') {
                                quotes += 1;
                        }
                }
                nextchar(ty);
                Token t = mktoken(ty, '"');
                t.integer = quotes;
                return t;
        } else if (C(0) == '.' && C(1) == '.') {
                nextchar(ty);
                nextchar(ty);
                if (C(0) == '.') {
                        return nextchar(ty), mktoken(ty, TOKEN_DOT_DOT_DOT);
                } else {
                        return mktoken(ty, TOKEN_DOT_DOT);
                }
        } else {
                return mktoken(ty, nextchar(ty));
        }
}

Token
lex_token(Ty *ty, LexContext ctx)
{
        if (ty_setjmp(jb) != 0) {
                return (Token) {
                        .type  = TOKEN_ERROR,
                        .start = Start,
                        .end   = state.loc,
                        .nl    = state.need_nl,
                        .ctx   = state.ctx,
                        .error = LexErrorMessage
                };
        }

        return dotoken(ty, ctx);
}

Token
lex_docstring_part(Ty *ty, Location start, char const *end, usize indent, bool first)
{
        LexState saved = state;
        Location savedstart = Start;
        Token t;

        state.loc = Start = start;
        state.ctx = LEX_DOC;

        if (ty_setjmp(jb) == 0) {
                t = lex_ss_string(ty, indent, first, end);
        } else {
                t = mktoken(ty, TOKEN_ERROR);
                t.end = state.loc;
                t.error = LexErrorMessage;
        }

        state = saved;
        Start = savedstart;

        return t;
}

void
lex_init(Ty *ty, char const *file, char const *src)
{
        lxst = &state;
        state = (LexState) {
                .loc = MkLoc(SourceRegister(src, strlen(src)), 0),
                .start = src,
                .end = src + strlen(src),
                .need_nl = false,
                .in_pp = false,
                .ctx = LEX_PREFIX
        };

        if (C(0) == 0xEF && C(1) == 0xBB && C(2) == 0xBF) {
                state.loc.byte += 3;
        }

        Start = state.loc;

        /*
         * Eat the shebang if there is one.
         */
        if (C(0) == '#' && C(1) == '!') {
                while (SRC != END && C(0) != '\n') {
                        nextchar(ty);
                }
        }
}

void
lex_start(Ty *ty, LexState const *st)
{
        state = *st;
}

void
lex_save(Ty *ty, LexState *s)
{
        *s = state;
}

void
lex_restore(Ty *ty, LexState *s)
{
        state = *s;
}

void
lex_rewind(Ty *ty, Location const *where)
{
        state.loc = *where;
}

void
lex_in_pp(Ty *ty, bool pp)
{
        state.in_pp = pp;
}

void
lex_need_nl(Ty *ty, bool need)
{
        state.need_nl = need;
}

LexState *
lex_state(Ty *ty)
{
        return &state;
}

Location
lex_pos(Ty *ty)
{
        return state.loc;
}

int
lex_peek_byte(Ty *ty)
{
        return C(0);
}

int
lex_look_byte(Ty *ty, isize i)
{
        return C(i);
}

int
lex_peek_char(Ty *ty, char *out)
{

        int gstate = 0;

        int cp1;
        int cp2;

        char const *s = SRC;

        int n = utf8proc_iterate((u8 *)s, END - s, &cp1);

        if (n == -1) {
                return 0;
        }

        for (;;) {
                while (n --> 0) {
                        *out++ = *s++;
                }

                n = utf8proc_iterate((u8 *)s, END - s, &cp2);
                if (n == -1) {
                        break;
                }

                if (utf8proc_grapheme_break_stateful(cp1, cp2, &gstate)) {
                        break;
                }
        }

        *out++ = '\0';

        return s - SRC;
}

bool
lex_next_char(Ty *ty, char *out)
{
        int n = lex_peek_char(ty, out);

        if (n == 0) {
                return false;
        }

        while (n --> 0) {
                nextchar(ty);
        }

        return true;
}

/* vim: set sts=8 sw=8 expandtab: */
