#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdnoreturn.h>
#include <setjmp.h>
#include <errno.h>

#include "include/parse.h"
#include "polyfill_unistd.h"
#include <fcntl.h>
#include <sys/stat.h>

#include "vm.h"
#include "prof.h"
#include "gc.h"
#include "value.h"
#include "sqlite.h"
#include "xd.h"
#include "itable.h"
#include "compiler.h"
#include "diag.h"
#include "types2.h"
#include "class.h"
#include "blob.h"
#include "str.h"
#include "json.h"
#include "dict.h"
#include "array.h"
#include "ty.h"
#include "highlight.h"
#include "polyfill_time.h"
#include "title.h"
#include "ty/debug.h"

#if defined(TY_EMBED_LIB)
#define TY_BUNDLER
#include "bundle.h"
#endif

#include "BuildFlags.h"

#if defined(__linux__)
#include <elf.h>
#endif

Ty vvv;
TY xD;

static Ty *ty;

#define MAX_COMPLETIONS 512

static bool basic = false;
static char buffer[8192];

static char const *print_function = "print";
static bool help_imported = false;
static bool date_imported = false;
static bool jit_imported = false;

#define HELP_IMPORT "import help (help, grep)\nimport help.which (which)\n"

static struct {
        char const *name;
        bool       *done;
        char const *code;
} LazyImports[] = {
        { "help",  &help_imported, HELP_IMPORT     },
        { "grep",  &help_imported, HELP_IMPORT     },
        { "which", &help_imported, HELP_IMPORT     },
        { "date",  &date_imported, "import date\n" },
};

static char const *SourceFile;

static int    TestArgIndex = -1;
static int    ToolArgIndex = -1;
static char const *ToolMode;
static bool   TestSuite;
static bool   SawEvalOption;
static char **TestRunnerArgs;
static int    TestRunnerArgc;
static char **TestProgramArgs;
static int    TestProgramArgc;

static char const TestSuiteSource[] = "\0import os\nimport ty.test.cli as cli\nos.exit(cli.main(argv[1;]))\n";

static bool KindOfEnableLogging = false;
int EnableLogging = 0;

#if defined(TY_TRACE_GC)
_Thread_local u64 ThisReached;
_Thread_local u64 TotalReached;
#endif

#if defined(TY_GC_STATS)
usize TotalBytesAllocated;
#endif

char const *COLOR_MODE_NAMES[] = {
        [TY_COLOR_AUTO]   = "auto",
        [TY_COLOR_ALWAYS] = "always",
        [TY_COLOR_NEVER]  = "never"
};

int  ColorMode = TY_COLOR_AUTO;
bool ColorStdout;
bool ColorStderr;
bool ColorOutput;

bool RunningTests       = false;
bool CompileOnly        = false;
bool HighlightOnly      = false;
bool AllowErrors        = false;
bool CheckTypes         = true;
bool DetailedExceptions = false;
bool NoJIT              = false;
bool InteractiveSession = false;

static char const *HighlightTheme = NULL;

#ifdef TY_BUNDLER
static char const *BundleOut = NULL;
static bool BundleRunning = false;
static char **BundleNatives = NULL;
static int BundleNativeCount = 0;
static char **BundleScripts = NULL;
static int BundleScriptCount = 0;
static char **BundleFiles = NULL;
static int BundleFileCount = 0;
static int BundleScanFd = -1;
#endif

extern bool ProduceAnnotation;
extern FILE *DisassemblyOut;

extern bool ColorProfile;

int
ls_main(Ty *vm, char **argv);

static char **
complete(char const *s, int start, int end);

#if !defined(TY_BUILD_PGO)
  #define TY_BUILD_PGO "off"
#endif

#if defined(TY_BUILD_BOLT)
  #define TY_BUILD_BOLT_RELOCS "yes"
#else
  #define TY_BUILD_BOLT_RELOCS "no"
#endif

static bool
isbolted(void)
{
#if defined(__linux__) && defined(__LP64__)
        Elf64_Ehdr eh;
        Elf64_Shdr sh;
        Elf64_Shdr strtab;
        char name[32];
        bool found = false;
        int fd = open("/proc/self/exe", O_RDONLY);

        if (fd == -1) {
                return false;
        }

        if (
                (pread(fd, &eh, sizeof eh, 0) != sizeof eh)
             || (eh.e_shstrndx == SHN_UNDEF)
             || (pread(fd, &strtab, sizeof strtab, eh.e_shoff + eh.e_shstrndx * sizeof sh) != sizeof strtab)
        ) {
                goto End;
        }

        for (int i = 0; !found && i < eh.e_shnum; ++i) {
                if (
                        (pread(fd, &sh, sizeof sh, eh.e_shoff + i * sizeof sh) != sizeof sh)
                     || (pread(fd, name, sizeof name, strtab.sh_offset + sh.sh_name) <= 0)
                ) {
                        break;
                }
                name[sizeof name - 1] = '\0';
                found = s_eq(name, ".note.bolt_info");
        }

End:
        close(fd);
        return found;
#else
        return false;
#endif
}

static void
usage(void)
{
        fputs(
                "usage: ty [options] [script [args]]\n"
                "       ty --test [FILE | TARGET...] [options]\n"
                "       ty --lint | --fmt | --fix [options] [PATH...]\n"
                "       ty --ls\n"
#ifdef TY_HAVE_SAMPLER
                "       ty --prof-report [FILE]\n"
                "       ty --prof-diff OLD NEW\n"
                "       ty --prof-attach PID [SECONDS] [options]\n"
#endif
                "\n"
                "Options:\n"
                "    -b                  Basic mode: no batteries included. Only has an effect when ty is\n"
                "                        running as a REPL or when the program was specified using -e\n"
                "    -c                  Exit after compilation without executing the program\n"
                "    -e EXPR             Evaluate and print EXPR\n"
                "    -f FILE             Interpret FILE before continuing. This differs from -M in that\n"
                "                        *all* top-level symbols from FILE will be visible, not just\n"
                "                        public ones\n"
                "    -j                  Disable JIT\n"
                "    -m MODULE           Import module MODULE before continuing\n"
                "    -M MODULE           Like -m, but uses an unqualified import: import MODULE (..)\n"
                "    -p                  Print the value of the last-evaluated expression before exiting\n"
                "    -q                  Ignore constraints on function parameters and return values\n"
                "    -S FILE             Write the program's annotated disassembly to FILE\n"
                "                        (- is interpreted as stdout, and @ is interpreted as stderr)\n"
                "    --color=WHEN        Explicitly control when to use colored output. WHEN can be set\n"
                "                        to 'always', 'never', or 'auto' (default: 'auto')\n"
                "    --highlight[=THEME] Print syntax-highlighted source and exit. Available themes:\n"
                "                        gruvbox, gruvbox-material, github-light, github-dark, monokai,\n"
                "                        one-dark, catppuccin, dracula, nord, solarized, tokyonight,\n"
                "                        rose-pine\n"
#ifdef TY_BUNDLER
                "    --bundle[=OUT] SCRIPT\n"
                "                        Write a standalone executable OUT (default: SCRIPT without .ty)\n"
                "                        that runs SCRIPT; ty options given alongside --bundle are kept\n"
                "    --bundle=OUT        Without SCRIPT, write a ty executable OUT that still starts a\n"
                "                        REPL or runs scripts, with the --bundle-* extras importable\n"
                "    --bundle-native=LIB Also include native library LIB in the bundle (repeatable)\n"
                "    --bundle-script=SCRIPT\n"
                "                        Also include SCRIPT and everything it imports (repeatable)\n"
                "    --bundle-file=PATH  Also include file or directory PATH verbatim (repeatable)\n"
#endif
                "    --version           Print ty version information and exit\n"
                "    --help              Print this help message and exit\n"
                "    --                  Stop handling options\n"
                "\n"
                "Tools:\n"
                "    --test [FILE | TARGET...] [OPTS]\n"
                "                        Run tests: top-level pub functions in test files\n"
                "                        (`ty --test --help` lists runner options)\n"
                "    --lint [OPTS] [PATH...]\n"
                "                        Lint Ty sources (`ty --lint --help` for options)\n"
                "    --fmt [OPTS] [PATH...]\n"
                "                        Format Ty sources (`ty --fmt --help` for options)\n"
                "    --fix [OPTS] [PATH...]\n"
                "                        Fix and tidy Ty sources (`ty --fix --help` for options)\n"
                "    --pm COMMAND [OPTS] Manage packages; same as `tpm` (`ty --pm --help` for commands)\n"
                "    --ls                Run the language server, reading requests from stdin and\n"
                "                        writing responses to stdout\n",
                stdout
        );
#ifdef TY_HAVE_SAMPLER
        putchar('\n');
        prof_usage(stdout);
#endif
#ifdef TY_HAVE_USDT
        putchar('\n');
        prof_usdt_usage(stdout);
#endif
}

static int
ArgCount(char **argv)
{
        int n = 0;

        while (argv[n] != NULL) {
                n += 1;
        }

        return n;
}

static bool
repl_exec(Ty *ty, char const *code)
{
        return vm_execute(ty, code, "(repl)");
}

static bool
repl_import(Ty *ty, char const *code)
{
        compiler_library_imports(true);
        bool ok = repl_exec(ty, code);
        compiler_library_imports(false);
        return ok;
}

static void
repl_setup(Ty *ty, bool ok)
{
        if (!ok) {
                fprintf(stderr, "%s\n", TyError(ty));
        }
}

static bool
import_help(Ty *ty)
{
        return help_imported
            || (help_imported = repl_import(ty, HELP_IMPORT));
}

inline static bool
isidchar(char c)
{
        return isalnum((unsigned char)c)
            || (c == '_')
            || (c == '-')
            || (c == '?')
            || (c == '!');
}

static bool
mentions(char const *line, char const *name)
{
        usize n = strlen(name);

        for (char const *s = strstr(line, name); s != NULL; s = strstr(s + 1, name)) {
                if ((s == line || !isidchar(s[-1])) && !isidchar(s[n])) {
                        return true;
                }
        }

        return false;
}

static void
repl_lazy(Ty *ty, char const *line)
{
        for (int i = 0; i < countof(LazyImports); ++i) {
                if (!*LazyImports[i].done && mentions(line, LazyImports[i].name)) {
                        *LazyImports[i].done = repl_import(ty, LazyImports[i].code);
                }
        }
}

static void
dump_quoted(byte_vector *out, char const *s)
{
        dump(out, "'");

        for (; *s != '\0' && *s != '\n'; ++s) {
                if (*s == '\'' || *s == '\\') {
                        dump(out, "\\");
                }
                dump(out, "%c", *s);
        }

        dump(out, "'");
}

static bool
execln(Ty *ty, char *line)
{
        byte_vector buffer = {0};
        bool good = true;

        if (line[strspn(line, " \t\n")] == '\0')
                return true;

        xvP(buffer, '\0');

        if (s_eq_n(line, ":!", 2)) {
                (void)system(line + 2);
                goto End;
        } else if (s_eq_n(line, ":s ", 3)) {
                dump(&buffer, "%s", line + 3);
                if (vm_execute_file(ty, v_(buffer, 1))) {
                        goto End;
                } else {
                        goto Bad;
                }
        } else if (s_eq_n(line, ":r ", 3)) {
                if (TyReloadModule(ty, line + 3)) {
                        goto End;
                } else {
                        goto Bad;
                }
        } else if (s_eq_n(line, "help ", 5) || s_eq(line, "help")) {
                dump(&buffer, "help(query: ");
                dump_quoted(&buffer, line + 4);
                dump(&buffer, ");");
                if (import_help(ty) && repl_exec(ty, v_(buffer, 1))) {
                        goto End;
                } else {
                        goto Bad;
                }
        } else if (s_eq_n(line, "grep ", 5)) {
                dump(&buffer, "grep(");
                dump_quoted(&buffer, line + 5);
                dump(&buffer, ");");
                if (import_help(ty) && repl_exec(ty, v_(buffer, 1))) {
                        goto End;
                } else {
                        goto Bad;
                }
        } else if (s_eq_n(line, "which ", 6) || s_eq(line, "which")) {
                dump(&buffer, "which(");
                dump_quoted(&buffer, line + 5);
                dump(&buffer, ");");
                if (import_help(ty) && repl_exec(ty, v_(buffer, 1))) {
                        goto End;
                } else {
                        goto Bad;
                }
        } else if (s_eq_n(line, ":t ", 3)) {
                dump(&buffer, "%s", line + 3);
                Stmt **prog = parse(ty, v_(buffer, 1), "(repl)");
                if (prog == NULL || prog[0] == NULL) {
                        goto Bad;
                }
                Expr expr = { .type = EXPRESSION_STATEMENT, .statement = prog[0] };
                if (compiler_symbolize_expression(ty, &expr, NULL)) {
                        int rows;
                        int columns;
                        bool sized = get_terminal_size(1, &rows, &columns);
                        char *shown = t2_render(ty, t2_infer(ty, &expr), (T2Render) {
                                .color = ColorStdout,
                                .width = sized ? (unsigned)columns : 0
                        });
                        printf("%s\n", shown);
                        ty_free(shown);
                        goto End;
                } else {
                        goto Bad;
                }
        } else if (s_eq(line, ":tt")) {
                CheckTypes = !CheckTypes;
                if (CheckTypes) {
                        puts("Types: \x1b[92;1mON\x1b[0m");
                } else {
                        puts("Types: \x1b[91;1mOFF\x1b[0m");
                }
                goto End;
#if defined(TY_RELEASE)
        } else if (s_eq_n(line, ":u ", 3)) {
                dump(&buffer, "(__type!((%s)))", line + 3);

                if (!repl_exec(ty, v_(buffer, 1))) {
                        goto Bad;
                }

                Expr *pair = TyToCExpr(ty, vm_get(ty, -1));

                T2Type t0 = t2_resolve(ty, v__(pair->es, 0));
                T2Type t1 = t2_resolve(ty, v__(pair->es, 1));

                bool related = (t0 == T2_TYPE_INVALID)
                            || (t1 == T2_TYPE_INVALID)
                            || (t2_subtype(t2_global_universe(), t0, t1) != T2_RELATION_NO);

                puts(related ? "true" : "false");

                goto End;
#endif
        } else if (s_eq_n(line, "jit ", 4)) {
                dump(&buffer, "%sprint(__jit.show(%s));", jit_imported ? "" : "import ty.jit as __jit\n", line + 4);
                if (repl_exec(ty, v_(buffer, 1))) {
                        jit_imported = true;
                        goto End;
                } else {
                        goto Bad;
                }
        } else if (s_eq_n(line, "dis ", 4)) {
                dump(&buffer, "print(ty.disassemble(%s));", line + 4);
                if (repl_exec(ty, v_(buffer, 1))) {
                        goto End;
                } else {
                        goto Bad;
                }
        }

        repl_lazy(ty, line);

        dump(&buffer, "%s(do (%s));", print_function, line);
        if (repl_exec(ty, v_(buffer, 1))) {
                goto End;
        }

        vN(buffer) = 1;
        dump(&buffer, "%s\n", line);

        if (
                (ClassOf(&ty->error) == CLASS_PARSE_ERROR)
             && repl_exec(ty, v_(buffer, 1))
        ) {
                goto End;
        }


Bad:
        good = false;
        fprintf(stderr, "%s\n", TyError(ty));

End:
        fflush(stdout);

        return good;
}

static char *
readln(Ty *ty)
{
        Value *_readln;

        if (!InteractiveSession) {
                return fgets(buffer, sizeof buffer, stdin);
        }

        ScratchTrim(&ty->scratch, 1 << 16);
        ty_collect(true);

        if (
                !basic
             && (_readln = vm_global(ty, NAMES._readln))
             && CALLABLE(*_readln)
        ) {
                if (TY_CATCH_ERROR()) {
                        char *trace = FormatTrace(ty, NULL, NULL);
                        Value exc = TY_CATCH();
                        char *msg = VSC(&exc);
                        fprintf(stderr, "\n%s\n%s\n", trace, msg);
                        xmF(trace);
                        xmF(msg);
                        return S2("");
                }

                Value line = vm_call(ty, _readln, 0);

                TY_CATCH_END();

                return (line.type != VALUE_NIL)
                     ? TyNewCString(ty, line, true)
                     : NULL;
        } else {
                fputs(">> ", stdout);
                fflush(stdout);
                return fgets(buffer, sizeof buffer, stdin);
        }
}

static void
pollute_with_bloat(void)
{
        repl_setup(ty, repl_import(
                ty,
                "import pretty (..)           \n"
                "import json                  \n"
                "import base64                \n"
                "import math (..)             \n"
                "import ty                    \n"
                "import ty.types as types     \n"
                "import os (..)               \n"
                "import time (..)             \n"
                "import errno                 \n"
                "import locale                \n"
                "import ioctls                \n"
                "import termios (..)          \n"
                "import thread                \n"
                "import ptr                   \n"
                "import io                    \n"
                "import path (Path)           \n"
                "import readln                \n"
                "import sh (sh)               \n"
                "import chalk (chalk as C)    \n"
        ));

        print_function = "pp";
}


noreturn static void
repl(Ty *ty)
{
        InteractiveSession = true;
        v_(Globals, NAMES.interactive)->boolean = true;

#ifndef _WIN32
        struct sigaction act = { .sa_flags = SA_SIGINFO, .sa_sigaction = vm_do_signal };
        sigemptyset(&act.sa_mask);
        sigaction(SIGINT, &act, NULL);
#endif

        if (!basic) {
                pollute_with_bloat();
                repl_setup(ty, repl_import(ty, "import ty.repl\n"));
#if defined(TY_HAVE_VERSION_INFO) && defined(TY_HAVE_GIT_STATUS)
                printf(
                        "ty %s (%s%.8s%s), built %s\n",
                        TY_VERSION_STRING,
                        VersionInfo_GitUncommittedChanges ? TERM(31) : "",
                        VersionInfo_GitCommitHash,
                        TERM(0),
                        TY_VERSION_DATE
                );
#endif
        }

        for (;;) {
                char *line = readln(ty);
                if (line == NULL) {
                        exit(EXIT_SUCCESS);
                }
                execln(ty, line);
        }
}

inline static bool
stdin_is_tty(void)
{
#ifdef _WIN32
        return _isatty(0);
#else
        return isatty(0);
#endif
}

static FILE *
OpenOutputFile(char const *path)
{
        if (path[0] == '\0' || s_eq(path, "-")) {
                return stdout;
        }

        if (s_eq(path, "@")) {
                return stderr;
        }

        FILE *file = fopen(path, "w+");

        if (file == NULL) {
                fprintf(
                        stderr,
                        "Failed to open %s for writing: %s",
                        path,
                        strerror(errno)
                );
                exit(EXIT_FAILURE);
        }

        return file;
}

#ifdef TY_BUNDLER
static bool
BundleOption(char **argv, int *argi, char const *name, char ***list, int *n, bool first)
{
        usize len = strlen(name);
        char const *arg = argv[*argi];
        char const *val;

        if (s_eq(arg, name)) {
                val = argv[++*argi];
        } else if (s_eq_n(arg, name, len) && arg[len] == '=') {
                val = arg + len + 1;
        } else {
                return false;
        }

        if (val == NULL || *val == '\0') {
                fprintf(stderr, "Missing argument for %s\n", name);
                exit(1);
        }

        if (first) {
                *list = realloc(*list, (*n + 1) * sizeof **list);
                (*list)[(*n)++] = (char *)val;
        }

        return true;
}

static bool
BundleSeparate(char const *arg)
{
        return s_eq(arg, "--bundle-native")
            || s_eq(arg, "--bundle-script")
            || s_eq(arg, "--bundle-file");
}
#endif

static int
ProcessArgs(char *argv[], bool first)
{
        int argi = 1;

        if (ToolArgIndex == 0) {
                return argi;
        }

        while (argv[argi] != NULL && argv[argi][0] == '-') {
                if (s_eq(argv[argi], "--")) {
                        argi += 1;
                        break;
                }

                if (s_eq(argv[argi], "--version")) {
#ifdef TY_HAVE_VERSION_INFO
                        printf(
                                "%s version %s (%s)\n"
                                "Compiler: %s %s\n"
                                "Platform: %s-%s\n"
#if defined(TY_HAVE_GIT_STATUS)
                                "Commit:   %s%s\n"
#endif
                                "PGO:      %s\n"
                                "BOLT:     %s (relocs: %s)\n"
                                "CFLAGS:   %s\n"
                                "LDFLAGS:  %s\n",
                                VersionInfo_ProjectName,
                                VersionInfo_ProjectVersion,
#if defined(TY_HAVE_GIT_STATUS)
                                VersionInfo_GitCommitDate,
#else
                                TY_BUILD_DATE,
#endif
                                VersionInfo_CompilerId,
                                VersionInfo_CompilerVersion,
                                VersionInfo_Architecture,
                                VersionInfo_BuildType,
#if defined(TY_HAVE_GIT_STATUS)
                                VersionInfo_GitCommitHash,
                                VersionInfo_GitUncommittedChanges ? " (dirty)" : "",
#endif
                                TY_BUILD_PGO,
                                isbolted() ? "yes" : "no",
                                TY_BUILD_BOLT_RELOCS,
                                TY_BUILD_CFLAGS,
                                TY_BUILD_LDFLAGS
                        );
#else
                        printf("ty version 0.1\n");
#endif
                        exit(0);
                }

                if (s_eq(argv[argi], "--help")) {
                        usage();
                        exit(0);
                }

                if (
                        s_eq(argv[argi], "--lint")
                     || s_eq(argv[argi], "--fmt")
                     || s_eq(argv[argi], "--fix")
                     || s_eq(argv[argi], "--pm")
                ) {
                        ToolMode = argv[argi] + 2;
                        if (first) {
                                ToolArgIndex = argi;
                        }
                        break;
                }

#ifdef TY_HAVE_SAMPLER
                if (s_eq(argv[argi], "--prof-report")) {
                        ToolMode = "prof-report";
                        if (first) {
                                ToolArgIndex = argi;
                        }
                        break;
                }

                if (s_eq(argv[argi], "--prof-diff")) {
                        exit(prof_diff_main(ArgCount(argv + argi), argv + argi));
                }

                if (s_eq(argv[argi], "--prof-attach")) {
                        exit(prof_attach_main(ArgCount(argv + argi), argv + argi));
                }

                if (s_eq_n(argv[argi], "--prof", 6)) {
                        if (first && !prof_option(argv[argi])) {
                                goto BadOption;
                        }
                        goto NextOption;
                }
#endif

                if (s_eq(argv[argi], "--ls")) {
                        exit(ls_main(ty, argv));
                }

                if (s_eq(argv[argi], "--test")) {
                        RunningTests = true;
                        if (first) {
                                TestArgIndex = argi;
                        }
                        break;
                }

                if (s_eq(argv[argi], "--highlight") || s_eq_n(argv[argi], "--highlight=", 12)) {
                        HighlightOnly = true;
                        CheckTypes = false;
                        char const *eq = strchr(argv[argi], '=');
                        if (eq != NULL && eq[1] != '\0') {
                                HighlightTheme = eq + 1;
                        }
                        goto NextOption;
                }

#ifdef TY_BUNDLER
                if (
                        BundleOption(argv, &argi, "--bundle-native", &BundleNatives, &BundleNativeCount, first)
                     || BundleOption(argv, &argi, "--bundle-script", &BundleScripts, &BundleScriptCount, first)
                     || BundleOption(argv, &argi, "--bundle-file", &BundleFiles, &BundleFileCount, first)
                ) {
                        goto NextOption;
                }

                if (s_eq_n(argv[argi], "--bundle-scan=", 14)) {
                        BundleScanFd = atoi(argv[argi] + 14);
                        goto NextOption;
                }

                if (s_eq(argv[argi], "--bundle") || s_eq_n(argv[argi], "--bundle=", 9)) {
                        char const *eq = strchr(argv[argi], '=');
                        BundleOut = (eq != NULL) ? eq + 1 : "";
                        goto NextOption;
                }
#endif

                char const prefix[] = "--color=";
                if (s_eq_n(argv[argi], prefix, countof(prefix) - 1)) {
                        char const *when = strchr(argv[argi], '=') + 1;
                        if      (s_eq(when, "always")) { ColorMode = TY_COLOR_ALWAYS; }
                        else if (s_eq(when, "never"))  { ColorMode = TY_COLOR_NEVER;  }
                        else if (s_eq(when, "auto"))   { ColorMode = TY_COLOR_AUTO;   }
                        else                           { goto BadOption;              }
                        goto NextOption;
                }

                if (argv[argi][1] != '-') {
                        if (argv[argi][1] == ':') {
                                break;
                        }
                        for (char const *opt = argv[argi] + 1; *opt != '\0'; ++opt) {
                                switch (*opt) {
                                case 'q':
                                        CheckTypes = false;
                                        DetailedExceptions = false;
                                        break;

                                case 'b':
                                        basic = true;
                                        break;

                                case 'c':
                                        CompileOnly = true;
                                        break;

                                case 'L':
                                        EnableLogging |= KindOfEnableLogging;
                                        KindOfEnableLogging = true;
                                        break;

                                case 'p':
                                        PrintResult |= !first;
                                        break;

                                case 'x':
                                        DetailedExceptions = true;
                                        break;

                                case 'j':
                                        NoJIT = true;
                                        break;

                                case 'e':
                                        SawEvalOption = true;
                                        ForgiveDuplicateImports = true;
                                        if (!first && !basic) pollute_with_bloat();
                                        if (opt[1] == '\0') {
                                                if (argv[argi + 1] == NULL) {
                                                        fprintf(stderr, "Missing argument for -e\n");
                                                        exit(1);
                                                }
                                                if (++argi, !first) {
                                                        exit((int)!execln(ty, argv[argi]));
                                                }
                                        } else {
                                                if (!first) {
                                                        exit((int)!execln(ty, (char *)(opt + 1)));
                                                }
                                                while (opt[1] != '\0') {
                                                        ++opt;
                                                }
                                        }
                                        break;

                                case 'f':
                                case 'm':
                                case 'M':
                                {
                                        char const *fmt = (*opt == 'M') ? "import %s (..)\n"
                                                        : (*opt == 'm') ? "import %s\n"
                                                        :                 ":s %s";
                                        char const *module;

                                        if (opt[1] != '\0') {
                                                module = opt + 1;
                                        } else if (argv[argi + 1] != NULL) {
                                                module = argv[++argi];
                                        } else {
                                                fprintf(stderr, "Missing argument for -%c\n", *opt);
                                                exit(1);
                                        }

                                        ty_snprintf(buffer, sizeof buffer, fmt, module);

                                        if (!first && !execln(ty, buffer)) {
                                                exit(1);
                                        }

                                        goto NextOption;
                                }
                                case 'S':
                                        if (opt[1] == '\0') {
                                                if (argv[argi + 1] == NULL) {
                                                        fprintf(stderr, "Missing argument for -S\n");
                                                        exit(1);
                                                }
                                                DisassemblyOut = OpenOutputFile(argv[++argi]);
                                        } else {
                                                DisassemblyOut = OpenOutputFile(opt + 1);
                                                while (opt[1] != '\0') {
                                                        ++opt;
                                                }
                                        }
                                        break;

                                default:
                                        fprintf(stderr, "ty: unrecognized option `-%c`\n", *opt);
                                        exit(1);
                                }
                        }
                } else {
BadOption:
                        fprintf(stderr, "ty: unrecognized option `%s`\n", argv[argi]);
                        exit(1);
                }
NextOption:
                argi += 1;
        }

        if (first && !RunningTests) {
                SourceFile = argv[argi];
                if (SourceFile == NULL || s_eq(SourceFile, "-"))  {
                        SourceFile = "/dev/stdin";
                }
#ifdef TY_HAVE_SAMPLER
                prof_set_target(SourceFile);
#endif
        }

        return argi;
}

static bool
IsRegularFile(char const *path)
{
        struct stat st;
        return (stat(path, &st) == 0) && S_ISREG(st.st_mode);
}

static bool
IsLegacyTestFlag(char const *arg)
{
        if (arg[0] != '-' || arg[1] == '\0') {
                return false;
        }

        for (char const *p = arg + 1; *p != '\0'; ++p) {
                if (*p != 'j' && *p != 'q') {
                        return false;
                }
        }

        return true;
}

static char *
CloneSlice(char const *s, usize n)
{
        char *clone = xmA(n + 1);

        memcpy(clone, s, n);
        clone[n] = '\0';

        return clone;
}

static bool
SplitTestTarget(char const *arg, char **file, char **id, char **line)
{
        char const *sep;

        *id   = NULL;
        *line = NULL;

        if (IsRegularFile(arg)) {
                *file = (char *)arg;
                return true;
        }

        if ((sep = strstr(arg, "::")) != NULL) {
                *file = CloneSlice(arg, sep - arg);
                if (IsRegularFile(*file)) {
                        *id = (char *)(sep + 2);
                        return true;
                }
        }

        if (
                ((sep = strrchr(arg, ':')) != NULL)
             && (sep[1] != '\0')
             && (strspn(sep + 1, "0123456789") == strlen(sep + 1))
        ) {
                *file = CloneSlice(arg, sep - arg);
                if (IsRegularFile(*file)) {
                        *line = (char *)(sep + 1);
                        return true;
                }
        }

        return false;
}

static void
ClassifyTestArgs(int argc, char **argv)
{
        int k = TestArgIndex + 1;
        char *file;
        char *id;
        char *line;

        while (argv[k] != NULL && IsLegacyTestFlag(argv[k])) {
                for (char const *p = argv[k] + 1; *p != '\0'; ++p) {
                        if (*p == 'j') {
                                NoJIT = true;
                        } else {
                                CheckTypes = false;
                                DetailedExceptions = false;
                        }
                }
                k += 1;
        }

        if (
                SawEvalOption
             || ((argv[k] != NULL) && s_eq_n(argv[k], "-e", 2))
        ) {
                fprintf(stderr, "ty: --test needs a file or directory, not -e\n");
                exit(2);
        }

        if (
                (argv[k] != NULL)
             && (argv[k][0] != '-')
             && ((argv[k + 1] == NULL) || (argv[k + 1][0] == '-'))
             && SplitTestTarget(argv[k], &file, &id, &line)
        ) {
                int end = k + 1;

                while (argv[end] != NULL && !s_eq(argv[end], "--")) {
                        end += 1;
                }

                TestRunnerArgs = xmA((end - k + 4) * sizeof (char *));
                TestRunnerArgc = 0;

                for (int i = k + 1; i < end; ++i) {
                        TestRunnerArgs[TestRunnerArgc++] = argv[i];
                }

                if (id != NULL) {
                        TestRunnerArgs[TestRunnerArgc++] = "--id";
                        TestRunnerArgs[TestRunnerArgc++] = id;
                }

                if (line != NULL) {
                        TestRunnerArgs[TestRunnerArgc++] = "--line";
                        TestRunnerArgs[TestRunnerArgc++] = line;
                }

                TestRunnerArgs[TestRunnerArgc] = NULL;

                int rest = (argv[end] == NULL) ? end : end + 1;

                TestProgramArgs = xmA((argc - rest + 2) * sizeof (char *));
                TestProgramArgc = 0;
                TestProgramArgs[TestProgramArgc++] = file;

                for (int i = rest; i < argc; ++i) {
                        TestProgramArgs[TestProgramArgc++] = argv[i];
                }

                TestProgramArgs[TestProgramArgc] = NULL;

                SourceFile = file;
                TestSuite  = false;

                return;
        }

        if (CompileOnly) {
                fprintf(stderr, "ty: -c --test needs a single test file\n");
                exit(2);
        }

        TestProgramArgs = xmA((argc - k + 2) * sizeof (char *));
        TestProgramArgc = 0;
        TestProgramArgs[TestProgramArgc++] = argv[TestArgIndex];

        for (int i = k; i < argc; ++i) {
                TestProgramArgs[TestProgramArgc++] = argv[i];
        }

        TestProgramArgs[TestProgramArgc] = NULL;

        SourceFile = "(ty --test)";
        TestSuite  = true;
}

#ifdef TY_BUNDLER
static char **
BundleArgv(int *argc, char **argv)
{
        char const *const *flags;
        char const *entry;
        int nflags;
        int k = 0;

        if (*argc == 0) {
                return argv;
        }

        switch (bundle_state()) {
        case BUNDLE_NONE:
                return argv;

        case BUNDLE_BROKEN:
                fprintf(stderr, "%s: failed to unpack bundle: %s\n", argv[0], bundle_error());
                exit(1);

        case BUNDLE_READY:
                break;
        }

        bundle_preload();

        char const *slash = strrchr(argv[0], '/');
        if (s_eq((slash != NULL) ? slash + 1 : argv[0], "ty")) {
                return argv;
        }

        entry  = bundle_entry();
        nflags = bundle_flags(&flags);

        if (entry == NULL && nflags == 0) {
                return argv;
        }

        char **out = xmA((*argc + nflags + 3) * sizeof *out);

        out[k++] = argv[0];
        for (int i = 0; i < nflags; ++i) {
                out[k++] = (char *)flags[i];
        }
        if (entry != NULL) {
                out[k++] = "--";
                out[k++] = (char *)entry;
        }
        for (int i = 1; i < *argc; ++i) {
                out[k++] = argv[i];
        }
        out[k] = NULL;

        *argc = k;

        BundleRunning = (entry != NULL);

        return out;
}

static noreturn void
RunBundler(int argc, char **argv, int nopt)
{
        char **flags = xmA((nopt + 1) * sizeof *flags);
        char const *script = (nopt < argc) ? SourceFile : NULL;
        int nflags = 0;

        if (script != NULL && s_eq(script, "/dev/stdin")) {
                fprintf(stderr, "ty --bundle: cannot bundle a script read from stdin\n");
                exit(1);
        }

        if (script == NULL && *BundleOut == '\0') {
                fprintf(stderr, "ty --bundle: an output name (--bundle=OUT) is required without a script\n");
                exit(1);
        }

        for (int i = 1; i < nopt; ++i) {
                if (BundleSeparate(argv[i])) {
                        i += 1;
                } else if (
                        !s_eq(argv[i], "--")
                     && !s_eq(argv[i], "--bundle")
                     && !s_eq_n(argv[i], "--bundle=", 9)
                     && !s_eq_n(argv[i], "--bundle-", 9)
                ) {
                        flags[nflags++] = argv[i];
                }
        }

        bundle_snapshot();

        if (!vm_init(ty, argc - nopt, argv + nopt)) {
                DyingOfError = true;
                fprintf(stderr, "%s\n", TyError(ty));
                exit(1);
        }

        BundleSpec spec = {
                .script   = script,
                .out      = BundleOut,
                .flags    = flags,
                .nflags   = nflags,
                .natives  = BundleNatives,
                .nnatives = BundleNativeCount,
                .scripts  = BundleScripts,
                .nscripts = BundleScriptCount,
                .files    = BundleFiles,
                .nfiles   = BundleFileCount
        };

        exit(bundle_create(ty, &spec));
}

static noreturn void
RunBundleScan(int argc, char **argv, int nopt)
{
        if (SourceFile == NULL || s_eq(SourceFile, "/dev/stdin")) {
                fprintf(stderr, "ty --bundle-scan: missing script\n");
                exit(1);
        }

        bundle_snapshot();

        if (!vm_init(ty, argc - nopt, argv + nopt)) {
                DyingOfError = true;
                fprintf(stderr, "%s\n", TyError(ty));
                exit(1);
        }

        exit(bundle_scan(ty, SourceFile, BundleScanFd));
}
#endif

static noreturn void
RunTestMode(void)
{
        if (TestSuite) {
                if (!compiler_module_exists(ty, "ty/test/cli")) {
                        fprintf(stderr, "ty --test: suite runner unavailable\n");
                        exit(70);
                }

                if (!vm_execute(ty, TestSuiteSource + 1, SourceFile)) {
                        DyingOfError = true;
                        fprintf(stderr, "%s\n", TyError(ty));
                        exit(70);
                }

                exit(0);
        }

        char *source = slurp(SourceFile, NULL);
        if (source == NULL) {
                fprintf(stderr, "ty: %s: %s\n", SourceFile, strerror(errno));
                exit(1);
        }

        TestFilePath = realpath(SourceFile, NULL);

        DebugWaitForClient(ty);

        if (!vm_execute(ty, source, SourceFile)) {
                DyingOfError = true;
                fprintf(stderr, "%s\n", TyError(ty));
                exit(67);
        }

        if (CompileOnly) {
                char **args = xmA((TestRunnerArgc + 3) * sizeof (char *));
                args[0] = "--list";
                args[1] = "--static";
                for (int i = 0; i < TestRunnerArgc; ++i) {
                        args[i + 2] = TestRunnerArgs[i];
                }
                args[TestRunnerArgc + 2] = NULL;
                exit(RunTestHarness(ty, args, TestRunnerArgc + 2));
        }

        exit(RunTestHarness(ty, TestRunnerArgs, TestRunnerArgc));
}

static char const *
BaseName(char const *path)
{
        char const *slash = strrchr(path, '/');
        return (slash == NULL) ? path : slash + 1;
}

int
main(int argc, char **argv)
{
        ty = &vvv;

#ifdef TY_BUNDLER
        argv = BundleArgv(&argc, argv);
#endif

        TyArgc = argc;
        TyArgv = argv;

#if defined(TY_PROFILE_TYPES) && 1
        atexit(xxx);
#endif

        if (argc > 0 && s_eq(BaseName(argv[0]), "tpm")) {
                ToolMode     = "pm";
                ToolArgIndex = 0;
        }

        int nopt = (argc == 0) ? 0 : ProcessArgs(argv, true);

#ifdef TY_HAVE_SAMPLER
        prof_setup();
#endif

        bool interactive = (nopt >= argc)
                        && !RunningTests
                        && (ToolMode == NULL)
                        && stdin_is_tty();

        ProduceAnnotation = (getenv("TY_ANNOTATE") != NULL)
                         || ((nopt >= argc) && stdin_is_tty());

        if (interactive) {
                VNoHugePages();
        }

        if (RunningTests) {
                ClassifyTestArgs(argc, argv);
        }

        switch (ColorMode) {
        case TY_COLOR_AUTO:   ColorStdout = isatty(1); ColorStderr = isatty(2); break;
        case TY_COLOR_ALWAYS: ColorStdout = true;      ColorStderr = true;      break;
        case TY_COLOR_NEVER:  ColorStdout = false;     ColorStderr = false;     break;
        }

        ColorOutput = ProfMode ? ColorProfile : ColorStderr;

#ifdef TY_BUNDLER
        if (BundleRunning && nopt < argc) {
                argv[nopt] = argv[0];
        }

        if (
                (BundleNativeCount + BundleScriptCount + BundleFileCount > 0)
             && (BundleOut == NULL)
        ) {
                fprintf(stderr, "ty: --bundle-native, --bundle-script and --bundle-file require --bundle\n");
                exit(1);
        }

        if (BundleScanFd >= 0) {
                RunBundleScan(argc, argv, nopt);
        }

        if (BundleOut != NULL && !RunningTests) {
                RunBundler(argc, argv, nopt);
        }
#endif

        compiler_set_import_fidelity(ToolMode != NULL && s_eq(ToolMode, "fix"));

        bool ok = RunningTests       ? vm_init(ty, TestProgramArgc, TestProgramArgs)
                : (ToolMode != NULL) ? vm_init(ty, argc - ToolArgIndex, argv + ToolArgIndex)
                :                      vm_init(ty, argc - nopt, argv + nopt);

        if (!ok) {
                DyingOfError = true;
                fprintf(stderr, "%s\n", TyError(ty));
                return -1;
        }

        argv += ProcessArgs(argv, false);

        if (RunningTests) {
                RunTestMode();
        }

        if (ToolMode != NULL) {
                char tool[128];
                static char name[32];
                tool[0] = '\0';
                if (s_eq(ToolMode, "prof-report")) {
                        ty_snprintf(tool + 1, sizeof tool - 1, "import prof\nprof.main()\n");
                } else if (s_eq(ToolMode, "pm")) {
                        ty_snprintf(tool + 1, sizeof tool - 1, "import tpm\ntpm.main()\n");
                        compiler_library_imports(true);
                } else {
                        ty_snprintf(tool + 1, sizeof tool - 1, "import syn.cli\nsyn.cli.main('%s')\n", ToolMode);
                }
                ty_snprintf(name, sizeof name, "(ty --%s)", ToolMode);
                SourceFile = name;
                if (!vm_execute(ty, tool + 1, SourceFile)) {
                        DyingOfError = true;
                        fprintf(stderr, "%s\n", TyError(ty));
                        exit(67);
                }
                return 0;
        }

        if (argv[0] == NULL && stdin_is_tty()) {
                repl(ty);
        }

        char *source = slurp(SourceFile, NULL);
        if (source == NULL) {
                fprintf(stderr, "ty: %s: %s\n", SourceFile, strerror(errno));
                return 1;
        }

        if (UNLIKELY(HighlightOnly)) {
                if (!vm_load_program(ty, source, SourceFile)) {
                        DyingOfError = true;
                        fprintf(stderr, "%s\n", TyError(ty));
                        return 1;
                }

                Module *mod = CompilerCurrentModule(ty);
                byte_vector out = {0};
                TokenVector tokens = {0};

                TokenUnpack(&mod->tokens, &tokens);

                syntax_highlight(
                        ty,
                        &out,
                        mod->source,
                        &tokens,
                        0,
                        strlen(source),
                        NULL,
                        HighlightTheme
                );
                fputs(vv(out), stdout);

                return 0;
        }

        DebugWaitForClient(ty);

        if (!vm_execute(ty, source, SourceFile)) {
                DyingOfError = true;
                fprintf(stderr, "%s\n", TyError(ty));
                exit(67);
        }

        return 0;
}

/* vim: set sts=8 sw=8 expandtab: */
