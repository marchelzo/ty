#include <errno.h>
#include <signal.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

#ifndef _WIN32
#include <fcntl.h>
#include <pthread.h>
#include <sys/mman.h>
#include <unistd.h>
#endif

#if !defined(_WIN32) && __has_include(<execinfo.h>)
#include <execinfo.h>
#define TY_HAVE_BACKTRACE 1
#endif

#include "ty.h"
#include "crash.h"
#include "vm.h"
#include "xd.h"

#ifndef _WIN32

enum { ALT_STACK_SIZE = 1 << 18 };

static int const Fatal[] = { SIGSEGV, SIGBUS, SIGILL, SIGFPE, SIGABRT, SIGTRAP };

static atomic_int           Crashing;
static int                  Dying;
static int                  Out = STDERR_FILENO;
static _Thread_local void  *AltStack;

static void
Say(char const *s, usize n)
{
        while (n > 0) {
                isize k = write(Out, s, n);
                if (k > 0) {
                        s += k;
                        n -= k;
                } else if (k == 0 || errno != EINTR) {
                        return;
                }
        }
}

static void
Sayf(char const *fmt, ...)
{
        char    buf[512];
        va_list ap;

        va_start(ap, fmt);
        int n = ty_vsnprintf(buf, sizeof buf, fmt, ap);
        va_end(ap);

        Say(buf, (usize)min(max(n, 0), (int)sizeof buf - 1));
}

static char const *
SignalName(int sig)
{
        switch (sig) {
        case SIGSEGV: return "SIGSEGV";
        case SIGBUS:  return "SIGBUS";
        case SIGILL:  return "SIGILL";
        case SIGFPE:  return "SIGFPE";
        case SIGABRT: return "SIGABRT";
        case SIGTRAP: return "SIGTRAP";
        default:      return "signal";
        }
}

static char const *
Cause(int sig, int code)
{
        if (code == SI_USER) {
                return "sent by kill()";
        }

#ifdef SI_KERNEL
        if (code == SI_KERNEL && sig == SIGSEGV) {
                return "general protection fault; the address may be non-canonical";
        }
#endif

        switch (sig) {
        case SIGSEGV:
                return (code == SEGV_MAPERR) ? "address not mapped"
                     : (code == SEGV_ACCERR) ? "invalid permissions for mapped object"
                     :                         NULL;

        case SIGBUS:
                return (code == BUS_ADRALN) ? "invalid address alignment"
                     : (code == BUS_ADRERR) ? "nonexistent physical address"
                     :                        NULL;

        case SIGFPE:
                return (code == FPE_INTDIV) ? "integer divide by zero"
                     : (code == FPE_INTOVF) ? "integer overflow"
                     :                        NULL;

        case SIGILL:
                return (code == ILL_ILLOPC) ? "illegal opcode" : NULL;

        default:
                return NULL;
        }
}

static void
Die(int sig)
{
        sigset_t set;

        signal(sig, SIG_DFL);
        sigemptyset(&set);
        sigaddset(&set, sig);
        pthread_sigmask(SIG_UNBLOCK, &set, NULL);
        raise(sig);
}

static void
Expire(int _)
{
        Sayf("\n(the Ty stack could not be printed in time)\n");
        Die(Dying);
}

static void
Exe(void)
{
#ifdef __linux__
        char    path[512];
        ssize_t n = readlink("/proc/self/exe", path, sizeof path - 1);

        if (n > 0) {
                path[n] = '\0';
                Sayf("  (resolve '+0x…' frames with: addr2line -fCe %s 0x…)\n", path);
        }
#endif
}

static void
OnFatal(int sig, siginfo_t *si, void *uc)
{
        (void)uc;

        if (atomic_exchange(&Crashing, 1) != 0) {
                for (;;) {
                        pause();
                }
        }

        Dying = sig;

        Ty         *ty    = get_my_ty();
        char const *cause = Cause(sig, si->si_code);
        char        name[32];

        if (pthread_getname_np(pthread_self(), name, sizeof name) != 0) {
                memcpy(name, "?", 2);
        }

        Sayf("\nty: fatal signal %s", SignalName(sig));

        if (cause != NULL) {
                Sayf(" (%s)", cause);
        }

        if (sig != SIGABRT && si->si_code != SI_USER && si->si_addr != NULL) {
                Sayf(" at address %p", si->si_addr);
        }

        Sayf("\n  pid %d, thread '%s'", (int)getpid(), name);

        if (ty != NULL) {
                Sayf(" (Ty thread %d)\n", (int)ty->id);
        } else {
                Sayf(" (not a Ty thread)\n");
        }

#ifdef TY_HAVE_BACKTRACE
        void *frames[64];
        int   n = backtrace(frames, countof(frames));

        Sayf("\nnative backtrace:\n");
        backtrace_symbols_fd(frames + 1, n - 1, Out);
        Exe();
#endif

        if (ty != NULL) {
                signal(SIGALRM, Expire);
                alarm(3);

                char *trace = CrashTrace(ty);

                if (trace != NULL && trace[0] != '\0') {
                        Sayf("\nTy stack:\n");
                        Say(trace, strlen(trace));
                }

                alarm(0);
        }

        Sayf("\n");

        Die(sig);
}

void
CrashThreadInit(void)
{
        if (AltStack != NULL) {
                return;
        }

        void *p = mmap(NULL, ALT_STACK_SIZE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);

        if (p == MAP_FAILED) {
                return;
        }

        stack_t ss = { .ss_sp = p, .ss_size = ALT_STACK_SIZE };

        if (sigaltstack(&ss, NULL) != 0) {
                munmap(p, ALT_STACK_SIZE);
                return;
        }

        AltStack = p;
}

void
CrashThreadFini(void)
{
        if (AltStack == NULL) {
                return;
        }

        stack_t ss = { .ss_flags = SS_DISABLE };

        sigaltstack(&ss, NULL);
        munmap(AltStack, ALT_STACK_SIZE);

        AltStack = NULL;
}

void
CrashInstall(void)
{
        char const      *knob = getenv("TY_CRASH_REPORT");
        struct sigaction sa   = { .sa_sigaction = OnFatal, .sa_flags = SA_SIGINFO | SA_ONSTACK };
        struct sigaction old;

        if (knob != NULL && s_eq(knob, "0")) {
                return;
        }

#ifdef TY_HAVE_BACKTRACE
        void *warm[1];
        backtrace(warm, 1);
#endif

        int fd = fcntl(STDERR_FILENO, F_DUPFD_CLOEXEC, 3);

        if (fd >= 0) {
                Out = fd;
        }

        sigemptyset(&sa.sa_mask);

        for (int i = 0; i < countof(Fatal); ++i) {
                if (sigaction(Fatal[i], NULL, &old) == 0 && old.sa_handler == SIG_DFL) {
                        sigaction(Fatal[i], &sa, NULL);
                }
        }

        CrashThreadInit();
}

#else

void
CrashInstall(void)
{
}

void
CrashThreadInit(void)
{
}

void
CrashThreadFini(void)
{
}

#endif
