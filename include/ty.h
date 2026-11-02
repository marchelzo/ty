#ifndef TY_H_INCLUDED
#define TY_H_INCLUDED

#include <assert.h>
#include <inttypes.h>
#include <setjmp.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#if defined(__SSE2__)
#include <emmintrin.h>
#endif

#include <pcre2.h>
#include <ffi.h>
#include "libco.h"

#include "panic.h"
#include "polyfill_stdatomic.h"
#include "ty/thread.h"
#include "vmem.h"
#include "gcblock.h"
#include "vec.h"
#include "log.h"
#include "xd.h"
#include "mod.h"
#include "types2_core.h"

#define TY_MAX_CALL_DEPTH (1UL << 10)
#define TY_TMP_BUF_COUNT 3
#define TY_TMP_SLOT      (1ULL << 26)
#define TY_SLAB_SIZE     (1ULL << 30)
#define TY_SCRATCH_KEEP  (1ULL << 20)
#define TY_GLOB_CACHE_N  32

#if defined(TY_RELEASE)
 #define CO_STACK_SIZE (1UL << 22)
#else
 #define CO_STACK_SIZE (1UL << 24)
#endif

typedef vec(Alloc *) AllocList;
typedef vec(char *)         IPVector;

typedef vec(void *)         ContextVector;
typedef vec(cothread_t)     CoThreadVector;
typedef vec(Frame)          FrameStack;
typedef vec(Value)          GCRootSet;
typedef struct { uptr p; usize lo; } GCWork;
typedef vec(GCWork)         GCWorkStack;
typedef vec(Scope *)        ScopeVector;
typedef vec(usize)          SPStack;
typedef vec(struct sigfn)   SigfnStack;
typedef vec(Target)         TargetStack;
typedef vec(struct token)   TokenVector;
typedef vec(struct try *)   TryStack;
typedef vec(Value)          ValueVector;
typedef vec(Value)          ValueStack;
typedef vec(Class *)        ClassVector;
typedef small_vec(Symbol *) symbol_vector;
typedef vec(TySavePoint *)  TySavePointVector;

enum { INTERN_TABLE_SIZE = 256 };

typedef struct {
        i64 id;
        char const *name;
        usize length;
        u64 hash;
        void *data;
} InternEntry;

typedef vec(InternEntry) InternBucket;

typedef struct {
        InternBucket set[INTERN_TABLE_SIZE];
        vec(u32) index;
} InternSet;

typedef struct location {
        u32 byte;
        u32 src;
} Location;

typedef struct source {
        char const *text;
        u32         len;
        u32         nl;
        u32 const  *lines;
        u64         hash;
} Source;

enum {
        TY_SOURCE_PAGE_BITS = 12,
        TY_SOURCE_PAGE_SIZE = 1 << TY_SOURCE_PAGE_BITS,
        TY_SOURCE_PAGES     = 1 << 14
};

extern Source *SourcePages[TY_SOURCE_PAGES];

u32
SourceRegister(char const *text, usize len);

u32
SourceLineOf(Source const *src, u32 byte);

inline static Source *
SourceOf(u32 id)
{
        return &SourcePages[id >> TY_SOURCE_PAGE_BITS][id & (TY_SOURCE_PAGE_SIZE - 1)];
}

inline static char const *
SourceText(u32 id)
{
        return (id == 0) ? NULL : SourceOf(id)->text;
}

inline static Location
MkLoc(u32 src, u32 byte)
{
        return (Location) { .byte = byte, .src = src };
}

inline static char const *
LocS(Location loc)
{
        return (loc.src == 0) ? NULL : SourceOf(loc.src)->text + loc.byte;
}

inline static u32
LocLine(Location loc)
{
        return (loc.src == 0) ? 0 : SourceLineOf(SourceOf(loc.src), loc.byte);
}

inline static u32
LocCol(Location loc)
{
        Source const *src;

        if (loc.src == 0) {
                return 0;
        }

        src = SourceOf(loc.src);

        return loc.byte - src->lines[SourceLineOf(src, loc.byte)];
}

inline static bool
LocSameLine(Location a, Location b)
{
        Source const *src;
        u32 lo;
        u32 hi;

        if (a.src != b.src || a.src == 0) {
                return LocLine(a) == LocLine(b);
        }

        src = SourceOf(a.src);
        lo  = (a.byte < b.byte) ? a.byte : b.byte;
        hi  = (a.byte < b.byte) ? b.byte : a.byte;
        hi  = (hi > src->len) ? src->len : hi;

        return (lo >= hi) || (memchr(src->text + lo, '\n', hi - lo) == NULL);
}

typedef struct {
        u64 key;
        i32 ref;
} CacheEntry;

typedef vec(CacheEntry) DispatchCache;

struct itable {
        i32Vector   ids;
        ValueVector values;
};

typedef struct table {
        struct bucket {
                u64Vector         hashes;
                ConstStringVector names;
                ValueVector       values;
        } buckets[VALUE_TABLE_SIZE];
} ValueTable;

struct alloc {
        union {
                struct {
                        u8 type;
                        atomic_uchar mark;
                        atomic_uint_least16_t hard;
                        u32 size;
                };
                void const * restrict padding;
        };
        char data[];
};

typedef struct arena Arena;

enum {
        ARENA_FREE_CLASSES = 16
};

struct arena {
        char *base;
        char *beg;
        char *end;
        Arena *next;
        bool gc;
        bool immortal;
        u32 fmask;
        void *free[ARENA_FREE_CLASSES];
};

typedef struct array {
        Value *items;
        usize count;
        usize capacity;
} Array;

typedef struct blob {
        unsigned char *items;
        usize count;
        usize capacity;
} Blob;

typedef struct regex {
        pcre2_code *pcre2;
        char const *pattern;
        bool gc;
        bool detailed;
        u32 ncap;
} Regex;

typedef struct {
        char *name;
        char *proto;
        char *doc;
        i32 class;
        Value *cif_owner;
        u32 ffi_nfixed;
        bool ffi_variadic;
        bool ffi_signature;
} FunUserInfo;

typedef struct object TyObject;

typedef struct queue Queue;
typedef struct shared_queue SharedQueue;
typedef struct dict Dict;
typedef struct dict_item DictItem;
typedef struct set Set;
typedef struct set_item SetItem;
typedef struct heap Heap;

typedef struct generator Generator;
typedef struct thread Thread;
typedef struct channel Channel;

typedef struct compiler_state CompileState;

enum { CTX_EXPR, CTX_TYPE };
enum { FT_NONE, FT_FUNC, FT_GEN, FT_PATTERN };

enum {
        MT_NONE,
        MT_DFL    = (1 << 0),
        MT_GET    = (1 << 1),
        MT_SET    = (1 << 2),
        MT_2OP    = (1 << 3),
        MT_STATIC = (1 << 4)
};

enum {
        VALUE_ZERO             ,
        VALUE_FUNCTION = 1     ,
        VALUE_BOUND_FUNCTION   ,
        VALUE_STAR_FUNCTION    ,
        VALUE_METHOD           ,
        VALUE_BUILTIN_FUNCTION ,
        VALUE_BUILTIN_METHOD   ,
        VALUE_FOREIGN_FUNCTION ,
        VALUE_JIT_FUNCTION     ,
        VALUE_NATIVE_FUNCTION  ,
        VALUE_CLASS            ,
        VALUE_GENERATOR        ,
        VALUE_GENERATOR_0      ,
        VALUE_TAG              ,
        VALUE_ARRAY            ,
        VALUE_DICT             ,
        VALUE_SET              ,
        VALUE_OBJECT           ,
        VALUE_OPERATOR         ,
        VALUE_TYPE             ,
        VALUE_REGEX            , // CALLABLE here and above
        VALUE_INTEGER          ,
        VALUE_REAL             ,
        VALUE_BOOLEAN          ,
        VALUE_NIL              ,
        VALUE_STRING           ,
        VALUE_BLOB             ,
        VALUE_QUEUE            ,
        VALUE_SHARED_QUEUE     ,
        VALUE_HEAP             ,
        VALUE_TIME             ,
        VALUE_DURATION         ,
        VALUE_TIMEDELTA        ,
        VALUE_SENTINEL         ,
        VALUE_INDEX            ,
        VALUE_NONE             ,
        VALUE_UNINITIALIZED    ,
        VALUE_NAMESPACE        ,
        VALUE_MODULE           ,
        VALUE_PTR              ,
        VALUE_REF              ,
        VALUE_THREAD           ,
        VALUE_TUPLE            ,
        VALUE_TRACE            ,
        VALUE_BREAK            ,
        VALUE_TOMBSTONE        ,
        VALUE_FUN_META         ,
        VALUE_ANY              ,
        VALUE_TAGGED           = (1 << 7),


        // Aliases for working around macro expansion issues
        // arising from NONE et al. being object-like macros
        VALUE__NONE   = VALUE_NONE,
        VALUE__NIL    = VALUE_NIL,
        VALUE__ANY    = VALUE_ANY
};

typedef Value BuiltinFunction(Ty *, int, Value *);
typedef Value BuiltinMethod(Ty *, Value *, int, Value *);

enum {
        FUN_INFO_HEADER_SIZE,
        FUN_INFO_CODE_SIZE,
        FUN_INFO_CAPTURES,
        FUN_INFO_BOUND,
        FUN_INFO_PARAM_COUNT,
        FUN_INFO_GATHER_IDXS,
        FUN_INFO_CLASS,
        FUN_INFO_FLAGS
};

enum {
        CAP_LOCAL,
        CAP_CAPTURED,
        CAP_BOUND
};

#define CAP_ENTRY(k, i) (((u32)(k) << 30) | (u32)(i))
#define CAP_KIND(x)     ((u32)(x) >> 30)
#define CAP_INDEX(x)    ((i32)((x) & 0x3FFFFFFF))

enum {
        FF_HIDDEN    = (1 << 0),
        FF_FROM_EVAL = (1 << 1),
        FF_DECORATED = (1 << 2),
        FF_HAS_META  = (1 << 3),
        FF_OVERLOAD  = (1 << 4),
        FF_STAR      = (1 << 5),
        FF_JIT_FIRST = (1 << 6),
        FF_JIT_NOSPEC = (1 << 7),
        FF_JIT_TIER2  = (1 << 8)
};

enum {
        FUN_HEADER_SIZE = 0,
        FUN_CODE_SIZE   = FUN_HEADER_SIZE + sizeof (i32),
        FUN_CAPTURES    = FUN_CODE_SIZE   + sizeof (i32),
        FUN_BOUND       = FUN_CAPTURES    + sizeof (i32),
        FUN_PARAM_COUNT = FUN_BOUND       + sizeof (i32),
        FUN_REST_IDX    = FUN_PARAM_COUNT + sizeof (i32),
        FUN_KWARGS_IDX  = FUN_REST_IDX    + sizeof (i16),
        FUN_CLASS       = FUN_KWARGS_IDX  + sizeof (i16),
        FUN_FLAGS       = FUN_CLASS       + sizeof (i32),
        FUN_METH        = FUN_FLAGS       + sizeof (i16),
        FUN_PROTO       = FUN_METH        + sizeof (i32),
        FUN_DOC         = FUN_PROTO       + sizeof (uptr),
        FUN_META        = FUN_DOC         + sizeof (uptr),
        FUN_NAME        = FUN_META        + sizeof (uptr),
        FUN_EXPR        = FUN_NAME        + sizeof (uptr),
        FUN_JIT         = FUN_EXPR        + sizeof (uptr),
        FUN_JIT_CODE    = FUN_JIT         + sizeof (uptr),
        FUN_CALLS       = FUN_JIT_CODE    + sizeof (uptr),
        FUN_PARAM_NAMES = FUN_CALLS       + sizeof (uptr)
};

enum {
        TY_F_DYING          = (1 << 0),
        TY_F_IN_GC          = (1 << 1),
        TY_F_TDB            = (1 << 2),
        TY_F_IN_EVAL        = (1 << 3),
        TY_F_IGNORING_TYPES = (1 << 4),
        TY_F_FOREIGN        = (1 << 5),
};

#define TY_IS(x)    (ty->flags & TY_F_ ## x)
#define TY_START(x) (ty->flags |= TY_F_ ## x)
#define TY_STOP(x)  (ty->flags &= ~TY_F_ ## x)

struct value {
        u8 type;
        u16 tags;
        u32 src;
        union {
                u16 tag;
                imax z;
                double real;
                bool boolean;
                Array *array;
                Dict *dict;
                Set *set;
                Heap *heap;
                Blob *blob;
                Queue *queue;
                SharedQueue *shared_queue;
                Thread *thread;
                Symbol *sym;
                Module *mod;
                struct {
                        union {
                                Value *ref;
                                void *ptr;
                        };
                        void *gcptr;
                        void *extra;
                };
                struct {
                        i32 class;
                        TyObject *object;
                };
                struct {
                        i32 uop;
                        i32 bop;
                };
                struct {
                        union {
                                struct {
                                        Value *this;
                                        union {
                                                Value *method;
                                                BuiltinMethod *builtin_method;
                                        };
                                };
                                struct {
                                        BuiltinFunction *builtin_function;
                                        char const *module;
                                };
                        };
                        i32 name;
                };
                struct {
                        u8 const *str;
                        u32 bytes;
                        bool ro;
                        u8 *str0;
                };
                struct {
                        imax i;
                        ptrdiff_t off;
                        int nt;
                };
                struct {
                        i128w ns;
                        i64   clk;
                };
                struct {
                        i32 count;
                        Value *items;
                        i32 *ids;
                };
                Regex const *regex;
                struct {
                        union {
                                struct {
                                        void (*ff)();
                                        ffi_cif *ffi;
                                };
                                struct {
                                        struct lir_code *jit_code;
                                        void (*jit_entry)(Ty *, Value *, Value const *, i32);
                                };
                                struct {
                                        i32 *info;
                                        Value **env;
                                };
                        };
                        FunUserInfo *xinfo;
                };
                Expr *namespace;
                Generator *gen;
        };
};

struct object {
        bool          init;
        bool          finalized;
        u32           nslot;
        Class         *class;
        struct itable *dynamic;
        Value         slots[];
};

struct class {
        int i;

        int ti;
        bool is_trait;

        bool final;
        bool really_final;
        bool extended;
        bool rooted;

        Class *super;

        u16Vector offsets_r;
        u16Vector offsets_w;

        struct itable methods;
        struct itable getters;
        struct itable setters;
        struct itable fields;

        struct itable s_methods;
        struct itable s_getters;
        struct itable s_setters;
        struct itable s_fields;

        i32Vector alias_ids;
        i32Vector s_alias_ids;

        vec(bool) impls;
        ClassVector traits;

        Value finalizer;
        Value init;
        bool init_patched;

        TyObject *proto;
        u16Vector empty;

        char const *name;
        char const *doc;

        Stmt *def;

        T2Type type;
        T2Type object_type;
};

struct frame {
        usize fp;
        char const *ip;
        Value f;
        i32 jit_resume;
        i32 deopts;
        uptr const *jit_pc;
        void const *jit_code;
};

typedef struct cothread_state {
        ValueStack stack;
        FrameStack frames;
        IPVector calls;
        SPStack sps;
        TargetStack targets;
        TryStack try_stack;
        ValueVector to_drop;
        GCRootSet gc_roots;
        Value ctx;
        int exec_depth;
} co_state;

struct generator {
        int fp;
        char *ip;
        cothread_t co;
        co_state *st;
        Value f;
        bool closing;
        bool kept;
};

#ifdef _WIN32
typedef volatile long TyThreadState;
#else
typedef atomic_bool TyThreadState;
#endif

enum {
        GC_PHASE_NONE  = (1 << 0),
        GC_PHASE_WAIT  = (1 << 1),
        GC_PHASE_MARK  = (1 << 2),
        GC_PHASE_SWEEP = (1 << 3),
        GC_PHASE_DONE  = (1 << 4),
        GC_PHASE_PREP  = (1 << 5)
};

typedef struct thread_group {
        TySpinLock Lock;

        u8                   id;
        bool                 dead;
        struct thread_group *parent;

        vec(Ty *) TyList;

        vec(TyThread)        ThreadList;
        vec(TySpinLock *)    ThreadLocks;
        vec(TyThreadState *) ThreadStates;

        TySpinLock  DLock;
        AllocList   DeadAllocs;
        AllocList   DeadFinalizable;
        AllocList   DeadFFIAutos;
        AllocList   DeadPinned;
        AllocList   DeadCleanup;
        GCBlockCache DeadBlocks;
        isize       DeadBuf;
        _Atomic isize DeadUsed;
        ValueVector Finalize;

        TySpinLock GCLock;
        int       *GCBlockedThreads;
        usize      GCThreadCapacity;

        atomic_bool WantGC;
        atomic_int  GCReadyCount;
        TyMutex     GCPhaseLock;
        TyCondVar   GCPhaseCond;
        int         GCPhase;
        bool        GCMinor;
        isize       GCLive;
        _Atomic isize GCSwept;
        isize       GCPromoted;
        isize       GCFullAt;
        isize       GCBudget;
        AllocList   PinYoung;

        TySpinLock    RefLock;
        atomic_bool   RefReady;
        atomic_int    RefScans;
        void const  **RefIndex;
        usize         RefMask;
} ThreadGroup;

struct thread {
        TyThread t;
        TyMutex mutex;
        TyCondVar cond;

        Value v;
        Value *ctx;
        u64 i;
        bool alive;
        bool joined;
        bool detached;
};

struct channel {
        bool      open;
        atomic_uint_least32_t waiters;
        TyMutex      m;
        TyCondVar    c;
        Value   **items;
        usize     head;
        usize     tail;
        usize     cap;
};

typedef atomic_intmax_t TyAtomicInt;

struct dict_item {
        Value k;
        Value v;
        u64   h;
        DictItem *prev;
        DictItem *next;
};

struct dict {
        DictItem *items;
        usize     size;
        usize     count;
        usize     tombs;
        DictItem *first;
        DictItem *last;
        Value     dflt;
};

struct set_item {
        Value    k;
        u64      h;
        SetItem *prev;
        SetItem *next;
};

struct set {
        SetItem *items;
        usize    size;
        usize    count;
        usize    tombs;
        SetItem *first;
        SetItem *last;
};

typedef struct {
        Value by;
        Value cmp;
        bool  desc;
} SortOrder;

struct heap {
        Array     xs;
        SortOrder order;
};

struct queue {
        Value *items;
        usize  head;
        usize  tail;
        usize  cap;
        usize  max;
};

struct shared_queue {
        struct queue_lane *lanes;
        usize              nlanes;
        bool               work;
        atomic_bool        open;
        _Atomic u64        event;
        TyMutex            park;
        TyCondVar          ready;
};

typedef struct target {
        struct {
                Value *t;
                void *gc;
        };
} Target;

typedef struct {
        int i;
        void *beg;
} ScratchSave;

typedef struct scratch {
        int i;
        vec(Arena) arenas;
        char *lo;
        char *next;
        char *end;
        char *dirty;
} Scratch;

enum { TRY_NONE, TRY_TRY, TRY_THROW, TRY_CATCH, TRY_FINALLY };
enum { TY_SAVE_INTERNAL, TY_SAVE_USER };

struct try {
        jmp_buf jb;

        u32 sp;
        u32 gc;
        u32 cs;
        u32 ts;
        u32 ds;
        u32 fs;
        u32 nsp;
        u16 vs;
        u16 ed;
        int off;

        bool executing;
        bool need_trace;
        bool native;
        bool clean;

        u8 state;

        u32 flags;

        ScratchSave ss;

        char *catch;
        char *finally;
        char *end;

        ValueVector defer;
};

struct ty_save {
        u8 type;
        byte_vector msg;
};

typedef struct {
        intrusive_vec(void *);
        vec(ValueVector) locals;
        Value exc;
        bool traced;
} ThrowCtx;

typedef struct {
        Stmt const *def;
        Symbol     *var;
        char const *name;
        bool        pub;
} TyTest;

typedef struct ty0 {
        Ty *ty;

        bool initialized;
        i32 loading;

        InternSet u_ops;
        InternSet b_ops;
        InternSet members;
        InternSet strings;

        IPVector tls0;

        CompileState *compiler;
        PackageCache pkg;
        PackageCache env;

        vec(TyTest) tests;
} TY;

typedef struct thread_group ThreadGroup;


typedef struct ty {
        char *ip;

        ValueStack stack;

        co_state *st;
        cothread_t co_top;

        isize memory_used;
        isize memory_limit;
        isize buf_used;
        isize old_used;

        int  GC_OFF_COUNT;
        bool gc_deferred;
        u8   gc_owner;

        bool locked;

        ThreadGroup   *group;
        TyThreadState *blocked;
        TySpinLock    *lock;

        ValueVector tls;

        vec(DispatchCache) _2op_cache;

        GCWorkStack marking;
        GCWorkStack *gc_helper;

        AllocList allocs;
        AllocList old;
        AllocList special;
        AllocList pinned;
        AllocList cleanup;
        AllocList finalizable;
        AllocList ffi_autos;

        GCBlockCache blocks;

        Value *result;

        CoThreadVector cothreads;
        vec(co_state *) co_states;

        vec(ThrowCtx *) throw_stack;

        i32 eval_depth;
        u32 flags;
        u64 id;

        usize queue_cursor;

        u64 prng[4];

        struct {
                pcre2_match_context *ctx;
                pcre2_jit_stack *stack;
                pcre2_match_data *match;
                struct {
                        u64 h;
                        usize n;
                        u32 options;
                        char *pat;
                        pcre2_code *re;
                } glob[TY_GLOB_CACHE_N];
        } pcre2;

        Arena arena;

        struct { void *p; usize n; } tmp[TY_TMP_BUF_COUNT];

        char *slab;
        Scratch scratch;

        vec(void *) visiting;

        Value exc;
        byte_vector err;

        Value error;
        Value error_detail;
        vec(DiagSink) sinks;
        ValueVector diags;

        char *code;

        struct ty_debug_thread *dbg;
        TY *ty;

        i32 jit_why;
        u64 jit_why_slots;
        u64 jit_stale;
        u32 jit_guard;
} Ty;

typedef struct {
        int a;
        int b;
        int call;
        int _cause;
        int _class_;
        int contains;
        int count;
        int _ctx;
        int _def_;
        int _drop_;
        int _enter_;
        int fmt;
        int _free_;
        int _fqn_;
        int groups;
        int _hash_;
        int _id_;
        int init;
        int _init_subclass_;
        int _iter_;
        int json;
        int len;
        int _len_;
        int match;
        int _meta_;
        int missing;
        int method_missing;
        int _name_;
        int negate;
        int _next_;
        int _path_;
        int ptr;
        int question;
        int _repr_;
        int slice;
        int source;
        int _src_;
        int str;
        int _str_;
        int subscript;
        int subscript_eq;
        int unapply;
        int _what;
        int _msg;
        int _locs;
        int _detail;
        int _related;
        int _code;
        int _notes;

        int _fields_;
        int _methods_;
        int _getters_;
        int _setters_;
        int _static_fields_;
        int _static_methods_;
        int _static_getters_;
        int _static_setters_;
        int _super_;

        int _readln;
        int env;
        int exit_hooks;
        int fork_hooks;
        int interactive;
        int path;
        int pp;
        int pretty;
        int q;
        int jit;
        int TEST;
        int version;
} InternedNames;

enum {
        TY_COLOR_AUTO,
        TY_COLOR_ALWAYS,
        TY_COLOR_NEVER,
        TY_COLOR_MODE_COUNT
};

#define MemoryUsed  (ty->memory_used)
#define MemoryLimit (ty->memory_limit)

#define TY_BEGIN_LOADING()  (xD.loading += 1)
#define TY_FINISH_LOADING() (xD.loading -= 1)
#define TY_IS_READY         (xD.loading == 0)
#define TY_IS_INITIALIZED   (xD.initialized)

#define EVAL_DEPTH (ty->eval_depth)

extern Ty vvv;
extern TY xD;

extern ValueVector Globals;
extern InternedNames NAMES;

extern int  ColorMode;
extern bool ColorStdout;
extern bool ColorStderr;
extern bool ColorProfile;
extern bool ColorOutput;
extern char const *COLOR_MODE_NAMES[TY_COLOR_MODE_COUNT];

extern bool RunningTests;
extern bool ProfMode;
extern bool LangServer;
extern char const *TestFilePath;
extern bool CheckTypes;
extern bool DetailedExceptions;
extern bool NoJIT;
extern bool CompileOnly;
extern bool AllowErrors;
extern bool InteractiveSession;


#define GC_OWNER_MAX 127

[[gnu::always_inline]]
inline static void
gc_mark_alloc(Alloc *a, u8 owner)
{
        if (InGCBlocks(a)) {
                GCBlock *b = GCBlockOf(a);
                if (b->owner == owner) {
                        b->marks[GCCellOf(b, a)] = 1;
                }
        } else if (atomic_load_explicit(&a->mark, memory_order_relaxed) == owner) {
                atomic_store_explicit(&a->mark, owner | 1, memory_order_relaxed);
        }
}

[[gnu::always_inline]]
inline static bool
gc_claim(Alloc *a, u8 owner)
{
        if (InGCBlocks(a)) {
                GCBlock *b = GCBlockOf(a);
                u8      *m = &b->marks[GCCellOf(b, a)];
                if ((b->owner != owner) || (*m != 0)) {
                        return false;
                }
                *m = 1;
                return true;
        }

        if (atomic_load_explicit(&a->mark, memory_order_relaxed) != owner) {
                return false;
        }

        atomic_store_explicit(&a->mark, owner | 1, memory_order_relaxed);

        return true;
}

[[gnu::always_inline]]
inline static bool
gc_marked(Alloc const *a, u8 owner)
{
        if (InGCBlocks(a)) {
                GCBlock const *b = GCBlockOf(a);
                return (b->owner != owner) || (b->marks[GCCellOf(b, a)] != 0);
        }

        return atomic_load_explicit(&a->mark, memory_order_relaxed) != owner;
}

#if !defined(TY_RELEASE)
extern volatile bool GC_EVERY_ALLOC;
#endif

#if defined(TY_TRACE_GC)
extern _Thread_local u64 ThisReached;
extern _Thread_local u64 TotalReached;
#define MARK(v) do {                        \
        gc_mark_alloc(ALLOC_OF(v), ty->gc_owner); \
        ThisReached += ALLOC_OF(v)->size;  \
        TotalReached += ALLOC_OF(v)->size; \
} while (0)
#define ADD_REACHED(n) do {          \
        ThisReached += (n);          \
        TotalReached += (n);         \
} while (0)
#define RESET_REACHED() do {         \
        ThisReached = 0;             \
} while (0)
#define RESET_TOTAL_REACHED() do {    \
        TotalReached = 0;             \
} while (0)
#define LOG_REACHED(...) XxLOG(__VA_ARGS__)
#else
#define MARK(v) do {                     \
        gc_mark_alloc(ALLOC_OF(v), ty->gc_owner); \
} while (0)
#define ADD_REACHED(n)
#define RESET_REACHED()
#define RESET_TOTAL_REACHED()
#define LOG_REACHED(...)
#endif
#define MARKED(v) gc_marked(ALLOC_OF(v), ty->gc_owner)
#define CLAIM(v)  gc_claim(ALLOC_OF(v), ty->gc_owner)

#if defined(TY_GC_STATS)
extern usize TotalBytesAllocated;
#endif

#define dont_printf(...) 0

#if 0
#define GC_STOP() do { XXX("GC_STOP(): " __FILE__ ":%d: %d", __LINE__, ty->GC_OFF_COUNT + 1); ty->GC_OFF_COUNT += 1; } while (0)
#define GC_RESUME() do { XXX("GC_RESUME(): " __FILE__ ":%d: %d", __LINE__, ty->GC_OFF_COUNT - 1); ty->GC_OFF_COUNT -= 1; } while (0)
#else
#define GC_STOP()   (ty->GC_OFF_COUNT += 1)
#define GC_RESUME() (ty->GC_OFF_COUNT -= 1)
#endif

#define ALLOC_OF(p) ((Alloc *)(((char *)(p)) - offsetof(Alloc, data)))


inline static void
GCPin(Ty *ty, Alloc *a)
{
        if (atomic_fetch_add_explicit(&a->hard, 1, memory_order_relaxed) == 0) {
                xvP(ty->pinned, a);
        }
}

#define NOGC(v)   GCPin(ty, ALLOC_OF(v))
#define OKGC(v)   atomic_fetch_sub_explicit(&(ALLOC_OF(v))->hard, 1, memory_order_relaxed)

#define POISON(v)   atomic_store_explicit(&(ALLOC_OF(v))->hard, 0xDEAD, memory_order_seq_cst)
#define POISONED(v) (atomic_load_explicit(&(ALLOC_OF(v))->hard, memory_order_seq_cst) == 0xDEAD)

#define ErrorBuffer (ty->err)

#if 1
#define TY_CATCH_ERROR() (!VM_TRY())
#define TY_CATCH()       (vm_catch(ty))
#define TY_CATCH_END()   (vm_finally(ty))
#else
#define TY_CATCH_ERROR() (XXX("%30s:%-7d: TRY",     __FILE__, __LINE__ + 1), !VM_TRY())
#define TY_CATCH()       (XXX("%30s:%-7d: CATCH",   __FILE__, __LINE__ + 1), vm_catch(ty))
#define TY_CATCH_END()   (XXX("%30s:%-7d: END_TRY", __FILE__, __LINE__ + 1), vm_finally(ty))
#endif
#define TY_CATCH_FAIL()  (TyCatchFail(ty))
#define TY_SUPPRESS(w)   (TySuppress(ty, vm_catch(ty), (w)))
#define TY_RETHROW()     (vm_rethrow(ty))


#define TODO(msg) UNREACHABLE("TODO: " msg)

#ifndef TY_RELEASE
#define ASSERT(expr, ...) do {                              \
        if (!(expr)) {                                      \
                fprintf(                                    \
                        stderr,                             \
                        "%s:%d: %s: assertion '%s' failed"  \
                        __VA_OPT__(": ")                    \
                        __VA_ARGS__                         \
                        "\n",                               \
                        __FILE__,                           \
                        __LINE__,                           \
                        __func__,                           \
                        #expr                               \
                );                                          \
                *(volatile char *)0 = 0;                    \
        }                                                   \
} while (0)
#else
#define ASSERT(...) ;
#endif

#define TY_INSTRUCTIONS           \
        X(NOP),                   \
        X(LOAD_LOCAL),            \
        X(LOAD_REF),              \
        X(LOAD_CAPTURED),         \
        X(LOAD_GLOBAL),           \
        X(LOAD_THREAD_LOCAL),     \
        X(CHECK_INIT),            \
        X(CAPTURE),               \
        X(DECORATE),              \
        X(INTO_METHOD),           \
        X(TARGET_LOCAL),          \
        X(TARGET_REF),            \
        X(TARGET_CAPTURED),       \
        X(TARGET_GLOBAL),         \
        X(TARGET_THREAD_LOCAL),   \
        X(TARGET_MEMBER),         \
        X(TARGET_DYN_MEMBER),     \
        X(TARGET_SELF_MEMBER),    \
        X(TARGET_SELF_STATIC),    \
        X(TARGET_STATIC_MEMBER),  \
        X(TARGET_SUBSCRIPT),      \
        X(INC),                   \
        X(DEC),                   \
        X(ASSIGN),                \
        X(ASSIGN_LOCAL),          \
        X(ASSIGN_SUBSCRIPT),      \
        X(ARRAY_REST),            \
        X(TUPLE_REST),            \
        X(RECORD_REST),           \
        X(INT8),                  \
        X(INTEGER),               \
        X(REAL),                  \
        X(TRUE),                  \
        X(FALSE),                 \
        X(STRING),                \
        X(REGEX),                 \
        X(ARRAY),                 \
        X(ARRAY0),                \
        X(DICT),                  \
        X(DEFAULT_DICT),          \
        X(SET),                   \
        X(TUPLE),                 \
        X(XTUPLE),                \
        X(GATHER_TUPLE),          \
        X(NIL),                   \
        X(SELF),                  \
        X(TAG),                   \
        X(CLASS),                 \
        X(CONCAT_STRINGS),        \
        X(TO_REGEX),              \
        X(COMPILE_REGEX),         \
        X(RANGE),                 \
        X(INCRANGE),              \
        X(CLASS_OF),              \
        X(MEMBER_ACCESS),         \
        X(TRY_MEMBER_ACCESS),     \
        X(SELF_MEMBER_ACCESS),    \
        X(SELF_STATIC_ACCESS),    \
        X(STATIC_MEMBER_ACCESS),  \
        X(GET_MEMBER),            \
        X(TRY_GET_MEMBER),        \
        X(TRY_MEMBER),            \
        X(TRY_UNAPPLY),           \
        X(UNAPPLY),               \
        X(SUBSCRIPT),             \
        X(SAFE_SUBSCRIPT),        \
        X(SLICE),                 \
        X(TAIL_CALL),             \
        X(TRY_YIELD_FROM),        \
        X(CALL),                  \
        X(CALL_GLOBAL),           \
        X(CALL_METHOD),           \
        X(TRY_CALL_METHOD),       \
        X(CALL_SELF_METHOD),      \
        X(CALL_STATIC_METHOD),    \
        X(CALL_SELF_STATIC),      \
        X(BIND_CLASS),            \
        X(GET_NEXT),              \
        X(PUSH_INDEX),            \
        X(READ_INDEX),            \
        X(LOOP_ITER),             \
        X(LOOP_CHECK),            \
        X(SPREAD_CHECK),          \
        X(POP),                   \
        X(POP2),                  \
        X(UNPOP),                 \
        X(DROP2),                 \
        X(DUP),                   \
        X(DUP2_SWAP),             \
        X(ARRAY_COMPR),           \
        X(DICT_COMPR),            \
        X(SET_COMPR),             \
        X(THROW_IF_NIL),          \
        X(PRE_INC),               \
        X(POST_INC),              \
        X(PRE_DEC),               \
        X(POST_DEC),              \
        X(FUNCTION),              \
        X(GENERATOR),             \
        X(JUMP),                  \
        X(JUMP_IF),               \
        X(JUMP_IF_NIL),           \
        X(JUMP_IF_NOT),           \
        X(JUMP_IF_NONE),          \
        X(JUMP_IF_TYPE),          \
        X(JUMP_IF_INIT),          \
        X(JLE),                   \
        X(JLT),                   \
        X(JGE),                   \
        X(JGT),                   \
        X(JEQ),                   \
        X(JNE),                   \
        X(JNI),                   \
        X(JII),                   \
        X(JUMP_AND),              \
        X(JUMP_OR),               \
        X(JUMP_WTF),              \
        X(SKIP_CHECK),            \
        X(RETURN),                \
        X(RETURN_PRESERVE_CTX),   \
        X(EXEC_CODE),             \
        X(HALT),                  \
        X(RETURN_IF_NOT_NONE),    \
        X(SENTINEL),              \
        X(FIX_TO),                \
        X(REVERSE),               \
        X(SWAP),                  \
        X(NONE),                  \
        X(NONE_IF_NIL),           \
        X(NONE_IF_NOT),           \
        X(PUSH_NTH),              \
        X(PUSH_ARRAY_ELEM),       \
        X(PUSH_TUPLE_ELEM),       \
        X(PUSH_TUPLE_MEMBER),     \
        X(JUMP_IF_SENTINEL),      \
        X(CLEAR_EXTRA),           \
        X(FIX_EXTRA),             \
        X(VALUE),                 \
        X(EVAL),                  \
        X(SAVE_STACK_POS),        \
        X(RESTORE_STACK_POS),     \
        X(POP_STACK_POS),         \
        X(POP_STACK_POS_POP),     \
        X(POP_STACK_POS_POP2),    \
        X(DROP_STACK_POS),        \
        X(YIELD),                 \
        X(YIELD_NONE),            \
        X(YIELD_SOME),            \
        X(THROW),                 \
        X(RETHROW),               \
        X(TRY),                   \
        X(CATCH),                 \
        X(END_TRY),               \
        X(FINISH_TRY),            \
        X(POP_TRY),               \
        X(FINALLY),               \
        X(PUSH_DEFER_GROUP),      \
        X(DEFER),                 \
        X(CLEANUP),               \
        X(DROP),                  \
        X(PUSH_DROP),             \
        X(PUSH_DROP_GROUP),       \
        X(DISCARD_DROP_GROUP),    \
        X(TAG_PUSH),              \
        X(DEFINE_TAG),            \
        X(DEFINE_CLASS),          \
        X(INIT_STATIC_FIELD),     \
        X(TRY_INDEX),             \
        X(TRY_INDEX_TUPLE),       \
        X(INDEX_TUPLE),           \
        X(TRY_TUPLE_MEMBER),      \
        X(TRY_TAG_POP),           \
        X(TRY_REGEX),             \
        X(ASSIGN_REGEX_MATCHES),  \
        X(TRY_ASSIGN_NON_NIL),    \
        X(TRY_RANGE),             \
        X(TRY_INCRANGE),          \
        X(MATCH_TAG),             \
        X(MATCH_STRING),          \
        X(BAD_MATCH),             \
        X(BAD_CALL),              \
        X(BAD_DISPATCH),          \
        X(BAD_ASSIGN),            \
        X(PUSH_UNTAGGED),         \
        X(UNTAG_OR_DIE),          \
        X(STEAL_TAG),             \
        X(TRY_STEAL_TAG),         \
        X(ENSURE_LEN),            \
        X(ENSURE_LEN_TUPLE),      \
        X(ENSURE_EQUALS_VAR),     \
        X(ENSURE_DICT),           \
        X(ENSURE_CONTAINS),       \
        X(ENSURE_SAME_KEYS),      \
        X(RENDER_TEMPLATE),       \
        X(BINARY_OP),             \
        X(UNARY_OP),              \
        X(TRAP),                  \
        X(TRAP_TY),               \
        X(DEBUG),                 \
        X(ADD),                   \
        X(SUB),                   \
        X(MUL),                   \
        X(DIV),                   \
        X(BIT_AND),               \
        X(BIT_OR),                \
        X(BIT_XOR),               \
        X(SHL),                   \
        X(SHR),                   \
        X(MOD),                   \
        X(EQ),                    \
        X(NEQ),                   \
        X(LT),                    \
        X(GT),                    \
        X(LEQ),                   \
        X(GEQ),                   \
        X(CMP),                   \
        X(CHECK_MATCH),           \
        X(TYPE),                  \
        X(MUT_ADD),               \
        X(MUT_MUL),               \
        X(MUT_DIV),               \
        X(MUT_MOD),               \
        X(MUT_SUB),               \
        X(MUT_AND),               \
        X(MUT_OR),                \
        X(MUT_XOR),               \
        X(MUT_SHL),               \
        X(MUT_SHR),               \
        X(NEG),                   \
        X(NOT),                   \
        X(QUESTION),              \
        X(COUNT),                 \
        X(TRACE),                 \
        X(ENTER),                 \
        X(OPERATOR),              \
        X(PATCH_ENV),             \
        X(GET_TAG),               \
        X(BIND_INSTANCE),         \
        X(BIND_GETTER),           \
        X(BIND_SETTER),           \
        X(BIND_STATIC),           \
        X(NAMESPACE)


#define X(i) INSTR_ ## i
enum {
        TY_INSTRUCTIONS
};
#undef X

_Static_assert(sizeof (Value) == 32, "Value is four words");
_Static_assert(offsetof(Value, z)      ==  8, "Value word 1");
_Static_assert(offsetof(Value, tag)    ==  8, "Value word 1");
_Static_assert(offsetof(Value, class)  ==  8, "Value word 1");
_Static_assert(offsetof(Value, count)  ==  8, "Value word 1");
_Static_assert(offsetof(Value, this)   ==  8, "Value word 1");
_Static_assert(offsetof(Value, uop)    ==  8, "Value word 1");
_Static_assert(offsetof(Value, bop)    == 12, "Value word 1");
_Static_assert(offsetof(Value, object) == 16, "Value word 2");
_Static_assert(offsetof(Value, gcptr)  == 16, "Value word 2");
_Static_assert(offsetof(Value, items)  == 16, "Value word 2");
_Static_assert(offsetof(Value, method) == 16, "Value word 2");
_Static_assert(offsetof(Value, bytes)  == 16, "Value word 2");
_Static_assert(offsetof(Value, ro)     == 20, "Value word 2");
_Static_assert(offsetof(Value, extra)  == 24, "Value word 3");
_Static_assert(offsetof(Value, ids)    == 24, "Value word 3");
_Static_assert(offsetof(Value, name)   == 24, "Value word 3");
_Static_assert(offsetof(Value, str0)   == 24, "Value word 3");
_Static_assert(offsetof(Value, ns)     ==  8, "Value words 1-2");
_Static_assert(offsetof(Value, clk)    == 24, "Value word 3");

[[gnu::always_inline]]
inline static u64
RealBits(double f)
{
        u64 b;
        memcpy(&b, &f, sizeof b);
        return b;
}

[[gnu::always_inline]]
inline static Value
PackValue(u8 type, u64 w1, u64 w2, u64 w3)
{
        Value v;
#if defined(__SSE2__)
        _mm_storeu_si128((__m128i *)&v + 0, _mm_set_epi64x(w1, type));
        _mm_storeu_si128((__m128i *)&v + 1, _mm_set_epi64x(w3, w2));
#else
        memcpy(&v, (u64[]) { type, w1, w2, w3 }, sizeof v);
#endif
        return v;
}

typedef i64 ValueHalf __attribute__((vector_size(16)));

[[gnu::always_inline]]
inline static void
MoveValue(Value *dst, Value const *src)
{
#if defined(__x86_64__) && defined(__GNUC__)
        ValueHalf   lo;
        ValueHalf   hi;
        char const *s = (char const *)src;

        __asm__ (
                "movq\t%2, %0\n\t"
                "movhps\t%3, %0\n\t"
                "movq\t%4, %1\n\t"
                "movhps\t%5, %1"
                : "=&x" (lo), "=x" (hi)
                : "m" (*(u64 const *)(s +  0)),
                  "m" (*(u64 const *)(s +  8)),
                  "m" (*(u64 const *)(s + 16)),
                  "m" (*(u64 const *)(s + 24))
        );

        memcpy((char *)dst +  0, &lo, sizeof lo);
        memcpy((char *)dst + 16, &hi, sizeof hi);
#else
        *dst = *src;
#endif
}

[[gnu::always_inline]]
inline static Value
PackTime(u8 type, i128 ns, i64 clk)
{
        return PackValue(type, (u64)ns, (u64)(ns >> 64), (u64)clk);
}

#define ValueWords(...) (((Value[]) { PackValue(__VA_ARGS__) })[0])
#define TimeWords(...)  (((Value[]) { PackTime(__VA_ARGS__)  })[0])
#define VWP(T, p)       ((u64)(uptr)(1 ? (p) : (T *)0))
#define VWI(x)          ((u64)(u32)(i32)(x))

#define INTEGER(k)               ValueWords(VALUE_INTEGER,        (imax)(k),                          0,                     0)
#define REAL(f)                  ValueWords(VALUE_REAL,           RealBits(f),                        0,                     0)
#define BOOLEAN(b)               ValueWords(VALUE_BOOLEAN,        (bool)(b),                          0,                     0)
#define ARRAY(a)                 ValueWords(VALUE_ARRAY,          VWP(Array, a),                      0,                     0)
#define TUPLE(vs, ns, n)         ValueWords(VALUE_TUPLE,          VWI(n),                             VWP(Value, vs),        VWP(i32, ns))
#define BLOB(b)                  ValueWords(VALUE_BLOB,           VWP(Blob, b),                       0,                     0)
#define QUEUE(q)                 ValueWords(VALUE_QUEUE,          VWP(Queue, q),                      0,                     0)
#define SHARED_QUEUE(q)          ValueWords(VALUE_SHARED_QUEUE,   VWP(SharedQueue, q),                0,                     0)
#define DICT(d)                  ValueWords(VALUE_DICT,           VWP(Dict, d),                       0,                     0)
#define SET(s)                   ValueWords(VALUE_SET,            VWP(Set, s),                        0,                     0)
#define HEAP(h)                  ValueWords(VALUE_HEAP,           VWP(Heap, h),                       0,                     0)
#define TIME(n, c)               TimeWords(VALUE_TIME,            (n),                                (c))
#define DURATION(n)              TimeWords(VALUE_DURATION,        (n),                                0)
#define TIMEDELTA(n)             TimeWords(VALUE_TIMEDELTA,       (n),                                0)
#define HEAP_VIEW(h)             ValueWords(VALUE_ARRAY,          VWP(Array, &(h)->xs),               0,                     0)
#define REGEX(r)                 ValueWords(VALUE_REGEX,          VWP(Regex const, r),                0,                     0)
#define FUNCTION()               ((Value){ .type = VALUE_FUNCTION,                                                                 .tags = 0 })
#define PTR(p)                   ValueWords(VALUE_PTR,            VWP(void const, p),                 0,                     0)
#define TPTR(t, p)               ValueWords(VALUE_PTR,            VWP(void const, p),                 0,                     VWP(void const, t))
#define GCPTR(p, gcp)            ValueWords(VALUE_PTR,            VWP(void const, p),                 VWP(void const, gcp),  0)
#define TGCPTR(p, t, gcp)        ValueWords(VALUE_PTR,            VWP(void const, p),                 VWP(void const, gcp),  VWP(void const, t))
#define EPTR(p, gcp, ep)         ValueWords(VALUE_PTR,            VWP(void const, p),                 VWP(void const, gcp),  VWP(void const, ep))
#define TRACE(t)                 ValueWords(VALUE_TRACE,          VWP(void const, t),                 0,                     0)
#define REF(p)                   ValueWords(VALUE_REF,            VWP(void const, p),                 0,                     0)
#define UNINITIALIZED(p)         ValueWords(VALUE_UNINITIALIZED,  VWP(void const, p),                 0,                     0)
#define TAG(t)                   ValueWords(VALUE_TAG,            (u16)(t),                           0,                     0)
#define CLASS(c)                 ValueWords(VALUE_CLASS,          VWI(c),                             0,                     0)
#define TYPE(t)                  ValueWords(VALUE_TYPE,           (imax)(t),                          0,                     0)
#define OBJECT(o, c)             ValueWords(VALUE_OBJECT,         VWI(c),                             VWP(TyObject, o),      0)
#define OPERATOR(u, b)           ValueWords(VALUE_OPERATOR,       VWI(u) | VWI(b) << 32,              0,                     0)
#define NAMESPACE(ns)            ValueWords(VALUE_NAMESPACE,      VWP(Expr, ns),                      0,                     0)
#define MODULE(m)                ValueWords(VALUE_MODULE,         VWP(Module, m),                     0,                     0)
#define METHOD(n, m, t)          ValueWords(VALUE_METHOD,         VWP(Value, t),                      VWP(Value, m),         VWI(n))
#define GENERATOR(g)             ValueWords(VALUE_GENERATOR,      VWP(Generator, g),                  0,                     0)
#define THREAD(t)                ValueWords(VALUE_THREAD,         VWP(Thread, t),                     0,                     0)
#define BUILTIN_METHOD(n, m, t)  ValueWords(VALUE_BUILTIN_METHOD, VWP(Value, t),                      VWP(BuiltinMethod, m), VWI(n))
#define FOREIGN_FUN(p, i, x)     ((Value){ .type = VALUE_FOREIGN_FUNCTION, .ffi            = (i),  .ff     = (p),  .xinfo = (x),   .tags = 0 })
#define JIT_FUN(c, e, x)         ((Value){ .type = VALUE_JIT_FUNCTION, .jit_code = (c), .jit_entry = (e), .xinfo = (x), .tags = 0 })
#define NIL                      ValueWords(VALUE_NIL,            0,                                  0,                     0)
#define INDEX(ix, o, n)          ((Value){ .type = VALUE_INDEX,            .i              = (ix), .off   = (o), .nt = (n),        .tags = 0 })
#define SENTINEL                 ValueWords(VALUE_SENTINEL,       0,                                  0,                     0)
#define NONE                     ValueWords(VALUE_NONE,           0,                                  0,                     0)
#define BREAK                    ValueWords(VALUE_BREAK,          0,                                  0,                     0)
#define ZERO                     ((Value){ 0 })

#define CALLABLE(v) ((v).type <= VALUE_REGEX)
#define ARITY(f)    ((f).type == VALUE_FUNCTION ? (((i16 *)((f).info + 5))[0] == -1 ? (f).info[4] : 100) : 1)

#define PAIR(a, b)            PAIR_(ty, (a), (b))
#define TRIPLE(a, b, c)       TRIPLE_(ty, (a), (b), (c))
#define QUADRUPLE(a, b, c, d) QUADRUPLE_(ty, (a), (b), (c), (d))

#define TAGGED(t, ...) tagged(ty, (t), __VA_ARGS__, NONE)
#define TAGGED_RECORD(t, ...) tagged(ty, (t), vTn(__VA_ARGS__), NONE)

#define v_cmp(a, b)  value_compare(ty, (a), (b))
#define v_eq(a, b)   value_test_equality(ty, (a), (b))
#define v_truthy(v)  value_truthy(ty, (v))

#define vs_eq_z(v, s) (                       \
        (sN((v)) == strlen((s)))              \
     && (memcmp(ss((v)), (s), sN((v))) == 0)  \
)

#define TY_UNARY_OPERATORS   \
        X(COMPL,      "~"),  \
        X(COUNT,      "#"),  \
        X(DEC,       "--"),  \
        X(INC,       "++"),  \
        X(NEG,        "-"),  \
        X(NOT,        "!"),  \
        X(QUESTION,   "?"),  \
        X(UOP_MAX,    "z")

#define TY_BINARY_OPERATORS  \
        X(ADD,       "+"),   \
        X(SUB,       "-"),   \
        X(MUL,       "*"),   \
        X(DIV,       "/"),   \
        X(MOD,       "%"),   \
        X(DIVMOD,   "/%"),   \
        X(BIT_AND,   "&"),   \
        X(BIT_OR,    "|"),   \
        X(BIT_XOR,   "^"),   \
        X(BIT_SHL,  "<<"),   \
        X(BIT_SHR,  ">>"),   \
        X(MUT_ADD,  "+="),   \
        X(MUT_SUB,  "-="),   \
        X(MUT_MUL,  "*="),   \
        X(MUT_DIV,  "/="),   \
        X(MUT_MOD,  "%="),   \
        X(MUT_AND,  "&="),   \
        X(MUT_OR,   "|="),   \
        X(MUT_XOR,  "^="),   \
        X(MUT_SHL, "<<="),   \
        X(MUT_SHR, ">>="),   \
        X(AND,      "&&"),   \
        X(OR,       "||"),   \
        X(EQL,      "=="),   \
        X(NEQ,      "!="),   \
        X(CMP,     "<=>"),   \
        X(GT,        ">"),   \
        X(LT,        "<"),   \
        X(GEQ,      ">="),   \
        X(LEQ,      "<="),   \
        X(IN,       "in"),   \
        X(NOT_IN,  "!in"),   \
        X(BOP_MAX,  "zz")

#define X(op, id) OP_ ## op
enum {
        TY_BINARY_OPERATORS
};
#undef X

#define X(op, id) OP_ ## op
enum {
        TY_UNARY_OPERATORS
};
#undef X

#define FMT_MORE "\n                 "
#define FMT_CS   "%s%s%s"

#define FMT_MAGENTA2(s) TERM(95), (s), TERM(0)

#define VSC(v, ...) value_show_color(ty, (v), __VA_ARGS__ + 0)

#define SHOW_4(v, f1, f2, f3) (value_show_color(ty, (v), TY_SHOW_##f1 | TY_SHOW_##f2 | TY_SHOW_##f3))
#define SHOW_3(v, f1, f2)     (value_show_color(ty, (v), TY_SHOW_##f1 | TY_SHOW_##f2))
#define SHOW_2(v, f1)         (value_show_color(ty, (v), TY_SHOW_##f1))
#define SHOW_1(v)             (value_show_color(ty, (v), 0))
#define SHOW(...) VA_SELECT(SHOW, __VA_ARGS__)

#define M_ID(m)   intern(&xD.members, (m))->id
#define M_NAME(i) intern_entry(&xD.members, (i))->name

#define S_ID(s)     intern(&xD.strings, (s))->id
#define S_STRING(i) intern_entry(&xD.strings, (i))->name

#define PMASK3 ((uptr)7)
#define pT(p) (((uptr)(p)) &  PMASK3)
#define pP(p) (((uptr)(p)) & ~PMASK3)

#define STACK (ty->stack)

void *
Allocate(Ty *ty, usize n);

void *
Reallocate(Ty *ty, void *p, usize old, usize n);

void
Release(Ty *ty, void *p, usize n);

void *
Regrow(Ty *ty, void *p, usize old, usize n);

typedef struct {
        void *blk;
        char *beg;
} TmpMark;

void *
AllocateTmp(usize n);

TmpMark
TmpSave(void);

void
TmpRestore(TmpMark m);

#define tmA(n) AllocateTmp((n))

inline static void *
Allocate0(Ty *ty, usize n)
{
        return memset(Allocate(ty, n), 0, n);
}

#define S(x)  (s->x)
#define SS(i) (&S(arenas.items)[i])
#define SSS   SS(S(i) - 1)
inline static void
ScratchAttach(Scratch *s, char *lo, char *end)
{
        S(lo)    = lo;
        S(next)  = lo;
        S(end)   = end;
        S(dirty) = lo;
}

inline static bool
ScratchOwns(Scratch const *s, void const *p)
{
        return ((char const *)p >= S(lo))
            && ((char const *)p <  S(end));
}

inline static void
ScratchNote(Scratch *s)
{
        if (SSS->beg > S(dirty) && SSS->beg <= S(end)) {
                S(dirty) = SSS->beg;
        }
}

inline static void
ScratchExpand(Scratch *s)
{
        if (S(i) == S(arenas.count)) {
                ptrdiff_t cap;

                if (S(i) == 0) {
                        cap = 1LL << 12;
                } else {
                        cap = 2 * (vvL(S(arenas))->end - vvL(S(arenas))->base);
                }

                bool  fits = (S(next) != NULL) && (S(end) - S(next) >= cap);
                char *_new = fits ? S(next) : mrealloc(NULL, cap);

                if (fits) {
                        S(next) += cap;
                }

                xvP(
                        S(arenas),
                        ((Arena) {
                                .base = _new,
                                .beg  = _new,
                                .end  = _new + cap
                        })
                );
        }

        S(i) += 1;
}

inline static void *
ScratchAlloc(Scratch *s, usize n)
{
        for (;;) {
                ptrdiff_t avail = SSS->end - SSS->beg;
                ptrdiff_t padding = -(iptr)SSS->beg & ((alignof (void *)) - 1);

                if (n > avail - padding) {
                        ScratchExpand(s);
                } else {
                        char *new = SSS->beg + padding;
                        SSS->beg += padding + n;
                        return new;
                }
        }
}

inline static bool
ScratchTop(Scratch const *s, void const *p, usize n)
{
        return (S(i) != 0)
            && (p != NULL)
            && ((char const *)p + n == SSS->beg)
            && ((char const *)p >= SSS->base);
}

inline static void *
ScratchResize(Scratch *s, void *p, usize n, usize m)
{
        if (ScratchTop(s, p, m) && (SSS->end - (char *)p) >= (ptrdiff_t)n) {
                ScratchNote(s);
                SSS->beg = (char *)p + n;
                return p;
        }

        void *new = ScratchAlloc(s, n);

        return (m == 0) ? new : memcpy(new, p, (m < n) ? m : n);
}

inline static void
ScratchRelease(Scratch *s, void *p, usize n)
{
        if (ScratchTop(s, p, n)) {
                ScratchNote(s);
                SSS->beg = p;
        }
}

inline static ScratchSave
ScratchMark(Scratch *s)
{
        return (ScratchSave) {
                .i = S(i),
                .beg = SSS->beg
        };
}

inline static void
ScratchRewind(Scratch *s, ScratchSave save)
{
        while (S(i) > save.i) {
                ScratchNote(s);
                SSS->beg = SSS->base;
                S(i) -= 1;
        }

        ScratchNote(s);
        SSS->beg = save.beg;
}

inline static void
ScratchTrim(Scratch *s, usize keep)
{
        usize pg = VPage();

        if (S(i) == 0 || !ScratchOwns(s, SSS->beg)) {
                return;
        }

        char *from = (char *)(((uptr)SSS->beg + keep + pg - 1) & ~(uptr)(pg - 1));

        if (S(dirty) > from) {
                VDrop(from, S(dirty) - from);
                S(dirty) = from;
        }
}

inline static void
ScratchFree(Scratch *s)
{
        for (int i = 0; i < vN(S(arenas)); ++i) {
                if (!ScratchOwns(s, SS(i)->base)) {
                        xmF(SS(i)->base);
                }
        }

        xvF(S(arenas));
#undef S
#undef SS
#undef SSS
}

inline static void
ExpandScratch(Ty *ty)
{
        ScratchExpand(&ty->scratch);
}

inline static void *
AllocateScratch(Ty *ty, usize n)
{
        return ScratchAlloc(&ty->scratch, n);
}

inline static void *
AllocateScratch0(Ty *ty, usize n)
{
        return memset(AllocateScratch(ty, n), 0, n);
}

inline static ScratchSave
SaveScratch(Ty *ty)
{
        return ScratchMark(&ty->scratch);
}

inline static void
RestoreScratch(Ty *ty, ScratchSave save)
{
        ScratchRewind(&ty->scratch, save);
}

inline static void
ResetScratch(Ty *ty)
{
        ScratchRewind(
                &ty->scratch,
                ((ScratchSave) {
                        .i = 1,
                        .beg = ty->scratch.arenas.items[0].base
                })
        );
}

#define SCRATCH_SAVE()    ScratchSave _scratch_save = SaveScratch(ty);
#define SCRATCH_RESTORE() RestoreScratch(ty, _scratch_save);
#define SCRATCH_RESET()   ResetScratch(ty);
#define WITH_SCRATCH for (                              \
        struct {                                        \
                ScratchSave save;                       \
                bool cond;                              \
        } _ss_ctx = { SaveScratch(ty), 1 };             \
        (                                               \
                _ss_ctx.cond                            \
             || (RestoreScratch(ty, _ss_ctx.save), 0)   \
        );                                              \
        _ss_ctx.cond = 0                                \
)

inline static void *
TyTmpSlot(Ty const *ty, u32 i)
{
        return (ty->slab == NULL) ? NULL : ty->slab + i * TY_TMP_SLOT;
}

inline static void *
TyEnsureTmpBuffer(Ty *ty, u32 i, usize n)
{
        void **p    = &ty->tmp[i].p;
        usize *cap  = &ty->tmp[i].n;
        void  *slot = TyTmpSlot(ty, i);

        if (*cap < n) {
                *p = (slot != NULL && n <= TY_TMP_SLOT) ? slot
                   : (slot != NULL && *p == slot)       ? memcpy(mrealloc(NULL, n), slot, *cap)
                   :                                      mrealloc(*p, n);
                *cap = n;
        }

        return *p;
}

inline static char *
TyTmpCString(Ty *ty, u32 i, Value val)
{
        usize n;
        void const *str;

        switch (val.type) {
        case VALUE_STRING:
                n = sN(val);
                str = ss(val);
                break;

        case VALUE_BLOB:
                n = vN(*val.blob);
                str = vv(*val.blob);
                break;

        case VALUE_PTR:
                n = strlen((char const *)val.ptr);
                str = val.ptr;
                break;

        default:
                UNREACHABLE();
        }

        char *c_str = TyEnsureTmpBuffer(ty, i, n + 1);

        memcpy(c_str, str, n);
        c_str[n] = '\0';

        return c_str;
}

inline static char const *
TyPathBytes(Value const *v, usize *n)
{
        switch (v->type) {
        case VALUE_STRING:
                *n = sN(*v);
                return (char const *)ss(*v);

        case VALUE_BLOB:
                *n = vN(*v->blob);
                return (char const *)vv(*v->blob);

        case VALUE_PTR:
                *n = strlen(v->ptr);
                return v->ptr;

        default:
                UNREACHABLE();
        }
}

inline static char const *
TyPathCString(Ty *ty, u32 i, Value v)
{
        usize n;
        char const *path;
        char *c_str;

        if (v.type == VALUE_PTR) {
                return v.ptr;
        }

        path  = TyPathBytes(&v, &n);
        c_str = TyEnsureTmpBuffer(ty, i, n + 1);

        memcpy(c_str, path, n);
        c_str[n] = '\0';

        return c_str;
}

inline static char *
TyNewCString(Ty *ty, Value val, bool nul_before)
{
        usize n;
        void const *str;

        switch (val.type) {
        case VALUE_STRING:
                n = sN(val);
                str = ss(val);
                break;

        case VALUE_BLOB:
                n = vN(*val.blob);
                str = vv(*val.blob);
                break;

        default:
                UNREACHABLE();
        }

        return memcpy(alloc0(n + 1 + nul_before) + nul_before, str, n);
}

#define TY_BUF_i(i, n) (                                                          \
        sizeof (                                                                  \
                struct {                                                          \
                        _Static_assert(                                           \
                                (i) < TY_TMP_BUF_COUNT,                           \
                                "we don't maintain that many temporary buffers!"  \
                        );                                                        \
                }                                                                 \
        ),                                                                        \
        TyEnsureTmpBuffer(ty, (i), (n))                                           \
)
#define TY_BUF_A(n) TY_BUF_i(0, (n))
#define TY_BUF_B(n) TY_BUF_i(1, (n))
#define TY_BUF_C(n) TY_BUF_i(2, (n))
#define TY_BUF(n)   TY_BUF_A(n)

#define KB_1   1024U
#define KB_8   (8   * KB_1)
#define KB_256 (256 * KB_1)
#define KB_512 (512 * KB_1)

#define MB_1 (KB_1 * KB_1)
#define MB_2 (2 * MB_1)
#define MB_4 (2 * MB_2)

#define TY_TMP_N MB_2
#define TY_TMP_A() TY_BUF_A(TY_TMP_N)
#define TY_TMP_B() TY_BUF_B(TY_TMP_N)
#define TY_TMP_C() TY_BUF_C(TY_TMP_N)
#define TY_TMP()   TY_BUF(TY_TMP_N)

#define TY_TMP_C_STR_i(i, n) (                                                    \
        sizeof (                                                                  \
                struct {                                                          \
                        _Static_assert(                                           \
                                (i) < TY_TMP_BUF_COUNT,                           \
                                "we don't maintain that many temporary buffers!"  \
                        );                                                        \
                }                                                                 \
        ),                                                                        \
        TyTmpCString(ty, (i), (n))                                                \
)
#define TY_TMP_C_STR_A(s) TY_TMP_C_STR_i(0, (s))
#define TY_TMP_C_STR_B(s) TY_TMP_C_STR_i(1, (s))
#define TY_TMP_C_STR_C(s) TY_TMP_C_STR_i(2, (s))
#define TY_TMP_C_STR TY_TMP_C_STR_A

#define TY_PATH_C_STR_i(i, v) (                                                   \
        sizeof (                                                                  \
                struct {                                                          \
                        _Static_assert(                                           \
                                (i) < TY_TMP_BUF_COUNT,                           \
                                "we don't maintain that many temporary buffers!"  \
                        );                                                        \
                }                                                                 \
        ),                                                                        \
        TyPathCString(ty, (i), (v))                                               \
)
#define TY_PATH_C_STR_A(v) TY_PATH_C_STR_i(0, (v))
#define TY_PATH_C_STR_B(v) TY_PATH_C_STR_i(1, (v))
#define TY_PATH_C_STR_C(v) TY_PATH_C_STR_i(2, (v))
#define TY_PATH_C_STR TY_PATH_C_STR_A

#define TY_C_STR(s) TyNewCString(ty, (s), false)
#define TY_0_C_STR(s) TyNewCString(ty, (s), true)

noreturn void
CompileError(Ty *ty, u32 type, char const *fmt, ...);

noreturn void
CompileThrow(Ty *ty, u32 type, Value err);

noreturn void
vm_panic(Ty *ty, char const *fmt, ...);

noreturn void
vm_error(Ty *ty, char const *fmt, ...);

noreturn void
vm_xerror(Ty *ty, int kind, char const *fmt, ...);


inline static bool
TyHasError(Ty *ty)
{
        return (ty->error.type != VALUE_ZERO);
}

inline static void
TyClearError(Ty *ty)
{
        m0(ty->error);
        m0(ty->error_detail);
}

char const *
TyError(Ty *ty);

Ty *
get_my_ty(void);

Value
this_executable(Ty *ty);

bool
executable_path(char *out, usize cap);

bool
embedded_lib_dir(char *out, usize cap);

void
TyFunctionsCleanup(void);

void
TyValueCleanup(void);

inline static u64
TyThreadCPUTime(void)
{
#ifdef _WIN32
        ULONG64 cycles;
        QueryThreadCycleTime(GetCurrentThread(), &cycles);
        return cycles;
#else
        struct timespec t;
        clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
        return 1000000000ULL * t.tv_sec + t.tv_nsec;
#endif
}

inline static u64
TyMonotonicTime(void)
{
#ifdef _WIN32
        LARGE_INTEGER counter;
        LARGE_INTEGER frequency;
        QueryPerformanceCounter(&counter);
        QueryPerformanceFrequency(&frequency);
        return (u64)(counter.QuadPart * 1000000000ULL / frequency.QuadPart);
#else
        struct timespec t;
        clock_gettime(CLOCK_MONOTONIC, &t);
        return 1000000000ULL * t.tv_sec + t.tv_nsec;
#endif
}

inline static u64
TyRealTime(void)
{
#ifdef _WIN32
        LARGE_INTEGER counter;
        LARGE_INTEGER frequency;
        QueryPerformanceCounter(&counter);
        QueryPerformanceFrequency(&frequency);
        return (u64)(counter.QuadPart * 1000000000ULL / frequency.QuadPart);
#else
        struct timespec t;
        clock_gettime(CLOCK_REALTIME, &t);
        return 1000000000ULL * t.tv_sec + t.tv_nsec;
#endif
}

inline static u64
xrotl(u64 x, int k)
{
        return (x << k) | (x >> (64 - k));
}

inline static u64
xoshiro256ss(Ty *ty)
{
        u64 const result = xrotl(ty->prng[1] * 5, 7) * 9;
        u64 const t = ty->prng[1] << 17;

        ty->prng[2] ^= ty->prng[0];
        ty->prng[3] ^= ty->prng[1];
        ty->prng[1] ^= ty->prng[2];
        ty->prng[0] ^= ty->prng[3];

        ty->prng[2] ^= t;
        ty->prng[3] = xrotl(ty->prng[3], 45);

        return result;
}

inline static double
TyRandom(Ty *ty)
{
        return xoshiro256ss(ty) / 0x1p64;
}

inline static isize
TyStrLen(Value const *str)
{
        return rune_count(ss(*str), sN(*str));
}

#define afmt(...) ((afmt)(ty, __VA_ARGS__))
#define adump(...) ((adump)(ty, __VA_ARGS__))
#define sxdf(...) ((sxdf)(ty, __VA_ARGS__))
#define vsxdf(...) ((scvdump)(ty, __VA_ARGS__))
#define sfmt(...) ((sfmt)(ty, __VA_ARGS__))
#define sdtoa(...) ((sdtoa)(ty, __VA_ARGS__))
#define vfmt(...) ((STRING_FORMAT)(ty, __VA_ARGS__))

#define XPRINT_CTX(fmt, ...) do { \
        Expr const *expr   = compiler_find_expr(ty, ty->ip - 1);                                  \
        char const *func   = (vN(ty->st->frames) > 0) ? name_of(&vvL(ty->st->frames)->f) : NULL;  \
        LOGX(                                                                                     \
                "(%d:%s) [s=%2zu f=%2zu c=%2zu] %s[%20.20s]%s [%s:%d:%d]: %s: " fmt,              \
                (int)ty->id,                                                                      \
                (co_active() != ty->co_top) ? ">" : " ",                                          \
                vN(STACK),                                                                        \
                vN(ty->st->frames),                                                               \
                vN(ty->st->calls),                                                                \
                TERM(91;1), func ? func : "   --  ", TERM(0),                                     \
                expr ? GetExpressionModule(expr) : "?",                                           \
                (expr ? expr->start.line : 0) + 1,                                                \
                (expr ? expr->start.col : 0) + 1,                                                 \
                (ty->ip ? GetInstructionName(ty->ip[-1]) : "--")                                  \
                __VA_OPT__(,) __VA_ARGS__                                                         \
        );                                                                                        \
} while (0)
#if 0
        Expr const *ret    = vN(ty->st.calls)  ? compiler_find_expr(ty, v_L(ty->st.calls)) : NULL;                  \
        Expr const *parent = (vN(ty->st.frames) > 1) ? compiler_find_expr(ty, (vZ(ty->st.frames) - 2)->ip) : NULL;  \
        if (ret != NULL) {                                                                                          \
                LOGX("    returning to [%s:%d:%d]: %s",                                                             \
                        GetExpressionModule(ret),                                                                   \
                        (ret->start.line) + 1,                                                                      \
                        (ret->start.col) + 1,                                                                       \
                        GetInstructionName(*v_L(ty->st.calls))                                                      \
                );                                                                                                  \
        } else if (vN(ty->st.calls) > 0) {                                                                          \
                LOGX("    returning to [unknown]: %s",                                                              \
                        GetInstructionName(*v_L(ty->st.calls))                                                      \
                );                                                                                                  \
        }                                                                                                           \
        if (parent != NULL || vN(ty->st.frames) > 1) {                                                              \
                LOGX("    parent %s[%s:%12.12s]%s:%d:%d: %s",                                                       \
                        TERM(94),                                                                                   \
                        parent ? GetExpressionModule(parent) : "?",                                                 \
                        name_of(&(vZ(ty->st.frames) - 2)->f),                                                       \
                        TERM(0),                                                                                    \
                        parent ? (parent->start.line) + 1 : 0,                                                      \
                        parent ? (parent->start.col) + 1 : 0,                                                       \
                        parent ? GetInstructionName(*(vZ(ty->st.frames) - 2)->ip) : "?"                             \
                );                                                                                                  \
        }                                                                                                           \
} while (0)
#endif
#if 0
#define PRINT_CTX(fmt, ...) XPRINT_CTX(fmt, __VA_ARGS__)
#else
#define PRINT_CTX(fmt, ...) ((void)0)
#endif

#define SLOW_BEGIN() u64 _ty_t0 = TyMonotonicTime();

#define SLOW_END(fmt, ...) do {                      \
        u64 _ty_t1 = TyMonotonicTime();              \
        double _ty_dt = (_ty_t1 - _ty_t0) / 1.e9;    \
        if (_ty_dt > 0.1) {                          \
                 LOGX(                               \
                        "%s%s:%d: [%fs]%s: " fmt,    \
                        TERM(91;1),                  \
                        __func__,                    \
                        __LINE__,                    \
                        _ty_dt,                      \
                        TERM(0)                      \
                        __VA_OPT__(,) __VA_ARGS__);  \
        }                                            \
} while (0)

#endif
/* vim: set sts=8 sw=8 expandtab: */
