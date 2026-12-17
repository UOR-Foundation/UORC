/* Stand-in for a kernel header, written for UORC's tests: more declared than any one unit uses. */
#ifndef __KERNEL__
#error "built without the unit's own -D flags"
#endif
extern int shared_base;
extern int never_used_global;
int helper(int x);
int never_called(int x);
long also_never_called(long a, long b);
static inline int twice(int x) { return x + x; }
struct pair { int a, b; };
struct pair make_pair(int a);
/* A function written by a macro this header defines, as SYSCALL_DEFINE and friends write them. */
#define DEFINE_WRAP(n) int wrap_##n(int x) { return helper(x) * n; }
int note(const char *fmt, ...);       /* a variadic callee, called through a macro as the kernel's printk is */
#define NOTE(...) note(MODNAME, __VA_ARGS__)
int seen_count(void);
int apply_fn(int (*f)(int), int x);   /* a callee taking a function pointer */
int fflush(int fd);                   /* a unit may declare a libc name its own way */
