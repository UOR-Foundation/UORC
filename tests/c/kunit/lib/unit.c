/* A kernel-shaped unit written for UORC's tests: forced include, -D, -I, a quoted include, a header that
   declares more than the unit uses, an extern global, and a callee with no body anywhere. */
#include <util.h>
#include "local.h"

static int bump(int x)
{
	return x + LIMIT + CONF_ON + STEP;
}

int scale(int x)
{
	return twice(bump(x));
}

int from_base(int x)
{
	return x + shared_base;
}

int through_helper(int x)
{
	return helper(x) + 1;
}

int below_zero(char c)
{
	return c < 0;   /* never, as a kernel builds: char is unsigned under -funsigned-char */
}

int drop_pair(int x)
{
	make_pair(x);   /* a callee returning a struct: its calls cannot be recorded yet */
	return x;
}

int second(const struct pair *p)
{
	return p->b;   /* a pointer argument, in a unit that does not build without its own flags */
}

DEFINE_WRAP(2)

__cold int chilly(int x)
{
	return helper(x) + 2;   /* the function's first token is a macro: its start is where the macro is used */
}

int steps(int x)
{
	int n = 0;

	switch (x & 3) {
	case 3:
		n += 4;
		fallthrough;
	case 2:
		n += 2;
		fallthrough;
	case 1:
		n += 1;
		break;
	default:
		n = -1;
	}
	return n;
}

int counted(int x)
{
	return x + 1;
}

int none_given(void)
{
	return counted(0) == 1;   /* a callee recorded with no pointer: its arguments, then zeros */
}

int tally(void)
{
	return seen_count();   /* a callee with no parameters: its record starts with no comma */
}

int five(void)
{
	return 5;
}

int use_five(void)
{
	return five() + 1;   /* a recorded callee with no parameters */
}

int via_fn(int x)
{
	return apply_fn(0, x);   /* the recorder writes the function-pointer parameter's type */
}

int down(int x)
{
	return x > 0 ? down(x - 1) + 1 : 0;   /* a recorded call to itself: declared before its own definition */
}

int from_asm(void)
{
	int v;

	__asm__("movl kernel_only_word(%%rip), %0" : "=r"(v));   /* a symbol only the kernel links */
	return v;
}

int main(void)
{
	return 7;   /* the unit's own main: the harness renames it */
}

int depth(int x)
{
	if (x <= 0)
		return 0;
	return depth(x - 1) + 1;   /* a recorded call to itself: declared before its own definition */
}

static const char MODNAME[] = "unit";

int noted(int x, long y)
{
	if (x > 5)
		NOTE("x is %d\n", x);   /* two argument lists of one variadic callee, each written by a macro, with constant text */
	return NOTE("both %d %ld\n", x, y);
}

static int total;

static int add_total(int x)
{
	total += x;
	return total;
}

static int peek_total(int x)
{
	return total ^ x;
}

int after_add(int x)
{
	int r = add_total(x);

	return r ^ total;   /* the callee changed a global this function reads: compared with a stand-in's answer instead */
}

int after_peek(int x)
{
	total = x;
	return peek_total(3) + total;   /* the callee changed none: compared with the callee's own answer */
}

int scale_again(int x) __attribute__((alias("scale")));   /* another name of a function defined here */

int call_again(int x)
{
	return scale_again(x) + 1;
}

static inline int boxed(int x, int n)
{
	extern void too_big(void) __attribute__((__error__("n is " "over \"7\"")));

	if (n > 7)
		too_big();   /* as BUILD_BUG_ON: an error unless the caller's constant shows the call is never made */
	return x + n;
}

int box(int x)
{
	return boxed(x, 3);
}

struct slot { int v; };

int slot_value(const struct slot *p)
{
	return p->v;
}

#define slot slots[0]   /* a macro with the name of a struct */
