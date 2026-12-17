/* An inline function whose assembly needs a constant argument compiles only inside its caller. */
static inline __attribute__((always_inline)) int add_constant(int x, const int n)
{
	__asm__("addl %1, %0" : "+r"(x) : "i"(n));
	return x;
}

int add_four(int x)
{
	return add_constant(x, 4) + 1;
}

int twice_here(int x)
{
	return x * 2;
}
