/* Calls through a pointer, written for UORC's tests. */

typedef int (*op_fn)(int, int);

int apply(op_fn f, int a, int b)
{
	return f(a, b) + 1;
}

int apply_star(int (*f)(int), int a)
{
	return (*f)(a) * 2;
}

struct ops {
	int (*get)(int);
};

int via_member(const struct ops *o, int x)
{
	return o->get(x);
}
