/* Statement expressions and expressions with effects, written for UORC's tests. */

#define likely(x) __builtin_expect(!!(x), 1)
#define min_of(a, b) ({ unsigned int _a = (a); unsigned int _b = (b); _a < _b ? _a : _b; })

unsigned int smaller(unsigned int a, unsigned int b)
{
	return min_of(a, b);
}

int guarded(int x)
{
	if (likely(x > 0))
		return x * 2;
	return -x;
}

int with_store(int *p, int v)
{
	int r = ({ *p = v + 1; *p * 3; });

	return r + *p;
}

int comma(int a, int b)
{
	int t;

	return (t = a + b, t * 2);
}

int chained(int *p, int v)
{
	int a, b;

	a = b = v;
	*p = a + b;
	return (*p += 1);
}

int bump(int *p)
{
	int old = (*p)++;
	int now = ++*p;

	return old * 100 + now;
}

unsigned int walk(const unsigned char *s)
{
	unsigned int n = 0;
	const unsigned char *q = s;

	while (n < 16 && *q++)
		n++;
	return n;
}

int count_down(int n)
{
	int k = n & 15;
	int steps = 0;

	while (k-- > 0)
		steps++;
	return steps + k;
}

int add_through(int *p, int v)
{
	int *q = p;

	return *q++ += v;
}

unsigned int name_length(void)
{
	return sizeof(__func__) + __func__[0];
}

int generic(int x)
{
	return _Generic(x, int: 1, long: 2, default: 3) + x;
}

int known(int x)
{
	return __builtin_constant_p(x) * 10 + __builtin_constant_p(4) + x;
}
