/* SPDX-License-Identifier: MIT OR Apache-2.0 */
/* Plain C written for UORC: one function per cause the lift refuses today. */

int emit(int code);

static int calls;

int sum_to(int n)
{
	int s = 0;
	int i;

	for (i = 0; i < n; i++)
		s += i;
	return s;
}

int load(const int *p)
{
	return *p;
}

int count_call(void)
{
	calls = calls + 1;
	return calls;
}

int report(int x)
{
	return emit(x + 1);
}

int divide(int a, int b)
{
	return a / b;
}

int shift_by(int a, int n)
{
	return a << n;
}

double half(double x)
{
	return x / 2;
}

struct pair {
	int a;
	int b;
};

int pair_sum(struct pair p)
{
	return p.a + p.b;
}

int pick(int k)
{
	switch (k) {
	case 0:
		return 10;
	default:
		return 20;
	}
}

int twice_sum(int n)
{
	return 2 * sum_to(n);
}
