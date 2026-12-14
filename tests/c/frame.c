/* SPDX-License-Identifier: MIT OR Apache-2.0 */
/* Plain C written for UORC: objects on a function's own stack. Nothing here comes from another project. */

struct pair {
	int a;
	int b;
};

static void add_to(int *acc, int v)
{
	*acc += v;
}

int twice(int v)
{
	int acc = 0;

	add_to(&acc, v);
	add_to(&acc, v);
	return acc;
}

int pick3(int i)
{
	int t[4] = { 1, 2, 3, 4 };

	return t[i & 3];
}

int swap_sum(int x, int y)
{
	struct pair p;
	int t;

	p.a = x;
	p.b = y;
	t = p.a;
	p.a = p.b;
	p.b = t;
	return p.a * 2 + p.b;
}

int via_pointer(int x)
{
	int y = x;
	int *p = &y;

	*p = *p + 1;
	return y;
}

unsigned long zeroed(unsigned int i)
{
	unsigned long a[4] = { 0 };

	a[i & 3] = i;
	return a[0] + a[3];
}

int bump_parameter(int x)
{
	int *p = &x;

	*p += 3;
	return x;
}

int pair_first(int x, int y)
{
	struct pair p = { x, y };

	return p.a - p.b;
}

int half_set(int c)
{
	int a[2];

	a[0] = c;
	return a[c & 1];
}

static void fill_three(int *out, int v)
{
	out[0] = v;
	out[1] = v + 1;
	out[2] = v + 2;
}

int sum_filled(int v)
{
	int a[3];

	fill_three(a, v);
	return a[0] + a[1] + a[2];
}

static void put_bytes(unsigned char *p, unsigned char c)
{
	p[0] = c;
	p[3] = c ^ 0x5a;
}

unsigned int byte_buffer(unsigned char c)
{
	unsigned char b[4] = { 1, 2, 3, 4 };

	put_bytes(b, c);
	return b[0] + b[1] + b[2] + b[3];
}
