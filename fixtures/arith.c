/* SPDX-License-Identifier: MIT OR Apache-2.0 */
/* Plain C written for UORC: integer arithmetic, no pointers, no library. */

typedef unsigned int u32;
typedef unsigned char u8;

int add(int a, int b)
{
	return a + b;
}

int max2(int a, int b)
{
	return a > b ? a : b;
}

int max3(int a, int b, int c)
{
	return max2(max2(a, b), c);
}

int clamp(int v, int lo, int hi)
{
	if (v < lo)
		return lo;
	if (v > hi)
		return hi;
	return v;
}

unsigned int abs_diff(int a, int b)
{
	unsigned int d;

	if (a < b)
		d = (unsigned int)b - (unsigned int)a;
	else
		d = (unsigned int)a - (unsigned int)b;
	return d;
}

int sign(int x)
{
	return (x > 0) - (x < 0);
}

long scale(int a, short b)
{
	long wide = a;

	wide *= b;
	return wide;
}

u8 low_byte(u32 x)
{
	return x;
}

int is_power_of_two(u32 x)
{
	return x && !(x & (x - 1));
}

u32 rotl8(u32 x)
{
	return (x << 8) | (x >> 24);
}

u32 fnv_step(u32 h, u8 c)
{
	h ^= c;
	h *= 16777619u;
	return h;
}

u32 split7(u32 x)
{
	return x / 7 + x % 7;
}

int signed_split(int x)
{
	return x / -3 + x % 5;
}

int halve(int x)
{
	return x >> 1;
}

_Bool in_range(unsigned long v, unsigned long lo, unsigned long hi)
{
	return lo <= v && v < hi;
}

int less_mixed(int a, unsigned int b)
{
	return a < b;
}

long long negate(long long x)
{
	x = -x;
	return ~x + 1 == -(-x) ? x : 0;
}
