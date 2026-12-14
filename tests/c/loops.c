/* Loops, written for UORC's tests. Counts are kept small so a sampled call ends quickly. */

unsigned int sum_to(unsigned int n)
{
	unsigned int s = 0;

	for (unsigned int i = 1; i <= (n & 31); i++)
		s += i;
	return s;
}

int count_bits(unsigned long x)
{
	int c = 0;

	while (x) {
		c += x & 1;
		x >>= 1;
	}
	return c;
}

int find_byte(const unsigned char *p, unsigned char c)
{
	for (int i = 0; i < 16; i++) {
		if (p[i] == c)
			return i;
	}
	return -1;
}

unsigned int skip_odd(unsigned int n)
{
	unsigned int s = 0;
	unsigned int i = 0;

	while (i < (n & 15)) {
		i++;
		if (i & 1)
			continue;
		s += i;
	}
	return s;
}

int first_over(const int *a, int limit)
{
	int i = 0;

	do {
		if (a[i] > limit)
			break;
		i++;
	} while (i < 8);
	return i;
}

unsigned int table(unsigned int n)
{
	unsigned int s = 0;

	for (unsigned int i = 0; i < (n & 3); i++)
		for (unsigned int j = 0; j < (n & 7); j++)
			s += i * j;
	return s;
}

void zero_bytes(unsigned char *p, unsigned int n)
{
	unsigned int i;

	for (i = 0; i < (n & 31); i++)
		p[i] = 0;
}

static int step(int x)
{
	return x * 3 + 1;
}

int iterate(int x)
{
	int k;

	for (k = 0; k < 4; k++)
		x = step(x);
	return x;
}

int two_loops(int n)
{
	int a = 0, b = 0;

	while (a < (n & 7))
		a++;
	while (b < a * 2)
		b += 3;
	return a + b;
}
