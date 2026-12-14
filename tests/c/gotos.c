/* Forward jumps to a label, written for UORC's tests: the kernel's way of leaving a function by one exit. */

int checked(int a, int b)
{
	int r = -1;

	if (a < 0)
		goto out;
	if (b < 0)
		goto out;
	r = a + b;
out:
	return r;
}

/* Two exits, one falling into the other. */
int unwind(int *p, int n)
{
	int r = 0;

	if (!p)
		goto fail;
	if (n > 4)
		goto undo;
	*p = n;
	return 1;
undo:
	*p = 0;
	r = -2;
fail:
	return r - 1;
}

/* A jump out of a loop, over what follows the loop. At most four bytes are read. */
int find(const unsigned char *s, int n, int want)
{
	int i;

	n &= 3;
	for (i = 0; i <= n; i++) {
		if ((s[i] & 1) == (want & 1))
			goto found;
	}
	return -1;
found:
	return i;
}

/* A label met in order, never jumped to from below. */
int skip(int x)
{
	if (x & 1)
		goto odd;
	x += 10;
odd:
	x *= 3;
	return x;
}

/* A jump back: a loop written with goto. The lift refuses it. */
int again(int n)
{
	int r = 0;
top:
	r += n;
	n--;
	if (n > 0)
		goto top;
	return r;
}
