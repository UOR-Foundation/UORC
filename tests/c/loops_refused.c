/* A loop the lift refuses, written for UORC's tests: x is never set before the loop, and read after it. */

int last_positive(int n)
{
	int x;

	while (n > 0) {
		x = n;
		n--;
	}
	return x;
}
