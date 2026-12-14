/* Switch statements and whole-struct copies, written for UORC's tests. */

int kind_of(int c)
{
	switch (c) {
	case 0:
		return 10;
	case 1:
	case 2:
		return 20;
	case 3 ... 7:
		return 30;
	default:
		return -1;
	}
}

int fall(unsigned int x)
{
	int r = 0;

	switch (x & 3) {
	case 0:
		r += 1;
	case 1:
		r += 2;
		break;
	case 2:
		r += 4;
	}
	return r;
}

int in_loop(const unsigned char *p)
{
	int n = 0;

	for (int i = 0; i < 8; i++) {
		switch (p[i] & 3) {
		case 0:
			continue;
		case 1:
			n += 1;
			break;
		default:
			n += 2;
		}
		n *= 2;
	}
	return n;
}

int negative(int x)
{
	switch (x) {
	case -1:
		return 1;
	case -2:
		return 2;
	}
	return 0;
}

struct pair {
	int a;
	int b;
	unsigned char tag;
};

void copy_pair(struct pair *to, const struct pair *from)
{
	*to = *from;
}

int swap_pairs(struct pair *x, struct pair *y)
{
	struct pair t = *x;

	*x = *y;
	*y = t;
	return t.a;
}
