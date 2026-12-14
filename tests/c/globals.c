/* Globals and constant data, written for UORC's tests. */

int counter;
static unsigned int seen;
static const unsigned char table[8] = { 3, 1, 4, 1, 5, 9, 2, 6 };
const int scale = 7;

int next_count(void)
{
	return ++counter;
}

unsigned int note(unsigned int v)
{
	seen += v;
	return seen;
}

unsigned int lookup(unsigned int i)
{
	return table[i & 7] * scale;
}

unsigned int first_char(void)
{
	const char *s = "hello";

	return s[1];
}

unsigned int local_string(unsigned int i)
{
	char b[] = "abcdef";

	b[i & 3] = 'z';
	return b[0] + b[1] + b[2] + b[3];
}

int add_counter(int v)
{
	counter += v;
	return counter * 2;
}

const char *name_of(void)
{
	return "name";
}
