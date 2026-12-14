/* Names an object of a type it never completes: a kernel links it; the harness gives it raw storage. */
struct opaque;
extern struct opaque thing;

unsigned long where(void)
{
	return (unsigned long)&thing;
}

int plain(int x)
{
	return x * 3;   /* judged even though the unit names an object no harness could type */
}
