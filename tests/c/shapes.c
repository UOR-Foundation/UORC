/* SPDX-License-Identifier: MIT OR Apache-2.0 */
/* Plain C written for UORC: one function per shape of signature. */
#include "shapes.h"

#ifndef SCALE
#error "SCALE comes from the compile command"
#endif

size_t length_of(const char *text)
{
	size_t n = 0;

	while (text[n])
		n++;
	return n;
}

static u32 scaled(u32 v)
{
	return v * SCALE;
}

int point_sum(const struct point *p, struct flags *f)
{
	return p->x + p->y + (int)scaled(f->level) + sign_of(f->stamp);
}

struct point make_point(int x, short y)
{
	struct point p = { x, y, 0 };

	return p;
}

enum colour next_colour(enum colour c, _Bool wrap)
{
	return c == BLUE && wrap ? RED : c + 1;
}

void bump(counter_t *c, union word w, int (*step)(int), ...)
{
	c->count += step((int)w.whole);
}

unsigned char *bytes_of(union word *w, uint64_t unused, double ratio)
{
	return w->bytes;
}
