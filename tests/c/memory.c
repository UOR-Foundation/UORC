/* SPDX-License-Identifier: MIT OR Apache-2.0 */
/* Plain C written for UORC: functions that read and write memory. Nothing here comes from another project. */

typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long u64;

struct cell {
	u8 tag;
	u16 half;
	u32 count;
	u64 total;
	union {
		int signed_word;
		u8 raw[4];
	};
	struct {
		short low;
		short high;
	} pair;
};

enum mode { MODE_OFF, MODE_ADD, MODE_SCALE = 5 };

u32 read_count(const struct cell *c)
{
	return c->count;
}

void set_tag(struct cell *c, u8 tag)
{
	c->tag = tag;
}

u64 bump(struct cell *c, u32 by)
{
	c->count += by;
	c->total = c->total + c->count;
	return c->total;
}

int widen(const struct cell *c)
{
	return c->signed_word + c->pair.low;
}

void swap_pair(struct cell *c)
{
	short t = c->pair.low;

	c->pair.low = c->pair.high;
	c->pair.high = t;
}

u8 byte_at(const u8 *p, u32 i)
{
	return p[i & 31];
}

void store_at(u32 *p, u32 i, u32 v)
{
	p[i & 7] = v;
}

int first_nonzero(const struct cell *c)
{
	if (c->tag)
		return 1;
	if (c->half != 0 && c->raw[1] > 3)
		return 2;
	return c->count ? 3 : 0;
}

u32 ratio(const struct cell *c, u32 d)
{
	return c->count / d + (c->count >> (d & 63));
}

long through(long *p, long *q)
{
	*p = *q + 1;
	(*q)++;
	return *p - *q;
}

void copy_word(struct cell *to, const struct cell *from)
{
	to->signed_word = from->signed_word;
	to++;
}

int apply(enum mode m, int *slot, int v)
{
	if (m == MODE_ADD)
		*slot += v;
	else if (m == MODE_SCALE)
		*slot *= v;
	return *slot;
}

u64 next_of(const u64 *p)
{
	const u64 *q = p + 2;

	return *q ^ sizeof(struct cell);
}

int null_safe(const int *p)
{
	return p ? *p : -1;
}
