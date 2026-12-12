/* SPDX-License-Identifier: MIT OR Apache-2.0 */
/* Plain C written for UORC: functions that call other functions. Nothing here comes from another project. */

typedef unsigned int u32;

struct box {
	u32 used;
	u32 slots[4];
};

int report(int code);

static u32 clamp_index(u32 i)
{
	return i & 3;
}

static void put(struct box *b, u32 i, u32 v)
{
	b->slots[clamp_index(i)] = v;
	b->used = b->used + 1;
}

u32 put_twice(struct box *b, u32 i, u32 v)
{
	put(b, i, v);
	put(b, i + 1, v ^ 0xff);
	return b->used;
}

int checked(int code)
{
	if (code < 0)
		return report(code);
	return code;
}

u32 total_after(struct box *b, u32 v)
{
	u32 before = b->slots[0];

	put(b, 0, v);
	return before + b->slots[0] + clamp_index(v);
}

char narrow_back(char c)
{
	return (char)clamp_index((u32)c) - c;
}
