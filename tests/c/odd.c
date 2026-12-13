/* SPDX-License-Identifier: MIT OR Apache-2.0 */
/* Plain C written for UORC: the odd shapes a large project's signatures have. */

struct packed_bits {
	unsigned int low : 3;
	unsigned int : 5;
	int : 0;
	unsigned long wide;
	union {
		int inner;
		char raw[4];
	};
};

#define DEFINE_PAIR(name) \
	static int name##_get(const struct packed_bits *b) { return b->low; } \
	static void name##_set(struct packed_bits *b, int v) { b->low = v; }

DEFINE_PAIR(low)

int old_style();

int old_style()
{
	struct packed_bits b = { 0 };

	low_set(&b, 1);
	return low_get(&b);
}

__typeof__(1 + 1) typed_by_expression(__typeof__(old_style) *callback)
{
	return callback();
}

int (*pick_callback(int which))(void)
{
	return which ? (int (*)(void))old_style : 0;
}

static __inline__ __attribute__((__always_inline__)) long tail_line(long v) { return v; } long same_line(void) { return tail_line(1); }
