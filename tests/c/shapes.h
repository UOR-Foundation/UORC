/* SPDX-License-Identifier: MIT OR Apache-2.0 */
/* Plain C written for UORC: the shapes a signature can mention. */
#ifndef SHAPES_H
#define SHAPES_H

#include <stddef.h>
#include <stdint.h>

typedef uint32_t u32;
typedef int8_t s8;

enum colour { RED, GREEN = 5, BLUE };

struct point {
	int x;
	short y;
	unsigned char tag;
};

struct flags {
	unsigned int ready : 1;
	unsigned int level : 3;
	uint64_t stamp;
	struct point origin;
	const char *label;
};

union word {
	u32 whole;
	unsigned char bytes[4];
};

typedef struct {
	long count;
} counter_t;

static inline s8 sign_of(long v)
{
	return (v > 0) - (v < 0);
}

#endif
