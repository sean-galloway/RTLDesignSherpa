/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 sean galloway
 *
 * vadd.c -- vector add, c[i] = a[i] + b[i] over 512 words, four passes.
 * Every element is independent: the ILP-rich end of the set.  A load,
 * a load, an add and a store per element, no dependence between
 * elements except through the loop counter.
 */
#include "kernel.h"

#define EXPECTED 0x438fa138u

#define N    512
#define REPS 4

static uint32_t a[N], b[N], c[N];

int main(void)
{
    uint32_t s = kernel_seed;
    for (int i = 0; i < N; i++) {
        a[i] = xs32(&s);
        b[i] = xs32(&s);
    }
    for (int r = 0; r < REPS; r++) {
        BARRIER();
        for (int i = 0; i < N; i++)
            c[i] = a[i] + b[i] + (uint32_t)r;
        BARRIER();
    }
    uint32_t sum = 0;
    for (int i = 0; i < N; i++)
        sum ^= c[i] + (uint32_t)i;
    return check(sum, EXPECTED);
}
