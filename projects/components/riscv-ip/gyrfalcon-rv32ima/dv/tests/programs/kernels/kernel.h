/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 sean galloway
 *
 * kernel.h -- shared helpers for the C kernels of test_gyrfalcon_vs_peregrine.
 *
 * Every kernel builds its inputs from xorshift32 (shifts and xors only, so
 * the input build adds no multiply or divide to the measurement), seeded
 * from a volatile word the compiler cannot fold.  main() returns
 * check(result, EXPECTED): 0 on pass, 1 on a wrong result (crt0.S turns
 * that into tohost = 3).  EXPECTED was computed by compiling the same
 * source for the host with -DHOST_PRINT, which prints the result instead.
 */
#ifndef KERNEL_H
#define KERNEL_H

#include <stdint.h>

static volatile uint32_t kernel_seed = 0x2545F491u;

static inline uint32_t xs32(uint32_t *s)
{
    uint32_t x = *s;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *s = x;
    return x;
}

/* A compiler barrier: keeps a loop's stores from being merged with the next. */
#define BARRIER() __asm__ volatile("" ::: "memory")

#ifdef HOST_PRINT
#include <stdio.h>
static inline int check(uint32_t got, uint32_t want)
{
    (void)want;
    printf("0x%08xu\n", got);
    return 0;
}
#else
static inline int check(uint32_t got, uint32_t want)
{
    return got != want;
}
#endif

#endif
