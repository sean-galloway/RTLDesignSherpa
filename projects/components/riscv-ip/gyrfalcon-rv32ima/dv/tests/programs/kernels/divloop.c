/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 sean galloway
 *
 * divloop.c -- a divide per element with independent work around it.
 * Each element divides a data word by a data divisor (no constant the
 * compiler could turn into a multiply) and, independently of the
 * quotient, runs an eight-operation hash step on a second array.  An
 * in-order core holds the pipeline for the divide; an out-of-order core
 * can run the hash past it.
 */
#include "kernel.h"

#define EXPECTED 0xcad336d6u

#define N 256

static uint32_t x[N], d[N], h[N], q[N];

int main(void)
{
    uint32_t s = kernel_seed;
    for (int i = 0; i < N; i++) {
        x[i] = xs32(&s);
        d[i] = (xs32(&s) & 0xFFFF) | 1;
        h[i] = xs32(&s);
    }
    uint32_t acc = 0;
    for (int i = 0; i < N; i++) {
        q[i] = x[i] / d[i];
        uint32_t v = h[i];
        v ^= v << 7;
        v += 0x9E3779B9u;
        v ^= v >> 11;
        v += i;
        v ^= v << 3;
        v ^= v >> 5;
        acc += v;
    }
    uint32_t sum = acc;
    for (int i = 0; i < N; i++)
        sum ^= q[i] + (uint32_t)i;
    return check(sum, EXPECTED);
}
