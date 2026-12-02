/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 sean galloway
 *
 * bytecopy.c -- byte-wise memcpy and a string scan.
 * Copies 2048 bytes one byte at a time, then finds each string's
 * terminator with a byte loop (strlen) over the copy.  Byte loads and
 * stores, a short loop-carried pointer chain.
 */
#include "kernel.h"

#define EXPECTED 0xdb8a566fu

#define N 2048

static uint8_t src[N], dst[N];

int main(void)
{
    uint32_t s = kernel_seed;
    for (int i = 0; i < N; i++) {
        uint8_t v = (uint8_t)xs32(&s);
        /* a terminator about every 32 bytes */
        src[i] = (v & 0x1F) == 0 ? 0 : (uint8_t)(v | 1);
    }
    src[N - 1] = 0;
    BARRIER();
    for (int i = 0; i < N; i++)
        dst[i] = src[i];
    BARRIER();
    uint32_t sum = 0;
    const uint8_t *p = dst;
    const uint8_t *end = dst + N;
    while (p < end) {
        const uint8_t *q = p;
        while (*q)
            q++;
        sum = (sum << 3 | sum >> 29) + (uint32_t)(q - p);
        p = q + 1;
    }
    return check(sum, EXPECTED);
}
