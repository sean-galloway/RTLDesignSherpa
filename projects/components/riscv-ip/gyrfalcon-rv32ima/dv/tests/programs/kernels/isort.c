/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 sean galloway
 *
 * isort.c -- insertion sort of 128 words.
 * A data-dependent inner loop: each compare decides whether the element
 * moves again (hard-to-predict exits) and each shift is a load and a
 * store to the next word.  The result check is sortedness plus a
 * position-weighted checksum.
 */
#include "kernel.h"

#define EXPECTED 0x11069ca6u

#define N 128

static uint32_t v[N];

int main(void)
{
    uint32_t s = kernel_seed;
    for (int i = 0; i < N; i++)
        v[i] = xs32(&s) & 0xFFFFF;
    for (int i = 1; i < N; i++) {
        uint32_t key = v[i];
        int j = i - 1;
        while (j >= 0 && v[j] > key) {
            v[j + 1] = v[j];
            j--;
        }
        v[j + 1] = key;
    }
    uint32_t sum = 0;
    for (int i = 0; i < N; i++) {
        if (i && v[i - 1] > v[i])
            return 1;
        sum = (sum << 5 | sum >> 27) ^ v[i];
    }
    return check(sum, EXPECTED);
}
