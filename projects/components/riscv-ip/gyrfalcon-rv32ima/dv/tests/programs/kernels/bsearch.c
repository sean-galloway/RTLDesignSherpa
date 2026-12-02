/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 sean galloway
 *
 * bsearch.c -- binary search: 256 random keys in a sorted array of 1024.
 * Each step's branch depends on a just-loaded word and goes either way
 * about half the time: the mispredict-heavy kernel.
 */
#include "kernel.h"

#define EXPECTED 0x03ff4641u

#define N    1024
#define KEYS 256

static uint32_t v[N];

int main(void)
{
    uint32_t s = kernel_seed;
    uint32_t t = 0;
    for (int i = 0; i < N; i++) {
        t += 1 + (xs32(&s) & 7);
        v[i] = t;
    }
    uint32_t found = 0, sum = 0;
    for (int k = 0; k < KEYS; k++) {
        uint32_t key = xs32(&s) & 0x1FFF;   /* past the end at times: a miss */
        int lo = 0, hi = N - 1;
        while (lo <= hi) {
            int mid = (lo + hi) >> 1;
            uint32_t m = v[mid];
            if (m == key) {
                found++;
                sum += (uint32_t)mid;
                break;
            }
            if (m < key)
                lo = mid + 1;
            else
                hi = mid - 1;
        }
        sum ^= (uint32_t)lo << 16;
    }
    return check(sum + found, EXPECTED);
}
