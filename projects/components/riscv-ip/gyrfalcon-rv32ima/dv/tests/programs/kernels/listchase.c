/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 sean galloway
 *
 * listchase.c -- linked-list pointer chase over 512 shuffled nodes.
 * Each load's address is the previous load's data: one serial dependence
 * chain, no ILP to find.  Four passes over the list.
 */
#include "kernel.h"

#define EXPECTED 0x0faa279cu

#define N    512
#define REPS 4

struct node {
    struct node *next;
    uint32_t     val;
};

static struct node nodes[N];
static uint16_t    perm[N];

int main(void)
{
    uint32_t s = kernel_seed;
    for (int i = 0; i < N; i++)
        perm[i] = (uint16_t)i;
    for (int i = 0; i < N; i++) {
        int j = (int)(xs32(&s) & (N - 1));
        uint16_t t = perm[i];
        perm[i] = perm[j];
        perm[j] = t;
    }
    for (int k = 0; k < N; k++) {
        nodes[perm[k]].next = &nodes[perm[(k + 1) & (N - 1)]];
        nodes[perm[k]].val = xs32(&s);
    }
    uint32_t sum = 0;
    for (int r = 0; r < REPS; r++) {
        struct node *p = &nodes[perm[0]];
        for (int k = 0; k < N; k++) {
            sum = (sum << 1 | sum >> 31) + p->val;
            p = p->next;
        }
    }
    return check(sum, EXPECTED);
}
