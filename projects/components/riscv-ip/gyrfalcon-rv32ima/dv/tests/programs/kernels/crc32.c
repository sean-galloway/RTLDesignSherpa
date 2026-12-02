/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 sean galloway
 *
 * crc32.c -- bitwise CRC-32 (reflected, polynomial 0xEDB88320) over 512 bytes.
 * Eight dependent shift/xor steps per byte on one register: a long
 * serial ALU chain.  Built with -fno-optimize-crc (GCC 15 would turn the
 * loop into a table lookup); at -O2 the bit step compiles branch-free
 * (slli/srai/and/srli/xor), so the chain is ALU latency, not branches.
 */
#include "kernel.h"

#define EXPECTED 0xc6c4bc40u

#define N 512

static uint8_t buf[N];

int main(void)
{
    uint32_t s = kernel_seed;
    for (int i = 0; i < N; i++)
        buf[i] = (uint8_t)xs32(&s);
    BARRIER();
    uint32_t crc = 0xFFFFFFFFu;
    for (int i = 0; i < N; i++) {
        crc ^= buf[i];
        for (int b = 0; b < 8; b++) {
            if (crc & 1)
                crc = (crc >> 1) ^ 0xEDB88320u;
            else
                crc >>= 1;
        }
    }
    return check(~crc, EXPECTED);
}
