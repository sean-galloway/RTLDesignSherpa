/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 sean galloway
 *
 * matmul.c -- integer matrix multiply, C = A * B, 16 x 16 words.
 * 4096 multiplies, each feeding an add chain per output element: the
 * multiply-latency kernel (peregrine's default MUL_DSP = 0 multiplies in
 * 33 cycles; gyrfalcon's default multiplier is pipelined).
 */
#include "kernel.h"

#define EXPECTED 0x4ece7a0du

#define N 16

static uint32_t A[N][N], B[N][N], C[N][N];

int main(void)
{
    uint32_t s = kernel_seed;
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++) {
            A[i][j] = xs32(&s) & 0xFFFF;
            B[i][j] = xs32(&s) & 0xFFFF;
        }
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++) {
            uint32_t acc = 0;
            for (int k = 0; k < N; k++)
                acc += A[i][k] * B[k][j];
            C[i][j] = acc;
        }
    uint32_t sum = 0;
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            sum = (sum << 1 | sum >> 31) ^ C[i][j];
    return check(sum, EXPECTED);
}
