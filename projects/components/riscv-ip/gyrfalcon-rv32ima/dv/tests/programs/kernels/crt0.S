# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# crt0.S -- startup for the C kernels of test_gyrfalcon_vs_peregrine.
#
# The same pass/fail convention as the directed .s programs and the
# predictor streams: tohost = 1 on pass, (code << 1) | 1 on failure.
# main() returns 0 on pass and 1 when its result is wrong (tohost = 3);
# any trap is a failure with code 2 (tohost = 5).  The store to tohost
# is the end of the run (the TB watches for it; spike exits on it).

        .section .text.init
        .globl _start
_start:
        la      t0, trap
        csrw    mtvec, t0
        la      sp, _stack_top
        call    main
        bnez    a0, fail
        li      t0, 1
        la      t1, tohost
        sw      t0, 0(t1)
1:      j       1b

trap:
        li      a0, 2
fail:
        slli    t0, a0, 1
        ori     t0, t0, 1
        la      t1, tohost
        sw      t0, 0(t1)
1:      j       1b

        .section .tohost, "aw", @progbits
        .balign 64
        .globl tohost
tohost: .word   0
        .word   0
        .globl fromhost
fromhost: .word 0
        .word   0
