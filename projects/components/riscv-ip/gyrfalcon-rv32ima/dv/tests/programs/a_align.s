# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# a_align.s -- gyrfalcon-A's misaligned and illegal A ops (riscv-ip/gyrfalcon-rv32ima
# TASK-001 stage 6, PRD §3: a misaligned LR / SC / AMO traps, never
# emulated).  An LR is a load for trap purposes (load address misaligned,
# cause 4), an SC or AMO a store (store/AMO address misaligned, cause 6);
# mtval is the address, rd and memory are untouched.  Locked against spike,
# which takes the same traps.  No SC follows a trap here: spike keeps the
# reservation across a trap, the core does not (a_resv.s).
#
# The handler logs {mcause, mepc, mtval} at `log` (s3 counts entries) and
# returns to mepc + 4.  Pass: tohost = 1.  Fail: tohost = (gp << 1) | 1.
#
#   1  lr.w at +2
#   2  sc.w at +1, the reservation held (an LR on the aligned word first)
#   3  amoadd.w at +3, amoswap.w at +2, amomaxu.w at +1
#   4  after the faults, an aligned AMO and LR work
#   5  illegal A encodings (cause 2, mtval the word): an LR with rs2 != 0,
#      a doubleword AMO (funct3 011, RV64 only), amocas.w (Zacas, not in
#      gyrfalcon-A) and a reserved funct5; rd untouched

        .equ    C_ILL,    2
        .equ    C_LALIGN, 4
        .equ    C_SALIGN, 6

# CHECK cause, label, tval-register: the last log entry is
# {cause, address of label, tval}, and it is entry number s4.
        .macro  CHECK cause, epc, tval
        addi    s4, s4, 1
        bne     s3, s4, fail
        addi    t0, s2, -12
        lw      t6, 0(t0)
        li      t5, \cause
        bne     t6, t5, fail
        lw      t6, 4(t0)
        la      t5, \epc
        bne     t6, t5, fail
        lw      t6, 8(t0)
        bne     t6, \tval, fail
        .endm

        .section .text
        .globl _start
_start:
        la      t0, handler
        csrw    mtvec, t0
        la      s2, log
        li      s3, 0
        li      s4, 0
        la      s0, buf
        li      t0, 0x11223344
        sw      t0, 0(s0)

# Test 1: lr.w misaligned: cause 4, rd unchanged
        li      gp, 1
        addi    t1, s0, 2
        li      a2, 0x5A5A
t1_lr:  lr.w    a2, (t1)
        CHECK   C_LALIGN, t1_lr, t1
        li      t5, 0x5A5A
        bne     a2, t5, fail

# Test 2: sc.w misaligned with the reservation held: cause 6, no write
        li      gp, 2
        lr.w    t0, (s0)
        addi    t1, s0, 1
        li      a2, 0x6B6B
        li      t2, 0x77
t2_sc:  sc.w    a2, t2, (t1)
        CHECK   C_SALIGN, t2_sc, t1
        li      t5, 0x6B6B
        bne     a2, t5, fail
        lw      t4, 0(s0)
        li      t5, 0x11223344
        bne     t4, t5, fail

# Test 3: misaligned AMOs: cause 6, rd and memory unchanged
        li      gp, 3
        li      t2, 1
        li      a2, 0x7C7C
        addi    t1, s0, 3
t3_a:   amoadd.w a2, t2, (t1)
        CHECK   C_SALIGN, t3_a, t1
        addi    t1, s0, 2
t3_b:   amoswap.w a2, t2, (t1)
        CHECK   C_SALIGN, t3_b, t1
        addi    t1, s0, 1
t3_c:   amomaxu.w a2, t2, (t1)
        CHECK   C_SALIGN, t3_c, t1
        li      t5, 0x7C7C
        bne     a2, t5, fail
        lw      t4, 0(s0)
        li      t5, 0x11223344
        bne     t4, t5, fail

# Test 4: aligned A ops still work
        li      gp, 4
        li      t2, 0x10
        amoadd.w a2, t2, (s0)
        li      t5, 0x11223344
        bne     a2, t5, fail
        lr.w    a3, (s0)
        li      t5, 0x11223354
        bne     a3, t5, fail
        li      t5, 5                   # 1 + 1 + 3 traps
        bne     s3, t5, fail

# Test 5: illegal A encodings (t1 = x6, t2 = x7, rd = a2 = x12)
        li      gp, 5
        mv      t1, s0
        li      a2, 0x2D2D
        li      a3, 0x1073262F
t5_a:   .word   0x1073262F              # lr.w a2, (t1) with rs2 = t2
        CHECK   C_ILL, t5_a, a3
        li      a3, 0x0073362F
t5_b:   .word   0x0073362F              # amoadd.d a2, t2, (t1)
        CHECK   C_ILL, t5_b, a3
        li      a3, 0x2873262F
t5_c:   .word   0x2873262F              # amocas.w a2, t2, (t1)
        CHECK   C_ILL, t5_c, a3
        li      a3, 0x3873262F
t5_d:   .word   0x3873262F              # funct5 00111: reserved
        CHECK   C_ILL, t5_d, a3
        li      t5, 0x2D2D
        bne     a2, t5, fail

        li      t1, 1
        j       report
fail:
        slli    t1, gp, 1
        ori     t1, t1, 1
report:
        la      t0, tohost
1:      sw      t1, 0(t0)
        j       1b

# The handler owns t0 (saved in mscratch), a0 and a1.
        .align 2
handler:
        csrrw   t0, mscratch, t0
        csrr    a0, mcause
        sw      a0, 0(s2)
        csrr    a1, mepc
        sw      a1, 4(s2)
        csrr    a0, mtval
        sw      a0, 8(s2)
        addi    s2, s2, 12
        addi    s3, s3, 1
        addi    a1, a1, 4
        csrw    mepc, a1
        csrrw   t0, mscratch, t0
        mret

        .section .data
        .align 3
        .globl tohost
tohost: .dword 0
        .globl fromhost
fromhost: .dword 0
        .align 4
buf:    .space  16
log:    .space  12 * 16
