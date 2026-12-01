# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# m_basic.s -- gyrfalcon M-unit directed test (TASK-001 stage 2, PRD §5).
#
# Pass: tohost = 1.  Fail: tohost = (gp << 1) | 1, gp = the test number.
# Any trap is a failure (mtvec = fail).
#
#   1  independent work past a busy divide: a divide, then multiplies,
#      loads and ALU ops that do not depend on it; they execute (and
#      complete) while the divider runs, and every result is checked.
#   2  back-to-back independent multiplies: one enters the pipelined
#      multiplier every cycle (MUL_DSP = 1).
#   3  the CDB0 collision sweep: a divide, then a chain of dependent
#      multiplies swept in length and offset, so that some multiply's
#      product reaches CDB0 in the cycle the divider's result is done;
#      the multiplier wins, the divider's result waits a cycle.  Losing
#      the divider's result there hangs the divide.
#   4  a divide on a path that a mispredicted branch discards: the
#      recovery (the flush under FLUSH_RESTART, the restore under
#      CKPT_RESTORE) cancels the busy divider.
#   5  M ops writing x0 and divide early-outs (by zero, overflow).

        .section .text
        .globl _start
_start:
        la      t0, fail
        csrw    mtvec, t0
        la      s0, data

# Test 1: independent work past a busy divide
        li      gp, 1
        li      a0, 1000003
        li      a1, 7
        div     s1, a0, a1          # 142857, ~33 cycles
        li      t1, 300
        li      t2, 11
        mul     t3, t1, t2          # 3300
        lw      t4, 0(s0)           # 0x11
        addi    t5, t4, 1           # 0x12
        mulh    t6, t1, t2          # 0
        add     a2, t3, t5          # 3318
        lw      a3, 4(s0)           # 0x1
        add     a4, a2, a3          # 3319
        li      a5, 142857
        bne     s1, a5, fail
        li      a5, 3319
        bne     a4, a5, fail
        bnez    t6, fail

# Test 2: back-to-back independent multiplies
        li      gp, 2
        li      t1, 3
        li      t2, 5
        li      t3, 7
        li      t4, 9
        mul     a0, t1, t2          # 15
        mul     a1, t2, t3          # 35
        mul     a2, t3, t4          # 63
        mul     a3, t4, t1          # 27
        mulhu   a4, t4, t1          # 0
        mul     a5, t1, t1          # 9
        add     a6, a0, a1
        add     a6, a6, a2
        add     a6, a6, a3
        add     a6, a6, a5          # 149
        li      a7, 149
        bne     a6, a7, fail
        bnez    a4, fail

# Test 3: the CDB0 collision sweep.  A divide, then a chain of K dependent
# multiplies (2 cycles each in the pipelined multiplier) after an offset of
# 0 or 1 instructions; K = 12 .. 17 with both offsets moves the last
# product across the cycle the divide's result is done, one cycle a step,
# while the ROB stays well short of full.
        .macro  collide k, off
        li      gp, 3
        li      a0, 1000003
        li      a1, 7
        li      t3, 1
        li      t0, 1
        div     s1, a0, a1
        .rept   \off
        addi    t5, t3, 0
        .endr
        .rept   \k
        mul     t0, t0, t3
        .endr
        li      a2, 142857
        bne     s1, a2, fail
        li      a3, 1
        bne     t0, a3, fail
        .endm
        collide 12, 0
        collide 12, 1
        collide 13, 0
        collide 13, 1
        collide 14, 0
        collide 14, 1
        collide 15, 0
        collide 15, 1
        collide 16, 0
        collide 16, 1
        collide 17, 0
        collide 17, 1

# Test 4: a divide on a mispredicted path (first pass: the BTB misses, so
# the branch is predicted not taken)
        li      gp, 4
        li      s3, 0
        li      a0, 1000003
        li      a1, 7
        # A CSR read serializes (G17): everything older has left, so the
        # divider is idle and the wrong-path divide starts at once.  The
        # branch then waits on a load and an ALU chain, so it resolves
        # (and, under CKPT_RESTORE, restores) while that divide is busy.
        csrr    t2, mscratch
        lw      t1, 4(s0)           # 1
        addi    t1, t1, 1
        addi    t1, t1, 1
        addi    t1, t1, 1
        addi    t1, t1, 1
        addi    t1, t1, 1
        addi    t1, t1, 1
        addi    t1, t1, -6
        bnez    t1, 1f              # taken: the divide below is wrong path
        div     s3, a0, a1
        div     s3, s3, a1
1:      bnez    s3, fail

# Test 5: x0 destinations and early-outs
        li      gp, 5
        li      a0, 1000003
        li      a1, 7
        div     zero, a0, a1
        mul     zero, a0, a1
        bnez    zero, fail
        div     a2, a0, zero        # -1
        li      a3, -1
        bne     a2, a3, fail
        rem     a2, a0, zero        # a0
        bne     a2, a0, fail
        li      a4, 0x80000000
        div     a2, a4, a3          # overflow: 0x80000000
        bne     a2, a4, fail
        rem     a2, a4, a3          # 0
        bnez    a2, fail

pass:
        li      t0, 1
        la      t1, tohost
        sw      t0, 0(t1)
1:      j       1b

fail:
        slli    t0, gp, 1
        ori     t0, t0, 1
        la      t1, tohost
        sw      t0, 0(t1)
1:      j       1b

        .section .data
        .balign 64
data:
        .word   0x11, 0x1, 0, 0, 0, 0, 0, 0
        .balign 64
        .globl tohost
tohost: .word   0
        .word   0
        .globl fromhost
fromhost: .word 0
