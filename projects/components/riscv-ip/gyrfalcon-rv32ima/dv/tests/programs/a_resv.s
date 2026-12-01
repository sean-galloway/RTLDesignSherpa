# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# a_resv.s -- the reservation across traps and mret (riscv-ip/
# gyrfalcon-rv32ima TASK-001 stage 6, PRD §4.9): any trap and any mret
# clear it, so an SC after one fails.  Self-checked and held to the TB's
# reservation model (check_atomics), not to spike: spike clears its
# reservation only on an SC (and at its hart interleave), so it would
# succeed every SC here that the core must fail.
#
# The handler counts traps (s3) and returns to mepc + 4; test 3's handler
# path takes its own LR before the mret.  Pass: tohost = 1.
# Fail: tohost = (gp << 1) | 1.
#
#   1  LR; SC succeeds (the control: no trap between)
#   2  LR; ecall; SC fails, the word unchanged
#   3  LR; an illegal instruction; SC fails
#   4  LR; a misaligned load; SC fails
#   5  the handler takes an LR on the word and returns (mret); the SC after
#      it fails: mret cleared the handler's reservation
#   6  after the failures, LR; SC succeeds again
#   7  the trap itself clears it, not only the mret that returns: LR, then
#      ecall, and the handler's SC on the word (before its mret) fails

        .section .text
        .globl _start
_start:
        la      t0, handler
        csrw    mtvec, t0
        li      s3, 0
        li      s5, 0                   # test 5's handler LR, armed by the main code
        la      s0, buf
        li      t0, 100
        sw      t0, 0(s0)

# Test 1: control
        li      gp, 1
        lr.w    t0, (s0)
        addi    t0, t0, 1
        sc.w    t1, t0, (s0)            # 101
        bnez    t1, fail

# Test 2: ecall between
        li      gp, 2
        lr.w    t0, (s0)
        ecall
        addi    t0, t0, 1
        sc.w    t1, t0, (s0)
        li      t5, 1
        bne     t1, t5, fail
        lw      t4, 0(s0)
        li      t5, 101
        bne     t4, t5, fail

# Test 3: an illegal instruction between
        li      gp, 3
        lr.w    t0, (s0)
        .word   0
        sc.w    t1, t0, (s0)
        li      t5, 1
        bne     t1, t5, fail

# Test 4: a misaligned load between
        li      gp, 4
        lr.w    t0, (s0)
        lw      t2, 1(s0)
        sc.w    t1, t0, (s0)
        li      t5, 1
        bne     t1, t5, fail

# Test 5: the handler's LR, then its mret
        li      gp, 5
        li      s5, 1
        ecall                           # the handler: lr.w on buf, mret
        li      t0, 55
        sc.w    t1, t0, (s0)
        li      t5, 1
        bne     t1, t5, fail
        lw      t4, 0(s0)
        li      t5, 101
        bne     t4, t5, fail

# Test 6: and LR / SC works again
        li      gp, 6
        lr.w    t0, (s0)
        addi    t0, t0, 1
        sc.w    t1, t0, (s0)
        bnez    t1, fail
        lw      t4, 0(s0)
        li      t5, 102
        bne     t4, t5, fail
        li      t5, 4
        bne     s3, t5, fail

# Test 7: the handler's SC, before its mret
        li      gp, 7
        li      s6, 0x55
        lr.w    t0, (s0)
        li      s5, 2
        ecall                           # the handler: sc.w s6, x0, (s0)
        li      t5, 1
        bne     s6, t5, fail
        lw      t4, 0(s0)
        li      t5, 102
        bne     t4, t5, fail

        li      t1, 1
        j       report
fail:
        slli    t1, gp, 1
        ori     t1, t1, 1
report:
        la      t0, tohost
1:      sw      t1, 0(t0)
        j       1b

# The handler owns t6 (saved in mscratch) and a1.
        .align 2
handler:
        csrrw   t6, mscratch, t6
        addi    s3, s3, 1
        li      a1, 1
        beq     s5, a1, 1f
        li      a1, 2
        beq     s5, a1, 3f
        j       2f
1:      li      s5, 0
        lr.w    a1, (s0)                # test 5: reserve, then mret
        j       2f
3:      li      s5, 0
        sc.w    s6, x0, (s0)            # test 7: the trap cleared it: fails
2:      csrr    a1, mepc
        addi    a1, a1, 4
        csrw    mepc, a1
        csrrw   t6, mscratch, t6
        mret

        .section .data
        .align 3
        .globl tohost
tohost: .dword 0
        .globl fromhost
fromhost: .dword 0
        .align 4
buf:    .space  16
