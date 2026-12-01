# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# a_irq.s -- interrupts against A ops (riscv-ip/gyrfalcon-rv32ima TASK-001
# stage 6, PRD §4.9, on the cached build).  Once the head A unit has started
# an A op its accesses cannot be undone, so the core takes no interrupt
# until it commits: an AMO interrupted after its read or write and
# re-executed would apply twice.  An interrupt between an LR and its SC
# clears the reservation, so the SC fails and the loop retries.  The TB
# raises the timer pin while the A unit is busy and right after an LR
# retires (test_gyrfalcon_sys._AAim), on cacheable words and on the
# uncached window (whose reads the TB also counts: one per retired read).
#
# The handler counts (s3) and stores to irq_ack, which drops the pin.
# Pass: tohost = 1.  Fail: tohost = (gp << 1) | 1.
#
#   1  64 amoadd.w on a cacheable word: exactly 64
#   2  64 amoadd.w on an uncached word: exactly 64
#   3  an LR / SC increment loop on a cacheable word, 64 times: exactly 64
#   4  the same on an uncached word
#   5  at least 8 interrupts landed

        .equ    UC,     0x10000200      # the uncached window (TB memory)
        .equ    N,      64

        .section .text
        .globl _start
_start:
        la      t0, handler
        csrw    mtvec, t0
        li      s3, 0
        li      t0, 0x80                # MTIE
        csrw    mie, t0
        la      s0, cnt
        li      s1, UC
        sw      x0, 0(s0)
        sw      x0, 4(s0)
        sw      x0, 0(s1)
        sw      x0, 4(s1)
        csrsi   mstatus, 8

# Test 1: AMOs, cacheable
        li      gp, 1
        li      t1, 1
        li      t2, N
1:      amoadd.w x0, t1, (s0)
        addi    t2, t2, -1
        bnez    t2, 1b
        lw      t4, 0(s0)
        li      t5, N
        bne     t4, t5, fail

# Test 2: AMOs, uncached
        li      gp, 2
        li      t2, N
2:      amoadd.w t3, t1, (s1)
        addi    t2, t2, -1
        bnez    t2, 2b
        lw      t4, 0(s1)
        li      t5, N
        bne     t4, t5, fail

# Test 3: LR / SC, cacheable
        li      gp, 3
        addi    a0, s0, 4
        li      t2, N
3:      lr.w    t3, (a0)
        addi    t3, t3, 1
        sc.w    t4, t3, (a0)
        bnez    t4, 3b
        addi    t2, t2, -1
        bnez    t2, 3b
        lw      t4, 0(a0)
        li      t5, N
        bne     t4, t5, fail

# Test 4: LR / SC, uncached
        li      gp, 4
        addi    a0, s1, 4
        li      t2, N
4:      lr.w    t3, (a0)
        addi    t3, t3, 1
        sc.w    t4, t3, (a0)
        bnez    t4, 4b
        addi    t2, t2, -1
        bnez    t2, 4b
        lw      t4, 0(a0)
        li      t5, N
        bne     t4, t5, fail

# Test 5: the interrupts landed
        li      gp, 5
        csrci   mstatus, 8
        li      t5, 8
        blt     s3, t5, fail

        li      t1, 1
        j       report
fail:
        csrci   mstatus, 8
        slli    t1, gp, 1
        ori     t1, t1, 1
report:
        la      t0, tohost
5:      sw      t1, 0(t0)
        j       5b

# The handler owns t0 through mscratch.
        .align 2
handler:
        csrrw   t0, mscratch, t0
        addi    s3, s3, 1
        la      t0, irq_ack
        sw      x0, 0(t0)
        csrrw   t0, mscratch, t0
        mret

        .section .data
        .align 3
        .globl tohost
tohost: .dword 0
        .globl fromhost
fromhost: .dword 0
        .align 4
cnt:    .word 0, 0
        .align 4
        .globl irq_ack
irq_ack: .word 0
