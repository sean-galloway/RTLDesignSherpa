# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# rename_basic.s -- gyrfalcon rename directed test (TASK-001 stage 1, PRD §5).
#
# Each test computes values whose correct result depends on renaming being
# right, then checks them; a wrong value branches to fail.  Pass: tohost = 1.
# Fail: tohost = (gp << 1) | 1, gp = the test number.  Any trap is a failure
# (mtvec = fail).
#
#   1  WAW: one register written many times back to back; the last write
#      wins, and readers between the writes see the write before them.
#   2  WAR: a reader of t1 dispatched before t1 is overwritten still sees
#      the old value, even when the overwrite executes first.
#   3  x0 as a destination: ALU, LUI, AUIPC, load and JAL writes to x0 are
#      discarded and x0 still reads 0.
#   4  a long dependent chain interleaved with independent work: the
#      independent results land out of order, the chain's in order.
#   5  free-list exhaustion at the sizing invariant: a load at the head
#      waits (partial overlap with a store the buffer cannot drain while
#      the loads behind it keep the data port busy), the ROB fills with
#      instructions that all write a register, and the free list empties
#      exactly when the ROB is full.  Then everything drains and the 31
#      results are checked.  (The TB counts the cycles with the ROB full
#      and the free list empty; this test is what must make them nonzero.)
#      It runs twice (mscratch counts): on the cached build (stage 5) the
#      first pass fetches through a cold I$, a line refill every 16
#      instructions, so the filler loads arrive too slowly to keep the port
#      busy and the store drains before the ROB fills; the second pass runs
#      from warm caches, as the cacheless build always does.

        .section .text
        .globl _start
_start:
        la      t0, fail
        csrw    mtvec, t0

# Test 1: WAW
        li      gp, 1
        li      t0, 1
        addi    t1, t0, 0        # t1 = 1 (reads the first t0)
        li      t0, 2
        addi    t2, t0, 0        # t2 = 2
        li      t0, 3
        li      t0, 4
        li      t0, 5
        addi    t3, t0, 0        # t3 = 5
        li      a0, 1
        bne     t1, a0, fail
        li      a0, 2
        bne     t2, a0, fail
        li      a0, 5
        bne     t3, a0, fail
        bne     t0, a0, fail

# Test 2: WAR.  t1's reader waits on a load (slow source), the overwrite of
# t1 is independent and executes first.
        li      gp, 2
        la      s0, data
        li      t1, 77
        lw      t4, 0(s0)        # t4 = 0x11 (data[0])
        add     t2, t4, t1       # waits for the load; must read t1 = 77
        li      t1, 5            # overwrites t1 (executes before the add)
        li      a0, 0x11 + 77
        bne     t2, a0, fail
        li      a0, 5
        bne     t1, a0, fail

# Test 3: x0 as a destination
        li      gp, 3
        addi    x0, x0, 5
        lui     x0, 0x12345
        auipc   x0, 1
        lw      x0, 0(s0)
        jal     x0, 1f
        j       fail
1:      add     t3, x0, x0
        bnez    t3, fail
        addi    t3, x0, 9
        li      a0, 9
        bne     t3, a0, fail

# Test 4: a dependent chain (a1) interleaved with independent writes
        li      gp, 4
        lw      a1, 4(s0)        # a1 = 1 (slow head of the chain)
        li      s1, 100
        addi    a1, a1, 1
        li      s2, 200
        addi    a1, a1, 1
        li      s3, 300
        addi    a1, a1, 1
        li      s4, 400
        addi    a1, a1, 1
        li      s5, 500
        add     a1, a1, s1       # 5 + 100
        add     a1, a1, s5       # + 500
        li      a0, 605
        bne     a1, a0, fail
        add     t0, s2, s3
        add     t0, t0, s4
        li      a0, 900
        bne     t0, a0, fail

# Test 5: free-list exhaustion (twice)
        li      gp, 5
        li      t0, 2
        csrw    mscratch, t0
t5_pass:
        la      s0, data
        addi    s6, s0, 64       # a different line for the filler loads
        li      t0, 0x5a
        sb      t0, 8(s0)        # byte store ...
        lw      t1, 8(s0)        # ... the head load overlaps it partially
        lw      a2,  0(s6)
        lw      a3,  4(s6)
        lw      a4,  8(s6)
        lw      a5, 12(s6)
        lw      a6, 16(s6)
        lw      a7, 20(s6)
        lw      s1, 24(s6)
        lw      s2, 28(s6)
        lw      s3, 32(s6)
        lw      s4, 36(s6)
        lw      s5, 40(s6)
        lw      s7, 44(s6)
        lw      s8, 48(s6)
        lw      s9, 52(s6)
        lw      s10, 56(s6)
        lw      s11, 60(s6)
        lw      t3, 0(s6)
        lw      t4, 4(s6)
        lw      t5, 8(s6)
        lw      t6, 12(s6)
        lw      a0, 16(s6)
        lw      a1, 20(s6)
        lw      tp, 24(s6)
        lw      ra, 28(s6)
        lw      a2, 32(s6)
        lw      a3, 36(s6)
        lw      a4, 40(s6)
        lw      a5, 44(s6)
        lw      a6, 48(s6)
        lw      a7, 52(s6)
        lw      s1, 56(s6)
        lw      s2, 60(s6)
        lw      s3, 0(s6)
        lw      s4, 4(s6)
        # the head load saw the byte store merged into the old word
        li      t2, 0xaabbcc5a
        bne     t1, t2, fail
        # the last writes of each register (fill[i] = 0x1000 + 4*i)
        li      t2, 0x1000 + 32
        bne     a2, t2, fail
        li      t2, 0x1000 + 52
        bne     a7, t2, fail
        li      t2, 0x1000 + 56
        bne     s1, t2, fail
        li      t2, 0x1000 + 4
        bne     s4, t2, fail
        li      t2, 0x1000 + 60
        bne     s11, t2, fail
        li      t2, 0x1000 + 28
        bne     ra, t2, fail
        li      t2, 0x1000 + 24
        bne     tp, t2, fail
        csrr    t2, mscratch
        addi    t2, t2, -1
        csrw    mscratch, t2
        bnez    t2, t5_pass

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
        .word   0x11, 0x1, 0xaabbccdd, 0, 0, 0, 0, 0
        .word   0, 0, 0, 0, 0, 0, 0, 0
fill:
        .word   0x1000, 0x1004, 0x1008, 0x100c, 0x1010, 0x1014, 0x1018, 0x101c
        .word   0x1020, 0x1024, 0x1028, 0x102c, 0x1030, 0x1034, 0x1038, 0x103c
        .balign 64
        .globl tohost
tohost: .word   0
        .word   0
        .globl fromhost
fromhost: .word 0
        .word   0
