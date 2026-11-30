# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# mem_basic.s -- gyrfalcon memory directed test (TASK-001 stage 1, PRD §5).
#
# Pass: tohost = 1.  Fail: tohost = (gp << 1) | 1, gp = the test number.
# Any trap is a failure (mtvec = fail).
#
#   1  store-to-load forwarding: a load right behind a store to the same
#      bytes takes the store's data from the buffer (word, half, byte, and
#      a byte load inside a word store).
#   2  the youngest store wins: three stores to one word, then a load.
#   3  partial overlap: a byte store, then a word load over it; the load
#      waits for the store to drain and sees the merged word.
#   4  a load behind a store whose address is not known yet (it comes from
#      a two-load pointer chase, so the younger load's own operands are
#      ready first): the younger load must not issue first.  Aliasing and
#      non-aliasing cases.
#   5  store buffer full: twelve stores in a row (eight entries), then
#      every one read back.
#   6  fence: stores, fence, loads.
#   7  a store on a wrong path never reaches memory: a store behind a
#      mispredicted (taken) branch is squashed.

        .section .text
        .globl _start
_start:
        la      t0, fail
        csrw    mtvec, t0
        la      s0, buf

# Test 1: forwarding
        li      gp, 1
        li      t0, 0x12345678
        sw      t0, 0(s0)
        lw      t1, 0(s0)
        bne     t1, t0, fail
        li      t0, 0xffff8001
        sh      t0, 4(s0)
        lh      t1, 4(s0)
        bne     t1, t0, fail
        li      t0, 0x7f
        sb      t0, 7(s0)
        lbu     t1, 7(s0)
        bne     t1, t0, fail
        li      t0, 0xa1b2c3d4
        sw      t0, 8(s0)
        lbu     t1, 9(s0)
        li      t2, 0xc3
        bne     t1, t2, fail
        lh      t1, 10(s0)
        li      t2, 0xffffa1b2
        bne     t1, t2, fail

# Test 2: youngest store wins
        li      gp, 2
        li      t0, 1
        sw      t0, 12(s0)
        li      t0, 2
        sw      t0, 12(s0)
        li      t0, 3
        sw      t0, 12(s0)
        lw      t1, 12(s0)
        li      t2, 3
        bne     t1, t2, fail

# Test 3: partial overlap
        li      gp, 3
        li      t0, 0x11223344
        sw      t0, 16(s0)
        fence                     # drain it: memory holds the word
        li      t0, 0xee
        sb      t0, 17(s0)
        lw      t1, 16(s0)        # overlaps the byte store partially
        li      t2, 0x1122ee44
        bne     t1, t2, fail
        li      t0, 0x5566
        sh      t0, 18(s0)
        lw      t1, 16(s0)        # partial again (half of the word)
        li      t2, 0x5566ee44
        bne     t1, t2, fail

# Test 4: a load behind an unknown store address
        li      gp, 4
        la      t0, pptr
        li      t3, 0xcafe
        lw      a0, 0(t0)         # a0 = &ptr
        lw      a0, 0(a0)         # a0 = &buf[24]: two dependent loads, slow
        sw      t3, 0(a0)         # store address depends on the chase
        lw      t4, 24(s0)        # same address: ready long before the
        bne     t4, t3, fail      # store's address, must still see 0xcafe
        li      t3, 0xbeef
        lw      a0, 0(t0)
        lw      a0, 0(a0)
        sw      t3, 0(a0)
        lw      t4, 28(s0)        # different address: must see the old 0x55
        li      t2, 0x55
        bne     t4, t2, fail
        lw      t4, 24(s0)
        bne     t4, t3, fail

# Test 5: store buffer full
        li      gp, 5
        addi    s1, s0, 32
        li      t0, 100
        sw      t0, 0(s1)
        addi    t0, t0, 1
        sw      t0, 4(s1)
        addi    t0, t0, 1
        sw      t0, 8(s1)
        addi    t0, t0, 1
        sw      t0, 12(s1)
        addi    t0, t0, 1
        sw      t0, 16(s1)
        addi    t0, t0, 1
        sw      t0, 20(s1)
        addi    t0, t0, 1
        sw      t0, 24(s1)
        addi    t0, t0, 1
        sw      t0, 28(s1)
        addi    t0, t0, 1
        sw      t0, 32(s1)
        addi    t0, t0, 1
        sw      t0, 36(s1)
        addi    t0, t0, 1
        sw      t0, 40(s1)
        addi    t0, t0, 1
        sw      t0, 44(s1)
        li      t2, 100
        li      t3, 12
        mv      t4, s1
1:      lw      t1, 0(t4)
        bne     t1, t2, fail
        addi    t2, t2, 1
        addi    t4, t4, 4
        addi    t3, t3, -1
        bnez    t3, 1b

# Test 6: fence
        li      gp, 6
        li      t0, 0x600
        sw      t0, 80(s0)
        sh      t0, 84(s0)
        fence
        lw      t1, 80(s0)
        bne     t1, t0, fail
        lhu     t1, 84(s0)
        bne     t1, t0, fail

# Test 7: a wrong-path store is squashed
        li      gp, 7
        li      t0, 0x77
        sw      t0, 88(s0)
        fence
        lw      t1, 88(s0)        # slow source, so the wrong path has time
        bnez    t1, 2f            # taken: predicted not taken, mispredicts
        li      t0, 0xbad
        sw      t0, 88(s0)        # wrong path
        sw      t0, 92(s0)        # wrong path
2:      lw      t2, 88(s0)
        li      t3, 0x77
        bne     t2, t3, fail
        lw      t2, 92(s0)
        bnez    t2, fail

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
buf:
        .word   0, 0, 0, 0, 0, 0, 0x0, 0x55
        .word   0, 0, 0, 0, 0, 0, 0, 0
        .word   0, 0, 0, 0, 0, 0, 0, 0
        .word   0, 0, 0, 0, 0, 0, 0, 0
ptr:
        .word   buf + 24
pptr:
        .word   ptr
        .balign 64
        .globl tohost
tohost: .word   0
        .word   0
        .globl fromhost
fromhost: .word 0
        .word   0
