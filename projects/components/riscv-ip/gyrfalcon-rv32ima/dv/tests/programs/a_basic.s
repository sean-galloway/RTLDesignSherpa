# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# a_basic.s -- gyrfalcon-A's directed basics (riscv-ip/gyrfalcon-rv32ima
# TASK-001 stage 6, PRD §4.9, §5): every AMO's operation at its edge values,
# LR / SC success and failure, the reservation's lifetime, aq / rl, and the
# machine cases an out-of-order core adds: an A op behind a store still in
# the store buffer (it waits for the drain), an A op on a wrong path (it
# dispatches behind the branch and is killed before it reaches the head),
# work that depends on an A op's rd, and loads behind an A op (held until it
# leaves).  No traps;
# locked against spike.  Short (well under spike's 5000-step hart interleave,
# which drops a reservation), so spike's SC results are the core's.
#
# Pass: tohost = 1.  Fail: tohost = (gp << 1) | 1.
#
#   1  the nine AMOs, rd = old word and memory = op(old, rs2), each right
#      behind the store that set the word up (the A op waits for its drain)
#   2  rd forms: rd = x0, rd = rs2, rd = rs1
#   3  LR / SC success: rd = 0 and the word written
#   4  SC with no reservation (right after a successful SC) fails, rd = 1,
#      the word unchanged; a second one too
#   5  an SC to another word fails and clears the reservation
#   6  the reservation survives a plain store, a load and an AMO to its word
#      (uniprocessor: nothing else clears it, G20)
#   7  an LR / SC increment loop, 16 times
#   8  an A op's rd used at once; a load after an AMO reads the new word
#   9  a loop whose body starts with an AMO: the exit mispredicts and the
#      AMO dispatches on the wrong path; it must not execute (the count is
#      exact)
#  10  aq / rl forms (decoded and carried, PRD G21), values as without
#  11  fence, fence.i (a flush, not a trap) and a CSR read between an LR and
#      its SC: the reservation holds, the SC succeeds
#  12  an AMO right behind stores that commit together or behind loads
#      (the drain is still going when the AMO reaches the head), and A ops
#      on lines nothing has touched (a D$ miss on the cached build)
#  13  a load held behind one A op is not held again by a later one: A1, a
#      divide, a store whose address comes from the quotient and a load
#      behind it (held until that store has its address), a branch on the
#      quotient that is taken but predicted not taken, A2 on its wrong path
#      (dispatched once A1 has left, killed by the restore), A3 at its
#      target.  Without the generation undo on the kill, A3 holds the older
#      load: deadlock (stream seed 38697001)
#  14  an AMO does not reserve: an SC to the word an AMO just wrote, with no
#      LR, fails and writes nothing; and an AMO after a cleared LR / SC pair
#      does not revive the old reservation (the SC to the LR's word fails)

        .section .text
        .globl _start
_start:
        la      s0, buf
        li      gp, 0

# AMO_T op, old, rs2, want: the word = old (a store, still buffered), then
# op; rd must be old and the word want.
        .macro  AMO_T op, old, src, want
        li      t0, \old
        sw      t0, 0(s0)
        li      t1, \src
        \op     t2, t1, (s0)
        li      t3, \old
        bne     t2, t3, fail
        lw      t4, 0(s0)
        li      t5, \want
        bne     t4, t5, fail
        .endm

# Test 1: every AMO at its edges
        li      gp, 1
        AMO_T   amoadd.w,  0x7FFFFFFF, 0x00000001, 0x80000000
        AMO_T   amoadd.w,  0xFFFFFFFF, 0x00000002, 0x00000001
        AMO_T   amoswap.w, 0x12345678, 0x9ABCDEF0, 0x9ABCDEF0
        AMO_T   amoxor.w,  0xFF00FF00, 0x0FF00FF0, 0xF0F0F0F0
        AMO_T   amoand.w,  0xFF00FF00, 0x0FF00FF0, 0x0F000F00
        AMO_T   amoor.w,   0xFF00FF00, 0x0FF00FF0, 0xFFF0FFF0
        AMO_T   amomin.w,  0x80000000, 0x00000001, 0x80000000
        AMO_T   amomin.w,  0x00000005, 0xFFFFFFFD, 0xFFFFFFFD
        AMO_T   amomin.w,  0x00000007, 0x00000007, 0x00000007
        AMO_T   amomax.w,  0xFFFFFFFF, 0x00000001, 0x00000001
        AMO_T   amomax.w,  0x7FFFFFFF, 0x80000000, 0x7FFFFFFF
        AMO_T   amominu.w, 0xFFFFFFFF, 0x00000001, 0x00000001
        AMO_T   amominu.w, 0x00000003, 0x80000000, 0x00000003
        AMO_T   amomaxu.w, 0x80000000, 0x7FFFFFFF, 0x80000000
        AMO_T   amomaxu.w, 0x00000001, 0xFFFFFFFE, 0xFFFFFFFE

# Test 2: rd = x0, rd = rs2, rd = rs1
        li      gp, 2
        li      t0, 100
        sw      t0, 0(s0)
        li      t1, 5
        amoadd.w x0, t1, (s0)           # rd = x0: memory only
        lw      t4, 0(s0)
        li      t5, 105
        bne     t4, t5, fail
        li      t1, 7
        amoswap.w t1, t1, (s0)          # rd = rs2: t1 = 105, word = 7
        li      t5, 105
        bne     t1, t5, fail
        lw      t4, 0(s0)
        li      t5, 7
        bne     t4, t5, fail
        mv      s1, s0
        li      t1, 1
        amoadd.w s1, t1, (s1)           # rd = rs1: s1 = 7, word = 8
        li      t5, 7
        bne     s1, t5, fail
        lw      t4, 0(s0)
        li      t5, 8
        bne     t4, t5, fail

# Test 3: LR / SC success
        li      gp, 3
        li      t0, 41
        sw      t0, 0(s0)
        lr.w    t0, (s0)
        addi    t0, t0, 1
        sc.w    t1, t0, (s0)
        bnez    t1, fail
        lw      t4, 0(s0)
        li      t5, 42
        bne     t4, t5, fail

# Test 4: SC without a reservation fails (the last SC cleared it), twice
        li      gp, 4
        li      t0, 99
        sc.w    t1, t0, (s0)
        li      t5, 1
        bne     t1, t5, fail
        sc.w    t2, t0, (s0)
        bne     t2, t5, fail
        lw      t4, 0(s0)
        li      t5, 42
        bne     t4, t5, fail

# Test 5: an SC to another word fails, and clears the reservation
        li      gp, 5
        addi    s2, s0, 4               # the next word
        lr.w    t0, (s0)
        li      t3, 0x55
        sc.w    t1, t3, (s2)
        li      t5, 1
        bne     t1, t5, fail
        sc.w    t2, t3, (s0)            # the LR's word: cleared by the SC above
        bne     t2, t5, fail
        lw      t4, 0(s0)
        li      t5, 42
        bne     t4, t5, fail
        lw      t4, 0(s2)
        bne     t4, x0, fail

# Test 6: a plain store, a load and an AMO to the reserved word do not clear
# the reservation (one hart: G20)
        li      gp, 6
        lr.w    t0, (s0)
        li      t3, 77
        sw      t3, 0(s0)
        lw      t4, 0(s0)
        bne     t4, t3, fail
        amoadd.w x0, t3, (s0)           # 154
        li      t3, 200
        sc.w    t1, t3, (s0)
        bnez    t1, fail
        lw      t4, 0(s0)
        bne     t4, t3, fail

# Test 7: an LR / SC increment loop
        li      gp, 7
        sw      x0, 0(s2)
        li      s3, 16
1:      lr.w    t0, (s2)
        addi    t0, t0, 1
        sc.w    t1, t0, (s2)
        bnez    t1, 1b
        addi    s3, s3, -1
        bnez    s3, 1b
        lw      t4, 0(s2)
        li      t5, 16
        bne     t4, t5, fail

# Test 8: an A op's rd used at once; a load after an AMO reads the new word
        li      gp, 8
        li      t0, 10
        sw      t0, 0(s0)
        li      t1, 3
        amoadd.w t2, t1, (s0)           # t2 = 10, word = 13
        add     t3, t2, t2              # 20
        lw      t4, 0(s0)               # 13
        add     t3, t3, t4              # 33
        li      t5, 33
        bne     t3, t5, fail
        amoswap.w t2, t3, (s0)          # t2 = 13, word = 33
        sub     t3, t3, t2              # 20
        lw      t4, 0(s0)
        add     t3, t3, t4              # 53
        li      t5, 53
        bne     t3, t5, fail

# Test 9: a wrong-path AMO.  The loop branch is taken 23 times and trained;
# at the exit fetch follows the trained guess back to the loop's first
# instruction, the AMO, which dispatches behind the branch and must not
# execute.
        li      gp, 9
        addi    s4, s0, 8
        sw      x0, 0(s4)
        li      s3, 24
        li      t1, 1
        .align  3
2:      amoadd.w x0, t1, (s4)
        addi    s3, s3, -1
        bnez    s3, 2b
        lw      t4, 0(s4)
        li      t5, 24
        bne     t4, t5, fail

# Test 10: aq / rl forms
        li      gp, 10
        li      t0, 1
        sw      t0, 0(s0)
        li      t1, 2
        amoadd.w.aq   t2, t1, (s0)      # 1 -> 3
        amoswap.w.rl  t3, t1, (s0)      # 3 -> 2
        amoor.w.aqrl  t4, t0, (s0)      # 2 -> 3
        li      t5, 1
        bne     t2, t5, fail
        li      t5, 3
        bne     t3, t5, fail
        li      t5, 2
        bne     t4, t5, fail
        lr.w.aq t0, (s0)                # 3
        addi    t0, t0, 4
        sc.w.rl t1, t0, (s0)            # 7
        bnez    t1, fail
        lr.w.aqrl t0, (s0)
        sc.w.aqrl t1, t0, (s0)
        bnez    t1, fail
        lw      t4, 0(s0)
        li      t5, 7
        bne     t4, t5, fail

# Test 11: fence, fence.i and a CSR read keep the reservation
        li      gp, 11
        lr.w    t0, (s0)                # 7
        fence
        fence.i
        csrr    t3, mtvec
        addi    t0, t0, 1
        sc.w    t1, t0, (s0)
        bnez    t1, fail
        lw      t4, 0(s0)
        li      t5, 8
        bne     t4, t5, fail

# Test 12: drains still pending at the head; cold lines
        li      gp, 12
        addi    s5, s0, 16
        li      t1, 9
        sw      t1, 4(s5)
        sw      t1, 8(s5)               # two stores, one commit pair
        amoadd.w t2, t1, (s5)           # word 0: 0 -> 9
        bnez    t2, fail
        sw      t1, 12(s5)
        lw      t3, 4(s5)
        sw      t1, 16(s5)
        lw      t4, 8(s5)               # loads in stage A hold the drain
        amoadd.w t2, t1, (s5)           # 9 -> 18
        li      t5, 9
        bne     t2, t5, fail
        add     t3, t3, t4
        li      t5, 18
        bne     t3, t5, fail
        sw      t1, 20(s5)
        sw      t1, 24(s5)
        sw      t1, 28(s5)
        sw      t1, 32(s5)
        amoswap.w t2, x0, (s5)          # 18 -> 0
        li      t5, 18
        bne     t2, t5, fail
        lw      t4, 32(s5)
        bne     t4, t1, fail
        la      s6, cold
        li      t1, 3
        amoadd.w t2, t1, (s6)           # cold line: 0 -> 3
        bnez    t2, fail
        addi    s7, s6, 64
        lr.w    t3, (s7)                # cold line
        bnez    t3, fail
        sc.w    t4, t1, (s7)
        bnez    t4, fail
        addi    s7, s6, 128
        amomaxu.w t3, t1, (s7)          # cold line: 0 -> 3
        bnez    t3, fail
        lw      t4, 0(s7)
        bne     t4, t1, fail

# Test 13: an older load and a later A op (see the header).  The load is
# held by an older store whose address comes from the divide (a load issues
# only when every older store has its address), which a restore does not
# clear; it becomes eligible after A3 has dispatched.
        li      gp, 13
        addi    s5, s0, 48
        sw      x0, 0(s5)
        li      t2, 0x77
        sw      t2, 8(s5)
        li      t1, 1
        li      t3, 1000
        li      t4, 3
        amoadd.w x0, t1, (s5)           # A1: word 0 -> 1
        div     t6, t3, t4              # 333, slow
        andi    t5, t6, 0
        add     t5, t5, s5              # s5, known only after the divide
        sb      t1, 4(t5)               # its address waits for the divide
        lh      a5, 8(s5)               # held until the store has its address
        beq     t6, t6, 4f              # taken; resolves with the divide
        amoadd.w x0, t1, (s5)           # A2: wrong path, never executes
        amoadd.w x0, t1, (s5)
4:      amoadd.w x0, t1, (s5)           # A3: word 1 -> 2
        lw      t5, 0(s5)
        li      t4, 2
        bne     t5, t4, fail
        li      t4, 0x77
        bne     a5, t4, fail
        lbu     t5, 4(s5)
        li      t4, 1
        bne     t5, t4, fail

# Test 14: an AMO does not reserve
        li      gp, 14
        sw      x0, 0(s0)               # (no reservation: test 13 ended with AMOs)
        li      t1, 5
        amoadd.w x0, t1, (s0)           # 0 -> 5
        li      t2, 99
        sc.w    t3, t2, (s0)
        li      t5, 1
        bne     t3, t5, fail
        lw      t4, 0(s0)
        li      t5, 5
        bne     t4, t5, fail
        addi    s7, s0, 4
        lr.w    t0, (s7)                # X
        sc.w    t3, t0, (s7)            # succeeds, clears
        bnez    t3, fail
        amoadd.w x0, t1, (s0)           # Y: 5 -> 10
        sc.w    t3, t2, (s7)            # X again: no reservation
        li      t5, 1
        bne     t3, t5, fail

        li      t1, 1
        j       report
fail:
        slli    t1, gp, 1
        ori     t1, t1, 1
report:
        la      t0, tohost
3:      sw      t1, 0(t0)
        j       3b

        .section .data
        .align 3
        .globl tohost
tohost: .dword 0
        .globl fromhost
fromhost: .dword 0
        .align 4
buf:    .space  64
        .align  6
cold:   .space  256
