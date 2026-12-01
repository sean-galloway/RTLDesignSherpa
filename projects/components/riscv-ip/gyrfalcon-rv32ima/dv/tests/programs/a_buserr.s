# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# a_buserr.s -- gyrfalcon-A's bus errors (riscv-ip/gyrfalcon-rv32ima
# TASK-001 stage 6, PRD §3, on the cached build).  An LR whose read fails is
# a load access fault (cause 5); an AMO whose read fails is a store/AMO
# access fault (cause 7: an AMO is a store for trap purposes).  Both are
# precise at the ROB head: mepc the A op, mtval its address, rd and memory
# untouched, and the AMO's write never issued.  From the uncached window and
# from amber's fills.  Locked against spike, which maps none of these
# addresses and takes the same traps (it reports an AMO's failed read as a
# store access fault too).  No SC here: spike faults an SC to an unmapped
# address even without the reservation, the core fails it without an access.
#
# The TB memory answers by address bits 27:24: 0xE DECERR, 0xD SLVERR.
# The handler logs {mcause, mepc, mtval} at `log` (s3 counts entries) and
# returns to mepc + 4.  Pass: tohost = 1.  Fail: tohost = (gp << 1) | 1.
#
#   1  lr.w, uncached DECERR, then uncached SLVERR
#   2  amoadd.w / amoswap.w, uncached DECERR and SLVERR
#   3  lr.w and amoor.w on amber, fills DECERR / SLVERR (each misses again:
#      a failed fill installs nothing)
#   4  a store right behind a faulting AMO never reaches memory; an AMO on
#      an ordinary word still works

        .equ    UC_DEC,  0x1E000010
        .equ    UC_SLV,  0x1D000020
        .equ    DC_DEC,  0x4E000040
        .equ    DC_SLV,  0x4D000100

        .equ    C_LFAULT, 5
        .equ    C_SFAULT, 7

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
        la      s0, data
        li      a2, 0x5A5A5A5A

# Test 1: LR, uncached
        li      gp, 1
        li      t1, UC_DEC
t1_a:   lr.w    a2, (t1)
        CHECK   C_LFAULT, t1_a, t1
        li      t1, UC_SLV
t1_b:   lr.w    a2, (t1)
        CHECK   C_LFAULT, t1_b, t1

# Test 2: AMOs, uncached
        li      gp, 2
        li      t2, 1
        li      t1, UC_DEC + 0x40
t2_a:   amoadd.w a2, t2, (t1)
        CHECK   C_SFAULT, t2_a, t1
        li      t1, UC_SLV + 0x40
t2_b:   amoswap.w a2, t2, (t1)
        CHECK   C_SFAULT, t2_b, t1

# Test 3: amber fills
        li      gp, 3
        li      t1, DC_DEC
t3_a:   lr.w    a2, (t1)
        CHECK   C_LFAULT, t3_a, t1
t3_b:   amoor.w a2, t2, (t1)
        CHECK   C_SFAULT, t3_b, t1
        li      t1, DC_SLV
t3_c:   amoor.w a2, t2, (t1)
        CHECK   C_SFAULT, t3_c, t1
        li      t5, 0x5A5A5A5A
        bne     a2, t5, fail

# Test 4: precision; an ordinary AMO
        li      gp, 4
        sw      x0, 4(s0)
        li      t1, UC_DEC + 0x80
        li      t3, 0x3C3C
t4_a:   amoadd.w a2, t2, (t1)
        sw      t3, 4(s0)               # after the handler: exactly once
        CHECK   C_SFAULT, t4_a, t1
        lw      t4, 4(s0)
        bne     t4, t3, fail
        li      t5, 0x5A5A5A5A
        bne     a2, t5, fail
        amoadd.w a3, t2, (s0)
        li      t5, 0xC0FFEE00
        bne     a3, t5, fail
        lw      t4, 0(s0)
        addi    t5, t5, 1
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
data:   .word   0xC0FFEE00
        .word   0
        .align 4
log:    .space  12 * 16
