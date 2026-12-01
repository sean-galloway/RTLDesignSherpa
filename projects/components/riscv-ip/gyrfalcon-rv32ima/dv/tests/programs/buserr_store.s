# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# buserr_store.s -- gyrfalcon's store bus errors (riscv-ip/gyrfalcon-rv32ima
# TASK-001 stage 5, the review's option a).  A store drains from the store
# buffer after it commits, so an error on its drain cannot trap the store:
# gyrfalcon_top records it like amber's failed write-back -- a sticky
# {address, overflow, valid} that is platform interrupt 16 (mcause
# 0x8000_0010) and the custom CSR mbuserr (0x7C0: [31:2] the word address,
# bit 1 overflow, bit 0 valid).  A write to mbuserr clears it.
#
# The TB memory (gyrfalcon_sys_tb_top, peregrine's model) answers by address
# bits 27:24: 0xE DECERR, 0xD SLVERR.  spike would take precise store
# faults here, so this program runs without lockstep: it checks itself, and
# the TB checks the trace rules and the write count.
#
# The handler takes only interrupt 16: it reads and clears mbuserr in one
# csrrw, logs {mcause, mepc, mbuserr} (s3 counts), and returns to the
# interrupted instruction.  Anything else fails.  Pass: tohost = 1.
# Fail: tohost = (gp << 1) | 1.
#
#   1  an uncached store, SLVERR: the interrupt, the word address
#   2  an amber store miss whose write-allocate fill fails (DECERR, a byte
#      store at offset 3): the interrupt, the word address
#   3  two failing stores with interrupts off: the first address and the
#      overflow bit, mip.16 pending, a write clears both, no interrupt after
#   4  mie.16 masks it; enabling mie.16 takes it
#   5  a store on a mispredicted path never reaches the bus: no interrupt

        .equ    UC_SLV,  0x1D000020
        .equ    DC_DEC,  0x4E000040
        .equ    MIE_BE,  0x10000        # mie / mip bit 16
        .equ    CAUSE,   0x80000010
        .equ    WAIT,    4000

        .macro  WAIT_IRQ n
        li      t1, WAIT
1:      li      t5, \n
        beq     s3, t5, 2f
        addi    t1, t1, -1
        bnez    t1, 1b
        j       fail
2:
        .endm

# LOG_IS n, info: entry n (0-based) is {CAUSE, -, info}
        .macro  LOG_IS n, info
        la      t0, log
        lw      t6, (12 * \n)(t0)
        li      t5, CAUSE
        bne     t6, t5, fail
        lw      t6, (12 * \n + 8)(t0)
        li      t5, \info
        bne     t6, t5, fail
        .endm

# QUIET n: spin a while; the interrupt count stays n
        .macro  QUIET n
        li      t1, 300
1:      addi    t1, t1, -1
        bnez    t1, 1b
        li      t5, \n
        bne     s3, t5, fail
        .endm

        .section .text
        .globl _start
_start:
        la      t0, handler
        csrw    mtvec, t0
        la      s2, log
        li      s3, 0
        li      t0, MIE_BE
        csrw    mie, t0
        csrsi   mstatus, 8

# Test 1: uncached store, SLVERR
        li      gp, 1
        li      t1, UC_SLV
        li      t2, 0x12345678
        sw      t2, 0(t1)
        WAIT_IRQ 1
        LOG_IS  0, UC_SLV | 1
        csrr    t0, mip
        li      t5, MIE_BE
        and     t0, t0, t5
        bnez    t0, fail                # cleared by the handler's write

# Test 2: amber store miss, the write-allocate fill DECERR, a byte store
        li      gp, 2
        li      t1, DC_DEC + 3
        li      t2, 0xA5
        sb      t2, 0(t1)
        WAIT_IRQ 2
        LOG_IS  1, DC_DEC | 1

# Test 3: two failing stores, interrupts off
        li      gp, 3
        csrci   mstatus, 8
        li      t1, UC_SLV + 0x40
        sw      t2, 0(t1)
        li      t1, DC_DEC + 0x80
        sw      t2, 0(t1)
        QUIET   2
        csrr    t0, mip
        li      t5, MIE_BE
        and     t0, t0, t5
        beqz    t0, fail                # pending
        csrr    t0, 0x7c0
        li      t5, (UC_SLV + 0x40) | 3 # the first, overflow, valid
        bne     t0, t5, fail
        csrw    0x7c0, x0               # clear
        csrr    t0, 0x7c0
        andi    t0, t0, 3
        bnez    t0, fail
        csrr    t0, mip
        li      t5, MIE_BE
        and     t0, t0, t5
        bnez    t0, fail
        csrsi   mstatus, 8
        QUIET   2

# Test 4: mie.16 masks it; enabling it takes it
        li      gp, 4
        csrw    mie, x0
        li      t1, UC_SLV + 0x80
        sw      t2, 0(t1)
        QUIET   2
        li      t0, MIE_BE
        csrw    mie, t0
        WAIT_IRQ 3
        LOG_IS  2, (UC_SLV + 0x80) | 1

# Test 5: a store on a mispredicted path (the branch is taken; a cold
# predictor guesses not taken, so the store behind it executes and is
# killed) never drains: no interrupt.
        li      gp, 5
        li      t1, UC_SLV + 0xC0
        li      t3, 0
        beqz    t3, 3f
        sw      t2, 0(t1)
        sw      t2, 4(t1)
3:      QUIET   3

        j       pass

fail:
        csrci   mstatus, 8
        slli    t1, gp, 1
        ori     t1, t1, 1
        j       report
pass:
        csrci   mstatus, 8
        li      t1, 1
report:
        la      t0, tohost
1:      sw      t1, 0(t0)
        j       1b

# The handler owns a0 and a1, and t0 through mscratch.
        .align 2
handler:
        csrrw   t0, mscratch, t0
        csrr    a0, mcause
        li      a1, CAUSE
        bne     a0, a1, fail
        sw      a0, 0(s2)
        csrr    a1, mepc
        sw      a1, 4(s2)
        csrrw   a1, 0x7c0, x0           # read and clear the status
        sw      a1, 8(s2)
        addi    s2, s2, 12
        addi    s3, s3, 1
        csrrw   t0, mscratch, t0
        mret

        .section .data
        .align 3
        .globl tohost
tohost: .dword 0
        .globl fromhost
fromhost: .dword 0
        .align 4
log:    .space  12 * 16
