# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# irq_uc.s -- interrupts aimed at uncached loads (riscv-ip/gyrfalcon-rv32ima
# TASK-001 stage 5, G15).  An uncached read can have side effects, so the
# core reads the window only as the ROB head and takes no interrupt while
# that read is in flight: the interrupt goes to the next instruction.  An
# interrupt taken on the load after its read went out would re-execute it
# and read the device twice.  The TB raises the timer pin exactly while an
# uncached load is in the LSU (test_gyrfalcon_sys._UcAim) and counts the
# reads the window takes against the loads that retire (GyrfalconSysTB's
# uncached-read count).
#
# The handler counts (s3) and stores to irq_ack, which drops the pin.
# Pass: tohost = 1.  Fail: tohost = (gp << 1) | 1.
#
#   1  64 uncached stores, then 64 uncached loads summed: the sum is exact
#   2  the same loads again, behind a divide (the load waits at the head
#      longer), sum exact
#   3  at least 8 interrupts landed during the loads

        .equ    UC,     0x10000100      # the uncached window (TB memory)
        .equ    N,      64

        .section .text
        .globl _start
_start:
        la      t0, handler
        csrw    mtvec, t0
        li      s3, 0
        li      t0, 0x80                # MTIE
        csrw    mie, t0

# Fill the window with 0..N-1 (uncached stores, interrupts off)
        li      gp, 1
        li      a0, UC
        li      t1, 0
        li      t2, N
1:      sw      t1, 0(a0)
        addi    a0, a0, 4
        addi    t1, t1, 1
        bne     t1, t2, 1b
        csrsi   mstatus, 8

# Test 1: N uncached loads, summed
        li      a0, UC
        li      s1, 0
        li      s2, N
2:      lw      t1, 0(a0)
        add     s1, s1, t1
        addi    a0, a0, 4
        addi    s2, s2, -1
        bnez    s2, 2b
        li      t5, (N * (N - 1)) / 2
        bne     s1, t5, fail

# Test 2: the same, each load behind a divide it does not depend on
        li      gp, 2
        li      a0, UC
        li      s1, 0
        li      s2, N
        li      t3, 1000
        li      t4, 7
3:      div     t6, t3, t4
        lw      t1, 0(a0)
        add     s1, s1, t1
        addi    a0, a0, 4
        addi    s2, s2, -1
        bnez    s2, 3b
        li      t5, (N * (N - 1)) / 2
        bne     s1, t5, fail

# Test 3: the interrupts landed
        li      gp, 3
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
4:      sw      t1, 0(t0)
        j       4b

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
        .globl irq_ack
irq_ack: .word 0
