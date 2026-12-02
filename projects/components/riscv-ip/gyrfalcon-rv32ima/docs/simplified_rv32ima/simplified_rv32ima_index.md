# Simplified RV32IMA: gyrfalcon

**Source:** Hennessy and Patterson's *Computer Architecture: A
Quantitative Approach* (H&P, Chapter 3), Shen and Lipasti's *Modern
Processor Design* (S&L, Chapters 4 to 7), the RISC-V Instruction Set
Manual, Volume I (the A extension) and Volume II (machine mode), and the
falcon-suite design documentation
**Edition:** Simplified for the gyrfalcon-rv32ima core, rung 4 of the
falcon suite. Derived from the as-built RTL and its measurements; the
gyrfalcon MAS is the reference for every signal-level detail.
**Version:** 0.1
**Last Updated:** 2026-12-02
**Status:** Draft. Personal study notes.

---

## Overview

gyrfalcon is the out-of-order rung of the falcon ladder. It runs
peregrine's RV32IM program for program, and with gyrfalcon-A the A
extension as well, but it does not run them in order: an instruction
executes as soon as its operands exist, and a reorder buffer puts the
results back in program order before anything can see them.

peregrine's book ended on the problem this rung exists to solve: a
divide held EX for 33 cycles and nothing could pass it, because results
had to be reported in order. gyrfalcon lets independent work pass the
divide, and this book is about what that costs: renaming, reservation
stations, a reorder buffer, a way to undo a wrong guess (built twice, and
measured), a store buffer, and an atomic unit at the head of the machine.
Every one of those structures is measured against the alternative that
was not built, and the last chapter adds up the bill against peregrine
itself, on the same programs, per clock and per second.

## Document Structure

### Chapter 1: Introduction

- [01_introduction.md](ch01_introduction/01_introduction.md) - What this book is, what gyrfalcon adds over peregrine, how to read it
- [02_rung_four.md](ch01_introduction/02_rung_four.md) - Where gyrfalcon sits on the falcon ladder, what it inherits and what garuda takes from it
- [03_conventions.md](ch01_introduction/03_conventions.md) - Names, cycle labels, the two recovery modes, citations and further reading

### Chapter 2: Renaming

- [01_names_not_data.md](ch02_renaming/01_names_not_data.md) - WAR and WAW are name dependences; the map table, the free list and one physical register file
- [02_renaming_a_pair.md](ch02_renaming/02_renaming_a_pair.md) - Two instructions a cycle, the slot-1 bypass, x0 and the old mapping
- [03_the_free_list.md](ch02_renaming/03_the_free_list.md) - Every physical register in exactly one place, and when the old one is freed

### Chapter 3: Scheduling

- [01_wakeup_and_select.md](ch03_scheduling/01_wakeup_and_select.md) - Reservation stations, two result buses, oldest-first select, back-to-back issue
- [02_passing_the_divide.md](ch03_scheduling/02_passing_the_divide.md) - peregrine's 33-cycle hold, undone: the M unit in the background
- [03_two_wide.md](ch03_scheduling/03_two_wide.md) - Dual dispatch and dual commit, and what the width A/B measured

### Chapter 4: In-Order Retirement

- [01_the_reorder_buffer.md](ch04_in_order_retirement/01_the_reorder_buffer.md) - H&P's four steps in gyrfalcon, and why RVFI reports at retire
- [02_precise_traps.md](ch04_in_order_retirement/02_precise_traps.md) - Exceptions, interrupts and serializing instructions at the head

### Chapter 5: Recovery

- [01_flush_restart.md](ch05_recovery/01_flush_restart.md) - The book method: wait for the branch to reach the head, then flush
- [02_ckpt_restore.md](ch05_recovery/02_ckpt_restore.md) - Rename checkpoints, restored in the cycle the branch resolves
- [03_what_recovery_costs.md](ch05_recovery/03_what_recovery_costs.md) - The RECOVERY_MODE measurement, and where gyrfalcon departs from H&P §3.7

### Chapter 6: Memory

- [01_the_store_buffer.md](ch06_memory/01_the_store_buffer.md) - Stores drain after commit, loads search the buffer, and no load passes an unknown address
- [02_caches_and_per_port_stalls.md](ch06_memory/02_caches_and_per_port_stalls.md) - The I\$ and amber behind an out-of-order core, and the path that set the clock

### Chapter 7: Atomics (gyrfalcon-A)

- [01_lr_and_sc.md](ch07_atomics/01_lr_and_sc.md) - The reservation, store-conditional failure, and its granularity
- [02_amos_at_the_head.md](ch07_atomics/02_amos_at_the_head.md) - Read-modify-write at the ROB head, and serializing versus dispatching measured
- [03_aq_and_rl_on_one_hart.md](ch07_atomics/03_aq_and_rl_on_one_hart.md) - Why one hart cannot observe the ordering bits

### Chapter 8: A Case Study and a Contrast

- [01_the_powerpc_620.md](ch08_case_study/01_the_powerpc_620.md) - S&L Chapter 6: the 620's stages and structures, mapped onto gyrfalcon's
- [02_the_p6_contrast.md](ch08_case_study/02_the_p6_contrast.md) - S&L Chapter 7: values in the reorder buffer and a retirement register file, against one physical register file

### Chapter 9: Verification

- [01_what_was_checked.md](ch09_verification/01_what_was_checked.md) - Lockstep against spike, random streams, planted bugs, and what each can see
- [02_targeted_formal.md](ch09_verification/02_targeted_formal.md) - Shadow-model proofs of in-order commit, recovery, conservation and liveness

### Chapter 10: What gyrfalcon Costs

- [01_what_gyrfalcon_costs.md](ch10_costs_and_the_next_rung/01_what_gyrfalcon_costs.md) - Cycles against peregrine on the same programs, the clock, the area
- [02_the_next_rung.md](ch10_costs_and_the_next_rung/02_the_next_rung.md) - What garuda takes, and what was named but not built

---

### Version History

| Version | Date | Change |
| --- | --- | --- |
| 0.1 | 2026-12-02 | First draft: gyrfalcon as built through riscv-ip/gyrfalcon-rv32ima TASK-001 (six stages), with the formal results of TASK-003, the FPGA measurement of TASK-004 and the peregrine comparison of TASK-005. |

: Version history
