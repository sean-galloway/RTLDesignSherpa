# Interrupts

## Sampled at MEM

An interrupt has no instruction of its own, so it attaches to one: a
pending, enabled interrupt attaches to the valid instruction entering
MEM. That instruction does not execute; `mepc` is its PC, and after
`mret` it runs from the start. The interrupt is precise at the oldest
uncommitted instruction, the same point as an exception, so one commit
mechanism serves both. If an instruction carries an exception and an
interrupt arrives, the interrupt wins; the exception is raised again when
the instruction re-executes.

The sources are a CLINT in the SiFive layout (`msip`, `mtimecmp`,
`mtime`) for software and timer interrupts, and an external line (PRD P7).

## The livelock that made M instructions uninterruptible

The first M-unit build let an interrupt attach to an M instruction in MEM
like any other. That discards the instruction, and with it up to 33
cycles of finished multiply or divide work. The directed interrupt test
then ran a timer that re-raised 3 to 40 cycles after each acknowledge.
Each re-raise caught the next M instruction just before it retired; the
handler returned; the M instruction started again; the timer caught it
again. The program never advanced: a **livelock**, found by the test's
timeout.

The first fix: an M instruction is not interruptible. It reaches MEM only with
its result done, and the interrupt is taken on the next instruction. The
boundary falls between the M instruction and its successor, and `mepc` is
the successor's PC, so it is still precise.

| | Interruptible M instruction (first build) | Uninterruptible (stage 2) | Interrupted from EX, with the progress rule (TASK-007, built) |
|-|-------------------------------------------|---------------------------|----------------------------------------------------------------|
| Precise | Yes | Yes | Yes |
| Forward progress under a fast timer | No: livelock | Yes | Yes (without the rule: no `tohost` in 14,600 cycles) |
| Worst interrupt latency over back-to-back divides | Lower | About 34 cycles more per M instruction | Bound 40 cycles, measured 38 |

: The trade (TASK-001 stage 2, ISSUE-001, TASK-007)

The Micro Architect kept the simple solution first ("do the simple solution first;
we can reevaluate later") and filed the latency as riscv-ip/peregrine-rv32im
ISSUE-001. The re-evaluation (TASK-007) separated the two things that fix
had tied together. A *running* M instruction is now interrupted from EX
(`ex_m_irq`: the unit is busy, MEM is empty, an interrupt is pending): it
moves to MEM tagged `irq_take`, traps there with `mepc` = its own PC, and
the unit is cancelled. A *finished* one is still not interruptible, so no
finished work is discarded. What prevents the livelock is a progress
rule: the first instruction after an `mret` cannot be interrupted until
it commits (`r_mret_shadow` holds the CSR file's interrupt decision low),
so every interrupt return retires at least one instruction and a
cancelled M instruction completes on its second issue.

The general lessons are handbook rules: an interrupt must not discard
work that is already finished, and a handler return must guarantee
progress.

## Two more rules

- **Nothing commits during a hold.** A trap is gated by `~mem_wait`; an
  interrupt pending during a cache miss is taken when the access
  completes.
- **A presented access is not interruptible as its hold drops** (cached
  build). A load or store that has shown its request to the cache, which
  has not yet accepted it, must not be withdrawn: the valid/ready rule
  forbids it. A lock bit makes the instruction uninterruptible on the
  cycle the hold drops. A test aimed the timer at exactly that cycle;
  without the lock, 161 requests were dropped (TASK-001 stage 4).
