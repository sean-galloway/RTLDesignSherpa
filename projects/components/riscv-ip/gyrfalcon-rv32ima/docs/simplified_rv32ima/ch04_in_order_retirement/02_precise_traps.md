# Precise Traps at the Head

## peregrine's commit point, moved

peregrine took its traps in MEM, the last place nothing had yet been
written (peregrine's book, Chapter 3). gyrfalcon has the same rule with
a different commit point: the oldest uncommitted instruction is the ROB
head, so that is where every trap is taken.

H&P §3.7 states the method: exceptions are "handled by not recognizing
the exception until it is ready to commit." An exception on a wrong path
is discarded with its instruction; one that reaches the head is taken.

## Exceptions ride in the entry

An instruction that faults still completes. Its ROB entry is marked done
with an exception code, and nothing else happens until it is the head.
At the head, `c_exc` wins over the instruction's own commit: `mepc`,
`mcause`, `mtval` and `mstatus` are written, everything in the machine is
flushed, the speculative map takes the committed map, and fetch goes to
`mtvec`. The trapping instruction never commits, so its register write
never enters the committed map, and a store behind it never leaves the
uncommitted part of the store buffer.

| Exception | Where it is found | mcause | mtval |
|-----------|-------------------|-------:|-------|
| Instruction access fault (cached) | Dispatch (the fetch failed) | 1 | the PC |
| Illegal instruction | Dispatch, or the head CSR unit | 2 | the instruction word |
| `ebreak` | Dispatch | 3 | the PC |
| `ecall` | Dispatch | 11 | 0 |
| Instruction address misaligned | ALU (a taken target) | 0 | the target |
| Load / store address misaligned | LSU stage A | 4 / 6 | the address |
| Load access fault (cached) | LSU, from the response | 5 | the address |

: Where exceptions are found (MAS Chapter 4; the A extension's causes are in Chapter 7)

peregrine took a load's or a store's access fault precisely in WB, one
stage past MEM, because the response arrived there (causes 5 and 7).
gyrfalcon needs no special case for a load: the error is one more
completion with a cause. A store writes memory only on the drain, after
it has committed, so its bus error is imprecise: it is reported as
interrupt 16 with `mbuserr`, the way peregrine reports only a failed
dirty write-back (PRD §4.7).

Both modes recover a trap the same way, by flushing at the head
(Chapter 5): there the committed map is the right state, so no
checkpoint is needed.

## Interrupts at the head

An interrupt has no instruction, so it is taken on the head instead of
the head committing. `c_irq` is the CSR file's registered decision with a
valid head, and it wins over everything, an exception included. The head
re-executes after `mret`. peregrine's rule against livelock carries
over: from an `mret`'s commit until the next instruction leaves the
head, `w_irq_block` holds the interrupt decision low, so every handler
return retires at least one instruction.

Three things are not interrupted, each a piece of work that cannot be
undone:

- an uncached load in flight (`lsu_uc_busy`): it issues only as the
  head, and an MMIO read can have side effects;
- `fence.i` once its cache sequence has started;
- an A op once the head A unit has started (Chapter 7): an AMO
  re-executed after a handler would apply twice.

## The bug: an interrupt on a finished load

Interrupts were built in stage 1 and not tested until stage 5. The
stage-5 mutation run planted M28, which lets an interrupt land on an
uncached load in flight, and it survived: no test aimed an interrupt
there. The new directed program `irq_uc.s` raises the timer exactly
while an uncached load is in the LSU and counts the reads. It failed on
the unmutated RTL: each load read the device twice (TASK-001 stage 5).

The block covered the load in stages A and B. But a load that has
written back is done, and it commits from the head the next cycle. An
interrupt pending in that cycle was taken on the done load, and the
handler's return ran it again. The fix: `uc_busy` holds one cycle past
the writeback (`r_uc_wb`). M28, and M40 beside it, are now caught by
`irq_uc.s`. It is peregrine's lesson again (its Chapter 3): an interrupt
must not discard finished work. There, discarding a divide cost cycles;
here, discarding a read with a side effect was wrong.

## Serializing instructions: drain the ROB, run alone

CSR ops, `mret`, `ecall`, `ebreak` and `fence.i` serialize (PRD G17).
Dispatch holds a serializing instruction until the ROB is empty
(`d_serial` against `rob_empty`), then `r_ser_busy` blocks all dispatch
behind it until it leaves the head. At the head it executes alone: a CSR
op reads and writes `rv32_csr` in one cycle and returns the old value on
CDB0, which is idle behind it.

Running alone is what makes the head CSR unit simple: a CSR write can
change the trap vector or enable an interrupt, and with nothing in
flight no younger instruction can have read the old state. `ecall` and
`ebreak` complete at dispatch and only trap at the head; serializing
them changes nothing observable and keeps G17 literal. `fence` does not
serialize: it only waits at the head for the committed stores to drain.

The cost, in the HAS's latency table, is the ROB drain plus 1: cheap
after a run of ALU ops, expensive behind a divide. On CSR-heavy code it
is the out-of-order machine running in order. The A ops were first
built this way; Chapter 7 shows what letting them dispatch bought.
