# The Reorder Buffer

## Why it exists

peregrine would not let work pass a divide because a late register
write could not be reported in order (Section 3.2).

gyrfalcon keeps the rule and moves the point where it applies. Results
may be produced in any order; they are *reported* and made architectural
in program order, at one place, the head of a reorder buffer. The reorder
buffer is the price of letting work pass. Chapter 3 spent the renaming
and the stations to let instructions execute early; this chapter is the
structure that hides that they did.

## H&P's four steps in gyrfalcon

H&P §3.7 describes speculation as four steps: issue, execute, write
result, commit. gyrfalcon has the same four, under the names of Section
1.3: dispatch for H&P's issue, issue for the moment a station selects,
complete for the ROB entry marked done, and commit. (S&L §4.3 calls the
last step complete; this book does not.)

| H&P §3.7 step | gyrfalcon | What happens |
|-------|-------------|----------------------------------------|
| Issue | Dispatch | Decode and rename; a ROB entry at the tail, a station entry, a store-buffer entry for a store; stall if any of them is full |
| Execute | Wait, issue, execute | The station waits for both sources, selects oldest ready first, and the unit runs |
| Write result | Writeback on a CDB, complete | The value goes to the physical register file and wakes waiting stations; the ROB entry is marked done |
| Commit | Commit at the head | The committed map takes rd, the old mapping is freed, a store's entry becomes committed, RVFI reports it |

: H&P §3.7's steps against gyrfalcon's (MAS Chapter 4, the life of an instruction)

One difference runs through the table. H&P's ROB holds each result in a
value field until commit. gyrfalcon's holds no value at all (PRD G9): the
result lives in its physical register from writeback onward, and commit
only changes which physical register the committed map names. This is
the alternative H&P §3.7 itself describes under "Register Renaming versus
Reorder Buffers": extra registers for renaming, and the ROB only to track
when instructions can commit. H&P names the benefit, which gyrfalcon gets:
commit is two simple actions, record the mapping as no longer
speculative and free the old register. Chapter 8 sets this against the
P6, which keeps values in the ROB.

## What an entry holds

The ROB has 32 entries (PRD G4), a circular queue with head and tail
pointers that carry a wrap bit. An entry holds no value, only what each
decision at the head needs:

- **May it commit?** `done`, set at dispatch for an instruction that
  completes there (a decode exception, a `fence`) or by any of three
  completion ports.
- **Does it trap?** `exc`, an exception found at decode or in execute.
- **Was it a mispredict?** `next_pc` and `mispredict`, written at
  dispatch with the next PC fetch followed and overwritten when an ALU
  resolves the branch.
- **What does commit change?** `rd`, `pd` and `pd_old`: `pd` goes into
  the committed map and `pd_old` is freed.
- **What is reported?** `pc` and `insn` (also for `mepc` and `mtval`),
  the access address, the load word and both source values, for RVFI.

Nothing is reset except `done`; the payload is written at allocation
before anything reads it.

## Two commits a cycle

The head is visible as two slots, the head and the entry behind it. Slot 0
commits when it is done. Slot 1 commits with it only behind a normal
slot-0 commit, and only if it is itself a plain done instruction: traps,
serializing instructions, fences and flushes stay on slot 0, so the
retirement logic never has to decide two exceptional events in one cycle.
With the predictor, slot 1 also waits a cycle when both slots would train
it, since it has one update port. An entry must be done the cycle before
it commits. Chapter 3 has what the second commit slot measured.

## RVFI at retire

RVFI reports at commit, `COMMIT_W` instructions a cycle (`NRET =
COMMIT_W`, PRD G19), slot 0 older. A retired instruction is reported with
its register write, because by commit the value is in the physical
register and is read from it for RVFI. That is the property peregrine's
scoreboard lacked, and the reason peregrine's battery runner and spike
lockstep carry over to an out-of-order core unchanged: they see an
in-order machine (Chapter 9).

RVFI on its own would hide the out-of-order execution completely. G19
adds three fields per retire slot so the testbench and the drill can see
it:

- `rvfi_rob_idx`, the ROB index the instruction held;
- `rvfi_iss_seq`, its issue sequence number: the order the stations
  selected in (ALU0, ALU1, LS within a cycle);
- `rvfi_dsp_lat`, its dispatch-to-commit latency in cycles (modulo
  2^16).

An instruction that issued after a younger one shows a larger issue
number while retiring first. The in-order report and the out-of-order
execution are then on one trace.

These fields are not free. The issue-sequence stamp, `r_iss` in the ROB,
is the endpoint of the worst timing path in every build measured (HAS
Chapter 5): the observation field lengthens the path it observes.
Chapter 10 counts the clock.
