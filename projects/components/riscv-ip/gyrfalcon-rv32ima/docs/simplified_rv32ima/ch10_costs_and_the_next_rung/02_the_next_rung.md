# The Next Rung

## What garuda takes

garuda, rung 5, is gyrfalcon's machine with the F extension. It does not
get a new pipeline; it gets a second register class through the one
gyrfalcon already has (PRD §1; the falcon-suite design, rung 5):

| gyrfalcon structure | What garuda adds to it |
|---------------------|------------------------|
| Rename: one map table, one free list, one physical register file | An FP map, free list and a 48-entry FP register file beside the integer ones |
| Three reservation stations | Two FP reservation stations (add / FMA, divide / square root) feeding long-latency FP units |
| The ROB, retiring in order | The `fcsr` accrued flags (NV, DZ, OF, UF, NX) carried in each entry and merged at retire, so they are precise |

: From rung 4 to rung 5

The reason the flags merge at retire is the reason gyrfalcon has a
reorder buffer at all: an instruction that executed early may still be
on a wrong path, and a flag it set must vanish with it.

## What gyrfalcon named and did not build

Each of these is the next step past a decision this book measured or
explained. None is part of gyrfalcon.

- **Memory-dependence prediction.** A load never issues past an older
  store whose address is unknown (G14, Chapter 6). Store-set prediction,
  with load replay when the guess is wrong, is the standard next step;
  it trades a recovery path for the loads that wait today.
- **A non-blocking D\$.** amber is blocking, so the out-of-order core
  has several memory operations queued and one D\$ access in flight. A
  lockup-free D\$ (jet) behind gyrfalcon is recorded in G15 as a later
  option.
- **A register between the LS station and stage A.** The per-port stall
  put stage A's classification in front of the LS select, and that path
  sets the clock of every build (Chapter 6). Holding the select in a
  register would cut it; the HAS names it as a follow-up.
- **The coherent reservation.** On one hart nothing but the hart itself
  can break an LR / SC reservation. In a coherent system a snoop to the
  reserved line must clear it. gyrfalcon leaves a named hook for that
  (PRD §4.9, onyx N2) and builds no second hart (Chapter 7).
- **Full riscv-formal.** The PRD rules it disproportionate for an
  out-of-order core (S&L §8.4 supports the stance) and replaces it with
  the targeted proofs of Chapter 9.

## Where the ladder stops

gyrfalcon is deliberately not BOOM: it is SystemVerilog, small enough to
hold in your head, and its simplifications are chosen, not forced (PRD
§2). It retires two instructions a cycle at most, maps 32
architectural registers onto 64 physical ones (x0 fixed to p0), holds 32 instructions in
flight, and runs one hart. The width, the register count and the ROB
size are parameters (`COMMIT_W`, `NUM_PREGS`, `ROB_ENTRIES`), and the
structures that depend on them were built to be read.
