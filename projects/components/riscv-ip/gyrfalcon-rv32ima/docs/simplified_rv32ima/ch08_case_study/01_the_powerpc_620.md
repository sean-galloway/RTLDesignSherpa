# The PowerPC 620

S&L Chapter 6 measures a real out-of-order machine instruction by
instruction. The 620 had out-of-order execution, distributed reservation
stations, renaming of every register file and a completion buffer for
precise exceptions, most of them new to a single chip at the time (S&L
§6.0). It has gyrfalcon's shape: an in-order front end, an out-of-order
middle and an in-order back end. Its measurements show which structures
limited it, and the choice gyrfalcon made about each one.

## Five stages, three buffers

The 620 has five stages with buffers between them (S&L §6.1):

- **Fetch** takes up to four instructions a cycle into an eight-entry
  instruction buffer.
- **Dispatch** sends up to four a cycle, in order. Each gets a station
  entry, a completion-buffer entry and, if it writes a register, a
  rename buffer. A source not renamed is read from the architected
  register file.
- **Execute** has six units, each with its own station of two to four
  entries. A result goes to its rename buffer and is forwarded to
  waiting instructions.
- **Complete** removes up to four finished instructions a cycle, in
  order, from the 16-entry completion buffer. S&L's complete is this
  book's commit.
- **Writeback** copies the committed results from the rename buffers
  into the architected register files.

The completion buffer is gyrfalcon's reorder buffer. The rename buffers
and the architected file are merged into one physical register file, so
gyrfalcon has no writeback stage: commit moves no value (G9; Section 8.2
compares the two).

## Branches

The 620 predicts twice. In fetch, a 256-entry two-way BTAC that holds
only taken branches supplies the next fetch address. In dispatch, a
2048-entry table of 2-bit counters (the BHT) overrides the BTAC when the
two disagree (S&L §6.3.1). The 620 can run past four unresolved
predicted branches; the fifth stalls at dispatch, and wrong-path work is
cancelled when its branch resolves (S&L §6.3.2). On integer code 89% to
91% of branches are resolved or predicted correctly (S&L §6.7), and
mispredicts waste 6.65% to 11.78% of fetch cycles (S&L Table 6.4).

gyrfalcon reads both of its tables in fetch, at peregrine's sizes (G12).
It has the same four-branch limit for the same reason: each unresolved
branch holds recovery state, one of four checkpoints in gyrfalcon (G13).
On the random streams the checkpoints were full on 43,607 cycles (HAS
Chapter 5). The 620 updates the BHT when a branch resolves; gyrfalcon
trains at commit, so a wrong-path branch never trains the predictor.

## Where dispatch stalled

S&L Table 6.7 sorts every dispatch stall cycle by cause. Station
saturation is the largest cause on every benchmark (22.36% to 42.70% of
cycles). Below it the order changes from benchmark to benchmark: rename
buffer saturation ranges from 1.36% to 34.13%, and "another to same
unit", which happens because each station takes one instruction a cycle
(S&L §6.4.2), from 7.17% to 24.30%. Three of these stalls map onto
choices in gyrfalcon:

- **Rename buffers.** The 620 has eight integer rename buffers and 16
  completion entries, so rename buffers can run out while completion
  entries are free. gyrfalcon's invariant `NUM_PREGS = 32 +
  ROB_ENTRIES` (PRD §4.1, G3) means the free list never runs out before
  the ROB does.
- **One write port per station.** gyrfalcon's ALU stations each have a
  second insert port, so both instructions of a pair can go to one
  station. The LS station has one, and on the two-wide random streams
  8,202 pairs split because both slots were memory operations (HAS
  Chapter 5).
- **The load/store station.** S&L §6.7 names the load/store unit as the
  620's hot spot. gyrfalcon's LS station is its largest (six entries
  against four, G11), but there is still one LSU.

## Memory ordering

In the 620, a store accesses the cache in order after it commits, and
loads may bypass pending stores. A store's address is checked for
aliases only then; on an alias the machine is flushed back to the load,
and a store never forwards data to a load (S&L §6.6.2). Between 21.05%
and 98.33% of loads bypassed a pending store, but at most 2.59% aliased
(S&L Table 6.10).

gyrfalcon takes the other side on both points. The store buffer forwards
to a matching load (G7), and a load waits until every older store has
its address (G14), so a load never needs a replay or a flush. The cost
is the loads that wait where the 620 would have gone ahead. No
speculative-load build of gyrfalcon exists, so that cost has not been
measured.

## Side by side

| | PowerPC 620 (S&L) | gyrfalcon | Row |
|---|---|---|---|
| Fetch / dispatch / commit width | 4 / 4 / 4 (§6.1) | 2 / 2 / 2 | G10 |
| Issue | up to 6, one per unit (§6.5) | 3, one per station; M ops from ALU1's | G5, G11 |
| Stations | six, 2 to 4 entries (Table 6.6) | three: 4, 4, 6 | G11 |
| Where values live | 8 integer rename buffers, copied to the architected file at writeback | one 64-register PRF, never copied | G3, G9 |
| In flight | 16 (completion buffer) | 32 (ROB) | G4 |
| Prediction | BTAC 256 at fetch, BHT 2048 at dispatch | BTB 32, BHT 256 at fetch, trained at commit | G12 |
| Unresolved branches | 4 (§6.3.2) | 4 checkpoints | G13 |
| Recovery | cancel at resolution | restore at resolution (default) or flush at the head | G8 |
| Loads against stores | bypass, no forwarding, flush on alias | wait for older addresses, forward | G7, G14 |
| Store queue | 6 x 8 bytes (Table 6.11) | 8-entry store buffer | G14 |

: The 620 against gyrfalcon

The 620 sustained an IPC of 0.99 to 1.44 on integer code and 0.96 to
1.77 on floating-point code, on SPEC92 traces (S&L §6.7, Table 6.2).
gyrfalcon's random streams are built to stress the machine, not to model
a workload (HAS Chapter 5), so the two IPCs cannot be compared.
