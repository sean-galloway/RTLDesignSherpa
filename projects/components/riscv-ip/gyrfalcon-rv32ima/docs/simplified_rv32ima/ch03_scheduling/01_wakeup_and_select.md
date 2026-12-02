# Wakeup and Select

## Tomasulo, with physical names

Renaming turns every source into a physical tag. Scheduling decides when
an instruction holding those tags may go. The template is Tomasulo's
(H&P §3.2 and §3.3, S&L §5.2.4): instructions wait in reservation
stations, every result is broadcast with its tag on a common data bus,
and a waiting instruction compares its source tags against the bus and
marks a source ready on a match.

gyrfalcon keeps the shape and changes what the tag names. In Tomasulo's
machine the tag is the reservation station that will produce the value,
and the station captures the value from the bus. In gyrfalcon the tag is
the physical register, and the value stays in the register file: a
station entry holds only tags and ready bits, and the operands are read
from the register file after the entry is selected (issue-then-read, PRD
§4.4). The renaming of Chapter 2 already gave every value a name, so the
stations need not hold values too.

## The stations and the buses

| Station | Entries | Takes | Leaves |
|------|------:|-----------------|-------------------------------|
| ALU0 | 4 | ALU ops, branches, JAL, JALR | when selected |
| ALU1 | 4 | the same, and every M op | when selected |
| LS | 6 | loads and stores | when the LSU is done with it; a replay sends it back to waiting |

: Reservation stations (`RS_ALU_ENTRIES`, `RS_LS_ENTRIES` defaults, PRD G11)

Dispatch puts an ALU op into the emptier ALU station. One module,
`gyrfalcon_rs`, builds all three; the LS instance keeps a selected entry
(`KEEP = 1`) because a load can replay.

Two CDBs carry four producers (PRD G11, as built at stage 2):

- **CDB0**: the head CSR unit's `rd` write, then the multiplier, then the
  divider, then ALU0, in that priority. ALU0 holds a cycle when it loses.
- **CDB1**: the LSU's load writeback (or the head A unit), then ALU1.
  ALU1 does not select an ALU op in a cycle that would collide with a
  load (the LSU-first rule).

A busy bit per physical register is cleared by its CDB write. Each CDB
also writes the register file, two write ports in all.

## One cycle: wakeup, select, bypass

In one cycle a station:

1. **Wakes up.** Each waiting source compares its tag with both CDB
   tags. A match makes the source ready at the edge, and usable already
   in this cycle.
2. **Selects.** Among entries whose sources are ready or on a CDB now,
   it picks the oldest: the smallest `rob - rob_head`, modulo the ROB
   size. Every live entry is within 32 of the head, so the modular
   difference orders them.
3. **Bypasses.** The selected entry's operands come from the register
   file, or from the CDB that is broadcasting them this cycle
   (`sel_byp1`, `sel_byp2`).

The selected instruction executes in the next cycle. An instruction
dispatching while its source is on a CDB checks the buses too, and
enters the station already ready. The earliest issue is one cycle after
dispatch (HAS Chapter 5).

The tag compares use CDB tags that come from registers, the execute
registers and the LSU's second stage, so the compare starts early in the
cycle. The CDB data arrives late and goes only to the operand mux.

## Back to back

A dependent ALU op issues the cycle after its producer. The producer is
selected in cycle t and executes in t+1, broadcasting its tag; the
consumer wakes and is selected in t+1 and executes in t+2, its operand
taken off the CDB. A chain of 200 dependent `addi` retired in 201 cycles
(TASK-001 stage 2). A load's consumer waits for the load's writeback on
CDB1, two cycles after the load issues.

Oldest-first is a policy, not a requirement for correctness: any ready
entry may go. It is chosen because the oldest instruction is the one
nearest the head, where commit is waiting for it.

## The issue-sequence stamp

PRD G19 asked for observation fields on RVFI so a testbench can see the
out-of-order schedule. One of them is the issue sequence: a 16-bit
counter, and each station select takes the next number (ALU0, then
ALU1, then LS within a cycle). The ROB entry keeps its last number in
`r_iss`, and commit reports it as `rvfi_iss_seq`.

It is a debug field, and it set the clock. The ROB write of `r_iss`
depends on which entry each select picked, so it sits at the end of the
select chain. At stage 4 every two-wide build failed timing on one path
family, 31 logic levels from the ROB head's commit decode through the
CDB tag, wakeup in the LS station and the select chains into `r_iss`
(HAS Chapter 5). Wakeup and select is the expected critical path of an
out-of-order core (PRD G22); the stamp behind it lengthens it. Chapter 6
has the path as it stands in the finished design.
