# The P6 Contrast

The P6 is the microarchitecture inside the Pentium Pro, II and III (H&P
§3.10), described by its own designers in S&L Chapter 7. It has
gyrfalcon's in-order front end, out-of-order core and in-order
retirement (S&L §7.1), and differs in one decision that shapes much of
the rest: the P6 keeps a result in the reorder buffer, gyrfalcon in one
physical register file, as the R10000 does (PRD G9).

## The P6's pieces

Each piece, led by the decision it serves:

- **Renaming names a ROB slot.** The register alias table (RAT) maps
  each logical register either to a ROB slot or to the retirement
  register file, with an RRF bit and a 6-bit address per entry. It
  renames three micro-ops a cycle through six read ports, with a bypass
  for a dependence inside the group (S&L §7.3.4), the job gyrfalcon's
  intra-pair bypass does (Chapter 2).
- **The ROB is the rename storage.** It has 40 entries of 157 bits,
  managed as a circular buffer; a micro-op's physical destination is its
  slot number, written through five writeback ports (S&L §7.5).
- **Committed values need a home of their own.** The retirement register
  file (RRF) holds them (S&L Table 7.1).
- **Operands are captured, not re-read.** A single central station of 20
  entries dispatches up to five micro-ops a clock. Its data fields
  capture operand values from six write ports: three for ROB reads and
  three for writebacks (S&L §7.4.1).
- **Memory order is kept by color.** The memory order buffer has a
  16-entry load buffer and a 12-entry store buffer. Each load is tagged
  with the youngest older store; the store buffer forwards on an address
  match, a load with a false conflict waits for that store to leave, and
  stores go to memory in program order once they retire (S&L §7.6).

H&P §3.10 gives the same totals: 40 renaming registers, 20 reservation
stations, 40 ROB entries, and up to three micro-ops renamed and committed
a clock.

## Commit: copy against rename

When a P6 micro-op retires, its value moves from its ROB slot into the
RRF; S&L §7.2.3 traces a result through ROB slot 14 into EAX. Every RAT
entry that still names the retiring slot must also be reset to point at
the RRF, by matching each entry against all three retirement pointers at
once (S&L §7.3.4.2).

At gyrfalcon's commit no data moves: the committed map takes the 6-bit
name `pd`, and `pd_old` goes back to the free list (MAS Chapter 4).

## Recovery

When the P6 mispredicts, the front end flushes and refetches at once
(S&L §7.2). The ROB clears the machine just before the first wrong-path
micro-op would retire (S&L §7.5), and the RAT resets every pointer to
the RRF (S&L §7.3.4). Recovery is simple because there is one reset
value: the RRF.

gyrfalcon's `FLUSH_RESTART` is the same method at the head. Because a
name is a register number, not a "committed" bit, the reset needs a
second map table: the committed map is copied over the speculative map,
and the free-list head returns to its committed position.
`CKPT_RESTORE` repairs earlier, when the branch resolves, from the map,
free-list head and store-buffer tail saved at its dispatch (Chapter 5).
On the two-wide random streams `FLUSH_RESTART` took 309,335 cycles and
the default 268,843 (HAS Chapter 5).

## Ports

A P6 source can come from the RRF, the ROB or a writeback bus (S&L
§7.5), and it is read before the station, which holds the value.
gyrfalcon's stations hold only tags; an operand is read from the PRF
after select, or from a CDB that carries it that cycle (PRD §4.4). The
PRF has two write ports, one per CDB, and nine read ports. Six serve the
three stations. Three serve the head: the two retiring `rd` values for
RVFI and the head CSR operation's `rs1` (MAS Chapter 2). The head A unit
adds none: it reads `rs1` on the CSR unit's port and `rs2` on commit
slot 1's `rd` port, which is free because nothing commits in slot 1
behind an A op (`gyrfalcon_core.sv`).

## What G9 costs gyrfalcon

The P6 frees a renaming register when its ROB slot retires and needs no
free list. gyrfalcon needs a free list, a `pd_old` field in every ROB
entry, a committed map, and the sizing invariant that keeps the free list
from running out first (PRD §4.1); a register is freed only when the
*next* writer of the same `rd` commits. Nor is the ROB narrow: it has no
result field, but carries the PC, instruction, memory address and data,
and both source values for RVFI. In return a value is
written once, read from one place and never copied. The Micro Architect's ruling
gives two more reasons (G9): it fits G3's 64 physical registers, and
garuda's floating-point registers can be added as a second PRF the same
way.

| | P6 (S&L Chapter 7) | gyrfalcon |
|---|---|---|
| Where a result is written | its ROB slot (§7.5) | its physical register, from a CDB |
| What commit does | copies the value into the RRF; resets matching RAT entries (§7.3.4) | writes `pd` into the committed map; frees `pd_old` |
| What recovery restores | every RAT pointer back to the RRF (§7.3.4) | the committed map (`FLUSH_RESTART`) or a branch checkpoint (`CKPT_RESTORE`) |
| Free renaming registers | implicit, the ROB's free slots | a free list; `NUM_PREGS = 32 + ROB_ENTRIES` |
| Where operands are read | RRF, ROB or writeback bus, before the station (§7.5) | PRF or CDB, after select |
| Station | one, 20 entries, holds values (§7.4.1) | three (4, 4, 6), hold tags (G11) |
| In flight / retire width | 40 / 3 (§7.5, §7.1) | 32 / 2 (G4, G10) |
| Store buffer | 12, forwarding by store color (§7.6) | 8, forwarding; loads wait for older addresses (G14) |

: Values in the ROB (P6) against values in the PRF (gyrfalcon)
