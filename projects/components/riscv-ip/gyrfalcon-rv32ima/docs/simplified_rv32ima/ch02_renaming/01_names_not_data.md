# Names, Not Data

## Two of the three hazards are about names

H&P §3.1 sorts dependences into three kinds. A true dependence carries a
value: `add x5, x1, x2` then `sub x6, x5, x3`. The other two carry
nothing. An antidependence (a later write to a register an earlier
instruction still reads) and an output dependence (two writes to the same
register) exist only because the program reused the name `x5`. Executed
out of order, they become the WAR and WAW hazards.

An in-order pipeline never sees them: a later instruction cannot write
before an earlier one reads, because it cannot run before it. An
out-of-order core can. H&P §3.2 states the cure: these are name
dependences, and register renaming eliminates them. Give every write its
own storage, and a later write can no longer overwrite a value an earlier
reader still needs (WAR), and two writes can no longer race for the same
place (WAW). Only true dependences are left, and those are what the
stations wait on (Chapter 3).

## gyrfalcon's three structures

The renaming is an explicit map table and free list, 32 architectural
registers over 64 physical ones (PRD G3), in `gyrfalcon_rename`. It is
the organization S&L §5.2.2 walks through on the IBM RS/6000 floating-
point unit: a map table, a free list, and a queue of registers waiting to
be returned.

| Structure | Size | What it holds |
|-----------|------|---------------|
| Speculative map `r_spec_map` | 32 x 6 bits | Each `x` register's newest physical register, including in-flight writes; read at dispatch |
| Committed map `r_com_map` | 32 x 6 bits | The same, for committed instructions only: the architectural state |
| Free list `r_fl` | 32 x 6 bits | Physical registers no one owns, a ring with three pointers (Section 2.3) |
| Busy bits `r_busy` | 64 bits | One per physical register: allocated and not yet written |
| Physical register file | 64 x 32 bits | Every value, architectural and speculative |

: Rename state (RTL defaults, `gyrfalcon_rename.sv` and `gyrfalcon_prf.sv`)

At reset both maps are the identity (`xi` to `pi`), and the free list
holds `p32` to `p63`. `x0` maps to `p0` forever. `p0` is never written,
never busy and reads zero, so it is never allocated and never freed.

An instruction that writes `rd` takes the register at the head of the
free list and writes it into `r_spec_map[rd]`. Its sources read
`r_spec_map` and come out as physical tags. The stage-1 rename suite
checks both hazards directly (MAS Chapter 4): a register written five
times in a row, with readers between the writes, each reader seeing the
write before it; and a reader stuck behind a load still seeing the old
value after an independent younger write to the same register has
executed.

## Where the values live

gyrfalcon keeps every value, old and new, in one merged physical
register file, as the R10000 does (PRD G9): a result is written once, by
its CDB, into the physical register rename gave it, and stays there
until that register is freed. Commit moves only 6-bit names, into the
committed map and back to the free list, so the ROB holds no value
field. Chapter 8 sets this against the P6, which keeps values in the ROB.

## What it costs

The sizing rule is in the RTL: `NUM_PREGS` must equal 32 + `ROB_ENTRIES`
(`gyrfalcon_rename` stops elaboration otherwise). With a 32-entry ROB
(G4) that is 64. The free list therefore holds at most 32 registers, one
per ROB entry, and it runs empty only when 32 instructions that each
write a register are in flight, which is a full ROB. A free register is
never what stops dispatch before the ROB does. The rename suite builds
that exact state on purpose and counted 8 cycles of a full ROB with an
empty free list at stage 1 (MAS Chapter 4).

The price is storage. Against the 32 registers an in-order core keeps,
the register file doubles, from 1,024 bits of values to 2,048. Renaming
adds two 192-bit maps, a 192-bit free list and 64 busy bits, and under
`CKPT_RESTORE` four more copies of the speculative map in the
checkpoints (Chapter 5). The file also gains ports: two writes, one per
CDB, and nine reads (MAS Chapter 2). None of it is block RAM. The
register file, maps and ROB are flops, with 128 LUTs used as memory
(HAS Chapter 5).

The other price is that a name now has to be translated twice an
instruction, at dispatch and at commit, two instructions a cycle. The
next section is how the pair is renamed in one cycle.
