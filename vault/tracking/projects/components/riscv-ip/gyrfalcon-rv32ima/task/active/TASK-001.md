# TASK-001: build gyrfalcon, the out-of-order RV32IM / RV32IMA core, in the PRD §7 stages

**Priority:** P2
**Status:** active (filed and started 2026-11-29; stage 1 of 6 done)
**Owner:** Claude (owner, 2026-11-29: "start gyrfalcon with the PRD")

## What

The [PRD](../../../../../../../../projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md)
v0.1, all 22 rows DECIDED 2026-11-29. Built in stages, each gated before
the next (PRD §7):

1. Scalar out-of-order core (`DISPATCH_W=1`, `CACHE_EN=0`, predict-not-
   taken, `FLUSH_RESTART`): ALU, LSU + store buffer, traps, CSRs. Gate:
   rv32ui + rv32mi lockstep, rename and memory directed suites.
2. The M unit passing in the background. Gate: rv32um, arch-test M.
3. Dual issue and dual commit. Gate: all of the above at `DISPATCH_W=2`,
   plus random streams (G18).
4. Predictor and `CKPT_RESTORE`. Gate: peregrine's predictor streams,
   recovery suites in both modes, retire-trace equivalence across modes.
5. I$, amber D$, AXI fabric, CLINT. Gate: everything at `CACHE_EN=1`,
   `fence.i`, the interrupt suite.
6. gyrfalcon-A (`A_EXT=1`). Gate: rv32ua, arch-test A, A directed suite;
   the baseline trace unchanged.

Then targeted formal (PRD §5), the FPGA measurement (G22), HAS/MAS, the
book and core_drills mode 4 as their own items.

## Blocked by

Nothing since 2026-11-29: riscv-ip/common-rv32i TASK-004 (the shared blocks
move, PRD G16) is closed. The blocks are `rv32_csr` (`A_EXT`), `rv32_mdu`,
`rv32_bpred` and `rv32_icache` (`FETCH_W=2` for the fetch pair, unit-tested),
`rv32_clint`, `rv32_uc_axi`, `rv32_axi4_arb`, and `rv32_csr_pkg`, all under
`projects/components/riscv-ip/common-rv32i/rtl/`.

## Progress

### Stage 1, scalar out-of-order core -- done 2026-11-29

As built (`rtl/`, `DISPATCH_W = COMMIT_W = 1`, `CACHE_EN = 0`, `BP_EN = 0`,
`M_EXT = 0`, `FLUSH_RESTART`):

- `gyrfalcon_rename` (spec and committed maps, a three-pointer free list
  whose committed head makes a flush one pointer copy, busy bits),
  `gyrfalcon_rob` (32 entries, three completion ports), `gyrfalcon_rs`
  (wakeup on both CDBs and oldest-ready select in one cycle, CDB data
  bypassed into the operand; `KEEP` mode for the LS station), `gyrfalcon_lsu`
  (store buffer = store queue, address stage A, load writeback B, in-order
  drain), `gyrfalcon_prf`, `gyrfalcon_core`; shared `rv32i_decode`,
  `rv32i_imm_gen`, `rv32i_alu`, `rv32_csr`.
- Choices inside the PRD rows, made in the build:
  - decode, rename and dispatch are one stage from the fetch register in
    the scalar build (the §4.1 D / R / DS split comes with dual issue);
  - a JAL redirects fetch at dispatch (its target is known there, G13);
  - serializing instructions (G17) execute at the ROB head with no
    station; the head CSR op writes rd over CDB0, which is idle behind it;
  - LSU first on CDB1 (G11) is ALU1 not selecting while a load is in A;
  - a load that partially overlaps an older store replays to its station
    and waits for a drain instead of stalling the LS pipe (a stall
    deadlocks against an older load still in the station);
  - fence and fence.i wait for the committed stores to drain, not for an
    empty buffer (a younger store can hold an entry behind the fence);
  - mem_wait holds the whole core, peregrine's cacheless contract.
- Verification (`dv/`): peregrine's battery runner and TB base loaded by
  path (PRD §5, unchanged); `GyrfalconTB` changes one check: every memory
  write is a retired store (a wrong-path load may read).  Directed
  `rename_basic.s` and `mem_basic.s`, each locked to spike and required to
  reach its machine states (counted off internal signals): ROB full with
  the free list empty; forward, replay, a load held by an unknown store
  address, store buffer full, mispredict, out-of-order completion.
  House GTKW in `dv/tests/GTKW/`.

Gate results:
- FULL `make clean-all && make run-all-full-parallel`: 12/12, 0 reruns.
- rv32ui 42/42 (ma_data as peregrine's expected fail), rv32mi 12/12 (the
  four peregrine exclusions), spike lockstep at func and full.
- Directed rename and memory: pass at 0, 10 and 25% mem_wait (5 runs each
  at full); rename_basic reached ROB-full-and-free-list-empty in 8 cycles.
- Mutants, each caught: forwarding from the oldest overlapping store
  (mem_basic test 2, rv32ui ld_st); no map restore on flush (rv32mi
  lw-misaligned); no older-store-address rule for loads (mem_basic test 4,
  after test 4 was strengthened to a two-load pointer chase: with one load
  feeding the store address the mutant survived, the race never opened).

Not covered by stage 1: interrupts are built (taken at the head, the
peregrine mret rule) but untested until the stage-5 interrupt suite.

### Stage 2 -- on hold for the plan review

2026-11-29 (owner: "Do all of these for gyrfalcon before proceeding so I
can see the plans before coding too much"): stage 2 waits on the owner's
review of the HAS / MAS v0.1 plan (gyrfalcon-rv32ima TASK-002, closed),
in particular the open questions in MAS 4.7-4.11.
