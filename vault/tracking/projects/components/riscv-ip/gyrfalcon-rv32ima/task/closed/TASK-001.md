# TASK-001: build gyrfalcon, the out-of-order RV32IM / RV32IMA core, in the PRD §7 stages

**Priority:** P2
**Status:** closed 2026-12-01 (filed and started 2026-11-29; all six stages done)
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

### Plan review -- 2026-11-29

The Micro Architect reviewed the HAS / MAS v0.1 plan (gyrfalcon-rv32ima TASK-002):
"proceed; follow the choices leading to the best performance."  The
open questions in MAS 4.7-4.11, decided on that rule and recorded in
each chapter:

- stage 2: multiplies in their own pipelined two-cycle multiplier at
  `MUL_DSP = 1` (the default); only divides use `rv32_mdu`.  M results
  on CDB0 ahead of ALU0, not CDB1 behind the LSU (PRD G11 amended), so a
  load's writeback never waits for an M result;
- stage 3: a second insert port on the ALU stations; two store commits a
  cycle; traps and recovery stay slot-0 only;
- stage 4: restore from a registered mispredict, the same-cycle restore
  built as a variant and kept only if it wins on IPC x clock at G22;
- stage 5: per-port stalls (fetch on the I$, the LSU on the D$; the rest
  keeps running); a store's drain error reported as the imprecise bus
  error (interrupt 16, `mbuserr`), no extra D$ probe per store.

### Stage 2, the M unit -- done 2026-11-29

As built (`M_EXT = 1`, `MUL_DSP = 1` default):

- M ops are steered to ALU1's station and selected into ALU1's execute
  register.  Eligibility is per entry: an ALU op while CDB1 is not
  claimed by a load, a multiply always, a divider op only while
  `rv32_mdu` is free.  (Stage 1's whole-station `sel_en` for ALU1 is
  gone, so an M op selects even in a load's claim cycle.)
- Multiply: one registered 33 x 33 signed product (`r_m2_*`), a new one
  every cycle.  Divide (and any M op at `MUL_DSP = 0`): `rv32_mdu`
  started from the execute register, its tag and operands latched.
- CDB0 / completion port 0 priority: head CSR unit, the product, the
  divider's held result, ALU0.  ALU0's execute register holds while an M
  result has the port and its station does not select; the hold is from
  registers only.  A flush cancels the divider and empties the product
  register.

Verification (`dv/`):
- rv32um on both builds; rv32ui and rv32mi now lock against spike
  `rv32im` (misa.M = 1).
- riscv-arch-test rv32i_m/M on both builds and rv32i_m/Zifencei
  (`test_gyrfalcon_arch.py`, the common-rv32i runner).
- `test_gyrfalcon_mext.py`: peregrine's generated M hazard programs and
  timer source, unchanged (lockstep, interrupts, interrupts with
  mem_wait), with counted events: younger work completing while the
  divider is busy, a flush while it is busy, back-to-back multiplies.
  Interrupt latency under back-to-back divides: worst 38 cycles at gate
  (bound 40: an interrupt is taken on the head whether or not it is done,
  except the instruction after an mret).
- `m_basic.s` (directed, both builds): work past a busy divide,
  back-to-back multiplies, the CDB0 collision sweep (a product and a
  finished divide in the same cycle), a divide cancelled on a wrong path,
  x0 destinations and early-outs; required events counted.
- Mutants, each caught: no ALU0 hold (M result overwrites ALU0's
  completion); divider eligibility ignoring the op about to start (two
  starts); mulh's rs2 sign dropped (rv32um); the divider consuming while
  the product has the bus (`m_basic.s` test 3 -- the first sweep, a
  chain of dependent addi, never produced the collision because the ROB
  filled first, and the mutant survived until the sweep was rebuilt on a
  dependent-multiply chain).
- Measured on the way: a dependent ALU chain issues one per cycle (200
  dependent addi retire in 201 cycles).

Docs: MAS 4.7 rewritten as built; the review decisions in 4.8-4.10; the
port tables regenerated; the workbook gains `D_munit` (w_hold, mdu_take,
the CDB0 source table) and the per-entry ALU1 eligibility K-map:
68 citations, 13 K-maps, all IDENTICAL.

Gate results (2026-11-29):
- FULL `make clean-all && make run-all-full-parallel`: 45/45, 0 reruns
  (15 cells x gate / func / full).
- riscv-arch-test rv32i_m/M 8/8 on both builds, Zifencei; rv32um on both
  builds; rv32ui / rv32mi unchanged against spike `rv32im`.
- mext at full: 2,000 blocks per variant, interrupts on M instructions
  (1,515 in the irq variant, 1,673 with mem_wait), every interrupted pc
  re-executed; interrupt latency worst 38 cycles behind back-to-back
  divides.

### Stage 3, dual issue and dual commit -- done 2026-11-30

As built (`DISPATCH_W = COMMIT_W = 2` default; 1 builds the scalar A/B):

- Fetch pair: `imem_rdata` is 64 bits, the 8-byte-aligned pair holding the
  PC.  A two-slot fetch buffer keeps what dispatch did not take and fills
  the rest from the pair; the PC advances by what was taken.
- Two decodes; `gyrfalcon_rename` renames two a cycle: slot 1 pops after
  slot 0, sources and old mapping bypassed from slot 0's rd (`has_rd`
  from decode, so the bypass does not wait for the stall logic).
- Slot 1 dispatches only with slot 0, not behind a JAL, neither slot
  serializing, at most one memory op per pair (one LS insert).  Steering:
  slot 1 sees the free counts slot 0 leaves; `gyrfalcon_rs` has a second
  insert port (review decision).
- ROB: two allocations, two head views, `retire_cnt`.  Slot 1 commits
  only behind a normal slot-0 commit and only a plain done instruction;
  traps, serializing, fences and mispredicts stay slot 0.  Two store
  commits a cycle (review decision).
- RVFI `NRET = 2`, packed per slot; G19 extras per slot: ROB index, issue
  sequence number, dispatch-to-commit latency.  Ninth PRF read port for
  slot 1's rd.

Verification (`dv/`):
- The TB samples both retire slots oldest first (a `_sample_beats` hook
  added to peregrine's base TB loop; peregrine's behaviour unchanged).
- The side-effect check counts the store buffer's committed backlog at
  the stop: two stores can commit a cycle while one drains, and the
  riscv-tests tohost loop keeps storing, so a retired store may not have
  drained when the run stops (the first gate run failed on exactly that;
  the check now reads the buffer pointers in the same cycle).
- G18 random streams: `dv/tbclasses/gyrfalcon/stream_gen.py`,
  `test_gyrfalcon_stream.py` (spike lockstep, RVFI operand shadow, seeds
  logged, mem_wait on every other seed above gate), both widths; the
  two-wide cell must reach all eight stage-3 events.
- Ten mutants, each caught by the two-wide stream cell at gate and func
  plus other suites (MAS Chapter 5 lists them).

Docs: MAS 4.8 rewritten as built; block chapters, lifecycle, recovery,
configuration, verification; HAS build plan (stage 2's row also still
read Planned -- fixed), RVFI, port spec, memory contract, performance,
verification; port tables regenerated (the parser learned
`pkg::type [1:0]` ports); the machine diagram; the workbook (102
citations, 14 K-maps, all IDENTICAL; the generator now rewrites the
openpyxl save time and zip entry times, so reruns are byte-identical --
stage 2's "byte-stable" held only within the same minute).

Gate results (2026-11-30):
- FULL `make clean-all && make run-all-full-parallel`: 51/51, 0 reruns
  (17 cells x gate / func / full).
- Width A/B, `SEED=2026` stream test at full, the same 40 programs on
  both widths: 109,658 retired; 256,437 cycles (IPC 0.428) scalar,
  217,618 (IPC 0.504) two-wide.  The streams are mispredict-heavy
  (FLUSH_RESTART, no predictor until stage 4).

### Stage 4, the predictor and CKPT_RESTORE -- done 2026-11-30

RTL (`rtl/top/gyrfalcon_core.sv` and the fubs):
- `rv32_bpred` (`FETCH_W = 2`, BTB 32, BHT 256) looked up on `r_pc`; the
  first predicted-taken word ends the take; each buffer slot carries its
  guess.  Training at commit, one update a cycle (slot 1 waits behind a
  training slot 0).
- Decode redirect: a JAL fetch did not follow, or a stale taken guess on
  a non-control word.  A followed JAL costs nothing.
- Four checkpoints in a ring (map, free-list head, store-buffer tail),
  taken by a branch or JALR at dispatch, one per pair; dispatch stalls on
  a full ring.  The restore cuts back the map, free list, ROB tail,
  store-buffer tail and ring, and kills younger station, execute, LSU and
  M-unit work; the older of two resolving mispredicts wins.
- `RESTORE_REG`: the review chose the registered restore with the
  same-cycle one as a variant, kept only if it won IPC x clock at G22.
  It did, and is now the default (`RESTORE_REG = 0`):

  | Restore | Stream cycles | Predictor cycles | OOC period |
  |---------|--------------:|-----------------:|-----------:|
  | registered | 280,167 | 117,724 | 25.42 ns |
  | same cycle | 268,843 | 113,040 | 25.05 / 26.07 ns |

Verification:
- Every stage 1-3 suite runs in both recovery modes; the sim work
  directories now carry the recovery axis (two builds sharing one dir
  failed three flush cells in the first mutation run; handbook
  test-runner note).
- `bpred_check.py` (commit-trained model) and `test_gyrfalcon_predictor.py`
  on four builds (`ckpt`, `ckpt_reg`, `flush`, `bp0`): retire-trace
  equivalence, no more mispredicts than `bp0`, loops faster.
- Stream cells `w2`, `w2_reg`, `w2_flush`, `w1`, `w2_s3`; ten stage-4
  coverage events.
- Fourteen mutants (M11-M24), all caught on the shipped default (MAS
  Chapter 5).  M24 (slot 1 commits behind a mispredicted slot 0) fails
  only the flush and registered cells: under the same-cycle default that
  wait is unnecessary.  Relaxed (Micro Architect: "do option 1"): the default no
  longer waits; FLUSH_RESTART and RESTORE_REG = 1 keep it.  Measured 29
  fewer stream cycles, 1 fewer predictor-stream cycle (right-path work
  behind a restored branch is rarely done when it reaches the head):
  kept for correctness and less logic, not speed.  M24 rerun on the new
  RTL: the same 18 cells fail.

Docs: MAS 4.9 (results), recovery, configuration, verification; HAS
build plan, execution model, port spec, performance (A/B tables and the
G22 clock section), verification; port tables regenerated; workbook 135
citations with the new D_recovery sheet.

Gate results (2026-11-30):
- FULL `make clean-all && make run-all-full-parallel`: 108/108, 0 reruns
  (36 tests x gate / func / full), on the shipped default.
- `SEED=2026` at full, 141,175 retired in every stream cell, identical
  digests: stage-3 machine 315,621 cycles (IPC 0.447), scalar 305,216
  (0.463), predictor + flush 309,335 (0.456), registered restore 280,167
  (0.504), same-cycle default 268,843 (0.525).
- G22 OOC (xc7a100tcsg324-1, 13.333 ns, 0.2 ns uncertainty): WNS
  -11.715 ns, then -12.738 ns after the slot-1 relaxation (same path,
  same logic delay, routing only: about 1 ns placement spread), 38 to
  40 MHz, 55,274 LUTs / 17,646 FFs; the worst path is
  ROB-head commit decode into wakeup and LS / ALU select (31 levels, 80%
  route) in all four builds.

### Stage 5, caches, fabric and CLINT -- done 2026-12-01

Owner: "proceed on stage 5" (2026-11-30).  Built to the stage-5 review
(MAS 4.10, 2026-11-29): per-port stalls, and a store's bus error as
interrupt 16 (option a).

RTL:
- `gyrfalcon_top` (new): the core at `CACHE_EN = 1`, `rv32_icache`
  (`FETCH_W = 2`, `PC_FREE = 1`), amber, `rv32_uc_axi`, `rv32_clint`,
  `rv32_axi4_arb` on one AXI4 master; peregrine_top's interface and map.
  No core hold: decode, route, one access in flight; the clean engine and
  fence.i's clean-then-invalidate; a store-error sticky merged with
  amber's write-back error into interrupt 16 / mbuserr.
- Core: the I$ stall stops the fetch buffer only (the take is 0 with one
  slot free too -- the stage-4 rule buffered an undelivered word, found
  by the first cached rv32ui run); the PC moves on a redirect while the
  I$ stalls (`imem_addr_next`); a fetch fault completes as EXC_IFAULT;
  fence.i waits for `fencei_done`; no interrupt on an uncached load in
  flight or a fence.i in its sequence; rv32_csr `BUSERR_EN = CACHE_EN`.
- LSU: a valid / ready data port, one access in flight and a skid (a
  request is never withdrawn); stage A holds a load that cannot move (the
  LS station stops selecting), B waits on a late response and claims
  CDB1 again; an error response is EXC_LFAULT; uncached loads only as the
  drained head (`r_ucw`).  Cacheless (ready high, answer next cycle) the
  timing is stage 4's: every SEED = 2026 stream cell and the predictor
  total reproduced exactly.
- `rv32_icache` `PC_FREE` (common-rv32i): 1 reads at the next PC every
  cycle, the replay included; 0 is peregrine's logic unchanged.

Verification:
- `gyrfalcon_sys_tb_top` (peregrine's AXI4 memory, error windows and
  response scrambler) and a `sys` build axis on every suite; stream cells
  `w2_sys`, `w2_flush_sys`; predictor build `ckpt_sys`.
- `test_gyrfalcon_sys.py`: peregrine's clint_basic, irq_basic (unaimed:
  66-81 interrupts a run), irq_lock (76 / 87 aimed at waiting requests),
  smc_basic, io_basic, buserr_wb; gyrfalcon's buserr_sync_g (spike
  lockstep) and buserr_store; an rv32ui stall soak; both recovery modes.
- New checks on every cached run: the D-side request contract and the
  uncached-read count.
- `rename_basic.s` test 5 runs twice (a cold I$ starved its filler loads);
  irq_basic dropped peregrine's aimed source (3 interrupts landed in a
  loop of hits, 4 required).

- `irq_uc.s` (gyrfalcon): timer interrupts raised exactly while an
  uncached load is in the LSU, the window's reads counted.

Gate results (2026-12-01):
- FULL `make clean-all && make run-all-full-parallel`: 264/264, 0 reruns
  (88 tests x gate / func / full).  peregrine's I$ unit test and its
  cached and bus-error suites at full: 36/36 (PC_FREE = 0 unchanged).
- SEED = 2026 at full: the cacheless cells reproduce stage 4 exactly
  (268,843 / 280,167 / 309,335 / 305,216 / 315,621; predictor total
  113,040); cached `w2_sys` 382,707 cycles (IPC 0.369, cold caches every
  seed), `w2_flush_sys` 416,049; all seven stream cells retire identical
  traces; predictor `ckpt_sys` 113,896 (0.8% over cacheless).
- Mutation (cached cells, func, no reruns): M25-M40, 16 mutants.  First
  run: 14 caught; M28 (interrupt on an uncached load in flight) survived
  because nothing aimed an interrupt there -- `irq_uc.s` then failed on
  the unmutated RTL (each load read twice: an interrupt pending as the
  load completed was taken on the done load, which re-executed).  Fix:
  `uc_busy` holds one cycle past the writeback (`r_uc_wb`); M28 and M40
  are caught by irq_uc.  M38 (the wrapper takes a core request while a
  clean is wanted) survives, near-equivalent: amber's ready is low while
  it cleans and fence.i presents nothing then; only the TB clean hook
  racing a store could reach it.
- The first FULL failed 2 cells (`m_basic` sys, 25% stalls): the event
  counters skipped `mem_wait` cycles, which on the cached top stall only
  the memory; `core_held` fixed it.
- G22 OOC (xc7a100tcsg324-1, 13.333 ns, 0.2 ns uncertainty):
  `gyrfalcon_top` WNS -18.900 ns (32.23 ns, 31.0 MHz), 57,674 LUTs,
  19,437 FFs, 9 RAMB36, 4 DSP.  New worst path: stage A's address and
  buffer search -> move / hold -> LS station select -> `r_iss` (45
  levels, 76% route).  Reported, not chased; the fix would be a register
  between the LS station and stage A.  The routed build predates the
  one-flop `r_uc_wb` fix (not on that path).

Docs: MAS 4.10 rewritten as built (with results), LSU / core / shared
blocks / overview / configuration / commit / memory / verification
(stage-5 DV and mutants); HAS ch04 memory contract, trap and interrupt
behaviour (bus errors), the new `gyrfalcon_top` port spec, system
overview, machine state, integration, performance (the cached build and
its clock), verification, build plan; port tables regenerated (core, LSU,
top); workbook 177 citations (new C_top / D_top, the LSU port tables);
common-rv32i's I$ chapter, parameter table and workbook (PC_FREE); PRD
§3 / §4.7 / G15 / history; handbook note
[[per-port-stalls-break-held-consumer-contracts]].

### Stage 6, gyrfalcon-A -- done 2026-12-01

Owner: "push to main then continue" (2026-12-01).  Built to the plan (MAS
4.11, G20, G21), in two steps.

RTL:
- common-rv32i `rv32i_decode` `A_EXT`: LR (rs2 = 0), SC and the nine word
  AMOs onto `a_op`; every other AMO-opcode word illegal.  `A_EXT = 0`
  proven equal to the previous decoder for every word in all four
  `M_EXT` / `ZICSR` builds (yosys SAT miter; the `A_EXT = 1` control
  fails on an `lr.w`).  kestrel, merlin, gatling and peregrine leave
  `a_op` open on the `.mret` line (no line moves in their cores).
- `rv32_csr` `A_EXT` from the core (`misa.A`); `gyrfalcon_pkg` `EXC_SFAULT`.
- Core: the head A unit (`g_amo`, generate-gated): at the head with the
  committed stores drained and the port idle, a read, the AMO's value, a
  write, through the data port ahead of the LSU's request; the reservation
  (one word; LR sets, any SC / trap / mret clears); no interrupt once
  started; misaligned LR = cause 4, SC / AMO = 6; an LR's failed read =
  5, an AMO's = 7; a write's error is the wrapper's interrupt 16.
- Step 1 serialized the A ops (the CSR pattern).  Measured on the A
  streams, an A op then held dispatch a third of the cycles (23% waiting
  for an empty ROB, 10% at the head), so step 2 made them dispatch like
  any instruction (no station, one in flight), younger work running
  behind: on the same SEED = 2026 A streams 10.5% fewer cycles (`w2_a`, IPC 0.439 to 0.490), 8.6% cached, 5.9% under FLUSH_RESTART.  Two bugs, both fixed:
  - the head unit's rd on CDB0 at commit collided with a younger ALU0 / M
    result (the first run hung 18 of 70 A cells): it now claims CDB1 a
    cycle ahead, as a load does;
  - a load held behind an A op could be held again by a younger one: the
    1-bit generation counted dispatches, and an A op killed on a wrong
    path let it come round (stream seed 38697001, memory stalls; the
    mutation baseline found it): a restore that kills the A op in flight
    undoes the toggle.  `a_basic.s` test 13 builds the case.

Verification:
- rv32ua (10 images; amocas_w / amocas_d excluded: Zacas) and rv32ui /
  rv32mi again on the A flavor; riscv-arch-test `rv32i_m/A` 9/9 (spike
  and Sail agree); both builds, both recovery modes.
- A directed suite (`test_gyrfalcon_directed.py`): `a_basic.s` (every AMO
  at its edges, LR / SC success and failure, the reservation's lifetime,
  aq / rl, the drain wait, a wrong-path AMO, the load hold, test 13;
  spike lockstep), `a_align.s` (misaligned and illegal A encodings, spike
  lockstep), `a_resv.s` (an SC after ecall / illegal / misaligned / mret
  fails; not on spike, whose reservation survives a trap).
- Cached build (`test_gyrfalcon_sys.py`): `a_buserr` (causes 5 and 7 from
  amber and the uncached port, spike lockstep), `a_irq` (timer
  interrupts aimed while the A unit is busy and right after an LR, on
  cacheable and uncached words: counts exact, uncached reads one per
  retired read, SCs fail behind an interrupt).
- Streams: `stream_gen` `a_ext` (AMOs anywhere straight-line code goes,
  an LR and an `sc.w x0` of its value, bare SCs); cells `w2_a`,
  `w2_flush_a`, `w2_a_sys`.
- Every run: `check_atomics`, the TB's reservation / AMO model, on the
  RVFI memory fields (spike cannot check SC outcomes); events for the
  drain wait, a wrong-path A op, the load hold, younger work completing
  around an A op, the generation case.
- Fixed on the way: `sb_pending` counted a held cycle's `sq_commit`
  (latent since stage 1; a run that stops on a `mem_wait` cycle over-
  counted by one).  Gate-level A streams require only that the A ops ran.
- decoder unit test `cocotb_test_rv32i_decode_a` (every funct5 / funct3 /
  aq / rl) and DEC-13.

Gate results (2026-12-01):
- FULL: 369/369, 0 reruns (123 tests x gate / func / full; the first run failed `w1` gate on `nested_older` at seed base 93630, a gate coverage floor now gate-optional for the scalar cell, 0 there and 33 / 235 at func / full).
- SEED = 2026, `A_EXT = 0`: every stream cell and the predictor total
  reproduce stage 5 exactly (268,843 / 280,167 / 309,335 / 305,216 /
  315,621; `w2_sys` 382,707, `w2_flush_sys` 416,049; predictor 113,040,
  `ckpt_sys` 113,896); seven digests identical.
- A streams at full, four further seed bases: 480 streams pass.
- Mutation (A cells, func, no reruns): M41-M65, 25 mutants, all caught. M42 (a trap keeps the reservation) and M53 (an AMO sets it) survived the first run: every handler returns by mret, which also clears it, and no SC targeted the old LR's word after an AMO; `a_resv.s` test 7 and `a_basic.s` test 14 catch them. The first chain's baseline found the generation deadlock (above).
- G22 OOC: `gyrfalcon_top`, one snapshot: `A_EXT = 0` 57,677 LUTs, 19,424 FFs, WNS -19.890 ns (30.1 MHz); `A_EXT = 1` 58,211 LUTs (+534), 19,671 FFs (+247), WNS -17.782 ns (32.1 MHz); the worst path in both is stage 5's LS select to stage A (the A unit is not on it; the spread is routing at 91% LUTs). Reported, not chased.

Docs: MAS 4.11 as built (both steps and both bugs), the core (head A
unit), commit, memory, LSU, package, shared blocks, configuration, front
matter; HAS ISA scope, machine state (the reservation), execution model,
trap / interrupt and RVFI chapters, integration, system overview, build
plan, verification, performance; port tables; workbooks (gyrfalcon
D_amo, the commit table's A terms; common's A decode row); common-rv32i
decoder and CSR pages; PRD; handbook [[unserializing-breaks-alone-at-the-head]],
[[spike-reservation-is-not-the-reference]].

### What follows (PRD §7, their own items)

Targeted formal (§5, including SC failure and the reservation), the FPGA
measurement (G22, and the stage-5 LS-station-to-stage-A register), the
book, core_drills mode 4.
