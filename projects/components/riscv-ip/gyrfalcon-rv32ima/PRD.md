# GYRFALCON PRD — Out-of-Order RV32IM / RV32IMA

**Version:** 0.1 (2026-11-29 — all 22 rows DECIDED: G1–G8 from the
spec; G9–G22 accepted by the Micro Architect 2026-11-29, "g9-22 look good for
now", with G16 revised to a shared common-rv32i home)
**Date:** 2026-11-29
**Design source:** [riscv-falcon-suite design spec](../../../../docs/superpowers/specs/2026-10-06-riscv-falcon-suite-design.md),
rung 4, with its 2026-10-11 amendments (the A flavor, the store buffer,
`RECOVERY_MODE`). Where this PRD narrows a choice the spec left open, the
row carries the Micro Architect's ruling and date.

---

## 1. Purpose

The largest falcon, apex of the ladder: **the machine hides the program
order.** gyrfalcon executes instructions as soon as their operands are
ready, in whatever order that turns out to be, and still makes the
program look as if it ran one instruction at a time.

peregrine's book ends on the problem that motivates this rung: an M
instruction holds EX for 33 cycles and nothing passes it, because results
have to be reported in program order (peregrine PRD P3). gyrfalcon lets
independent work pass the busy unit, and pays for it with the structures
that put the order back:

1. **Register renaming** (an explicit map table and free list over a
   physical register file). WAR and WAW hazards disappear because they
   are name dependences, not data dependences (H&P §3.2).
2. **Reservation stations with wakeup and select** over two common data
   buses. An instruction issues when its sources are broadcast, not when
   it reaches the head of a pipe (Tomasulo; S&L §5.2.4).
3. **A reorder buffer** that retires in program order. It is the undo
   log: traps are precise at retire, and a misprediction is repaired by
   discarding everything younger than the branch (H&P §3.7).
4. **Speculative dispatch with rename rollback**, two ways behind
   `RECOVERY_MODE` (spec, ruled 2026-10-11). Rolling back rename state is
   the hard part of speculation, and building it twice makes the cost of
   each method a measured result rather than a claim.
5. **A store buffer** drained at commit, with loads forwarding from it by
   associative address search (S&L §5.3.3).
6. **gyrfalcon-A** (`A_EXT=1`) adds the atomicity study: LR/SC
   reservations, store-conditional failure, AMOs, and the `aq`/`rl`
   ordering bits.

What gyrfalcon depends on:
- **peregrine**, whose ISA it keeps exactly in the baseline flavor, so
  every peregrine battery carries over unchanged, and whose predictor,
  trap machinery, L1s and AXI fabric it reuses (spec rung 4).
- **common-rv32i**, whose one `rv32i_decode` gains `A_EXT` the way it
  gained `M_EXT` and `ZICSR` (peregrine P11).
- **amber** as the D$ (as in peregrine), and later **onyx N2** for the
  coherent-rig reservation hook (§4.9).

What depends on gyrfalcon:
- **garuda** (rung 5) is gyrfalcon's out-of-order machine plus an FPU. Its
  FP rename, FP reservation station and `fcsr` flag merge at retire all
  plug into the structures this PRD defines, so the interfaces in §4 are
  written with a second register class in mind.
- **core_drills** mode 4, the rename/ROB viewer (spec, suite-wide
  packaging).

## 2. Non-goals

- **No performance target.** gyrfalcon is a teaching core. CPI and clock
  are reported, not chased (spec non-goal). It will be slower per clock
  than a well-tuned in-order core on many kernels, and the book should say
  so with numbers. *Measured 2026-12-02 (TASK-005): not per clock;
  per second, yes.* Against peregrine on the same images, gyrfalcon takes
  0.52 to 0.73 of the cycles on all eight C kernels, with the same
  mispredicts. It takes more cycles only on trap-heavy and BTB-thrash
  stress streams (up to 1.24). At 31.5 / 32.1 MHz against 75 MHz it takes
  1.41 to 1.47 times as long on the kernels without the multiply one
  (book Chapter 10, `docs/csv/vs_peregrine.csv`).
- **No F, C or D extension.** F is garuda's.
- **No supervisor or user mode, no MMU and no PMP** (peregrine's
  machine-mode-only scope).
- **No memory-dependence prediction.** Loads never issue past an older
  store whose address is unknown (G14). Store-set prediction and
  load-replay are named in the book as the next step, not built.
- **No non-blocking D$.** amber is blocking. The out-of-order core can
  have several memory operations in its queues, but one D$ access in
  flight at a time. A lockup-free D$ (jet) behind gyrfalcon is a later
  option, recorded in G15, not part of this PRD.
- **No full riscv-formal.** The spec rules it disproportionate for an
  out-of-order core and makes it an optional stretch goal only (S&L §8.4
  supports the stance). Targeted formal replaces it (§5).
- **No multicore.** gyrfalcon-A is a uniprocessor atomicity study. The
  coherent rig, where a snoop clears a reservation, is a named hook (§4.9),
  not a deliverable.
- **Not BOOM.** gyrfalcon is SystemVerilog, small enough to hold in your
  head, and it makes its teaching simplifications on purpose
  (references, entry 15).

## 3. ISA

Two flavors, one core, one directory (spec, 2026-10-11, Sean):

| Flavor | `A_EXT` | ISA | Golden model |
|---|---|---|---|
| **gyrfalcon** (baseline) | 0 | RV32IM + Zicsr + Zifencei + machine mode: peregrine's ISA exactly | spike RV32IM |
| **gyrfalcon-A** | 1 | baseline + Zalrsc (`lr.w`, `sc.w`) + Zaamo (the nine word AMOs) | spike RV32IMA |

- `A_EXT=0` must be **behavior-identical** to the baseline for every
  non-A program. The A machinery is generate-gated, so it is absent from
  the baseline build, not merely idle (amber/amber_ace precedent).
- **Traps** are peregrine's set: illegal instruction, `ecall`, `ebreak`,
  misaligned fetch / load / store, the access faults (causes 1, 5, 7; a
  plain store's bus error is reported as interrupt 16 instead, §4.7),
  and machine software, timer and external interrupts, plus platform
  interrupt 16 on the cached build (peregrine P6, TASK-005). gyrfalcon-A
  adds the AMO forms of the misaligned and access-fault causes (6 and 7:
  an AMO or SC is a store for trap purposes).
- **CSRs** are peregrine's P6 set unchanged, including `mbuserr`, the
  zero-entry PMP CSRs and no Zicntr.
- **Misaligned LR/SC/AMO** traps; it is never emulated or split.

## 4. Microarchitecture

### 4.1 The machine

The canonical in-order front end, out-of-order execution, in-order back
end (S&L §4.3):

```
  in order        F1  fetch pair: PC, BTB/BHT lookup, I$ access
                  F2  fetch buffer; predecode branches
                  D   decode x2 (rv32i_decode, A_EXT), imm_gen
                  R   rename x2: map-table read, free-list pop, intra-pair bypass
                  DS  dispatch x2: ROB alloc, RS insert, LSQ alloc, checkpoint
  out of order    IS  wakeup/select per RS; operand read from the PRF
                  EX  ALU0, ALU1 (+ branch resolve), LSU, M unit
                  WB  result onto CDB0/CDB1; PRF write; ROB done bit
  in order        CM  commit x2 from the ROB head; store buffer drain; free old phys
```

Defaults (spec open-decisions row, parameterized where cheap):

| Structure | Size | Parameter |
|---|---|---|
| Fetch / decode / rename / dispatch width | 2 | `DISPATCH_W` (1 or 2, G10) |
| Commit width | 2 | `COMMIT_W` (G10) |
| Physical registers | 64 (32 architectural + 32 in flight) | `NUM_PREGS` |
| ROB | 32 entries | `ROB_ENTRIES` |
| Reservation stations | ALU0, ALU1, LS | `RS_ALU_ENTRIES`, `RS_LS_ENTRIES` (G11) |
| Common data buses | 2 | fixed |
| Branch checkpoints (`CKPT_RESTORE`) | 4 | `NUM_CKPT` (G13) |
| Store buffer | 8 entries | `SB_ENTRIES` (G14) |

`NUM_PREGS = 32 + ROB_ENTRIES` is the sizing invariant: one physical
register per in-flight result means rename can never run out before the
ROB does, so the free list needs no stall path of its own. A build that
breaks the invariant fails elaboration.

### 4.2 Front end and prediction

- **Fetch pair.** F1 fetches the 8-byte-aligned pair containing the PC.
  A PC at offset 4 fetches one instruction that cycle (G12).
- **Prediction.** peregrine's BTB + 2-bit bimodal BHT, moved to
  common-rv32i with `FETCH_W=2` (G16; peregrine P2/P5:
  32-entry direct-mapped BTB, 256 counters by PC[9:2], no RAS, `BP_EN`
  for the predict-not-taken A/B), looked up for both slots of the pair.
  The first predicted-taken slot ends the pair. The table update moves
  from EX resolution to **commit**, so a wrong-path branch never trains
  the predictor (G12).
- **Redirect** comes from EX (a branch resolves out of order) or from
  commit (trap, `mret`, `fence.i`, serializing CSR). An EX redirect for a
  branch younger than a redirect already taken is discarded.

### 4.3 Rename

- **Map table** (32 entries x 6 bits), **free list** (a FIFO of physical
  register numbers), **busy bits** (one per physical register: "not yet
  written"). x0 never renames; it maps to physical register 0, which is
  hard-wired zero and never free.
- **Two per cycle.** The second instruction of a pair sees the first's
  new mapping (the intra-pair bypass), so a dependence inside the pair is
  renamed correctly in the same cycle.
- **Retire.** At commit the instruction's *previous* mapping for its rd is
  pushed back on the free list. The committed map (the architectural
  state) is kept as a second map table for `FLUSH_RESTART` and for trap
  recovery.
- **Register file organization: merged physical register file**, R10000
  style (references, entry 11): values live only in the PRF, never in the
  ROB (G9).

### 4.4 Issue and execute

- **Three reservation stations** (spec): ALU0 and ALU1 take ALU ops and
  branches; LS takes loads, stores and, in gyrfalcon-A, LR/SC/AMO. Each
  entry holds its source physical tags and ready bits; a CDB broadcast
  sets the ready bit (wakeup), and the oldest ready entry issues (select,
  age by ROB index).
- **The M unit** is peregrine's iterative radix-2 unit, moved to
  common-rv32i (G16) (33 cycles, 1 on a
  divide early-out, `MUL_DSP` for the 2-cycle DSP multiply; peregrine P8),
  now a **non-pipelined unit with a busy bit**. This is the true
  scoreboard peregrine deferred (peregrine P3): an M instruction issues
  from ALU1's station when the unit is free, and independent work keeps
  issuing past it (G11).
- **Two CDBs, four producers.** ALU0 owns CDB0 and ALU1 owns CDB1. The LSU
  takes CDB1 (LSU first: ALU1 does not select an ALU op behind a load) and
  the M unit takes CDB0, ahead of ALU0, whose execute register holds for the
  cycle (G11, as built in stage 2: loads and M results never compete).
- **Multiply** (G11, Micro Architect 2026-11-29, best performance): with `MUL_DSP = 1`
  (the default) a multiply goes to a pipelined two-cycle multiplier, one a
  cycle; only divides use `rv32_mdu`.  `MUL_DSP = 0` keeps both in
  `rv32_mdu`.
- **Operand read** is from the PRF after select (issue-then-read), with a
  CDB bypass for a source woken the same cycle.

### 4.5 Memory

- **Load/store queue.** Memory operations are allocated an LSQ entry in
  program order at dispatch.
- **Store buffer** (spec, ruled 2026-10-11; S&L §5.3.3). A store executes
  (address and data into its entry) out of order, *completes* at commit,
  and drains to the D$ in program order from the committed portion of the
  buffer. A load searches the buffer associatively: a full match on an
  older store forwards its data, a partial overlap waits for that store
  to drain, and no match goes to the D$.
- **Disambiguation: conservative** (G14). A load issues only when every
  older store in the LSQ has its address. No memory-dependence
  prediction, no replay.
- **D$ = amber**, as in peregrine: blocking, MESI with the snoop port tied
  idle, 1-cycle hit since cache-ip/amber-mesi-l1 TASK-005 (peregrine P13).
  The **I$ is peregrine's**, moved to common-rv32i with `FETCH_W=2` to
  deliver a fetch pair (G16).
- **Non-speculative accesses.** An access to the uncached window
  (`UC_BASE`/`UC_MASK`, peregrine P7) executes only at the ROB head, since
  an MMIO read can have side effects that cannot be undone (G15).
- **`fence`** commits only when the store buffer has drained. **AMENDED
  2026-12-02 (Micro Architect, ISSUE-001): younger cached loads are not held behind
  it.** On one hart nothing can observe the difference: a younger load to
  a buffered address forwards or waits (G14), and an uncached access runs
  at the ROB head, after the fence. Before any second agent observes
  memory (the coherent rig of §4.9, DMA), younger loads must wait behind
  an uncommitted fence; that hold is a precondition of the §4.9 hook.
  **`fence.i`** is peregrine's P10 sequence (D$ clean-all, I$
  invalidate, flush), issued from the ROB head.

### 4.6 Recovery: `RECOVERY_MODE`

Both ship, both pass identical batteries, and the recovery-cycle delta is
a measured book result (spec, ruled 2026-10-11; alignment memo R2):

- **`CKPT_RESTORE`** (default; Hwu & Patt, references entry 9; R10000).
  At each branch dispatch, the map table and the free-list head are
  copied into a checkpoint. On a mispredict the checkpoint is restored in
  one cycle, younger ROB/RS/LSQ entries are invalidated by an age compare,
  and fetch redirects. Dispatch stalls when every checkpoint is in use
  (G13).
- **`FLUSH_RESTART`** (book-canonical; H&P §3.7). A
  mispredicted branch is marked; when it reaches the ROB head, everything
  is flushed, the committed map is copied over the speculative map, and
  fetch restarts. Simpler, and slower by the time the branch waits to
  reach the head. **AMENDED 2026-12-02 (Micro Architect, "follow the book"):** this
  row cited S&L §5.1.4 beside H&P, but S&L removes the wrong path by
  speculation tags when the branch resolves, which is the early recovery
  `CKPT_RESTORE` performs with an age compare; the book (Chapter 5) has
  the comparison.

A **trap** recovers the `FLUSH_RESTART` way in both modes: traps are taken
at the ROB head, where the committed map is the right state.

### 4.7 Traps, CSRs and serialization

- **Precise at retire.** An exception is recorded in the ROB entry when
  the instruction executes and taken when it reaches the head: `mepc`,
  `mcause`, `mtval` written, everything younger flushed. Nothing younger
  than a trapping instruction has written the PRF's committed state, the
  store buffer's committed portion or a CSR (the property in §5).
- **Interrupts** are taken between two retirements, at the head, with
  peregrine's priority order and its rule that the first instruction
  after an `mret` is not interruptible (peregrine TASK-007).
- **Interrupt latency bound: 50 cycles** from the interrupt line rising to
  the trap beat (Micro Architect, 2027-01-01). The worst case is an interrupt
  that arrives at an `mret` followed by a divide: the divide cannot be
  interrupted, and under flush recovery it is refetched first. Measured worst
  49 over six seeds at FULL (`test_gyrfalcon_mext`, `LAT_BOUND`). peregrine's bound is 40.
- **CSR instructions, `mret`, `ecall`, `ebreak` and `fence.i`
  serialize** (G17): they wait at dispatch until the ROB is empty, execute
  alone, and let the front end restart behind them. `wfi` retires as a
  no-op, as in peregrine's shared decode. The CSR file is
  peregrine's, moved to common-rv32i (G16), written at commit.
- **Bus errors** follow peregrine TASK-005: a load's or a fetch's access
  fault is precise (it traps when its instruction reaches the head);
  amber's failed write-back is platform interrupt 16 with `mbuserr`. A
  store's bus error arrives on its drain, after it committed, so it is
  reported the same imprecise way (stage-5 review, 2026-11-29, option a:
  probing each store's line at execute was rejected as a D$ access per
  store).

### 4.8 RVFI / retire

RVFI reports at commit, up to `COMMIT_W` instructions a cycle
(`NRET = COMMIT_W`), in program order. peregrine's extra fields carry over
(`rvfi_trap`, `rvfi_trap_cause`, `rvfi_bp_*`). gyrfalcon adds per retire
slot the ROB index, the dispatch-to-commit latency and the
issue order, so the TB and the drill can show out-of-order *execution*
under the in-order *retirement* the golden model checks (G19).

### 4.9 gyrfalcon-A: the atomicity machinery

Generate-gated on `A_EXT` (spec):

- **Reservation register**: one address (word granularity, G20) and a
  valid bit. `lr.w` sets it, `sc.w` succeeds only while it holds and
  writes 0 / 1 to `rd`, and any `sc.w`, trap, interrupt or `mret` clears
  it. Uniprocessor-first: nothing else clears it until a coherent rig
  exists, and that hook is explicit — a snoop touching the reserved line
  must clear it, which is the onyx N2 activation (onyx PRD N2, OPEN until
  that rig is designed). The same rig needs `fence` to hold younger
  loads first (§4.5, ISSUE-001).
- **LR/SC and AMOs execute non-speculatively at the ROB head**, after the
  store buffer drains, as read-modify-writes through the memory pipe
  (G20). Executing them speculatively would put a reservation and a
  half-done RMW under rollback, which is the advanced version of this
  lesson, not the honest first one. **Built (stage 6, 2026-12-01):** a
  head A unit beside the CSR unit performs them on the data port (the
  LSU is untouched); the A op dispatches like any instruction (one in
  flight), younger work runs behind it, and only a load dispatched behind
  it waits until it commits. A serializing first build cost a third of an
  A-heavy stream's cycles in held dispatch (MAS 4.11).
- **`aq`/`rl`.** With the A ops executing alone at the head (older work
  committed, the store buffer drained, no younger load issued), every
  `aq` and `rl` constraint holds by construction,
  and on a single hart they are unobservable anyway: a hart always sees
  its own accesses in program order. The bits are decoded, carried and
  reported on RVFI; the book explains why they only bite with a second
  observer (G21).

## 5. Verification

- **Batteries carried from peregrine, unchanged** (the spec's reason the
  baseline ISA is peregrine's): rv32ui, rv32um, rv32mi (peregrine's pass
  set), riscv-arch-test `rv32i_m/I`, `M`, `Zifencei`, `privilege` at the
  3.10.0 pin; gyrfalcon-A adds rv32ua and arch-test `rv32i_m/A`.
- **Spike lockstep at retire** in the rds-dv cocotb flow, RV32IM or
  RV32IMA by flavor, up to two retirements a cycle compared in order.
- **Randomized program streams are the primary gate** (spec). Directed
  tests reach the cases a person thinks of; an out-of-order core's bugs
  live in the interleavings nobody thought of. The stream source is G18.
- **Directed suites:**
  - rename: WAR/WAW chains, x0 as a destination, a dependence inside a
    dispatch pair, free-list exhaustion at the sizing invariant;
  - recovery: a mispredict under every checkpoint count, a mispredict
    while an M op is busy, nested mispredicts (the younger resolves
    first), the same streams in both `RECOVERY_MODE`s;
  - memory: store-to-load forwarding, partial overlap, a load behind an
    unknown store address, the uncached window, `fence`;
  - traps: every cause with older and younger instructions in flight, an
    interrupt during an M op, during a D$ miss and on a wrong path;
  - gyrfalcon-A: LR/SC success, SC failure across a trap or interrupt,
    every AMO's ALU op, `aq`/`rl` carried to RVFI.
- **`RECOVERY_MODE` equivalence.** Both modes run every battery and
  stream; the retire traces must be identical, cycle counts aside.
- **Targeted formal** (SymbiYosys; spec), each mutation-checked:
  - in-order commit: ROB indices retire in allocation order, and nothing
    retires twice or is skipped;
  - precision: no committed state written by an instruction younger than
    a trapping or mispredicted one;
  - recovery correctness: after a restore, the map table equals the map a
    sequential rename of the surviving instructions would build (both
    modes);
  - free-list conservation: every physical register is in exactly one of
    {free list, map table, in-flight old mapping};
  - deadlock / livelock freedom: bounded liveness that the ROB head
    retires or traps within N cycles given memory responds;
  - gyrfalcon-A: SC-failure correctness and reservation granularity
    (spec).
- **Waves.** A house GTKW file from day one, with the ROB, the map table
  and both CDBs grouped.

## 6. Decision rows

| # | Decision | Status | What it drives |
|---|---|---|---|
| G1 | Execution model | **DECIDED (spec, rung 4):** out-of-order execution, in-order commit; dual-issue fetch/decode/dispatch | everything |
| G2 | Flavors | **DECIDED (spec, 2026-10-11, Sean):** one directory, `A_EXT=0` baseline RV32IM, `A_EXT=1` gyrfalcon-A RV32IMA; A machinery generate-gated; `A_EXT=0` behavior-identical for non-A programs | decode, LSU, verification |
| G3 | Rename | **DECIDED (spec):** explicit map table, 32 architectural x 64 physical, free list | rename, PRF |
| G4 | ROB | **DECIDED (spec):** 32 entries, in-order commit, precise exceptions at commit | ROB, traps |
| G5 | Stations and buses | **DECIDED (spec):** three reservation stations (2x ALU, 1x load-store) plus the multicycle M unit; wakeup/select over two CDBs | issue, timing |
| G6 | Prediction | **DECIDED (spec):** peregrine's BTB + 2-bit bimodal reused for speculative dispatch | front end |
| G7 | Store buffer | **DECIDED (spec, 2026-10-11, Sean; alignment R1):** commit-drained store buffer, associative load forwarding, both flavors | LSU |
| G8 | Recovery | **DECIDED (spec, 2026-10-11, Sean; alignment R2):** `RECOVERY_MODE = CKPT_RESTORE` (default) and `FLUSH_RESTART`, both shipped, identical batteries, recovery-cycle delta measured for the book | rename, ROB, book |
| G9 | Where values live | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** merged physical register file (values in the PRF only; R10000, references entry 11), not P6-style values in the ROB with a retirement file. Matches G3's 64 physical registers, and garuda's FP class adds a second PRF the same way; `references/microarchitecture-papers.md` entry 15 records both (merged PRF and branch checkpoints) | PRF, ROB width, book |
| G10 | Widths | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** fetch/decode/rename/dispatch 2, commit 2 (`COMMIT_W`); `DISPATCH_W=1` builds as the scalar out-of-order bring-up stage and as an A/B for the book | every in-order stage, RVFI `NRET` |
| G11 | Station sizes and the M unit | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** 4 entries per ALU station, 6 in LS; M ops issue from ALU1's station to the non-pipelined M unit (keeps the spec's three stations); CDB0 = ALU0, CDB1 = ALU1, and the LSU and M unit arbitrate for a bus (LSU first), a loser holding one cycle. **Amended 2026-11-29 (Micro Architect, "follow the choices leading to the best performance"):** the M unit takes CDB0 ahead of ALU0 (ALU0 holds a cycle) and the LSU keeps CDB1, so loads and M results never compete; `MUL_DSP = 1` (default) multiplies in a pipelined two-cycle multiplier, divides stay in `rv32_mdu` | issue, area, timing |
| G12 | Fetch and predictor shape | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** 8-byte-aligned fetch pair, BTB/BHT read for both slots, first predicted-taken slot ends the pair; peregrine's table sizes (P5); training moves to commit so wrong-path branches never train | front end, predictor area |
| G13 | Checkpoints | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** 4 (`NUM_CKPT`), dispatch stalls the next branch when all are live; JAL takes no checkpoint (its target is known at decode), JALR and conditional branches do | rename area, mispredict stalls |
| G14 | Memory disambiguation and buffer | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** conservative (a load waits for every older store address), no dependence prediction or replay; store buffer 8 entries; partial overlap waits for the drain | LSU, CPI |
| G15 | D$ and MMIO | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** amber as in peregrine (blocking, 1-cycle hit); uncached-window accesses execute only at the ROB head. A non-blocking D$ (jet) is out of scope for this PRD. Built at stage 5 (2026-12-01) with per-port stalls (the stage-5 review: an I$ refill stops fetch, a D$ miss the LSU, the rest runs); an uncached load reads only as the drained head and is not interruptible from its issue to its commit | memory path |
| G16 | Reuse of peregrine RTL | **DECIDED 2026-11-29, revised (Micro Architect: "can the reused parts be stored in the common area?"):** the blocks gyrfalcon reuses move from peregrine to `common-rv32i`, renamed off the `peregrine_` prefix, and both cores instantiate them (the P11 precedent: one shared source behind parameters, not copies). Unchanged moves: `peregrine_mdu`, `peregrine_clint`, `peregrine_axi4_arb`, `peregrine_uc_axi`. `peregrine_csr` moves with its CSR and trap constants split out of `peregrine_pkg` into a common package and gains `A_EXT` for `misa.A`. **DECIDED 2026-11-29 (Micro Architect, "follow your recommendations"):** `peregrine_bpred` and `peregrine_icache` move too, behind a `FETCH_W` parameter (default 1, peregrine's logic unchanged; 2 delivers gyrfalcon's fetch pair, G12), rather than diverging gyrfalcon copies. Gate for the move: peregrine FULL, riscv-formal 52/52, core_props / top_props and the 75 MHz OOC check unchanged; `peregrine_top`'s interface unchanged, so hive is unaffected | common-rv32i, peregrine filelists / tests / formal / MAS |
| G17 | Serializing instructions | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** CSR ops, `mret`, `ecall`, `ebreak` and `fence.i` wait for an empty ROB, execute alone and restart the front end; `fence` only drains the store buffer (younger cached loads are not held; §4.5 amended 2026-12-02, ISSUE-001); `wfi` stays peregrine's no-op | dispatch, CPI on CSR-heavy code |
| G18 | Random stream source | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** a house generator in `dv/` (constrained-random RV32IM/IMA streams that always terminate, seeds logged), with riscv-dv as the alternative if the house generator's coverage stalls | DV effort |
| G19 | RVFI extras | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** `NRET = COMMIT_W`; add per-slot ROB index, issue order and dispatch-to-commit latency for the TB and core_drills mode 4 | RVFI, drill |
| G20 | A-extension execution | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** LR/SC/AMO non-speculative at the ROB head after the store buffer drains; reservation granularity one aligned word. Built at stage 6 (2026-12-01): the head A unit on the data port, the A op dispatching normally (one in flight) with younger loads held behind it; the reservation cleared by any SC, trap or mret | LSU, gyrfalcon-A formal |
| G21 | `aq`/`rl` | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** satisfied by construction under G20; decoded, carried, reported on RVFI; the book explains why one hart cannot observe them. The spec's "acquire at execute, release at commit" becomes real only with speculative A ops or a second observer | book, onyx N2 |
| G22 | FPGA target | **DECIDED 2026-11-29 (Micro Architect, "g9-22 look good for now"):** report, don't chase (spec non-goal); measure OOC on the Nexys A7 (xc7a100t-1) with the 0.2 ns uncertainty budget, against the 75 MHz floor the Micro Architect set for peregrine (P14, "the slowest clock I want is 75mhz"). Wakeup/select and the rename bypass are the expected critical paths. Measured at stage 4: 38 to 40 MHz (25.05 and 26.07 ns in two runs of the default), the worst path commit decode into wakeup and select (HAS Chapter 5). The finished design (2026-12-02, TASK-004): 31 to 32 MHz, core and cached top in both modes, the stage-5 stage-A-into-LS-select path; the default core routes only with the congestion-spreading placer | timing, book |

## 7. Deliverables & sequencing

1. This PRD, ruled. Before gyrfalcon RTL, the G16 move of the shared
   blocks into common-rv32i, gated on peregrine unchanged. Implementation
   then becomes riscv-ip/gyrfalcon-rv32ima TASK-001, built in stages, each
   gated before the next:
   1. **Scalar out-of-order core**, `DISPATCH_W=1`, `CACHE_EN=0`, no
      predictor (predict-not-taken, `FLUSH_RESTART`), ALU + LSU + store
      buffer + traps + CSRs. Gate: rv32ui + rv32mi lockstep, rename and
      memory directed suites.
   2. **The M unit** passing in the background. Gate: rv32um, arch-test
      M, the "independent work passes a busy divide" directed test.
   3. **Dual issue and dual commit.** Gate: everything again at
      `DISPATCH_W=2`, plus random streams.
   4. **The predictor and `CKPT_RESTORE`.** Gate: peregrine's predictor
      streams, recovery suites in both modes, trace equivalence.
   5. **I$, amber D$, AXI fabric, CLINT.** Gate: everything at
      `CACHE_EN=1`, `fence.i`, the interrupt suite.
   6. **gyrfalcon-A.** Gate: rv32ua, arch-test A, the A directed suite;
      the baseline still identical.
2. Targeted formal (§5). Built 2026-12-01 (TASK-003, `formal/gyrfalcon/`).
3. FPGA measurement (G22). Measured 2026-12-02 (TASK-004, HAS Chapter 5).
4. `gyrfalcon_has` and `gyrfalcon_mas` v0.1.
5. Book: *Simplified RV32IMA: gyrfalcon — out-of-order execution*, with
   the atomics chapter for gyrfalcon-A, the `RECOVERY_MODE` measurement,
   S&L ch6 (PowerPC 620) as the case study and ch7 (P6) as the contrast
   (alignment R3), and the H&P §3.7 divergence stated. Written 2026-12-02 (TASK-005,
   `docs/simplified_rv32ima/`, 0.1).
6. core_drills mode 4, the rename/ROB viewer, held to the RTL by a
   generated fixture as modes 1–3 are. Built 2026-12-02 (TASK-006;
   design `docs/superpowers/specs/2026-12-02-core-drills-rob-viewer-design.md`,
   six Micro Architect decisions): five programs replayed from the RTL under both
   recovery modes, `test_gyrfalcon_drill_fixture.py` in this regression.

Effort: the spec rates gyrfalcon "very large, 2–4x peregrine".

## 8. History

- 2026-11-29: v0.1 drafted from the suite spec rung 4 (2026-10-06,
  amended 2026-10-11), the COD/H&P/S&L alignment memo (§2.4, R1–R4) and
  peregrine as built. G1–G8 carry the spec's decisions; G9–G22 proposed.
- 2026-11-29: G9–G22 accepted (Micro Architect, "g9-22 look good for now"). G16
  revised: the reused peregrine blocks move to common-rv32i, the
  predictor and I$ included behind `FETCH_W` (Micro Architect, "follow your
  recommendations"). Implementation: common-rv32i TASK-004 (the move),
  then gyrfalcon-rv32ima TASK-001.
- 2026-11-29: the G16 move done (common-rv32i TASK-004): the blocks are
  `rv32_*` in common-rv32i, the CSR constants in `rv32_csr_pkg`; peregrine
  measured unchanged (FULL, riscv-formal 52/52 on both builds, property
  sets, 75 MHz OOC identical). §7 step 1 is complete.
- 2026-11-29: TASK-001 stage 1, the scalar out-of-order core (§7 1.1):
  rename, ROB, three stations, the LSU with its store buffer, traps and
  CSRs at `DISPATCH_W=1`, cacheless, `FLUSH_RESTART`. rv32ui 42/42 and
  rv32mi 12/12 in spike lockstep; rename and memory directed suites pass
  with and without mem_wait.
- 2026-11-29: TASK-001 stage 2, the M unit (§7 1.2): a pipelined
  multiplier and `rv32_mdu` as the divider, issued from ALU1's station,
  results on CDB0 (G11 amended). rv32um and arch-test M on both multiply
  builds; FULL 45/45.
- 2026-11-30: TASK-001 stage 3, dual issue and dual commit (§7 1.3,
  G10, G12, G18, G19): the fetch pair and a two-slot fetch buffer, two
  renames a cycle with the intra-pair bypass, a second insert port on the
  ALU stations, two commits a cycle (two stores), RVFI `NRET = 2` with the
  per-slot ROB index, issue order and dispatch-to-commit latency. The
  house random-stream generator locks constrained-random RV32IM streams
  to spike on both widths; FULL 51/51; IPC 0.428 to 0.504 on the same
  streams.
- 2026-11-30: TASK-001 stage 4, the predictor and `CKPT_RESTORE` (§7 1.4,
  G8, G12, G13, G22): `rv32_bpred` on the fetch pair, trained at commit,
  a decode redirect for JALs and stale guesses, four rename checkpoints
  restored at resolution. The restore point was measured, not assumed:
  the same-cycle restore takes 4.0% fewer cycles than the registered one
  and routed within placement noise of it OOC, so it is the
  default (`RESTORE_REG = 0`). FULL 108/108; fourteen planted bugs
  caught; IPC 0.447 (stage 3) to 0.525 on the same streams. G22 first
  measured: 38 to 40 MHz, reported against the 75 MHz floor.
- 2026-12-01: TASK-001 stage 5, the caches, fabric and CLINT (§7 1.5,
  G15, G16): `gyrfalcon_top` (I$ with `FETCH_W = 2`, amber, the CLINT,
  the uncached port, the AXI arbiter; peregrine_top's interface), with
  per-port stalls (the stage-5 review) and a store's bus error reported
  as interrupt 16 (option a). `rv32_icache` gained `PC_FREE` for a core
  whose PC moves while the I$ stalls; peregrine's logic is unchanged.
  Every suite runs on both builds; FULL 264/264; the cached traces equal
  the cacheless ones; the mutation run found an interrupt landing on a
  completed uncached load (fixed). G22: `gyrfalcon_top` routes at 31 MHz
  (the stage-A hold feeds the LS select).
- 2026-12-01: TASK-001 stage 6, gyrfalcon-A (§7 1.6, G20, G21): `rv32i_decode`
  `A_EXT` (proven unchanged at 0), `misa.A`, and a head A unit beside the
  CSR unit that performs LR / SC / the AMOs on the data port at the ROB
  head. Built first serializing, then (measured: a third of an A-heavy
  stream's cycles in held dispatch) dispatching normally with younger
  loads held behind the A op: 10.5% fewer cycles on the same streams.
  rv32ua 10/10, arch-test A 9/9, the A directed suite, A ops in the random
  streams, a TB reservation model in place of spike's (which survives
  traps); FULL 369/369; 25 planted bugs caught; the baseline unchanged to
  the cycle. TASK-001 is complete; §7 items 2-6 follow.
- 2026-12-01: targeted formal (§7 item 2, TASK-003): four SymbiYosys
  units, the properties spliced into the RTL's flat (none in the RTL).
  In-order commit proven unbounded on the ROB (k-induction, 4 and 8
  entries); recovery correctness, free-list conservation and busy-bit
  soundness on rename by BMC from reset (steps 0-13 `FLUSH_RESTART`,
  0-11 `CKPT_RESTORE`); precision and the unit contracts on the core
  (0-13 / 0-13); bounded liveness (10 advancing cycles, measured)
  and the SC reservation (0-20 / 0-19). 25 mutants killed, each by
  its own property; no RTL bug found.
- 2026-12-02: FPGA measurement (§7 item 3, G22, TASK-004): the finished
  design on one snapshot, out of context on xc7a100t-1 with the 0.2 ns
  budget. 31 to 32 MHz for the core and the cached top in both recovery
  modes, against the 75 MHz floor; reported, not chased. One path limits
  all of them: stage 5's stage-A hold into the LS select and `r_iss`,
  which put the core itself at 30 to 32 MHz (its 38 MHz stage-4 figure had
  not been re-measured). The default core fails to route with the Default
  directives (congestion, 87% of the LUTs) and routes at 31.5 MHz with the
  congestion-spreading placer; the timing-driven directives were 5 to 9 ns
  worse.
- 2026-12-02: the book (§7 item 5, TASK-005): *Simplified RV32IMA:
  gyrfalcon* 0.1, ten chapters, the 620 as the case study and the P6 as
  the contrast, the H&P §3.7 departure stated, the `RECOVERY_MODE` and
  A-op measurements. For its last chapter a head-to-head against
  peregrine on the same images (`test_gyrfalcon_vs_peregrine.py`, eight C
  kernels, the predictor streams, `m_basic`): §2's "slower per clock"
  did not hold (0.52-0.73 of peregrine's cycles on every kernel); per
  second it did, at 31-32 MHz against 75. Found while writing: ISSUE-001
  (`fence` does not hold younger loads; §4.5 says it does), and the
  riscv-arch-test I and privilege suites listed in §5 were never run.
- 2026-12-02: Micro Architect rulings. ISSUE-001: §4.5 and G17 amended to the RTL,
  and the load hold made a precondition of the §4.9 hook (closed). §4.6:
  the S&L §5.1.4 citation moved off `FLUSH_RESTART` ("follow the book").
  §5: arch-test `I` (39) and `privilege` (15) added to
  `test_gyrfalcon_arch.py` on both builds and both recovery modes; the
  shared runner gained the privilege suite's trap-handler define and
  references that model a machine-mode-only core (spike `--priv=m`, a
  Sail override down to `rv32i_zicsr`). Full regression 396/396 from
  clean-all.
- 2026-12-02: §7 item 6 built (TASK-006): core_drills mode 4, the ROB
  Viewer, all six design decisions as recommended (Micro Architect, "accept all
  six"). Every PRD §7 item is now done.
