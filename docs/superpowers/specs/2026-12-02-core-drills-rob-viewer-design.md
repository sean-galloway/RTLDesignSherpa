# core_drills mode 4: the gyrfalcon rename / ROB viewer -- Design Spec

- **Date:** 2026-12-02
- **Status:** accepted 2026-12-02, all six decisions as recommended (sec. 10);
  gyrfalcon PRD §7 item 6
- **App:** `bin/apps/core_drills/` (modes 1-3: `2026-11-27-core-drills-app-design.md`,
  whose sec. 12 reserved the `rob` tab and this mode's hooks)
- **Core:** `projects/components/riscv-ip/gyrfalcon-rv32ima/` (PRD §4, G19; MAS ch04;
  the book *Simplified RV32IMA: gyrfalcon*, chapters 2 to 7)

## 1. Intent

A fourth tab, **ROB Viewer** (`rob`, gyrfalcon pack). The learner steps a short
program through gyrfalcon one cycle at a time and watches what the book teaches in
prose: an instruction renamed onto a physical register, waiting in a station for its
operands, issuing out of order, broadcasting on a result bus, waiting in the reorder
buffer, and retiring in order; and what a wrong guess costs under each recovery mode.

The mode teaches the core **as built**, like modes 1-3. Unlike them it has no model of
its own: every cycle it shows is a cycle the RTL ran (decision 1).

## 2. Verified facts this design rests on

gyrfalcon as built (`rtl/top/gyrfalcon_core.sv` header, PRD §4, MAS ch04):

- Two-wide in order at both ends: a fetch pair into a two-slot fetch buffer, two
  renames and dispatches a cycle, two commits a cycle (G10).
- Rename (`u_rename`): speculative map `r_spec_map[32]`, committed map `r_com_map[32]`,
  a free-list FIFO `r_fl[ROB_ENTRIES]` with three pointers (`r_head` pops at dispatch,
  `r_tail` takes commits' old mappings, `[r_chead, r_tail)` is the committed-free set),
  busy bits `r_busy[NUM_PREGS]`. 64 physical registers, x0 fixed to p0 (G3).
- Three stations: ALU0 and ALU1 (`g_alu[u].u_rs`, 4 entries each; M ops go to ALU1's)
  and LS (`u_rs_ls`, 6). Each entry: `r_valid`, `r_issued`, `r_rdy1/2`, `r_ps1/2`,
  `r_rob`. Oldest-ready select per station.
- Execute: `g_alu[u].r_x_valid/r_x_rob`; the multiplier `r_m2_valid/r_m2_rob`; the
  divider `r_md_rob` while busy (`mdu_idle` low); the LSU address stage
  `u_lsu.r_a_valid/r_a_rob`.
- Two result buses, `cdb_v[1:0]`, `cdb_tag`, `cdb_data`: CDB0 = ALU0 or the M unit,
  CDB1 = ALU1 or a load (or the head A unit).
- ROB (`u_rob`, 32): `r_head`, `r_tail`, and per entry `r_done`, `r_pc`, `r_insn`,
  `r_rd`, `r_pd`, `r_pd_old`, `r_mispred`, `r_exc`.
- Store buffer (`u_lsu`, 8): `r_sq_head`, `r_sq_cmt`, `r_sq_tail`, per entry
  `r_sq_addr_v`, `r_sq_addr`, `r_sq_data`.
- Checkpoints (CKPT_RESTORE only): ring `r_ck_head/r_ck_tail` in the core, maps and
  heads in `u_rename.g_ck` (4, G13).
- Recovery: `w_flush` (trap, mret, fence.i, and the mispredict at the head under
  FLUSH_RESTART) and `w_rs_v` (the restore at resolution under CKPT_RESTORE).
- RVFI with G19's extras: `rvfi_rob_idx`, `rvfi_iss_seq`, `rvfi_dsp_lat`, the
  predictor fields. The DV already locksteps these traces against spike
  (`test_gyrfalcon_directed.py`).
- `RECOVERY_MODE` is a build parameter (0 flush, 1 checkpoint); both builds pass the
  same batteries (G8).

App facts (modes 1-3 spec, sec. 2 and 12): mode contract `CORED.<name>Mode =
{mount, unmount}`, tab enabled when the pack lists the mode and the module is loaded;
fixtures are `.js` files assigning `CORED_FIXTURES.<name>` so they load from
`file://`; `test/load_order.js` is the one load order, held to both html files by
`test_shell`; every tag carries a hand-bumped `?v=`.

## 3. Goals / success criteria

- The ROB Viewer tab works from `file://` and on the deployed site, mobile-first,
  ASCII only, no dependencies.
- Every cycle shown comes from the RTL fixture; the node suite checks the fixture's
  internal consistency and the pack against it; the gyrfalcon regression fails when the
  fixture no longer matches the RTL (decision 6).
- PRD §7 item 6: "core_drills mode 4, the rename/ROB viewer, held to the RTL by a
  generated fixture as modes 1-3 are."

## 4. Non-goals

- No JavaScript model of gyrfalcon and no program editing (decision 1). No generated
  quiz (decision 5).
- No cached build: the I$ and amber add miss timing that is not the lesson (decision 4).
- No mode 5 (garuda).
- The app's assembler and interpreter stay RV32I. gyrfalcon programs use M and A, so
  they are assembled by GNU as in the generator; the fixture carries the words and the
  disassembly.

## 5. The fixture

Generator: `gyrfalcon-rv32ima/dv/tests/test_gyrfalcon_drill_fixture.py`, a cocotb test
in the gyrfalcon regression. Output: `bin/apps/core_drills/test/fixtures/gyrfalcon_rob.js`.

For every program in `packs/gyrfalcon.js`:

1. `node test/export_programs.js gyrfalcon` gives the program text (no app assembly).
2. GNU as / ld (`rv32ima_zicsr_zifencei`, linked at 0x8000_0000, the directed tests'
   flags); `objdump -d` gives the disassembly of every text word.
3. Run on `gyrfalcon_tb_top` (cacheless, `MUL_DSP = 1`, `A_EXT = 1`, the predictor on)
   twice, `RECOVERY_MODE = 1` (ckpt) and `0` (flush), to the `tohost` store.
4. Per run, the usual checks: tohost == 1, RVFI order, x0, trap beats, store side
   effects, and spike lockstep. The fixture cannot record a wrong value.
5. Sample the machine every cycle (falling edge, ReadOnly, the state the next edge
   acts on), and reduce it to the record below.
6. Compare the text with the committed fixture, or rewrite it with
   `CORE_DRILLS_REGEN=1`.

Record, per program (`programs[key]`): `listing`, `[pc, word, text]` for every text word
(objdump), and per recovery mode (`modes.ckpt`, `modes.flush`):

- `params`: ROB, physical-register, store-buffer, station and checkpoint sizes, read
  from the build.
- `init`: the speculative map, committed map and free-list array at cycle 0.
- `uops`: one per dispatched ROB entry, wrong path included:
  `[rob, pc, rd, pd, pdOld, unit, dispatch, issue, done, end, fate]`. `unit` is the
  station it sat in (`alu0`, `alu1`, `ls`) or `none` (completes at dispatch, or
  executes at the head: CSR, fence, A ops). `issue` is the first cycle the entry sits
  in an execute register, `done` the first cycle its ROB done bit is set, `end` the
  cycle whose edge commits or kills it; -1 for never / not within the record. `fate` is
  `c` (committed), `k` (killed by a flush or restore) or `-` (still in flight when the
  record ends). An rd = x0 uop allocates nothing; its `pd` / `pdOld` are 0.
- `beats`: the RVFI retirements `[cycle, slot, rob, pc, rd, rdWdata, mispredict]`.
- `cycles`: one row per cycle, fields named by the fixture's `cycleFields`:
  ROB head / tail, free-list head / committed head / tail, checkpoint ring head / tail,
  store-buffer head / committed / tail (raw pointers with their wrap bit); `flags` =
  flush | restore << 1 | redirect << 2 | forward << 3 (`forward` is `u_lsu.w_ld_fwd`: a
  load takes store-buffer data this cycle); `nCommit`; the busy bits as two 32-bit
  words; `exec` (the ROB index in ALU0, ALU1, the multiplier, the busy divider and the
  LSU address stage, -1 idle); `cdb` (`[bus, preg, value]` per active bus); `rs` (per
  station the valid entries `[rob, rdy1, rdy2, issued]`); `sq` (the occupied store-
  buffer slots `[slot, addrValid, addr, data]`); and the diffs `specMap`, `comMap`,
  `fl` as `[index, value]` pairs against the previous cycle. The viewer rebuilds the
  tables by applying them in order from `init`.

Each row holds the registers as the cycle starts and the combinational signals that
say what its edge does (CDBs, flags, commits).
Cycles are normalised so cycle 0 is the first after reset release. The record ends at
the cycle the `tohost` store retires.

## 6. The pack

`packs/gyrfalcon.js`, `modes: ['rob']`. Five programs (decision 3), each self-checking
(`tohost = 1` on success), with `focus`, `look` notes pinned to cycles (checked
against the fixture), and the guess prompts (sec. 7):

1. `div_pass` -- independent work passes a busy divide; a dependent add waits for the
   divide's broadcast. (book ch03.2)
2. `mispredict` -- a branch behind a slow divide mispredicts; under ckpt the restore
   happens when the branch resolves, under flush the machine waits until the branch
   reaches the head. The same program in both modes, side by side. (ch05)
3. `war_waw` -- one architectural register written twice and read between, behind a
   slow producer: the second write takes a new physical register and completes first;
   the old mapping is freed only when the overwriting instruction commits. (ch02)
4. `store_load` -- a load forwards from an uncommitted store in the buffer; a load
   behind a store whose address waits on a divide does not issue until the address is
   known (G14). (ch06.1)
5. `amo_head` -- an AMO waits at the ROB head for the store buffer to drain while
   younger independent work executes behind it. (ch07.2)

## 7. The mode (UI)

- Program picker; a ckpt / flush toggle (side by side on a wide screen, decision 3);
  step, back, run to cycle, cycle slider.
- Panels: the instruction window (every uop as a row: dispatch, issue, done, commit or
  kill cycle, the current cycle outlined, killed rows struck out); the ROB (head and
  tail, done and mispredict marks); the three stations with ready bits; the execute
  units; the two CDBs this cycle; the speculative and committed maps (changed entries
  highlighted), the free list with its three pointers, busy bits; the store buffer
  with its pointers; the checkpoint ring.
- Guess before step (decision 5): before revealing the next cycle the learner may
  commit one guess, drawn from the next cycle's real events: "which instructions issue
  next?" (multi-select from the station entries), "how many commit?", or "what does the
  recovery restore?". Each prompt's answer is read from the fixture. Score per session.
- Deep links `#/rob/gyrfalcon/mispredict`.

## 8. Node tests

`test_rob.js`, in TEST_ORDER before `test_packs`:

- Fixture integrity, every program and mode: the rebuilt maps and free list are a
  valid rename state every cycle (each physical register in exactly one of: the
  speculative map, the free span, an in-flight uop's pd, or p0; the committed-free span
  holds 32 registers); every uop's cycles are ordered (dispatch <= issue <= done <= end);
  committed uops end in ROB order and match the `beats`; at most two commits a cycle;
  `cdb` tags match the `pd` of a uop executing in that unit.
- Recovery: a mispredicting program's flush run commits nothing between the
  mispredict's resolution and its commit that is younger than the branch, and its
  ckpt run kills the wrong path before the branch commits.
- The pack: `look` cycles are within each run, every program is in the fixture with
  both modes, and the guess generator returns an answer equal to the fixture's events
  for a sample of cycles.

`test_shell`'s order check picks up the new files through `load_order.js`.

## 9. Docs

- `vault/handbook/tools/apps/core-drills.md`: mode 4 and the gyrfalcon regen command.
- gyrfalcon PRD §7 item 6 and history; the HAS build plan; `README` of riscv-ip if it
  lists the modes.

## 10. Decisions for the Micro Architect

Decided 2026-12-02: the Micro Architect accepted all six as recommended ("accept all six").

- **D1 Timing source.** Replay cycle traces recorded from the RTL (recommended), or a
  JavaScript model of gyrfalcon.
- **D2 What it shows.** Map table, free list and busy bits, ROB, the three stations,
  both CDBs, store buffer, checkpoints (recommended), or map table and ROB only.
- **D3 Programs.** The five lessons of sec. 6, the mispredict in both modes side by
  side.
- **D4 Build.** The cacheless core (recommended), not the cached top.
- **D5 Interaction.** Guess before step, as the predictor drill (recommended), not a
  generated quiz.
- **D6 Fixture sync.** A cocotb test records the traces into the pack fixture and the
  gyrfalcon regression fails when they drift (recommended), as modes 1-3.
