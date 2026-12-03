# TASK-006: core_drills mode 4, the gyrfalcon rename / ROB viewer (PRD §7 item 6)

**Priority:** P2
**Status:** closed 2026-12-02 (filed, started and closed the same day)
**Owner:** Claude (owner, 2026-12-02: "accept all six, write the spec and build it")

## What

PRD §7 item 6: "core_drills mode 4, the rename/ROB viewer, held to the RTL
by a generated fixture as modes 1–3 are." The core_drills spec (2026-11-27,
sec. 12) reserved the `rob` tab and its hooks only.

Design: `docs/superpowers/specs/2026-12-02-core-drills-rob-viewer-design.md`.
Six decisions, all as recommended:

1. Replay cycle traces recorded from the RTL; no JavaScript model of gyrfalcon.
2. Show the map tables, free list and busy bits, the ROB, the three
   stations, both CDBs, the store buffer and the checkpoints.
3. Five programs: a divide passed by independent work, a mispredict behind
   a slow divide (both recovery modes side by side), WAR / WAW removed by
   renaming, store-to-load forwarding and an unknown store address, an AMO
   at the ROB head.
4. The cacheless core.
5. Guess before step, prompts read from the fixture.
6. A cocotb test records the fixture; the gyrfalcon regression fails when
   it drifts from the RTL.

## Done

- `bin/apps/core_drills/packs/gyrfalcon.js` (the five programs, `assembler:
  'gnu'`, look notes pinned to fixture events), `js/rob.js` (fixture reader,
  prompts, integrity check), `js/robview.js` (the tab),
  `test/fixtures/gyrfalcon_rob.js` (generated, 122 KB), `test/test_rob.js`.
  `export_programs.js` exports a GNU pack only by name; `test_asm`,
  `test_pipe_merlin` and `test_packs` skip it; `test_shell` routes to it.
  Node suite 11 suites, 1803 assertions; selftest.html passes in headless
  Chrome; the tab checked by screenshot at the restore cycle and in the
  compare view.
- Generator `gyrfalcon-rv32ima/dv/tests/test_gyrfalcon_drill_fixture.py`:
  GNU as, both `RECOVERY_MODE` builds of `gyrfalcon_tb_top`, the directed
  tests' checks and spike lockstep, a per-cycle sampler whose RVFI count
  must equal the TB's beats.
- What the fixture shows (ckpt / flush): mispredict 51 / 58 cycles, 4 / 29
  uops killed; the wrong path dies in the resolution cycle (9) under ckpt
  and at the head (43) under flush. Every cycle of all ten runs is a valid
  rename state (spec map + free + in-flight old mappings partition
  p1-p63). `u_lsu.w_ld_fwd` recorded so the forwarding note is the RTL's
  word, not an inference from timing.
- Handbook `tools/apps/core-drills.md`: mode 4, the regen command, the
  `fromhost` trap. Launcher blurb. PRD §7 item 6 and history; HAS build plan
  and scope.

## Found on the way

- A program without a `fromhost` symbol never ends in spike (HTIF), so
  `run_spike` times out: the pack's tail defines it.
- An AMO commits from the head A unit without its ROB done bit ever set;
  the integrity check allows that for station-less uops only.
