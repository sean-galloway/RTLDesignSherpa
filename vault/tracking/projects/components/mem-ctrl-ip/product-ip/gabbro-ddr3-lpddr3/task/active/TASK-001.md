# TASK-001: gabbro, the DDR3 product -- granite's composition on the DDR3 stack, Genesys2

> Source: owner, 2026-12-03: "can you also work on a ddr3 granite
> equivalent?" and "use the Genesys2 board for gabbro". DDR3 only (LPDDR is
> deferred on every product until summer 2027, memory-controllers INDEX).

**Status:** ACTIVE 2026-12-03 -- plan; phase 1 started.
**Owner:** TBD

## Decisions (owner, 2026-12-03)

1. **Board: Genesys2** (Kintex-7 XC7K325T-2, 2 x MT41J256M16, 32-bit DDR3,
   LiteDRAM `k7ddrphy`), reusing `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/`'s
   PHY, pin and constraint generators.
2. **scoria's DDR3 blocks are promoted to common-ip** (`mc_xddr3_*`), the
   way every plane granite uses is common-ip: the init sequencer (with
   ZQCL), mode register, ZQCS controller, write-leveling interface, elastic
   refresh and the DDR3 DFI command formatter (which `mc_dfi_3p1_cmd_path`
   already pulls from the scoria tree). scoria switches to the common
   copies and its suite is re-run once; no other scoria work.
3. **Board time after sim is green.** The Genesys2 is shared with the
   cache-ip sessions; bring-up starts by re-proving the PHY with the
   LiteDRAM build, then gabbro.

## Starting point (survey, 2026-12-03)

- granite = `granite_core` / `granite_top_geared` composing common planes
  only (`mc_axi4_plane`, `mc_bank_fifo_store`, `mc_init_plane`,
  `mc_scheduler_plane` with `SCHED_CORE` = BANK_PICK, `mc_training_plane`,
  `mc_dfi_2p1_plane`, `mc_ocelus_plane`), its CSR block derived from
  pumice's RDL, and a top-level suite with its own replay DFI model.
- BANK_PICK (`mc_cmd_arb_bank`) has a ZQ branch (`HAS_ZQ`, tZQCS recovery,
  init > refresh > ZQ > maintenance), never exercised by any test.
- `mc_dfi_3p1_plane` lacks 2p1's `rd_ret_busy_o`, `rd_beat_lost_o`,
  `CMD_FALLTHRU`, the row lane (`DUAL_ISSUE`, `row_phase_i`).
- The DDR3 formatter drives no ODT and no A12 (fixed BL8 only).
- No CKE output exists anywhere; the scoria Genesys2 macro ties CKE high,
  which breaks JEDEC's CKE-low 500 us step.
- RDS-DV's DFI slave PHY decodes ZQCS / ZQCL as NOP and records no DDR3
  MRS; `DramStateModel` ignores init and ZQ.

## Plan

Phase 1 -- common-ip DDR3 blocks (promotion, no behaviour change):
- `scoria_dfi_cmd_formatter` (+ the history checker `mc_dfi_3p1_cmd_path`
  instantiates) -> common-ip; `mc_dfi_3p1_cmd_path.f` common-only.
- `scoria_init_sequencer`, `scoria_mode_register` -> `mc_xddr3_*`, selectable
  in `mc_init_plane`; a real CKE output.
- `scoria_zq_ctrl`, `scoria_wrlvl_ifc` -> `mc_training_plane` options.
- `scoria_refresh_ctrl`'s elastic refresh -> a `mc_scheduler_plane` option.
- scoria re-pointed at the common copies; scoria suite re-run.

Phase 2 -- gabbro RTL: `gabbro_pkg`, `gabbro_core` (granite's composition,
`HAS_ZQ` 1, the DDR3 init / training, `mc_dfi_3p1_plane`, BANK_PICK,
`DUAL_ISSUE` 0 to start), `gabbro_top_geared`, `gabbro_csr.rdl` (granite's
map + scoria's `INIT_TIMING2` / `ZQ_*` / `WRLVL_*` / `REF_CTRL`, `memtype`
able to say DDR3), filelists registered in `bin/filelists.toml`.
`mc_dfi_3p1_plane` gains `rd_ret_busy_o` / `rd_beat_lost_o`.

Phase 3 -- DV: RDS-DV DFI model gains ZQ decode, DDR3 MRS capture and the
tZQ / tMOD / tMRD checks; gabbro `dv/tests/top` on `DFISlavePHY` +
`DramStateModel` (DDR3, gear 1:4, BL8): init order, ZQ on, refresh, data
integrity; BANK_PICK + `HAS_ZQ` covered in common-ip.

Phase 4 -- Genesys2: LiteDRAM PHY re-proof, a gabbro char target (CKE wired,
read alignment), A/B against LiteDRAM.

Later, not in this task: the DDR3 row lane, read leveling, dynamic ODT.

## Progress

- 2026-12-03 phase 1a (8aaf54ac1): scoria's DDR3 blocks promoted to
  common-ip as `mc_xddr3_*` (dfi_cmd_formatter, init_sequencer,
  mode_register, zq_ctrl, wrlvl_ifc, refresh_ctrl, training_plane);
  `scoria_cmd_history_checker` was a duplicate of `mc_cmd_history_checker`
  and is gone. scoria fub / macro fail the same 10 / 7 tests as HEAD before
  the move (pre-existing: bank_timer x9, cmd_arbiter column_pick_smoke,
  scheduler_plane x7).
- 2026-12-03 phase 2 (gabbro_core): `gabbro_pkg`, `gabbro_core`, filelists,
  `bin/filelists.toml` area. `mc_xddr3_init_sequencer` gains `cke_o` (CKE low
  for the reset wait after RESET# rises, high tXPR before MR2; scoria's init
  is ~500 us longer on the board, its sims unchanged); `mc_dfi_3p1_plane`
  gains `rd_ret_busy_o` / `rd_beat_lost_o` (as 2p1) and `CMD_FALLTHRU`.
  Review fixes: the BANK_PICK core (`mc_cmd_arb_bank`) never blocked
  commands inside tZQCS -- the FRFCFS core's scoria BUG-002 fix was never
  carried over, and gabbro is the first BANK_PICK build with `HAS_ZQ`; now
  every demand ACT, refresh and the row lane wait it out (`w_rank_busy`),
  proven by the new `zq` task in `formal/mc_common/mc_cmd_arb_bank`
  (mutation-checked). The read-enable window is one read's DQ occupancy in
  DFI cycles, ceil(BL_PUMICE / DFI_RATE) = 1 at the Genesys2 geometry (64 b
  per phase on 32-bit DQ); scoria's ceil(DRAM_BL / DFI_RATE) = 2 there would
  capture the empty second cycle as the next read's data.

Open, found by the review, not yet fixed:
- `init_restart_i` re-runs RESET#, which closes every bank, but DDR3 init
  sends no PREA, so the bank timers keep their open-row image and the first
  demand after re-init can be a column to a closed bank; demand is also not
  held off while `!init_done` outside an init command's cycle (shared with
  granite at power-up). Needed before any runtime re-init (e.g. the write-
  leveling MR1 flow) is used.
- scoria's own Genesys2 build (`scoria_char_harness`, 64 b per phase) has the
  2-cycle read window; not touched here (scoria).
