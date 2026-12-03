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

- 2026-12-03 runtime init restart made safe (the review's open item;
  uncommitted). `init_restart_i` re-ran RESET# with the controller live: open
  rows stayed open in the bank timers (DDR3 init sends no PREA), demand kept
  firing through the re-init (`mc_cmd_arb_bank`'s demand path had no
  init_done term), and reads on the wire at RESET# never returned (aligner
  hang). New knob `RESTART_QUIESCE`, default 0 (bit-identical: granite,
  pumice, scoria, `make equiv equiv_n4` pass), on in gabbro_core:
  `mc_cmd_arb_bank` fires no demand while init_done is low and closes every
  open bank with a PRE through the override path (the refresh drain's close);
  `mc_xddr3_init_sequencer` drops init_done on the edge but holds RESET# / CKE
  high, waits for gabbro_core's quiesce condition (no bank open, every issued
  read returned, every committed write's data handed to the DFI plane), runs
  the S_DFI_INIT t_init_wait with RESET# still high (the command path drains),
  and drops RESET# / CKE at S_D3_RSTN. Power-up unchanged. Proven by the
  `restart` / `restart_1clk` cells in dv/tests/top (`restart` fails 9 checks on the old RTL, RESET# fell
  with all 8 banks open and 40 read bursts in flight) and the `restart` formal
  task (no demand while !init_done, mutation-checked). Same pass: the review's
  smaller items (tRTW floor clamps at 255, DFI_PHASE phases 2 bits + clamp,
  CSR text: PHY placeholders, t_init_wait used three times, timer ceilings)
  and cells data_h256 / rtw_floor / zq. ISSUE-010 (memory-controllers) filed:
  a CSR above a narrow timer's range is enforced shorter than programmed.

Open, found by the review, not yet fixed:
- scoria's own Genesys2 build (`scoria_char_harness`, 64 b per phase) has the
  2-cycle read window; not touched here (scoria).

- 2026-12-03 phase 4a, Genesys2 target (no board touched):
  `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/` (char top / harness /
  macro on gabbro_top_geared; scoria's k7ddrphy, pin XDC, DFI adapter and
  bridge by reference; host `gabbro_device.py` / `gabbro_char.py` subclass
  scoria's). k7ddrphy alignment derived at CL6 / CWL5, 80 MHz, nphases 4:
  rd_phase 2, wr_phase 3, t_rddata_en 0, t_phy_wrlat 0 plus a one-cycle
  wrdata register in the harness. Sim gate (host program over the cocotb
  UART): smoke 64 beats and rows 512 beats, 0 mismatched; three alignment
  mutants killed. Bitstream at 80 MHz: sys WNS +1.978 ns with 0.200 ns
  uncertainty; gabbro_top_geared 16,087 LUT / 17,026 FF / 8 BRAM36.
  `mc_xddr3_zq_ctrl` inferred 32 latches (a CSR input loaded in the async
  reset branch) -- fixed, seeded on the first cycle out of reset.

Open (board side):
- PHY leveling (IDELAY taps, read bitslip, write leveling) has no host flow
  for k7ddrphy yet; reads on silicon mean nothing until it exists (LiteDRAM's
  BIOS does it at every boot).
- ODT is never driven by the controller (the DDR3 formatter holds it 0,
  mc_xddr3_mode_register's odt_o is unused); the harness forces static ODT
  high after init_done, as LiteDRAM runs. Belongs in gabbro's RTL.
- The DFI write path has no write-data offset knob; the k7ddrphy wants data
  one cycle after wrdata_en, met by a harness register.
- memory-controllers ISSUE-011: the char framework's read CRC reports a match
  while beats mismatch.
- scoria's Genesys2 host and build were never exercised (REG.field register
  names, an unadapted LiteDRAM tcl, a soft reset that drops its own write);
  gabbro overrides what it uses, scoria untouched.

- 2026-12-03 phase 4b, FIRST SILICON on the Genesys2 (board lock taken for
  every hardware step). LiteDRAM reference re-proven first (BIOS memtest OK,
  same calibration as 2026-09-30). New host k7ddrphy leveling
  (`host/gabbro_leveling.py`, `host_level.py`; handbook
  [[litedram-phy-leveling]]): cdly 25, write bitslip 6, read bitslip 2 on all
  four lanes, read taps 16 / 17 / 19 / 19 (eyes 8..24 .. 11..28), wdly_dq 4;
  verify 2048 beats clean. gabbro: init_done, MR decode CL6 / CWL5 / BL8,
  smoke 64 / 64, rows 8 x 2048 beats across the whole 1 GiB, 0 mismatched,
  0 error flags. First bandwidth (4 generators, sequential, one GO): 1209 /
  1209.6 MB/s write / read at 64-beat bursts (94.5 % of the 128-bit port at
  80 MHz), 1048.8 / 1065.4 at 16 -- lower bounds (the harness timer is tied
  off; measured over the bus-meter window incl. ~1-2 ms of UART). Bitstream
  committed as `gabbro_ddr3_2026-12-03.bit`.
