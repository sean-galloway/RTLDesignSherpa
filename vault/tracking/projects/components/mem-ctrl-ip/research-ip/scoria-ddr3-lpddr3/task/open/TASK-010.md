# TASK-010: scoria onto the common planes -- the DDR3 pumice

> Filed 2026-12-05 (Micro Architect): "yes scoria, go with your four picks;
> implement with an eye to the future where the scheduler/arbiter are common
> for FR-FCFS, and a scheduler/arbiter common for age fifo's storage."

**Priority:** P1
**Status:** open 2026-12-05
**Owner:** TBD
**Blocks:** memory-controllers MC-037, MC-038, MC-039, MC-040 (scoria is their first consumer).

## Why

Scoria still runs its own scheduler plane (`scoria_scheduler_plane`,
`scoria_cmd_arbiter`, `scoria_page_policy`, `scoria_addr_mapper`,
`scoria_powerdown_ctrl`, `scoria_dfi_signal_pack`). Pumice moved onto the
common planes long ago and gabbro (the DDR3 product) is built on them with
the promoted `mc_xddr3_*` blocks. Scoria becomes the research DDR3 controller
the way pumice is the research DDR2 one.

## Scope

1. `scoria_core` rebuilt on pumice's plane stack: `mc_axi4_plane`,
   `mc_storage_plane` (CAM store), `mc_scheduler_plane` with `SCHED_CORE`
   default FR-FCFS (BANK_PICK selectable, as on pumice), the DDR3 init /
   mode-register / refresh / ZQ blocks gabbro uses (`mc_xddr3_*`),
   `mc_xddr3_training_plane`, `mc_dfi_3p1_plane`, `mc_ocelus_plane`.
2. CSR: scoria's RDL regenerated through `bin/peakrdl_generate.py`, carrying
   pumice's mode CSRs (sched / paging / refresh axes) plus the DDR3 fields.
3. Retire the scoria-only FUBs and macro the common planes replace; their
   tests and formal dirs go with them (TASK-006 / TASK-007 are about that RTL).
4. `scoria_top_geared` and a Genesys2 sim gate on the same board flow as
   gabbro (k7ddrphy, host leveling).
5. Verification: scoria fub / macro / top suites from clean, gabbro's DDR3
   DV collateral reused; perf proxy cells against gabbro at the same clock.

## Done when

Scoria's top suite is green from clean on the common planes with FR-FCFS,
the Genesys2 sim gate passes, and the old scoria scheduler RTL is gone.

## Progress 2026-12-05 (uncommitted; awaiting the Micro Architect's review)

- scoria_core rebuilt on the common planes (FR-FCFS default, BANK_PICK
  selectable, CAM store, mc_xddr3_* blocks as gabbro wires them, DUAL_ISSUE row
  lane, FAST_RD_RELEASE, Ocelus plane, gabbro's static-ODT / tphy_wrdata stages).
  scoria_top / scoria_top_geared updated (geared is port-compatible with
  gabbro_top_geared). No common-ip edit.
- scoria_csr regenerated (bin/peakrdl_generate.py -o regs/generated): pumice's
  dual_issue / fast_rd_release / row_phase / TIMINGS_RP_AP, gabbro's
  t_phy_wrdata / odt_static / REF_STATUS / STORE_STATS_* / MON_*, CL/CWL/BL MR
  decode; timing / MR / init resets = the Genesys2 board point.
- Retired: scoria_scheduler_plane, scoria_cmd_arbiter, scoria_page_policy,
  scoria_addr_mapper, scoria_powerdown_ctrl, scoria_dfi_signal_pack, their .f
  files, fub/macro tests and TB classes, formal/scoria/{cmd_arbiter,addr_mapper}.
- Top suite 9/9 func (FR-FCFS and BANK_PICK traffic, row lane, refresh under
  traffic); Genesys2 sim gate 6/6 func (smoke, rows, 4 mutants killed).
- Open: init restart is not quiesced on FR-FCFS (RESTART_QUIESCE is BANK_PICK
  only); test_scoria_bank_timer.py is a stale pre-existing TB (mc_bank_timer
  ports since MC-007); perf proxy cells against gabbro not done.

- 2026-12-05: `dv/tests/fub/test_scoria_bank_timer.py` retired (it drove `t_rcd_i`, gone from `mc_bank_timer` since MC-007; `common-ip` `test_mc_bank_timers.py` covers the module). scoria fub gate from clean: 19 passed, 1 skipped; top gate 3/3.
- 2026-12-06: board clock (Micro Architect): 100 MHz is the target for gabbro and a nice-to-have for scoria. scoria keeps gabbro's 100 MHz reset values (`scoria_pkg.sv` SCORIA_G2_*); if scoria does not close at 100 MHz, its board point falls back to 80 MHz without a design change. Still open: core knobs (`FR_*`, `BANK_*`, `BANK_CAM_DEPTH`, `CLOSE_ON_DRAIN`, ...) passed through `scoria_top` / `scoria_top_geared`; perf proxy against gabbro at the same clock; Vivado build of the scoria board target.
- 2026-12-06: the "core knobs passed through" item is answered by TASK-012 (Micro Architect: config bits as much as possible): the behavioural knobs are CSRs, the structural ones are parameters on `scoria_top` / `scoria_top_geared`; the init restart now quiesces on FR-FCFS too behind `CTRL.restart_quiesce_en` (memory-controllers MC-041).
- 2026-12-06: scoria closes 100 MHz on the Genesys2 (the Micro Architect's nice-to-have). The FR-FCFS classify cone (-2.348 ns, 29 levels: row-lane pick -> row mux -> row compare -> column mask -> QoS tree) restructured, cycle-identical, behind `mc_cmd_arb_frfcfs` `FAST_CLASSIFY` / `mc_scheduler_plane` `FR_FAST_CLASSIFY` (default 0; set by `scoria_core` only): per-entry compares against both pre-pick ACT candidates selected by the late pick, lane bank from the riding direction, QoS filter as a greater-than matrix. Proven equal to 0 by yosys equiv at 8 entries (`formal/mc_common/mc_cmd_arb_frfcfs` `make equiv_fast`); the 16-entry run (`equiv_fast_board`) did not finish in a 2 h time-box (inconclusive). Routed: WNS +0.026 / WHS +0.047 (AltSpreadLogic_high, the board bitstream `scoria_ddr3_100mhz_2026-12-06.bit`), ExtraTimingOpt -0.043 -- thin; u_ctrl -587 LUT. Board: levelled at cdly 15, smoke 18,496 beats clean, eight profiles 193 records clean; scoria / gabbro 0.88 / 0.88, scoria / LiteDRAM 1.62 / 1.61 at equal clocks (multigen streak cap on 0.28x, off 1.08x). Results: `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/results/assessment_scoria_sku80_2026-12-06.md` (100 MHz section). Still open: perf proxy against gabbro at the same clock.
