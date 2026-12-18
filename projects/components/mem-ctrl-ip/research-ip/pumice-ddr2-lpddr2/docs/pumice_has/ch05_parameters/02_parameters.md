<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# Top-Level Parameter Table

All build-time parameters of the controller, with default, the constraint the RTL enforces (if any), the governing section, and a one-line purpose. Defaults are those of `pumice_top` at the 2026-12-17 RTL (`rtl/top/pumice_top.sv`); `pumice_top_geared` has the same defaults and adds `HOST_AXI_DATA_WIDTH`. Where a column says "not checked", the RTL accepts other values without an elaboration check and only the default and the board configuration are exercised.

## Geometry and Width Parameters

| Parameter             | Type | Default | Constraint | Section | Purpose |
|-----------------------|------|---------|------------|---------|---------|
| `AXI_ID_WIDTH`        | int  | 8       | not checked | §3.1 | AXI ID width (`IW`). |
| `AXI_ADDR_WIDTH`      | int  | 32      | not checked | §3.1 | AXI byte-address width (`AW`). |
| `NUM_RANKS`           | int  | 1       | must be 1 in practice (the record plane discards the rank, §2.1, until memory-controllers MC-050 carries it) | §3.3 | Physical ranks. Sizes the `dfi_cs_n_o` / `dfi_odt_o` buses. |
| `NUM_BANKS`           | int  | 8       | not checked | §3.3 | Banks per device. |
| `ROW_WIDTH`           | int  | 14      | not checked | §3.3 | Row-address width; also sizes `dfi_address_o`. |
| `COL_WIDTH`           | int  | 10      | not checked | §3.3 | Column-address width; the `ROW_MAJOR` setting of `ADDR_MAP.bank_lsb`. |
| `DFI_RATE`            | int  | 2       | not checked | §3.6 | DFI frequency ratio (phase count). Drives every DFI bus width. |
| `DRAM_BEAT_WIDTH`     | int  | 64      | not checked | §3.6 | Data width of one DRAM beat (one DFI phase). The board build uses 32. |
| `DRAM_DEVICE_WIDTH`   | int  | `DRAM_BEAT_WIDTH` | not checked | §3.8 | Physical device word (DQ width, 16 for x16). The MR0 burst length and the column stride are device-word quantities. |
| `DRAM_BL`             | int  | 8       | not checked | §3.6 | DRAM burst length in device words. The board build uses 4. |
| `CSR_ADDR_W`          | int  | 12      | — | §4.3 | CSR cpuif address width (4 KB). |
| `HOST_AXI_DATA_WIDTH` | int  | 128     | power-of-two ratio to `DW` (`$fatal` at elaboration) | §3.1 | **`pumice_top_geared` only.** Host AXI data width; converters bridge it to `DW`, bypassed when equal. |

## Record Store Parameters

| Parameter | Type | Default | Constraint | Purpose |
|---|---|---|---|---|
| `NUM_ENTRIES` | int | 16 | not checked | Records per direction in `mc_rec_wr_cam` / `mc_rec_rd_cam`. The B release queue is `2 x NUM_ENTRIES`. |
| `N_SRAM_SLOTS` | int | `NUM_ENTRIES` | not checked | Write burst slots in the write CAM's pool. |
| `REC_MAX_BURSTS` | int | 255 | not checked | Most DRAM bursts one record may cover. |
| `RD_RET_DEPTH` | int | 32 | power of 2 (module comment) | DRAM read bursts in flight from issue to R; also sizes the DFI read FIFO. The Nexys A7 board top builds 64 (`build-perf/rtl/ddr2_char_top.sv:320-324`; `PUMICE_RD_RET_DEPTH` overrides it). |
| `AGG_DEPTH` | int | 0 | — | Aggregation-CAM entries per direction (MC-044); 0 = not built. MC-044 is deferred. |
| `RD_ISS_PIPE` | bit | 0 | — | A registered read-issue stage (MC-048). Kept off: the BL4 build was no better with it on (MC-048, 2026-12-15). |

: Record store parameters

## Scheduler Parameters

| Parameter | Type | Default | Constraint | Purpose |
|---|---|---|---|---|
| `SCHED_CORE` | int | 1 (BANK_PICK) | must be 1 (`$error`, `pumice_core.sv:605`) | The pick core. 0, the per-entry FR-FCFS arbiter, was the default from 2026-10-22 to 2026-12-08 and is retired on pumice (MC-043). |
| `HEAD_REC_STORE` | bit | `SCHED_CORE == 1` | must be 1 (`$error`, `:600`) | The head-record store; always on. |
| `HEAD_REC_EXACT` | bit | 0 | unread | Records are always exact on the record store. |
| `CAM_LOOKUP` | `logic [MC_LU_N-1:0]` | `1 << MC_LU_ROW_HIT` (= 1) | — | The head records' lookup lanes; the row-hit lane by default. |
| `BANK_CAM_DEPTH` | int | 0 | must be 0 (`$error`, `:600`) | The retired per-bank CAM store. |
| `CLOSE_ON_DRAIN` | bit | 1 | — | The last visible column of a row carries auto-precharge, armed per bank by the page policy. |
| `DUAL_ISSUE` | bit | 1 | — | Builds the row lane; runtime `SCHED_POLICY.dual_issue` (reset 1 since the 2026-12-17 CSR reset ruling) enables it once `DFI_PHASE.row_phase` is moved off the column phases (§5.1). |
| `FAST_RD_RELEASE` | bit | 1 | — | Builds the fast command release; runtime `SCHED_POLICY.fast_rd_release` (reset 1). |
| `FAST_REARM_SPAN` | bit | 1 | — | Builds the span re-arm (BUG-009); runtime `SCHED_POLICY.fast_rearm_span` (reset 1). |
| `CMD_DELAY` | int | 0 | — | Command release lead in cycles; 0 = auto, `5 + 2 x BURST_WORDS`. |
| `RESTART_QUIESCE` | bit | 0 | — | Builds the quiescing runtime restart (§3.5). |
| `RUNTIME_PICK_MODES` | bit | 0 | — | Read only by the retired per-entry core; no effect on pumice. |

: Scheduler parameters

## Retired Configuration Parameters

These remain on `pumice_top` so existing instantiations elaborate. Any value other than the one shown stops elaboration (`pumice_core.sv:603-622`, `test_pumice_core_elab_guards.py`):

| Parameter | Required value | Was |
|---|---|---|
| `WR_MERGE_EN`, `RD_MERGE_EN` | 0 | write / read combining in the per-burst CAMs |
| `HAS_SNARF` | 0 | read-from-write forwarding |
| `NARROW_EN` | 0 | narrow-transfer packing |
| `RD_PER_ID` | 1 (default `!HAS_SNARF`) | the AR-order return ring (0) |
| `RD_RET_BYPASS`, `RD_RET_FALLTHRU` | 0 | the AR-order ring's bypass and fall-through |

`pumice_core` has further parameters that `pumice_top` does not expose, kept for the same reason: `HEAD_HIT_FIRST` and `BANK_CAM_WR_POOL` (must be 0), `WR_B_AW_ORDER` and `HAS_STREAK_CAP` (unread; B order and the streak cap are always built), the `BANK_*` and `FR_*` / `AP_*` knobs of the retired cores, `REC_FAIR_AGE` (2048), `DFI_CMD_FIFO_DEPTH` (32) and `AGE_WIDTH` (16).

## Observability and DV Parameters

| Parameter | Type | Default | Purpose |
|---|---|---|---|
| `HAS_LPDDR2` | bit | 1 | Builds the LPDDR2 ZQ and DQ calibration clients; 0 = a DDR2-only build. |
| `DFI_CDC_EN` | bit | 1 | 1 = `aclk` and `dfi_clk` are separate clocks, async FIFOs in the DFI plane; 0 = one clock, synchronous FIFOs. |
| `PUMICE_PERF_CNT` | bit | 0 | Builds `mc_perf_counters` (PERF_* CSRs); `PERF_INFO.built` reads it. |
| `HAS_MON` | bit | 0 | Builds the Ocelus monitors in `mc_ocelus_plane`. |
| `MON_ACLK_MHZ` | int | 100 | Clock frequency the monitor timestamps assume. |
| `MON_UNIT_ID` | 8-bit | `8'h20` | Ocelus unit ID. |
| `MON_AGENT_RD`, `MON_AGENT_WR`, `MON_AGENT_CORE` | 16-bit | `16'h0010`, `16'h0011`, `16'h0012` | Ocelus agent IDs. |
| `CMD_HISTORY_EN` | int | 0 | DV: arms the DFI-wire command-history checker in `mc_dfi_cmd_path`. |
| `HIST_T_RFC_CORE`, `HIST_T_RTW_CORE`, `HIST_T_WTR_CORE` | int | 0 | DV: the checker's spacing windows. |

: Observability and DV parameters

**Derived parameters** (computed at elaboration, not overridable independently):

- `DW = DRAM_BEAT_WIDTH * DFI_RATE`: the core AXI data width and the DFI word width (default 128). One core AXI beat is one DFI word, `DFI_RATE` DRAM beats.
- `SW = DW / 8`: strobe width. `PHW = clog2(DFI_RATE)` (min 1): DFI sub-phase index width.
- `BYTE_OFFSET_WIDTH = clog2(DRAM_DEVICE_WIDTH / 8)`: byte-offset bits stripped before address decode.
- `BL_PUMICE = DRAM_BL >> BL_SHIFT` (`BL_SHIFT` from `DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH`), `BURST_WORDS = max(1, BL_PUMICE / DFI_RATE)` DFI words per DRAM burst, `N_SUBCMD = max(1, DFI_RATE / BL_PUMICE)` JEDEC bursts per DFI word.
- `DFI_STRB_WIDTH = DW/8`, `DFI_EN_WIDTH = DFI_VALID_WIDTH = DFI_RATE`, `DFI_ADDR_BUS_W = ROW_WIDTH*DFI_RATE`, `DFI_BANK_BUS_W = clog2(NUM_BANKS)*DFI_RATE`, `DFI_CS_BUS_W = NUM_RANKS*DFI_RATE`: the DFI 2.1 pin-bus widths.

**Runtime CSR knobs (not build parameters).** Full field detail is in §5.4 and §6.3.

- `PHY_TIMING.memtype`: 0 = DDR2, 1 = LPDDR2 (`pumice_top.sv` `w_memtype`). There is no build-time `MEMTYPE`.
- `DFI_PHASE.rd_phase` / `wr_phase` / `row_phase`: the DFI sub-phase of read, write and row-lane commands (resets 0).
- `ADDR_MAP.bank_lsb` (reset `0x0A`), `hash_en`, `hash_seed`: the address-map placement knob and optional bank XOR-hash.
- `REFRESH_TUNING.page_policy_or`: 0 or 3 = build default (OPEN), 1 = OPEN, 2 = CLOSE. `refpb_policy_or`, `refresh_defer_active` and `zqcs_freq_hz` were retired 2026-09-09.
- `PAGE_POLICY_CFG.policy_mode` (reset 3, `fixed_open`) and `PAGE_TIMEOUT_CFG.tr_init` (reset 0 since 2026-10-23, pumice TASK-048: no idle timer; the armed close-on-drain carries the row walk). `tr_init = 0` disables the idle timeout; it is not a build-default value. Modes 5 to 7 are retired and fall through to the build default; mode 4 is implemented in RTL as drain-timeout although the RDL calls it retired (§5.4).
- `REF_CTRL.mode` / `postpone_limit` / `pullin_limit`, `REF_TIMING_PB`, `PHY_TIMING.refresh_burst`: refresh (§3.4).
- `SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`: the streak cap and the direction policy (§3.2).
- `SCHED_POLICY.dual_issue`, `fast_rd_release`, `fast_rearm_span`: runtime selects of the build-time features above. The other `SCHED_POLICY` fields and `SCHED_WR_WM` are not read on BANK_PICK.
- `AGG.*`: the aggregation CAM, read only when `AGG_DEPTH > 0`.
- Timing CSRs: `TIMINGS_RC_RCD_RP_RAS`, `TIMINGS_RFC_REFI`, `TIMINGS_RRD_FAW_WTR_CCD`, `TIMINGS_CL_CWL_WR` (only `tWR` is read), `TIMINGS_RTP_RTW`, `TIMINGS_RP_AP`; init timings `INIT_TIMING0` / `INIT_TIMING1`.
- The retired `SCHED_TUNING` register (0x040) is all reserved.

## Memtype-Dependent Constraints

`PHY_TIMING.memtype` is a runtime CSR field, so the DDR2-vs-LPDDR2 selection does not gate elaboration. At run time:

- `memtype == 1` (LPDDR2) selects the CA-bus encoding and the LPDDR2 init, enables the training-plane clients, allows per-bank refresh (`REF_CTRL.mode = 2`, with `REF_TIMING_PB.trfc_pb` as the per-bank recovery) and sets `REF_CTRL.perbank_supported`.
- `memtype == 0` (DDR2) uses the DDR2 command encoding and all-bank refresh, and allows the row lane.
- The DFI address bus is `ROW_WIDTH * DFI_RATE` wide and carries the LPDDR2 CA packing when `memtype == 1`.

## Timing-Configuration Sanity Checks

These relationships are boot-time programming contracts the firmware must honor; the RTL does not check them:

- `tREFI_cycles >= 100`: the refresh timer must be well resolved.
- `tRCD_cycles >= 2`, `tRP_cycles >= 2`, `tRC_cycles >= tRAS + tRP`: basic JEDEC consistency.
- `tRFC_cycles > tRP_cycles`.

`pumice_top` floors the read-to-write turnaround itself: the value used is `max(tRTW, t_rddata_en + ceil(DRAM_BL / DFI_RATE) - t_phy_wrlat)` (pumice BUG-014). `t_ccd` is clamped to at least `BURST_WORDS`.

## Parameter Categories

| Category         | Parameters |
|------------------|------------|
| Geometry         | `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH` |
| Bus widths       | `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH`, `DRAM_BEAT_WIDTH`, `DRAM_DEVICE_WIDTH`, `HOST_AXI_DATA_WIDTH`; derived `DW` |
| Gear / DFI       | `DFI_RATE`, `DRAM_BL` (with runtime `DFI_PHASE`) |
| Record store     | `NUM_ENTRIES`, `N_SRAM_SLOTS`, `REC_MAX_BURSTS`, `RD_RET_DEPTH`, `AGG_DEPTH`, `RD_ISS_PIPE` |
| Scheduler        | `SCHED_CORE`, `CAM_LOOKUP`, `CLOSE_ON_DRAIN`, `DUAL_ISSUE`, `FAST_RD_RELEASE`, `FAST_REARM_SPAN`, `CMD_DELAY`, `RESTART_QUIESCE` |
| Observability    | `PUMICE_PERF_CNT`, `HAS_MON`, `MON_*`, `CMD_HISTORY_EN`, `HIST_T_*` |
| Characterization | runtime CSRs, see §5.3 |
