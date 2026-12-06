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

The parameters of `scoria_core` / `scoria_top` / `scoria_top_geared`. The
three share their defaults, which are **simulation** defaults (a 1:2 DFI gear,
14 row bits, eight CAM entries). The Genesys 2 board point is the
`SCORIA_G2_*` constants in `scoria_pkg` (`scoria_pkg.sv:40-50`), which the
board harness passes. The pick-core and FR-FCFS knobs take pumice's values, so
a scoria build and a pumice build make the same scheduling choices; the DDR3
and DFI knobs take gabbro's.

## Geometry and widths

| Parameter | Default (sim) | Board point | Source | Meaning |
|---------------------|------------|------------|---------------|----------------------------------------|
| `AXI_ID_WIDTH` | 8 | 8 | all cores | host AXI ID width |
| `AXI_ADDR_WIDTH` | 32 | 32 | all cores | host AXI address width |
| `AXI_USER_WIDTH` | 1 | 1 | gabbro | `scoria_top` / `scoria_top_geared` only |
| `NUM_RANKS`, `NUM_CS` | 1, `NUM_RANKS` | 1, 1 | board | one CS per rank; the DFI v3.1 leveling handshake is per CS |
| `NUM_BANKS` | 8 | 8 | DDR3 | |
| `ROW_WIDTH` / `COL_WIDTH` | 14 / 10 | 15 / 10 | MT41J256M16 | |
| `DFI_RATE` | 2 | 4 | `K7DDRPHY` `nphases` | must equal the PHY's phase count |
| `DRAM_BEAT_WIDTH` | 64 | 64 | DFI data per phase | two DQ beats of 32 bits on the board |
| `DRAM_DEVICE_WIDTH` | `DRAM_BEAT_WIDTH` | 32 | the DQ bus | two x16 devices in parallel |
| `DRAM_BL` | 8 | 8 | MR0 | one burst length per controller instance |
| `HOST_AXI_DATA_WIDTH` | 128 | the harness's | `scoria_top_geared` only | host width; a power-of-two ratio to the DFI word, enforced at elaboration (`scoria_top_geared.sv:229-236`) |

: Geometry parameters (`scoria_core.sv:80-99`; `scoria_pkg.sv:40-50`)

## Store and scheduler

| Parameter | Scoria | Same as | Meaning |
|------------------------------|-----------------------|-------------|-------------------------------------------|
| `NUM_ENTRIES` | 8 default; 16 on the board (`SCORIA_G2_NUM_ENTRIES`) | pumice's 16 at the board | CAM entries per direction |
| `RD_RET_DEPTH` | 32 | pumice | reads in flight in the return ring |
| `SCHED_CORE` | `MC_SCHED_FRFCFS` | pumice | `MC_SCHED_BANK_PICK` builds `mc_cmd_arb_bank` on the storage plane's head records |
| `DUAL_ISSUE` | 1 | pumice, gabbro | row lane; runtime enable `SCHED_POLICY.dual_issue` (reset 0) |
| `FAST_RD_RELEASE`, `CLOSE_ON_DRAIN` | 1, 1 | pumice | read release (runtime `SCHED_POLICY.fast_rd_release`, reset 1) and close-on-drain |
| `RUNTIME_PICK_MODES` | 1 | pumice | the `SCHED_POLICY` pick knobs are live |
| `FR_RD_PRIO` | 1 | pumice | FR-FCFS read-priority direction register (MC-038 relies on it) |
| `FR_WR_STARVE` / `FR_WR_BURST` / `FR_DIR_IDLE` | 512 / 128 / 32 | pumice | direction-register thresholds |
| `ROW_HIT_HELD` | 1 (built only with `WR_MERGE_EN = 0`) | pumice | MC-033 cut 1 |
| `PP_OPEN_DRAIN_ARM` | 1 | pumice | page-policy armed drain close (MC-035) |
| `BANK_RD_PRIO`, `BANK_DIR_OWNS_ROWS`, `BANK_DIR_HOLD_IDLE` | 0, 0, 0 | pumice's defaults (gabbro sets the first to 1) | BANK_PICK direction knobs, inert on FR-FCFS |
| `BANK_CAM_DEPTH`, `BANK_CAM_WR_POOL` | 0, 0 | pumice | the per-bank CAM store (MC-034), BANK_PICK only |
| `HAS_SNARF`, `NARROW_EN` | 1, 1 | the old scoria build | snarf and the narrow pack |
| `WR_MERGE_EN`, `RD_MERGE_EN` | 0, 0 | | combining off |
| `WR_B_AW_ORDER` | 1 | pumice (BUG-034) | B responses in AW order |
| `CMD_DELAY` | 0 (auto: 5 + 2 x `BURST_WORDS`) | all cores | command release delay so write data leads |
| `AGE_WIDTH` | 16 | all cores | entry age counter |

: Store and scheduler parameters (`scoria_core.sv:95-140`)

## DFI and observability

| Parameter | Scoria | Same as | Meaning |
|----------------------|----------------------------|-------------|--------------------------------|
| `DFI_CDC_EN` | 1 default; 0 on the Genesys 2 build | gabbro option | 0 = `aclk` and `dfi_clk` one clock, synchronous FIFOs |
| `DFI_CMD_FIFO_DEPTH`, `DFI_WD_FIFO_DEPTH`, `DFI_RD_FIFO_DEPTH` | 32, 32, 4 | gabbro | raised to the derived minimum on a crossing build (`scoria_core.sv:1199-1205`) |
| `HAS_MON` | 0 | pumice, gabbro | builds `mc_ocelus_plane`; `MON_*` ids and `MON_ACLK_MHZ` (100) beside it |
| `CMD_HISTORY_EN`, `HIST_T_*_CORE` | 0 | all cores | DV only: the wire-level JEDEC checker |

: DFI and observability parameters (`scoria_core.sv:142-160`)

## Mode parameters (Planned, MC-037 .. MC-040)

Each DDR3 mode adds one build parameter, default 0, on every block it touches,
so a core that does not ask for it elaborates unchanged. Names are the MAS's
to fix; the architecture fixes only that they exist, default 0, and are
honoured by both pick cores (Chapter 3.8).

## What scoria does not take from pumice

`HAS_LPDDR2` (the LPDDR2 training clients) and the LPDDR2 maintenance path:
scoria ties the plane's generic maintenance slot off
(`scoria_core.sv:1122-1129`). Everything else, `RUNTIME_PICK_MODES` and the
`BANK_CAM_*` knobs of pumice's per-bank CAM experiment included, scoria
carries at pumice's defaults.
