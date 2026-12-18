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

# Build-Time Configuration Reference

> Per HAS §5.2 for the parameter table and §5.1 for the build-vs-runtime philosophy. This chapter is the **build-script-author's** view: the synthesis-time parameters and how the data-width geometry works. Most behaviour is runtime CSR-driven ([§4.2](../ch04_apb_config/02_csr_map.md)); the build parameters set the geometry, the sizes of the record store, and which optional blocks exist.

---

## Hierarchy

```text
pumice_top_geared     optional host-width wrapper (axi4_dwidth_converter_wr / _rd)
  pumice_top          PeakRDL register block + pumice_core
    pumice_core
      mc_axi4_rec_plane    record store: intakes, record CAMs, head records, read return
      mc_init_plane        mc_xddr2_init_sequencer, mode-register shadow
      mc_scheduler_plane   mc_cmd_arb_bank (BANK_PICK), bank and global timers,
                           page policy, refresh, command release line
      mc_training_plane    LPDDR2 ZQ and DQ calibration (HAS_LPDDR2)
      mc_dfi_2p1_plane     DFI 2.1 command path, write serializer, read aligner, CDC
      mc_perf_counters     PERF_* (PUMICE_PERF_CNT)
      mc_ocelus_plane      MON_* observability (HAS_MON)
```

`mc_axi4_plane` and `mc_storage_plane` are no longer in pumice
(memory-controllers MC-043 package 5, 2026-12-10).

## Parameters

The build parameters are those of `pumice_top` (`rtl/top/pumice_top.sv`);
`pumice_top_geared` has the same set plus `HOST_AXI_DATA_WIDTH`. "Board SKU"
is the Nexys A7 `build-perf` bitstream (`ddr2_char_top` through
`ddr2_char_harness` and `ddr2_char_macro` to `pumice_top_geared`) with no
override defines.

### Geometry

| Parameter | Default | Legal range | Board SKU | Meaning |
|---|---|---|---|---|
| `AXI_ID_WIDTH` | 8 | 1.. | 8 | AXI id bits |
| `AXI_ADDR_WIDTH` | 32 | | 32 | AXI address bits |
| `NUM_RANKS` | 1 | 1 | 1 | Ranks; only single-rank is built and verified |
| `NUM_BANKS` | 8 | power of 2 (8 verified) | 8 | Banks per rank |
| `ROW_WIDTH` | 14 | | 13 | Row address bits |
| `COL_WIDTH` | 10 | | 10 | Column address bits, in device words |
| `DFI_RATE` | 2 | 1, 2, 4 | 2 | DFI phases per MC clock; must equal the PHY's phase count |
| `DRAM_BEAT_WIDTH` | 64 | | 32 | Bits per DRAM beat at the DFI |
| `DRAM_DEVICE_WIDTH` | `DRAM_BEAT_WIDTH` | divides `DRAM_BEAT_WIDTH` | 16 | Physical device word (x16 = 16) |
| `DRAM_BL` | 8 | 4, 8 verified | 4 | JEDEC burst length in device beats (`PUMICE_DRAM_BL` = 8 builds BL8) |
| `HOST_AXI_DATA_WIDTH` (geared only) | 128 | power-of-two ratio to `DW` | 64 | Host AXI width |
| `CSR_ADDR_W` | 12 | 12 | 12 | Register cpuif address bits |

: Table 6.1.1: Geometry parameters

### Record store and read return

| Parameter | Default | Legal range | Board SKU | Meaning |
|---|---|---|---|---|
| `NUM_ENTRIES` | 16 | power of 2 | 16 | Records per direction |
| `N_SRAM_SLOTS` | `NUM_ENTRIES` | power of 2 | 16 | Write-data pool, in DRAM-burst slots |
| `REC_MAX_BURSTS` | 255 | 1..256 (256 = no cap) | 255 | Longest record in DRAM bursts; a longer transfer is cut into more records, so this only sizes counters |
| `RD_RET_DEPTH` | 32 | power of 2 | 64 | Read bursts in flight from issue to R (the return FIFO); also sizes the DFI read FIFO and aligner |
| `AGG_DEPTH` | 0 | 0 (not built), 2..8 (PRD range; 4 the starting point) | 0 | Aggregation CAM entries per direction (memory-controllers MC-044, deferred); runtime control is `AGG` |
| `RD_ISS_PIPE` | 0 | 0, 1 | 0 | One register stage on the read issue into the record store (MC-048). 0 = the c31 controller, wire for wire; 1 is the timing fix kept for MC-044 |
| `CAM_LOOKUP` | `1 << MC_LU_ROW_HIT` (= 1) | bit mask | 1 | Head-record lookup lanes; 0 = ablation |
| `CMD_DELAY` | 0 | 0 or cycles | 0 | Command release delay; 0 = auto, `5 + 2 * BURST_WORDS` (7 on the board, 13 at the defaults) |

: Table 6.1.2: Record-store parameters

Board-side, `RD_RET_DEPTH` is 64 because the board's read round trip is about
49 MC cycles and 32 entries cap reads at about 0.78 of the DRAM rate
(470.9 MB/s at depth 32, 571.3 at 64; `ddr2_char_top.sv`).

### Optional blocks and runtime-enabled features

| Parameter | Default | Board SKU | Meaning |
|---|---|---|---|
| `CLOSE_ON_DRAIN` | 1 | 1 | The last same-row column of a drained row carries auto-precharge (armed per bank by the page policy) |
| `DUAL_ISSUE` | 1 | 1 | Build the row lane; runtime `SCHED_POLICY.dual_issue` |
| `FAST_RD_RELEASE` | 1 | 1 | Build the fast read release; runtime `SCHED_POLICY.fast_rd_release` (reset 1) |
| `FAST_REARM_SPAN` | 1 | 1 | Build the span re-arm (memory-controllers BUG-009); runtime `SCHED_POLICY.fast_rearm_span` (reset 1) |
| `RESTART_QUIESCE` | 0 | 0 | Build the quiescing init restart (MC-041); runtime `CTRL.restart_quiesce_en` |
| `HAS_LPDDR2` | 1 | 0 | Build the LPDDR2 training plane (ZQ, DQ calibration) |
| `DFI_CDC_EN` | 1 | 0 | 1 = asynchronous DFI crossing; 0 = `aclk` and `dfi_clk` are one clock |
| `PUMICE_PERF_CNT` | 0 | 0 | Build `mc_perf_counters` (`PERF_*`, MC-042) |
| `HAS_MON` | 0 | 0 | Build the Ocelus observability plane (`MON_*`, `m_axil_mon_*`, `mon_irq_o`) |
| `MON_ACLK_MHZ`, `MON_UNIT_ID`, `MON_AGENT_RD` / `_WR` / `_CORE` | 100, 0x20, 0x0010 / 0x0011 / 0x0012 | | Ocelus clock and packet ids (`HAS_MON` builds) |

: Table 6.1.3: Optional-block parameters

### Retired selections (kept so instantiations elaborate)

`pumice_core` stops elaboration with `$error` on any value that asks for a
path the record store does not have:

| Parameter | Required value | Default | Why |
|---|---|---|---|
| `SCHED_CORE` | 1 (BANK_PICK) | 1 | `mc_cmd_arb_frfcfs` is retired for pumice |
| `HEAD_REC_STORE` | 1 | `SCHED_CORE == 1` | The record store is the pooled head-record store |
| `BANK_CAM_DEPTH` | 0 | 0 | No per-bank CAM store |
| `WR_MERGE_EN`, `RD_MERGE_EN` | 0 | 0 | No combining |
| `HAS_SNARF` | 0 | 0 | No read-from-write forwarding |
| `NARROW_EN` | 0 | 0 | No narrow pack; the host issues full-width INCR |
| `RD_PER_ID` | 1 | `!HAS_SNARF` | The return is a FIFO in issue order (R interleaves ids) |
| `RD_RET_BYPASS`, `RD_RET_FALLTHRU` | 0 | 0 | Options of the retired return ring |

: Table 6.1.4: Elaboration guards

Two more parameters are accepted and unread: `HEAD_REC_EXACT` (records are
always exact) and `RUNTIME_PICK_MODES` (it affected only the FR-FCFS core).
`CMD_HISTORY_EN` and `HIST_T_*_CORE` are simulation-only checkers (0 = not
built).

### Fixed inside `pumice_core`

| Constant | Value | Meaning |
|---|---|---|
| Pick core | BANK_PICK, record lock on | `mc_cmd_arb_bank` with `REC_LOCK` |
| `BP_AP_DRAIN_ARMED`, `BP_DRAIN_CLOSE_ARMED`, `BP_AP_SIBLING_HOLD`, `BP_ROW_FIRE_STALE`, `BP_RD_PRIO`, `BP_DIR_ADAPT` | 1 | The BANK_PICK knobs pumice builds on |
| Read priority | write starve 512, write burst 128 | `BANK_WR_STARVE`, `BANK_WR_BURST` |
| `REC_FAIR_AGE` | 2048 | Record-store fairness age (cycles) |
| `DFI_CMD_FIFO_DEPTH` | 32 | DFI command FIFO |
| Streak cap | always built | Runtime `SCHED_FAIR_CFG` |

: Table 6.1.5: Constants fixed in pumice_core

`mc_axi4_rec_plane` has three more build switches from memory-controllers
MC-049 (`HR_ISS_OH`, `HR_GS_REG`, `HR_INS_TOT`), stages inside head-record
formation. All three default to 1 and pumice does not override them, so they
are on in every pumice build; they are not `pumice_top` parameters.

## Data-Width Geometry

```
DW          = DRAM_BEAT_WIDTH * DFI_RATE               // 128 default, 64 board
BL_PUMICE   = DRAM_BL >> log2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH)   // DRAM beats per burst
BURST_WORDS = max(1, BL_PUMICE / DFI_RATE)             // DFI words = AXI beats per DRAM burst
N_SUBCMD    = max(1, DFI_RATE / BL_PUMICE)             // column commands per DFI word
```

- One AXI beat is one DFI word. One DRAM burst is `BURST_WORDS` AXI beats: 4
  at the defaults, 1 on the board.
- An AXI transfer need not be a whole DRAM burst; the record store pads or
  drops the extra beats ([§3.1](../ch03_interfaces/01_axi4_interface_spec.md)).
- The DW-to-phase split is in the DFI plane (`DFI_DATA_WIDTH = DW`,
  `DFI_EN_WIDTH = DFI_RATE`).

### Host-width freedom (`pumice_top_geared`)

`pumice_top_geared` inserts the formally verified `axi4_dwidth_converter_wr` /
`_rd` between a `HOST_AXI_DATA_WIDTH` slave and the `DW` core.
`HOST_AXI_DATA_WIDTH == DW` is a generate bypass, bit-identical to bare
`pumice_top`. Any other ratio must be a power of two or elaboration fails
(`initial assert ... $fatal`).

## Board Build Knobs

The `build-perf` flow (`fpga/tcl/create_project.tcl`) turns environment
variables into defines that override the SKU values above:

| Variable | Effect |
|---|---|
| `PUMICE_SYS_75` (default), `PUMICE_SYS_100`, `PUMICE_SYS_50` | MC clock 75 / 100 / 50 MHz |
| `PUMICE_DRAM_BL` | `DRAM_BL` (8 builds BL8; the SKU is BL4) |
| `PUMICE_RD_RET_DEPTH` | `RD_RET_DEPTH` |
| `PUMICE_AGG_DEPTH` | `AGG_DEPTH` |
| `PUMICE_RD_ISS_PIPE` | `RD_ISS_PIPE` |
| `PUMICE_DUAL_ISSUE` | `DUAL_ISSUE` (0 for a control build) |
| `PUMICE_CAM_LOOKUP` | `CAM_LOOKUP` |
| `CHAR_NUM_GEN` | Harness traffic generators per direction (4 by default) |
| `PUMICE_SCHED_CORE`, `PUMICE_HEAD_REC`, `PUMICE_HEAD_REC_EXACT`, `PUMICE_BANK_CAM_DEPTH`, `PUMICE_RD_PER_ID`, `PUMICE_RESEARCH_CFG` | Still accepted by the harness; any value that asks for a retired path now fails elaboration (Table 6.1.4) |

: Table 6.1.6: Board build knobs

## Filelists

FUB filelists live in `rtl/filelists/`; the build closure comes from
`bin/filelists.toml`. The DDR2 and LPDDR2 command paths coexist in
`mc_xddr2_cmd_formatter` and branch on `PHY_TIMING.memtype`, so one build
serves both families.

## Open Questions / Future Work

- **Multi-rank build.** `NUM_RANKS` > 1 would need per-rank registers and a
  per-rank init chain, and the rank carried through the record store and
  BANK_PICK (memory-controllers MC-050, open). Until then a `NUM_RANKS` > 1
  build elaborates but sends every access to rank 0.
- **Retired parameters.** The guarded parameters could be removed once every
  instantiation stops passing them.
- **Geared-top width matrix.** Extend the verified `HOST_AXI_DATA_WIDTH` set as
  needed.
