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

# The pumice_csr Register Block

This chapter is the complete register reference for pumice. For every
register it gives the offset, every field, the field's reset value, the
`pumice_core` port the field drives or the signal it reads (traced through
`pumice_top`), and whether the field does anything in pumice at all.

## Block diagram

### Figure 16.1: pumice CSR block: host bus in, register groups, configuration out, status back, and the board false-path groups

![pumice CSR block: host bus in, register groups, configuration out, status back, and the board false-path groups](../assets/graphviz/85_pumice_csr.png)

**Source:** [85_pumice_csr.dot](../assets/graphviz/85_pumice_csr.dot)

Read the left column downward: a host request is decoded into one write
strobe per register, the read-write fields are stored in the register block,
and the stored values go through the glue in `pumice_top` to the core's
configuration inputs. The return path runs up the right side: the core's
status and counters are mapped into the read-only fields, and the readback
mux answers a read in its request cycle.

The table in the middle is the register map by group. Its last column gives
the timing treatment on the Nexys A7 board: a shaded "false path" group must
be written only while the controller is idle, and a "timed" group has no
such exception. The rule behind that column is in "The configuration-CSR
false-path rule" below. The block has no sub-block with structure of its
own, so this is the chapter's only figure.

## About this chapter

Every statement is read from the documented tree (commit `ae51a748f` with the
fixes of 2026-12-27 and the scheduler convergence of 2026-12-28,
memory-controllers MC-063, applied). Where the RDL text and the
RTL wiring disagree, this chapter follows the RTL and says so in the field's
row. A meaning that begins "RDL:" is what the register description says
about a field that the RTL does not use.

The register block is generated code, committed under
`research-ip/pumice-ddr2-lpddr2/regs/generated/`. The generated register map of
the documented tree carries 120 register instances (104 registers and 16
array elements); every offset, field, bit range, access and reset in this
chapter was compared against it (`pumice_csr_regmap.py`). Before MC-063 the
map had 117 instances: `SCHED_DIR_RP`, `SCHED_KNOBS` and `SCHED_FR_DIR` are
new.

## Source files and citation keys

Citations are `file:line`. The short file names are in Table 16.1. Paths are
relative to `projects/components/mem-ctrl-ip/` unless they start with
`projects/`, which means relative to the repository root.

| Citation key | Path |
|---|---|
| `pumice_csr.rdl` | `research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl` |
| `mc_sched_csr.rdl` | `common-ip/regs/mc_sched_csr.rdl` (the scheduler register types, shared by every controller's map) |
| `pumice_csr.md` | `research-ip/pumice-ddr2-lpddr2/regs/generated/docs/pumice_csr.md` (PeakRDL output, the offset authority) |
| `pumice_csr.sv` | `research-ip/pumice-ddr2-lpddr2/regs/generated/rtl/pumice_csr.sv` (PeakRDL output) |
| `pumice_csr_regmap.py` | `research-ip/pumice-ddr2-lpddr2/regs/generated/pumice_csr_regmap.py` (by-name map for hosts and tests) |
| `pumice_top.sv` | `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv` |
| `pumice_top_geared.sv` | `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top_geared.sv` |
| `pumice_core.sv` | `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv` |
| `mc_scheduler_plane.sv` | `common-ip/rtl/macro/mc_scheduler_plane.sv` |
| `mc_axi4_plane.sv`, `mc_store_cam.sv` | `common-ip/rtl/macro/mc_axi4_plane.sv`, `common-ip/rtl/macro/mc_store_cam.sv` |
| `mc_rec_wr_cam.sv`, `mc_rec_rd_cam.sv` | `common-ip/rtl/fub/mc_rec_wr_cam.sv`, `common-ip/rtl/fub/mc_rec_rd_cam.sv` |
| `mc_training_plane.sv` | `common-ip/rtl/macro/mc_training_plane.sv` |
| `mc_ocelus_plane.sv` | `common-ip/rtl/macro/mc_ocelus_plane.sv` |
| `ddr2_char_top.xdc` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/fpga/constraints/ddr2_char_top.xdc` |
| `ddr2_char_top.sv` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_top.sv` |
| `ddr2_char_harness.sv` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_harness.sv` |
| `ddr2_char_macro.sv` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/rtl/ddr2_char_macro.sv` |
| `bridge_ddr2_char_axil.toml` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/rtl/bridges/configs/bridge_ddr2_char_axil.toml` |
| `cell_tuning.py` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host/cell_tuning.py` |

: Table 16.1: Source files and citation keys

## Access path, clock and reset

### The register interface

The block is the PeakRDL-generated module `pumice_csr`, instantiated as
`u_csr` in `pumice_top` (`pumice_top.sv:348-365`). `pumice_top_geared`
wraps `pumice_top` and passes the register interface straight through
(`pumice_top_geared.sv:149-160`, `:450-461`). The interface is the PeakRDL
passthrough ("cpuif"), not a bus protocol: request, write flag, byte
address, write data, write bit-enables, two stall outputs, and read and
write acknowledges (`pumice_top.sv:104-115`). The address is 12 bits, a
4 KB window (`pumice_csr.sv:10`, `pumice_top.sv:99`). Every register is 32
bits wide.

The block never stalls and never signals an error:

- both stall outputs are constant 0 (`pumice_csr.sv:59-60`);
- a write is acknowledged in its request cycle and `s_cpuif_wr_err` is a
  constant 0 (`pumice_csr.sv:4768`, `pumice_csr.sv:4770`);
- a read is acknowledged in its request cycle and the read error is only
  ever assigned 0 (`pumice_csr.sv:5097-5098`, `pumice_csr.sv:5104-5106`).

A read of an unmapped offset returns 0, because the read data is the OR of
the per-register readback terms and no term matches
(`pumice_csr.sv:5100-5101`). A write to an unmapped offset is dropped.

On the Nexys A7 characterization rig the host reaches the cpuif through
this chain:

- the UART host drives an AXI4-Lite crossbar, `u_bridge`
  (`ddr2_char_harness.sv:327`);
- its `ddr2_apb` slave is an APB window at base 0x0000_0000, 4 KB
  (`bridge_ddr2_char_axil.toml:10`, `bridge_ddr2_char_axil.toml:130-140`);
- `apb4_to_peakrdl` (`u_csr_shim`, `ddr2_char_macro.sv:507-531`) converts
  APB to the cpuif, and the macro connects it to `pumice_top_geared`
  (`ddr2_char_macro.sv:587-599`). The harness ties the shim's `pclk` to
  `aclk` (`ddr2_char_harness.sv:786`), so on the rig the APB side and the
  register block run on one clock.

A register's absolute address on the rig is therefore its offset. Registers
are addressed by name in this repository, through `pumice_csr_regmap.py`;
the offsets in this chapter are taken from the generated map
(`pumice_csr.md:17-136`).

### Clock

`u_csr` runs on `aclk` (`pumice_top.sv:349`), the controller clock: the
clock of the axi4-plane, the storage-plane, the scheduler plane, the init plane and the
training plane. Every CSR output enters the core in `aclk`. On the rig the
DFI clock input is tied to the controller clock (`ddr2_char_macro.sv:585`).

### Reset

`u_csr` takes `rst = ~aresetn` (`pumice_top.sv:350`). The generated storage
resets synchronously on `rst` (`always_ff @(posedge clk)` with `if(rst)`,
`pumice_csr.sv:1522-1524`). Every read-write field returns to the reset
value in its table below. Read-only fields with `hw = w` have no storage: a
read returns the live signal in the cycle of the read
(`pumice_csr.sv:4792`, the `STATUS.init_done` readback), so they have no
reset value of their own and the tables show "live". Read-only constants
(`hw = na`) always read their declared value.

There is no software reset. `CTRL.soft_reset` exists in the map and drives
nothing (the CTRL table).

### The status default

`pumice_top` builds the read-only side in one `always_comb`. Its first
statement sets every member of `hwif_in` to 0 (`pumice_top.sv:234`); the
statements after it assign the fields that have a source
(`pumice_top.sv:235-345`). A read-only field with no assignment therefore
reads 0. Those fields are marked "unwired, reads 0" in the tables.

### Glue between the register block and the core

Most fields go straight from `hwif_out` to a `pumice_core` port. Four
pieces of logic sit in between, all in `pumice_top`:

- **Memory type decode.** `PHY_TIMING.memtype` (1 bit) becomes the family
  enumeration: 0 is DDR2, 1 is LPDDR2 (`pumice_top.sv:373-374`).
- **Page-policy override decode.** `REFRESH_TUNING.page_policy_or` uses a
  software encoding (0 = build default, 1 = open, 2 = close, 3 = build
  default) and is translated to the core's enumeration; the build default
  is open page (`pumice_top.sv:380-389`).
- **tRTW floor.** The core receives the larger of `TIMINGS_RTP_RTW.tRTW`
  and `t_rddata_en + RD_EN_CYC - t_phy_wrlat`, where `RD_EN_CYC` is
  `(DRAM_BL + DFI_RATE - 1) / DFI_RATE` (`pumice_top.sv:418-434`). The sum
  is formed in 9 bits and the floor is clamped to the range 0 to 255: it is
  0 when `t_phy_wrlat` is at or above `t_rddata_en + RD_EN_CYC`
  (`pumice_top.sv:423-431`). The floor
  keeps a write off the data bus while pumice's own read window is open. It
  does not cover read-path delay added outside the controller
  (`pumice_top.sv:410-417`).
- **Ocelus configuration.** The `MON_*` fields are packed into one
  `mc_mon_cfg_t` struct (`pumice_top.sv:206-227`).

### The configuration-CSR false-path rule

The rig's constraints declare the configuration registers false paths from
their PeakRDL field storage, by the Micro Architect's ruling of 2026-11-08
(`ddr2_char_top.xdc:312-313`). The contract the rule relies on: software
writes these registers before traffic, with the controller idle, and never
while DRAM commands are queued or in flight (`ddr2_char_top.xdc:292-305`).

The pattern names these registers (`ddr2_char_top.xdc:313`): every
`TIMINGS_*`, `DFI_PHASE`, `PHY_TIMING`, `REFRESH_TUNING`, `ADDR_MAP`,
`INIT_TUNING`, `INIT_TIMING0`, `INIT_TIMING1`, `CAL_ZQ_INTERVAL`,
`CAL_ZQ_TIMING`, `CAL_TRAIN_TIMING`, `SCHED_POLICY`, `SCHED_WR_WM`, `SCHED_DIR_RP`,
`SCHED_KNOBS`, `SCHED_FR_DIR`, `SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`, `AGG`,
`PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG`, `REF_CTRL`, `REF_TIMING_PB`, `MR0` to
`MR3`, `LP_MR1_OP` to `LP_MR3_OP`, `MON_LATENCY_THRESH`, `MON_ROUTE`,
`MON_CORE_EV` and the four `MON_*_ADDR` windows. An older, narrower rule covers `ADDR_MAP.bank_lsb` as well
(`ddr2_char_top.xdc:262`).

Deliberately left timed (`ddr2_char_top.xdc:302-305`): `CTRL`, `CAL_CTRL`,
`MON_CTRL`, `MON_WATERMARK`, and every status and statistics register.
`PERF_CTRL` is not in the pattern either, so the snap pulse is timed.

The three registers MC-063 added to pumice (`SCHED_DIR_RP`, `SCHED_KNOBS`,
`SCHED_FR_DIR`) are in the pattern because the scheduler plane's knob latch
takes them, and `SCHED_POLICY.dir_mode`, only at a quiet point of 512
cycles, so they are never live under traffic (`ddr2_char_top.xdc:307-310`).

`SCHED_TUNING` (0x040) is not in the pattern and needs no rule: it has no
storage. `INIT_TUNING` is in the pattern and drives nothing (open
question 1).

The consequence for software: a write to any false-path register while
traffic runs is outside the timing contract, whether or not the RTL would
tolerate it functionally.

## Register summary

Table 16.2 lists every register in address order. "Drives or reads" names
the block the register configures or is read from; "none" means the
register exists and is reachable but no field of it reaches the core. The
last column is the line of the register in `pumice_csr.rdl`; for the
scheduler register block that is the line of the instance, and the fields
are in `mc_sched_csr.rdl`.

| Offset | Name | Purpose | Drives or reads | RDL |
|---|---|---|---|---|
| 0x000 | CTRL | init restart, restart quiesce; unwired init, power and soft-reset requests | init plane (two fields) | `:95` |
| 0x004 | STATUS | init done; other status fields read 0 | init plane | `:146` |
| 0x008 | STATUS_HISTORY | declared power-state history; reads 0 | none | `:157` |
| 0x010 | TIMINGS_RC_RCD_RP_RAS | tRC, tRCD, tRP, tRAS | scheduler plane | `:183` |
| 0x014 | TIMINGS_RFC_REFI | tRFC, tREFI | scheduler plane (refresh) | `:195` |
| 0x018 | TIMINGS_RRD_FAW_WTR_CCD | tRRD, tFAW, tWTR, tCCD | scheduler plane | `:206` |
| 0x01C | TIMINGS_CL_CWL_WR | tWR live; CL, CWL, tRFCpb unwired | scheduler plane (one field) | `:217` |
| 0x020 | MR0 | DDR2 MR0 value for init | init plane | `:324` |
| 0x024 | MR1 | DDR2 EMR1 value | init plane | `:333` |
| 0x028 | MR2 | DDR2 EMR2 value | init plane | `:342` |
| 0x02C | MR3 | DDR2 EMR3 value | init plane | `:351` |
| 0x030 | PASR_BANK_MASK_RANK0 | declared LPDDR2 PASR bank mask | none | `:364` |
| 0x034 | PASR_SEG_MASK_RANK0 | declared LPDDR2 PASR segment mask | none | `:373` |
| 0x038 | TEMP_DERATE_RANK0 | declared LPDDR2 temperature class; reads 0 | none | `:386` |
| 0x040 | SCHED_TUNING | retired; every bit reserved | none | `:398` |
| 0x048 | REFRESH_TUNING | static page-policy override | scheduler plane | `:420` |
| 0x04C | ADDR_MAP | bank position and bank hash | axi4-plane | `:477` |
| 0x050 | INIT_TUNING | declared ZQ retries and init timeout | none | `:488` |
| 0x054 | TIMINGS_RTP_RTW | tRTP, tRTW | scheduler plane; tRTW through the floor | `:229` |
| 0x058 | INIT_TIMING0 | init settle and DLL-lock waits | init plane | `:498` |
| 0x05C | INIT_TIMING1 | init tMRD, tRP, tRFC waits | init plane | `:510` |
| 0x060 | DFI_PHASE | command sub-phases, burst length, build gear (read-only) | DFI plane, core | `:276` |
| 0x064 | PHY_TIMING | write and read data timing, memory type, refresh burst | DFI plane, top glue, scheduler plane | `:306` |
| 0x068 | SCHED_POLICY | dual issue, fast read release, read-priority mode; six inert fields; age threshold | scheduler plane, storage-plane | `:684` |
| 0x06C | SCHED_WR_WM | write batch bound; two inert watermarks | scheduler plane | `:691` |
| 0x070 | PAGE_POLICY_CFG | runtime page-policy mode | scheduler plane | `:695` |
| 0x074 | PAGE_TIMEOUT_CFG | page idle timeout | scheduler plane | `:699` |
| 0x078 | TIMINGS_RP_AP | tRP after an auto-precharge, per column kind | scheduler plane | `:234` |
| 0x07C | AGG | aggregation CAM controls | axi4-plane | `:1270` |
| 0x080-0x09C | OBS_ROW_HIT[8] | row hits per bank | scheduler plane | `:539` |
| 0x0A0 | CAL_CTRL | ZQ enables, DQ-calibration start and abort | training plane | `:558` |
| 0x0A4 | CAL_ZQ_INTERVAL | ZQ calibration interval | training plane | `:566` |
| 0x0A8 | CAL_ZQ_TIMING | ZQ post-grant holds | training plane | `:575` |
| 0x0AC | CAL_TRAIN_TIMING | mode-register read spacing and timeout | training plane | `:584` |
| 0x0B0-0x0BC | CAL_MRR32_DATA[4] | captured MR32 read data | training plane | `:594` |
| 0x0E0-0x0EC | CAL_MRR40_DATA[4] | captured MR40 read data | training plane | `:604` |
| 0x0F0 | CAL_STATUS | calibration and ZQ status | training plane | `:618` |
| 0x140 | REF_CTRL | refresh mode, postpone and pull-in limits | scheduler plane (refresh) | `:751` |
| 0x144 | REF_TIMING_PB | per-bank refresh timing | scheduler plane (refresh) | `:761` |
| 0x148 | PAGE_STATS_HIT | column commands issued | scheduler plane | `:787` |
| 0x14C | PAGE_STATS_MISS | columns that needed PRE and ACT | scheduler plane | `:792` |
| 0x150 | PAGE_STATS_EMPTY | columns that needed ACT only | scheduler plane | `:797` |
| 0x154 | SCHED_STATS_ACT | ACT commands | scheduler plane | `:802` |
| 0x158 | SCHED_STATS_PRE | PRE and PREA commands | scheduler plane | `:807` |
| 0x15C | REF_STATS_REF | refresh commands | scheduler plane | `:812` |
| 0x160 | STALL_BP | stall cycles: DFI back-pressure | scheduler plane | `:836` |
| 0x164 | STALL_REFRESH | stall cycles: refresh | scheduler plane | `:841` |
| 0x168 | STALL_TURNAROUND | stall cycles: bus turnaround | scheduler plane | `:846` |
| 0x16C | STALL_TCCD | stall cycles: column spacing | scheduler plane | `:851` |
| 0x170 | STALL_ACTLIMIT | stall cycles: tFAW or tRRD | scheduler plane | `:856` |
| 0x174 | STALL_BANKTIMER | stall cycles: per-bank timer | scheduler plane | `:861` |
| 0x178 | STALL_NOREQ | cycles with nothing pending | scheduler plane | `:866` |
| 0x17C | REF_STATS_REF_BUSY | refresh commands issued with work pending | scheduler plane | `:872` |
| 0x180 | LP_MR1_OP | LPDDR2 MR1 operand | init plane | `:1094` |
| 0x184 | LP_MR2_OP | LPDDR2 MR2 operand | init plane | `:1102` |
| 0x188 | LP_MR3_OP | LPDDR2 MR3 operand | init plane | `:1110` |
| 0x18C | STORE_STATS_MERGE | AWs that joined an aggregation entry | core counter | `:884` |
| 0x190 | STORE_STATS_RD_MERGE | ARs that joined an aggregation entry | core counter | `:898` |
| 0x194 | SCHED_DIR_RP | read-priority bounds: write starvation, write hold cap | scheduler plane (knob latch) | `:958` |
| 0x1A0 | SCHED_KNOBS | pick-core policy bits | scheduler plane (knob latch) | `:978` |
| 0x1A4 | SCHED_FR_DIR | per-entry core's read-priority thresholds; inert | scheduler plane (knob latch) | `:984` |
| 0x1AC | SCHED_FAIR_CFG | row-hit streak cap | scheduler plane | `:992` |
| 0x1B0 | SCHED_BANK_CNT_RD0 | read CAM entries per bank, 4 banks | storage-plane | `:920` |
| 0x1B4 | SCHED_BANK_CNT_RD1 | read CAM entries per bank, 4 banks | storage-plane | `:921` |
| 0x1B8 | SCHED_BANK_CNT_RD2 | read CAM entries per bank, 4 banks | storage-plane | `:922` |
| 0x1BC | SCHED_BANK_CNT_RD3 | read CAM entries per bank, 4 banks | storage-plane | `:923` |
| 0x1C0 | SCHED_BANK_CNT_WR0 | write CAM entries per bank, 4 banks | storage-plane | `:924` |
| 0x1C4 | SCHED_BANK_CNT_WR1 | write CAM entries per bank, 4 banks | storage-plane | `:925` |
| 0x1C8 | SCHED_BANK_CNT_WR2 | write CAM entries per bank, 4 banks | storage-plane | `:926` |
| 0x1CC | SCHED_BANK_CNT_WR3 | write CAM entries per bank, 4 banks | storage-plane | `:927` |
| 0x1D0 | SCHED_DIR_ADAPT | adaptive read / write direction switch | scheduler plane | `:941` |
| 0x1D4 | SCHED_DIR_STARVE | direction starvation bound | scheduler plane | `:945` |
| 0x200 | MON_CTRL | Ocelus source enables, packet classes, timeout | Ocelus plane | `:1015` |
| 0x204 | MON_LATENCY_THRESH | Ocelus latency threshold | Ocelus plane | `:1021` |
| 0x208 | MON_ROUTE | Ocelus packet mask and error routing | Ocelus plane | `:1030` |
| 0x20C | MON_CORE_EV | Ocelus internal-event enables, active threshold | Ocelus plane | `:1039` |
| 0x210 | MON_BASE_ADDR | trace window base | Ocelus plane | `:1041` |
| 0x214 | MON_LIMIT_ADDR | trace window limit | Ocelus plane | `:1042` |
| 0x218 | MON_ERR_BASE_ADDR | error window base | Ocelus plane | `:1043` |
| 0x21C | MON_ERR_LIMIT_ADDR | error window limit | Ocelus plane | `:1044` |
| 0x220 | MON_WATERMARK | flush watermarks | Ocelus plane | `:1051` |
| 0x224 | MON_ERR_STATUS | error records landed, events dropped | Ocelus plane | `:1059` |
| 0x228 | MON_RD_STATS | read monitor counts | Ocelus plane | `:1065` |
| 0x22C | MON_WR_STATS | write monitor counts | Ocelus plane | `:1071` |
| 0x230 | MON_CORE_STATS | internal-event error count | Ocelus plane | `:1077` |
| 0x300 | PERF_CTRL | snap pulse | performance counters | `:1134` |
| 0x304 | PERF_INFO | whether the counters are built | build parameter | `:1141` |
| 0x308 | PERF_CYCLES_LO | window length, bits 31:0 | performance counters | `:1147` |
| 0x30C | PERF_CYCLES_HI | window length, bits 47:32 | performance counters | `:1154` |
| 0x310 | PERF_CMD_RD | RD and RDA commands | performance counters | `:1160` |
| 0x314 | PERF_CMD_RDA | RDA commands | performance counters | `:1166` |
| 0x318 | PERF_CMD_WR | WR and WRA commands | performance counters | `:1172` |
| 0x31C | PERF_CMD_WRA | WRA commands | performance counters | `:1178` |
| 0x320 | PERF_CMD_ACT | ACT commands | performance counters | `:1184` |
| 0x324 | PERF_CMD_PRE | precharges of every kind | performance counters | `:1190` |
| 0x328 | PERF_ROW_HIT | read columns on an open row | performance counters | `:1196` |
| 0x32C | PERF_ROW_EMPTY | read columns that needed an ACT | performance counters | `:1202` |
| 0x330 | PERF_ROW_CONFLICT | read columns that needed a precharge | performance counters | `:1208` |
| 0x334 | PERF_AR_STALL | cycles AR was stalled | performance counters | `:1214` |
| 0x338 | PERF_RDQ_OCC_SUM_LO | sum of reads outstanding, bits 31:0 | performance counters | `:1220` |
| 0x33C | PERF_RDQ_OCC_SUM_HI | sum of reads outstanding, bits 47:32 | performance counters | `:1227` |
| 0x340 | PERF_RDQ_OCC_MAX | most reads outstanding | performance counters | `:1234` |
| 0x344 | PERF_RD_LAT_SUM_LO | sum of reads with no R beat, bits 31:0 | performance counters | `:1240` |
| 0x348 | PERF_RD_LAT_SUM_HI | sum of reads with no R beat, bits 47:32 | performance counters | `:1247` |
| 0x34C | PERF_RD_LAT_CNT | AR handshakes | performance counters | `:1253` |
| 0xFF0 | ID | constant identity word | none (constant) | `:1284` |
| 0xFF4 | BUILD | constant build word, reads 0 | none (constant) | `:1289` |

: Table 16.2: pumice_csr register summary (offsets from pumice_csr.md:17-136)

The map keeps the addresses used across the controller family, so one host
program reads every controller of the family by name. A feature pumice does
not use is a hole or an unwired register, not a moved one; the holes are
listed in "Holes and what MC-063 changed". The map occupies
0x000 to 0xFF7 (size 0xFF8, `pumice_csr.md:11`).

## Field tables

### Conventions

Access codes: `rw` is read-write storage; `ro` is a live read of a core
signal (`sw = r; hw = w`, no storage, no reset); `ro const` is a constant
(`sw = r; hw = na`); `rw pulse` is a PeakRDL `singlepulse` field: a write of
1 drives the core for one cycle and the field reads back 0; `wo pulse` is
the same with no read access. There are no write-1-to-clear fields in this
map. Reserved fields (`RSVD*`) are `ro const` 0 and are omitted.

"Wiring" gives the `pumice_core` port the field connects to in
`pumice_top.sv`, with the line, and the plane the core hands it to.
"unwired" means no logic in `pumice_top.sv` reads the field. "inert" means
the field reaches a core port but nothing behind that port uses it in
pumice's build. The citation in parentheses at the end of a meaning is the
field's line in `pumice_csr.rdl`.

### Identity and status

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| CTRL.init_start | 0 | rw | 0 | RDL: not wired in pumice. Stores the written value only; init runs from reset without it (`pumice_csr.rdl:39`) | unwired |
| CTRL.init_force_restart | 1 | rw | 0 | Re-run the init sequence. A stored level, not self-clearing: software writes 1, then 0 before the next restart. The core's quiesce latch uses its rising edge (`pumice_core.sv:994-995`) (`pumice_csr.rdl:44`) | `init_restart_i` (`pumice_top.sv:577`) to the init plane (`pumice_core.sv:1027`) |
| CTRL.pwr_req_low_power | 4 | rw | 0 | RDL: request power-down state. Drives nothing (`pumice_csr.rdl:54`) | unwired |
| CTRL.pwr_req_dpd | 5 | rw | 0 | RDL: request deep power-down (LPDDR2). Drives nothing (`pumice_csr.rdl:59`) | unwired |
| CTRL.pwr_req_active | 6 | rw | 0 | RDL: request return to active. Drives nothing (`pumice_csr.rdl:64`) | unwired |
| CTRL.pwr_req_self_refresh | 7 | rw | 0 | RDL: request self-refresh. Drives nothing (`pumice_csr.rdl:69`) | unwired |
| CTRL.restart_quiesce_en | 8 | rw | 0 | 1 = a restart first quiesces: init done drops, open banks close, issued reads return and committed writes drain, then init re-runs. Sampled at the restart edge. Acts only in a `RESTART_QUIESCE` = 1 build (default 0, `pumice_core.sv:209`); 0 = restart at once, so restart only an idle controller (`pumice_csr.rdl:83`) | `restart_quiesce_en_i` (`pumice_top.sv:578`) to the init plane (`pumice_core.sv:1029`) and, in a `RESTART_QUIESCE` build, latched at the restart edge for the scheduler plane (`pumice_core.sv:995`, `:1164`) |
| CTRL.soft_reset | 31 | rw | 0 | RDL: not wired in pumice; a write resets nothing. Stores the written value, not self-clearing (`pumice_csr.rdl:93`) | unwired |

: Table 16.3: CTRL (0x000)


Three CTRL fields carry the PeakRDL `swmod` property in the RDL
(`init_start`, `init_force_restart`, `soft_reset`). `pumice_top` reads only
the stored value of `init_force_restart` and does not use any `swmod`
strobe (`pumice_top.sv:577`).

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| STATUS.init_done | 0 | ro | live | 1 once the init sequence has completed (`pumice_csr.rdl:104`) | `init_done_o` (`pumice_top.sv:341`, `:620`) from the init plane (`pumice_core.sv:1037`) |
| STATUS.init_error | 1 | ro | live | RDL: init error (`pumice_csr.rdl:109`) | unwired, reads 0 (`pumice_top.sv:234`) |
| STATUS.power_state | 7:4 | ro | live | RDL: power-state FSM state. pumice has no such FSM output (`pumice_csr.rdl:119`) | unwired, reads 0 (`pumice_top.sv:234`) |
| STATUS.pasr_active | 8 | ro | live | RDL: LPDDR2 PASR mask non-zero (`pumice_csr.rdl:124`) | unwired, reads 0 (`pumice_top.sv:234`) |
| STATUS.init_step_dbg | 23:16 | ro | live | RDL: current init step. The init state exists in the core as `w_ev_init_state` (`pumice_core.sv:1038`) but goes only to the Ocelus plane (`pumice_csr.rdl:134`) | unwired, reads 0 (`pumice_top.sv:234`) |
| STATUS.version_match | 31 | ro | live | RDL: build matches expected version (`pumice_csr.rdl:144`) | unwired, reads 0 (`pumice_top.sv:234`) |
| STATUS_HISTORY.history | 31:0 | ro | live | RDL: 8 x 4-bit power-state history (`pumice_csr.rdl:155`) | unwired, reads 0 (`pumice_top.sv:234`) |

: Table 16.4: STATUS (0x004) and STATUS_HISTORY (0x008)


| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| ID.version | 7:0 | ro const | 0x01 | Build version, a constant (`pumice_csr.rdl:1279`) | none (constant) |
| ID.memtype | 15:8 | ro const | 0x00 | Declared 0 = DDR2. A constant: it does not follow `PHY_TIMING.memtype` (`pumice_csr.rdl:1280`) | none (constant) |
| ID.n_phases | 23:16 | ro const | 0x02 | Declared "gear ratio (1, 2 or 4)". A constant 2 on every build; `DFI_PHASE.gear_ratio` is the live build gear (`pumice_csr.rdl:1281`) | none (constant) |
| ID.module_id | 31:24 | ro const | 0xD2 | Fixed module identifier (`pumice_csr.rdl:1282`) | none (constant) |
| BUILD.VAL | 31:0 | ro const | 0 | Declared build hash; a constant 0 (`pumice_csr.rdl:1288`) | none (constant) |

: Table 16.5: ID (0xFF0) and BUILD (0xFF4)


### Address map and hash

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| ADDR_MAP.bank_lsb | 4:0 | rw | 10 | Position of the bank field in the device-word address; the column fills below and above it. 10 = `COL_WIDTH`, row-major (`pumice_csr.rdl:459`) | `bank_lsb_i` (`pumice_top.sv:538`) to the axi4-plane (`pumice_core.sv:811`) |
| ADDR_MAP.hash_en | 8 | rw | 0 | 1 = bank = bank XOR fold(row) XOR hash_seed (`pumice_csr.rdl:466`) | `hash_en_i` (`pumice_top.sv:539`) to the axi4-plane (`pumice_core.sv:812`) |
| ADDR_MAP.hash_seed | 23:16 | rw | 0 | Hash seed; the low bank-width bits are used (`pumice_csr.rdl:473`) | `hash_seed_i` (`pumice_top.sv:540`) to the axi4-plane (`pumice_core.sv:813`) |

: Table 16.6: ADDR_MAP (0x04C)


### Scheduler policy

The scheduler registers are one block, defined once in `common-ip/regs/mc_sched_csr.rdl` and placed at the same offsets in every controller's map. The block, its rules, every field and every reset are described in the shared chapter [The scheduler register block](../../shared_mas/ch_sched_registers/01_sched_registers.md). This section gives what is particular to pumice: which fields are live in this build and where each is wired.

pumice builds every register of the block: `SCHED_POLICY` (0x068),
`SCHED_WR_WM` (0x06C), `PAGE_POLICY_CFG` (0x070), `PAGE_TIMEOUT_CFG`
(0x074), `TIMINGS_RP_AP` (0x078), `SCHED_DIR_RP` (0x194), `SCHED_KNOBS`
(0x1A0), `SCHED_FR_DIR` (0x1A4), `SCHED_FAIR_CFG` (0x1AC),
`SCHED_DIR_ADAPT` (0x1D0) and `SCHED_DIR_STARVE` (0x1D4). `pumice_csr.rdl`
instances the shared types and sets each reset parameter to pumice's
setting (`pumice_csr.rdl:678-699`, `:934-992`). The page-policy pair and
`TIMINGS_RP_AP` are tabulated under "Page policy" and "JEDEC timings"
below.

pumice has one scheduler core, the bank-pick core. Six `SCHED_POLICY`
fields and two `SCHED_WR_WM` fields are read only by the per-entry core
pumice does not build; in the bank-pick branch of the scheduler plane
they are in an unused-signal list (`mc_scheduler_plane.sv:1726-1729`).
The same holds for the ten `fr_*` bits of `SCHED_KNOBS` and for
`SCHED_FR_DIR`. They stay in the map and hold what is written.

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| SCHED_POLICY.order_mode | 1:0 | rw | 0 | RDL: 0 = build default, 1 = in order, 2 = FR-FCFS, 3 = age threshold. Inert: read only by the retired per-entry core (`mc_sched_csr.rdl:75`) | `sched_order_mode_i` (`pumice_top.sv:493`) to the scheduler plane (`pumice_core.sv:1301`) |
| SCHED_POLICY.prio_sub | 3:2 | rw | 0 | RDL: priority sub-policy. Inert, as order_mode (`mc_sched_csr.rdl:80`) | `sched_prio_sub_i` (`pumice_top.sv:500`) to the scheduler plane (`pumice_core.sv:1311`) |
| SCHED_POLICY.row_sel | 5:4 | rw | 0 | RDL: row-arbiter select. Inert, as order_mode (`mc_sched_csr.rdl:85`) | `sched_row_sel_i` (`pumice_top.sv:494`) to the scheduler plane (`pumice_core.sv:1302`) |
| SCHED_POLICY.col_sel | 7:6 | rw | 0 | RDL: column-arbiter select. Inert, as order_mode (`mc_sched_csr.rdl:90`) | `sched_col_sel_i` (`pumice_top.sv:495`) to the scheduler plane (`pumice_core.sv:1303`) |
| SCHED_POLICY.access_pref | 9:8 | rw | 0 | RDL: command-class preference. Inert, as order_mode (`mc_sched_csr.rdl:95`) | `sched_access_pref_i` (`pumice_top.sv:496`) to the scheduler plane (`pumice_core.sv:1304`) |
| SCHED_POLICY.qos_en | 11 | rw | 0 | RDL: 1 = AxQOS in the pick. Inert, as order_mode (`mc_sched_csr.rdl:102`) | `sched_qos_en_i` (`pumice_top.sv:501`) to the scheduler plane (`pumice_core.sv:1312`) |
| SCHED_POLICY.dual_issue | 12 | rw | 1 | 1 = a ready ACT or PRE may ride the same DFI word as a column, on `DFI_PHASE.row_phase`. Takes effect only on a `DUAL_ISSUE` build, on DDR2, with row_phase different from rd_phase and wr_phase, and one column command per DFI word (`mc_sched_csr.rdl:107`) | `dual_issue_en_i` (`pumice_top.sv:582`); one term of the effective enable `w_dual_en` (`pumice_core.sv:621-624`) to the scheduler plane (`pumice_core.sv:1156`) |
| SCHED_POLICY.fast_rd_release | 13 | rw | 1 | 1 = after the command line has been idle long enough, commands skip the write-data lead delay until the next WRITE. 0 = the uniform delay. Acts only on a `FAST_RD_RELEASE` build (`mc_sched_csr.rdl:112`) | `fast_rd_en_i` (`pumice_top.sv:583`) to the scheduler plane (`pumice_core.sv:1157`) |
| SCHED_POLICY.fast_rearm_span | 14 | rw | 1 | How the fast release re-arms after a WRITE. 0 = after a full idle run. 1 = as soon as every spacing started by an earlier delayed command has expired and the line is empty. Acts only on a `FAST_REARM_SPAN` build with fast_rd_release set (`mc_sched_csr.rdl:117`) | `fast_rearm_span_i` (`pumice_top.sv:584`) to the scheduler plane (`pumice_core.sv:1158`) |
| SCHED_POLICY.age_thresh | 23:16 | rw | 0 | Age limit of a record, in units of 16 MC cycles; 0 = off (the reset). Each of the storage-plane's two record CAMs (`mc_store_cam.sv:340`, `:437`) sets a valid record's age-exceeded flag once its age reaches 16 x this value, and the flag then holds for as long as the record is valid and this field is non-zero (`mc_rec_wr_cam.sv:733-734`, `mc_rec_rd_cam.sv:594-595`). The shared RDL describes it for the per-entry core as part of `order_mode` 3 and calls it inert on the bank-pick core; in pumice the flag is formed whatever `order_mode` holds (`mc_sched_csr.rdl:124`) | `sched_age_thresh_i` (`pumice_top.sv:502`) to the storage-plane `mc_store_cam` (`pumice_core.sv:908`) |
| SCHED_POLICY.dir_mode | 24 | rw | 1 | Direction register mode of the pick core. 1 = read priority (the reset, `CFG_RD_PRIO_EN`): a read hold has no cap, a write hold is capped at `SCHED_DIR_RP.wr_burst` columns, and the bus turns to writes when a write head has waited `SCHED_DIR_RP.wr_starve` cycles. 0 = symmetric: both directions capped at `SCHED_WR_WM.wr_batch_max`. Taken at the next quiet point. New in MC-063; read priority was a build parameter before (`mc_sched_csr.rdl:129`) | `sched_rd_prio_en_i` (`pumice_top.sv:608`, `pumice_core.sv:409`) to the scheduler plane's knob latch (`pumice_core.sv:1308`) |

: Table 16.7: SCHED_POLICY (0x068)

The register resets to 0x01007000 (0x00007000 before MC-063: bit 24 is new).
`dual_issue` resets 1, but the row lane does not run out of reset: the
effective enable also needs `DFI_PHASE.row_phase` different from `rd_phase`
and `wr_phase`, and all three reset 0 (`pumice_core.sv:621-624`).

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| SCHED_WR_WM.wr_high_wm | 7:0 | rw | 2 | RDL: start a write drain at this occupancy. Inert in pumice: unread by the bank-pick branch (`mc_scheduler_plane.sv:1726-1729`) (`mc_sched_csr.rdl:167`) | `sched_wr_high_wm_i` (`pumice_top.sv:497`) to the scheduler plane (`pumice_core.sv:1305`) |
| SCHED_WR_WM.wr_low_wm | 15:8 | rw | 1 | RDL: stop the drain at this occupancy. Inert, as wr_high_wm (`mc_sched_csr.rdl:172`) | `sched_wr_low_wm_i` (`pumice_top.sv:499`) to the scheduler plane (`pumice_core.sv:1307`) |
| SCHED_WR_WM.wr_batch_max | 23:16 | rw | 16 | Direction batch cap: consecutive columns in one direction before the pick offers the bus to the other; 0 = unbounded. With `SCHED_POLICY.dir_mode` 1 (the reset) the pick core uses it only when read priority is off; the read hold is then uncapped and the write hold is capped by `SCHED_DIR_RP.wr_burst`. Goes to the pick core's `dir_batch_max_i` (`mc_scheduler_plane.sv:1686`) (`mc_sched_csr.rdl:177`) | `sched_wr_batch_max_i` (`pumice_top.sv:498`) to the scheduler plane (`pumice_core.sv:1306`) |
| SCHED_DIR_RP.wr_starve | 11:0 | rw | 512 | Write starvation bound in MC cycles, read with `dir_mode` 1: the direction register turns to writes when a write head has waited this long with no write column; 0 = never. Reset is `CFG_WR_STARVE`. Taken at the next quiet point (`mc_sched_csr.rdl:264`) | `sched_wr_starve_i` (`pumice_top.sv:609`, `pumice_core.sv:410`) to the scheduler plane's knob latch (`pumice_core.sv:1309`) |
| SCHED_DIR_RP.wr_burst | 23:16 | rw | 128 | Write hold cap in columns, read with `dir_mode` 1: a write hold gives the bus back to waiting reads after this many write columns; 0 = no cap. Reset is `CFG_WR_BURST`. Taken at the next quiet point (`mc_sched_csr.rdl:271`) | `sched_wr_burst_i` (`pumice_top.sv:610`, `pumice_core.sv:411`) to the scheduler plane's knob latch (`pumice_core.sv:1310`) |

: Table 16.8: SCHED_WR_WM (0x06C) and SCHED_DIR_RP (0x194)

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| SCHED_KNOBS.close_on_drain | 0 | rw | 1 | The last same-row column carries auto-precharge. Live: the pick core reads it. The top ANDs it with the `CLOSE_ON_DRAIN` build parameter. Reset is `CFG_CLOSE_ON_DRAIN` (`mc_sched_csr.rdl:315`) | `close_on_drain_i` (`pumice_top.sv:588`, `pumice_core.sv:389`), packed into `w_knobs` |
| SCHED_KNOBS.fr_prepick_ap_last | 1 | rw | 0 | Per-entry core only. Inert. Reset is `CFG_PREPICK_AP_LAST` (`mc_sched_csr.rdl:316`) | `fr_prepick_ap_last_i` (`pumice_top.sv:589`, `pumice_core.sv:390`), packed into `w_knobs` |
| SCHED_KNOBS.fr_ap_next_row_early | 2 | rw | 1 | Per-entry core only. Inert. Reset is `CFG_AP_NEXT_ROW_EARLY` (`mc_sched_csr.rdl:317`) | `fr_ap_next_row_early_i` (`pumice_top.sv:590`, `pumice_core.sv:391`), packed into `w_knobs` |
| SCHED_KNOBS.fr_ap_guard_same_row | 3 | rw | 1 | Per-entry core only. Inert. Reset is `CFG_AP_GUARD_SAME_ROW` (`mc_sched_csr.rdl:318`) | `fr_ap_guard_same_row_i` (`pumice_top.sv:591`, `pumice_core.sv:392`), packed into `w_knobs` |
| SCHED_KNOBS.fr_pre_early | 4 | rw | 1 | Per-entry core only. Inert. Reset is `CFG_PRE_EARLY` (`mc_sched_csr.rdl:319`) | `fr_pre_early_i` (`pumice_top.sv:592`, `pumice_core.sv:393`), packed into `w_knobs` |
| SCHED_KNOBS.fr_ap_on_conflict | 5 | rw | 1 | Per-entry core only. Inert. Reset is `CFG_AP_ON_CONFLICT` (`mc_sched_csr.rdl:320`) | `fr_ap_on_conflict_i` (`pumice_top.sv:593`, `pumice_core.sv:394`), packed into `w_knobs` |
| SCHED_KNOBS.fr_ap_drain_open | 6 | rw | 0 | Per-entry core only. Inert. Reset is `CFG_FR_AP_DRAIN_OPEN` (`mc_sched_csr.rdl:321`) | `fr_ap_drain_open_i` (`pumice_top.sv:594`, `pumice_core.sv:395`), packed into `w_knobs` |
| SCHED_KNOBS.fr_anre_lane | 7 | rw | 1 | Per-entry core only. Inert. Reset is `CFG_FR_ANRE_LANE` (`mc_sched_csr.rdl:322`) | `fr_anre_lane_i` (`pumice_top.sv:595`, `pumice_core.sv:396`), packed into `w_knobs` |
| SCHED_KNOBS.fr_ref_early | 8 | rw | 1 | Per-entry core only. Inert. Reset is `CFG_FR_REF_EARLY` (`mc_sched_csr.rdl:323`) | `fr_ref_early_i` (`pumice_top.sv:596`, `pumice_core.sv:397`), packed into `w_knobs` |
| SCHED_KNOBS.fr_pre_hold_hit | 9 | rw | 1 | Per-entry core only. Inert. Reset is `CFG_FR_PRE_HOLD_HIT` (`mc_sched_csr.rdl:324`) | `fr_pre_hold_hit_i` (`pumice_top.sv:597`, `pumice_core.sv:398`), packed into `w_knobs` |
| SCHED_KNOBS.fr_rd_prio | 10 | rw | 1 | Per-entry core only. Inert. Reset is `CFG_FR_RD_PRIO` (`mc_sched_csr.rdl:325`) | `fr_rd_prio_i` (`pumice_top.sv:598`, `pumice_core.sv:399`), packed into `w_knobs` |
| SCHED_KNOBS.pp_open_drain_arm | 11 | rw | 1 | The page policy's drain-close predictor also arms in page mode 0. Live (`mc_scheduler_plane.sv:894`). Reset is `CFG_PP_OPEN_DRAIN_ARM` (`mc_sched_csr.rdl:326`) | `pp_open_drain_arm_i` (`pumice_top.sv:602`, `pumice_core.sv:403`), packed into `w_knobs` |
| SCHED_KNOBS.bank_ap_drain_armed | 16 | rw | 1 | Pick core `AP_DRAIN_ARMED`. Live. Reset is `CFG_BANK_AP_DRAIN_ARMED` (`mc_sched_csr.rdl:328`) | `bank_ap_drain_armed_i` (`pumice_top.sv:603`, `pumice_core.sv:404`), packed into `w_knobs` |
| SCHED_KNOBS.bank_ap_sibling_hold | 17 | rw | 1 | Pick core `AP_SIBLING_HOLD`. Live. Reset is `CFG_BANK_AP_SIBLING_HOLD` (`mc_sched_csr.rdl:329`) | `bank_ap_sibling_hold_i` (`pumice_top.sv:604`, `pumice_core.sv:405`), packed into `w_knobs` |
| SCHED_KNOBS.bank_row_fire_stale | 18 | rw | 1 | Pick core `ROW_FIRE_STALE`. Live. Reset is `CFG_BANK_ROW_FIRE_STALE` (`mc_sched_csr.rdl:330`) | `bank_row_fire_stale_i` (`pumice_top.sv:605`, `pumice_core.sv:406`), packed into `w_knobs` |
| SCHED_KNOBS.bank_dir_owns_rows | 19 | rw | 0 | Pick core `DIR_OWNS_ROWS`: the bus direction may close the other direction's row. Live. Reset is `CFG_DIR_OWNS_ROWS` (`mc_sched_csr.rdl:331`) | `bank_dir_owns_rows_i` (`pumice_top.sv:606`, `pumice_core.sv:407`), packed into `w_knobs` |
| SCHED_KNOBS.bank_dir_hold_idle | 31:24 | rw | 0 | Pick core `DIR_HOLD_IDLE`: hold the direction on a queued head this many idle cycles; 0 = off. Live. Reset is `CFG_DIR_HOLD_IDLE` (`mc_sched_csr.rdl:333`) | `bank_dir_hold_idle_i` (`pumice_top.sv:607`, `pumice_core.sv:408`), packed into `w_knobs` |
| SCHED_FR_DIR.wr_starve | 11:0 | rw | 512 | Per-entry core's read priority: cycles a write may wait. Inert. Reset is `CFG_FR_WR_STARVE` (`mc_sched_csr.rdl:349`) | `fr_wr_starve_i` (`pumice_top.sv:599`, `pumice_core.sv:400`), packed into `w_knobs` |
| SCHED_FR_DIR.wr_burst | 23:16 | rw | 128 | Per-entry core's read priority: write columns per hold. Inert. Reset is `CFG_FR_WR_BURST` (`mc_sched_csr.rdl:351`) | `fr_wr_burst_i` (`pumice_top.sv:600`, `pumice_core.sv:401`), packed into `w_knobs` |
| SCHED_FR_DIR.dir_idle | 31:24 | rw | 32 | Per-entry core's read priority: idle cycles before the other side takes the bus. Inert. Reset is `CFG_FR_DIR_IDLE` (`mc_sched_csr.rdl:352`) | `fr_dir_idle_i` (`pumice_top.sv:601`, `pumice_core.sv:402`), packed into `w_knobs` |
| SCHED_FAIR_CFG.streak_en | 0 | rw | 1 | 1 = the row-hit streak cap is on (`mc_sched_csr.rdl:376`) | `fair_en_i` (`pumice_top.sv:529`) to the scheduler plane (`pumice_core.sv:1160`) |
| SCHED_FAIR_CFG.streak_cap | 15:8 | rw | 32 | Consecutive column commands to one (bank, row) after which waiting records of other AXI ids are served as a batch; 0 = off (`mc_sched_csr.rdl:379`) | `fair_cap_i` (`pumice_top.sv:530`) to the scheduler plane (`pumice_core.sv:1161`) |
| SCHED_DIR_ADAPT.en | 0 | rw | 1 | 1 = the adaptive read / write direction switch; 0 = the pick core's plain direction register (`mc_sched_csr.rdl:407`) | `dir_adapt_en_i` (`pumice_top.sv:531`) to the scheduler plane (`pumice_core.sv:1277`) |
| SCHED_DIR_ADAPT.close_excl | 1 | rw | 0 | 1 = the bus owner closes the other side's row only while it has no column request in any bank (`mc_sched_csr.rdl:408`) | `dir_close_excl_i` (`pumice_top.sv:537`) to the scheduler plane (`pumice_core.sv:1283`) |
| SCHED_DIR_ADAPT.close | 7:4 | rw | 0 | Cycles without an own column after which a blocked owner may close a row the other direction holds open; 0 = at once (`mc_sched_csr.rdl:410`) | `dir_close_i` (`pumice_top.sv:536`) to the scheduler plane (`pumice_core.sv:1282`) |
| SCHED_DIR_ADAPT.wr_hi | 13:8 | rw | 0 | Write queue depth that forces the writes; 0 = no watermark (`mc_sched_csr.rdl:411`) | `dir_wr_hi_i` (`pumice_top.sv:532`) to the scheduler plane (`pumice_core.sv:1278`) |
| SCHED_DIR_ADAPT.wr_lo | 21:16 | rw | 4 | Write queue depth that releases a watermark drain (`mc_sched_csr.rdl:413`) | `dir_wr_lo_i` (`pumice_top.sv:533`) to the scheduler plane (`pumice_core.sv:1279`) |
| SCHED_DIR_ADAPT.idle | 31:24 | rw | 32 | Cycles without an own column before the bus may switch (raised to the turnaround time) (`mc_sched_csr.rdl:415`) | `dir_idle_i` (`pumice_top.sv:534`) to the scheduler plane (`pumice_core.sv:1280`) |
| SCHED_DIR_STARVE.starve | 11:0 | rw | 128 | Starvation bound in cycles: the waiting direction gets the bus after this long (`mc_sched_csr.rdl:427`) | `dir_starve_i` (`pumice_top.sv:535`) to the scheduler plane (`pumice_core.sv:1281`) |

: Table 16.9: SCHED_KNOBS (0x1A0), SCHED_FR_DIR (0x1A4), SCHED_FAIR_CFG (0x1AC), SCHED_DIR_ADAPT (0x1D0), SCHED_DIR_STARVE (0x1D4)

`SCHED_KNOBS` resets to 0x00070FBD and `SCHED_FR_DIR` to 0x20800200; both
registers, and `SCHED_DIR_RP` (reset 0x00800200), are new in pumice's map
since MC-063. `SCHED_FAIR_CFG` has no `bc4_otf` bit on pumice: the bit is
DDR3 only and bit 1 reads 0.

**The knob latch.** pumice builds the scheduler plane's knob latch
(`CFG_RUNTIME_POLICY_KNOBS` 1, since MC-063). `pumice_core` packs the 20
knob ports into one `mc_sched_knobs_t` (`pumice_core.sv:1048-1070`) and
hands it to the plane on `knobs_i` (`pumice_core.sv:1159`) together with
the three read-priority inputs. The plane copies all of them into its own
registers only when the scheduler has been quiet for 512 consecutive
cycles: no queued demand and no command other than a periodic refresh,
and then outside that refresh's tRFC window (memory-controllers BUG-023:
a refresh no longer restarts the count, so the write is taken at any
refresh interval). So a write to `SCHED_KNOBS`,
`SCHED_FR_DIR`, `SCHED_DIR_RP` or `SCHED_POLICY.dir_mode` takes effect at
the next quiet point, not at the write. Until the first quiet point the
latch holds its reset values, which are the same settings the registers
reset to. A host that programs any of these must leave the controller idle
for about 512 cycles before traffic. `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`
and `SCHED_FAIR_CFG` do not go through the latch. The latch is described
in the shared scheduler chapter,
[The policy knob latch](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#the-policy-knob-latch-g_knob_latch).

Every reset of the block that has a setting equals the `CFG_*` value of
the scheduler settings file
`research-ip/pumice-ddr2-lpddr2/rtl/includes/pumice_sched_cfg.svh`, which
also gives the defaults of the matching `pumice_core` ports
(`pumice_core.sv:340-344`, `:382`, `:389-411`).
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` checks each
reset against the file, and `dv/tests/macro/test_pumice_csr_map.py` checks
the block's offsets, fields and resets in pumice's generated map. The
settings files of every controller are in the shared scheduler chapter,
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what).


`SCHED_TUNING` (0x040) has no live field: all 32 bits are one reserved
read-only field (`pumice_csr.rdl:398`).

### Aggregation CAM

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| AGG.enable | 0 | rw | 1 | 1 = gather sub-burst transactions in the aggregation CAM (`pumice_csr.rdl:1265`) | `agg_enable_i` (`pumice_top.sv:520`) to the axi4-plane (`pumice_core.sv:823`) |
| AGG.age | 6:1 | rw | 16 | Cycles an entry may wait for members, from its allocation; 0 = never wait (`pumice_csr.rdl:1266`) | `agg_age_i` (`pumice_top.sv:521`) to the axi4-plane (`pumice_core.sv:824`) |
| AGG.bypass_thresh | 11:7 | rw | 0 | An entry waits only while more than this many records of its direction are queued (`pumice_csr.rdl:1267`) | `agg_bypass_thresh_i` (`pumice_top.sv:522`) to the axi4-plane (`pumice_core.sv:825`) |
| AGG.idle | 15:12 | rw | 2 | An entry leaves once its direction's host channel has carried no request for this many cycles; 0 = off (`pumice_csr.rdl:1268`) | `agg_idle_i` (`pumice_top.sv:523`) to the axi4-plane (`pumice_core.sv:826`) |

: Table 16.10: AGG (0x07C)


The four fields reach the axi4-plane in every build, but the plane reads
them only when the aggregation CAM is built, `AGG_DEPTH` above 0
(`pumice_core.sv:323`, `pumice_core.sv:76`). The board build leaves
`AGG_DEPTH` at 0 unless the define `PUMICE_AGG_DEPTH` is set
(`ddr2_char_top.sv:325-328`).

### Page policy

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| REFRESH_TUNING.page_policy_or | 3:2 | rw | 0 | Static page-policy override in the software encoding: 0 = build default (open page), 1 = open, 2 = close, 3 = build default (`pumice_csr.rdl:414`) | decoded to `w_page_policy` (`pumice_top.sv:381-389`), then `page_policy_i` (`pumice_top.sv:490`) to the scheduler plane (`pumice_core.sv:1155`) |
| PAGE_POLICY_CFG.policy_mode | 2:0 | rw | 3 | Runtime page-policy mode: 0 = build default, 1 = static open, 2 = static close, 3 = fixed open (the reset), 4 = drain timeout; 5 to 7 fall through to the build default (`mc_sched_csr.rdl:194`) | `page_mode_i` (`pumice_top.sv:491`) to the scheduler plane (`pumice_core.sv:1166`) |
| PAGE_TIMEOUT_CFG.tr_init | 7:0 | rw | 0 | Idle MC cycles a row is held open before the background precharge fires; 0 = no idle timer (`mc_sched_csr.rdl:212`) | `page_tr_init_i` (`pumice_top.sv:492`) to the scheduler plane (`pumice_core.sv:1167`) |

: Table 16.11: REFRESH_TUNING (0x048), PAGE_POLICY_CFG (0x070), PAGE_TIMEOUT_CFG (0x074)


The reset pair is `policy_mode` 3 with `tr_init` 0: fixed open with no idle
timer. The RDL records that this is not plain open page, because the
drain-close logic still closes a row (`mc_sched_csr.rdl:193`). Both
registers are part of the shared scheduler register block; pumice's resets
are set at the instances (`pumice_csr.rdl:693-699`).

### JEDEC timings

Every timing is in MC (`aclk`) cycles and is a runtime value; pumice has no
fixed-timing build option.

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| TIMINGS_RC_RCD_RP_RAS.tRC | 7:0 | rw | 60 | tRC in MC cycles (`pumice_csr.rdl:178`) | `t_rc_i` (`pumice_top.sv:546`) to the scheduler plane (`pumice_core.sv:1188`) |
| TIMINGS_RC_RCD_RP_RAS.tRCD | 15:8 | rw | 15 | tRCD in MC cycles (`pumice_csr.rdl:179`) | `t_rcd_i` (`pumice_top.sv:541`) to the scheduler plane (`pumice_core.sv:1183`) |
| TIMINGS_RC_RCD_RP_RAS.tRP | 23:16 | rw | 15 | tRP in MC cycles (`pumice_csr.rdl:180`) | `t_rp_i` (`pumice_top.sv:542`) to the scheduler plane (`pumice_core.sv:1184`) |
| TIMINGS_RC_RCD_RP_RAS.tRAS | 31:24 | rw | 40 | tRAS in MC cycles (`pumice_csr.rdl:181`) | `t_ras_i` (`pumice_top.sv:545`) to the scheduler plane (`pumice_core.sv:1187`) |
| TIMINGS_RFC_REFI.tRFC | 15:0 | rw | 16 | tRFC in MC cycles (`pumice_csr.rdl:192`) | `t_rfc_i` (`pumice_top.sv:558`) to the scheduler plane (`pumice_core.sv:1202`) |
| TIMINGS_RFC_REFI.tREFI | 31:16 | rw | 1950 | tREFI in MC cycles (`pumice_csr.rdl:193`) | `t_refi_i` (`pumice_top.sv:554`) to the scheduler plane (`pumice_core.sv:1200`) |
| TIMINGS_RRD_FAW_WTR_CCD.tRRD | 7:0 | rw | 6 | tRRD in MC cycles (`pumice_csr.rdl:201`) | `t_rrd_i` (`pumice_top.sv:550`) to the scheduler plane (`pumice_core.sv:1192`) |
| TIMINGS_RRD_FAW_WTR_CCD.tFAW | 15:8 | rw | 35 | tFAW in MC cycles: at most 4 ACTs per rank in the window (`pumice_csr.rdl:202`) | `t_faw_i` (`pumice_top.sv:549`) to the scheduler plane (`pumice_core.sv:1191`) |
| TIMINGS_RRD_FAW_WTR_CCD.tWTR | 23:16 | rw | 4 | tWTR in MC cycles (`pumice_csr.rdl:203`) | `t_wtr_i` (`pumice_top.sv:551`) to the scheduler plane (`pumice_core.sv:1193`) |
| TIMINGS_RRD_FAW_WTR_CCD.tCCD | 31:24 | rw | 4 | tCCD in MC cycles (`pumice_csr.rdl:204`) | `t_ccd_i` (`pumice_top.sv:553`); the core raises it to at least `BURST_WORDS` (`pumice_core.sv:597-598`) and passes it to the scheduler plane (`pumice_core.sv:1195`) |
| TIMINGS_CL_CWL_WR.CL | 7:0 | rw | 6 | RDL: CAS latency. Drives nothing; the latency the DRAM uses is programmed through MR0 (`pumice_csr.rdl:212`) | unwired |
| TIMINGS_CL_CWL_WR.CWL | 15:8 | rw | 4 | RDL: CAS write latency. Drives nothing (`pumice_csr.rdl:213`) | unwired |
| TIMINGS_CL_CWL_WR.tWR | 23:16 | rw | 15 | Write recovery in MC cycles, from the end of the burst (`pumice_csr.rdl:214`) | `t_wr_i` (`pumice_top.sv:547`) to the scheduler plane (`pumice_core.sv:1189`) |
| TIMINGS_CL_CWL_WR.tRFCpb | 31:24 | rw | 70 | RDL: LPDDR2 per-bank tRFC. Drives nothing; the live field is `REF_TIMING_PB.trfc_pb` (`pumice_csr.rdl:215`) | unwired |
| TIMINGS_RTP_RTW.tRTP | 7:0 | rw | 4 | Read to precharge in MC cycles (`pumice_csr.rdl:225`) | `t_rtp_i` (`pumice_top.sv:548`) to the scheduler plane (`pumice_core.sv:1190`) |
| TIMINGS_RTP_RTW.tRTW | 15:8 | rw | 6 | Read to write in MC cycles. The value the core uses is never below the tRTW floor (`pumice_csr.rdl:226`) | through the tRTW floor (`pumice_top.sv:418-434`), then `t_rtw_i` (`pumice_top.sv:552`) to the scheduler plane (`pumice_core.sv:1194`) |
| TIMINGS_RP_AP.tRP_AP_RD | 7:0 | rw | 15 | tRP after a read with auto-precharge, in MC cycles to the ACT (`mc_sched_csr.rdl:238`; pumice's reset at `pumice_csr.rdl:231-234`) | `t_rp_ap_rd_i` (`pumice_top.sv:543`) to the scheduler plane (`pumice_core.sv:1185`) |
| TIMINGS_RP_AP.tRP_AP_WR | 15:8 | rw | 15 | tRP after a write with auto-precharge, in MC cycles to the ACT (`mc_sched_csr.rdl:239`) | `t_rp_ap_wr_i` (`pumice_top.sv:544`) to the scheduler plane (`pumice_core.sv:1186`) |

: Table 16.12: TIMINGS_* (0x010 to 0x01C, 0x054, 0x078)


### Refresh

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| REF_CTRL.mode | 1:0 | rw | 0 | 0 = build default (all-bank refresh), 1 = all-bank, 2 = per-bank round-robin (LPDDR2) (`pumice_csr.rdl:730`) | `ref_mode_i` (`pumice_top.sv:562`) to the scheduler plane (`pumice_core.sv:1206`) |
| REF_CTRL.postpone_limit | 7:4 | rw | 0 | Most refreshes postponed under demand, 0 to 8; 0 = strict (`pumice_csr.rdl:737`) | `ref_postpone_i` (`pumice_top.sv:560`) to the scheduler plane (`pumice_core.sv:1204`) |
| REF_CTRL.pullin_limit | 11:8 | rw | 0 | Most refreshes pulled in while idle, 0 to 8; 0 = strict (`pumice_csr.rdl:742`) | `ref_pullin_i` (`pumice_top.sv:561`) to the scheduler plane (`pumice_core.sv:1205`) |
| REF_CTRL.perbank_supported | 12 | ro | live | 1 = per-bank refresh is available; software reads it before selecting mode 2 (`pumice_csr.rdl:747`) | 1 when the decoded memory type is LPDDR2 (`pumice_top.sv:344-345`) |
| REF_TIMING_PB.trefi_pb | 15:0 | rw | 0 | Per-bank refresh interval; 0 = derive from tREFI (`pumice_csr.rdl:757`) | `ref_trefi_pb_i` (`pumice_top.sv:563`) to the scheduler plane (`pumice_core.sv:1207`) |
| REF_TIMING_PB.trfc_pb | 23:16 | rw | 0 | Per-bank refresh recovery time (`pumice_csr.rdl:758`) | `ref_trfc_pb_i` (`pumice_top.sv:564`) to the scheduler plane (`pumice_core.sv:1208`) |

: Table 16.13: REF_CTRL (0x140) and REF_TIMING_PB (0x144)


`PHY_TIMING.refresh_burst` also belongs to refresh; it is in the PHY_TIMING
table below. The core's `refi_reload_i` input is tied to 0 in `pumice_top`
(`pumice_top.sv:555-557`); no register drives it.

### Initialization

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| INIT_TIMING0.t_init_wait | 15:0 | rw | 512 | CKE / tINIT settle wait, MC cycles (`pumice_csr.rdl:495`) | `t_init_wait_i` (`pumice_top.sv:565`) to the init plane (`pumice_core.sv:1015`) |
| INIT_TIMING0.t_dll_wait | 31:16 | rw | 256 | DLL lock wait (tDLLK), MC cycles (`pumice_csr.rdl:496`) | `t_dll_wait_i` (`pumice_top.sv:566`) to the init plane (`pumice_core.sv:1016`) |
| INIT_TIMING1.t_mrd_wait | 7:0 | rw | 8 | Wait after a mode-register write (tMRD), MC cycles (`pumice_csr.rdl:505`) | `t_mrd_wait_i` (`pumice_top.sv:567`) to the init plane (`pumice_core.sv:1017`) |
| INIT_TIMING1.t_rp_wait | 15:8 | rw | 8 | Wait after the init precharge (tRP), MC cycles (`pumice_csr.rdl:506`) | `t_rp_wait_i` (`pumice_top.sv:568`) to the init plane (`pumice_core.sv:1018`) |
| INIT_TIMING1.t_rfc_wait | 23:16 | rw | 16 | Wait after an init refresh (tRFC), MC cycles (`pumice_csr.rdl:507`) | `t_rfc_wait_i` (`pumice_top.sv:569`) to the init plane (`pumice_core.sv:1019`) |
| INIT_TUNING.zq_retries | 3:0 | rw | 3 | RDL: ZQ retries. Drives nothing (`pumice_csr.rdl:483`) | unwired |
| INIT_TUNING.init_timeout_ms | 15:8 | rw | 10 | RDL: init timeout in ms. Drives nothing (`pumice_csr.rdl:485`) | unwired |

: Table 16.14: INIT_TIMING0 (0x058), INIT_TIMING1 (0x05C), INIT_TUNING (0x050)


The init waits, the four DDR2 mode-register values and the restart level
are also connected to ports of the scheduler plane (`pumice_core.sv:1209-1218`).
pumice builds that plane with `HAS_INIT_SEQUENCER` 0 (`pumice_core.sv:1088`),
and in that build the plane lists those inputs as unused
(`mc_scheduler_plane.sv:786-788`). The init plane is their only reader.

### Mode registers

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| MR0.VAL | 15:0 | rw | 0x0433 | DDR2 MR0 value for the init sequence. Reset 0x0433: burst length 8, CAS latency 3, write recovery 3 (`pumice_csr.rdl:321`) | `mr0_i` (`pumice_top.sv:570`) to the init plane (`pumice_core.sv:1020`) |
| MR1.VAL | 15:0 | rw | 0x0000 | DDR2 EMR1 value (`pumice_csr.rdl:330`) | `mr1_i` (`pumice_top.sv:571`) to the init plane (`pumice_core.sv:1021`) |
| MR2.VAL | 15:0 | rw | 0x0000 | DDR2 EMR2 value (`pumice_csr.rdl:339`) | `mr2_i` (`pumice_top.sv:572`) to the init plane (`pumice_core.sv:1022`) |
| MR3.VAL | 15:0 | rw | 0x0000 | DDR2 EMR3 value (`pumice_csr.rdl:348`) | `mr3_i` (`pumice_top.sv:573`) to the init plane (`pumice_core.sv:1023`) |
| LP_MR1_OP.VAL | 7:0 | rw | 0x23 | LPDDR2 MR1 operand (`pumice_csr.rdl:1092`) | `lp_mr1_op_i` (`pumice_top.sv:574`) to the init plane (`pumice_core.sv:1024`) |
| LP_MR2_OP.VAL | 7:0 | rw | 0x01 | LPDDR2 MR2 operand (`pumice_csr.rdl:1100`) | `lp_mr2_op_i` (`pumice_top.sv:575`) to the init plane (`pumice_core.sv:1025`) |
| LP_MR3_OP.VAL | 7:0 | rw | 0x02 | LPDDR2 MR3 operand (`pumice_csr.rdl:1108`) | `lp_mr3_op_i` (`pumice_top.sv:576`) to the init plane (`pumice_core.sv:1026`) |

: Table 16.15: MR0 to MR3 (0x020 to 0x02C) and LP_MR1_OP to LP_MR3_OP (0x180 to 0x188)


### DFI phase, burst and latency

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| DFI_PHASE.rd_phase | 2:0 | rw | 0 | DFI sub-phase that carries a READ command (`pumice_csr.rdl:247`) | `rd_phase_i` (`pumice_top.sv:579`) to the DFI plane (`pumice_core.sv:1459`) |
| DFI_PHASE.wr_phase | 6:4 | rw | 0 | DFI sub-phase that carries a WRITE command (`pumice_csr.rdl:248`) | `wr_phase_i` (`pumice_top.sv:580`) to the DFI plane (`pumice_core.sv:1460`) |
| DFI_PHASE.gear_ratio | 8:7 | ro | live | Read-only: log2 of the build's `DFI_RATE`. Writes are ignored (`pumice_csr.rdl:255`) | the constant `GEAR_RATIO` = log2(`DFI_RATE`) (`pumice_top.sv:175`, `:248`) |
| DFI_PHASE.bl | 12:9 | rw | 8 | JEDEC burst length in device beats: 4, 8 or 16 (`pumice_csr.rdl:266`) | `bl_i` (`pumice_top.sv:616`); the core derives the sub-command count and column stride from it (`pumice_core.sv:604-614`) |
| DFI_PHASE.row_phase | 15:13 | rw | 0 | DFI sub-phase that carries a non-column (row) command (`pumice_csr.rdl:273`) | `row_phase_i` (`pumice_top.sv:581`) to the DFI plane (`pumice_core.sv:1461`) |
| PHY_TIMING.t_phy_wrlat | 7:0 | rw | 1 | Cycles from a WR command to write-data enable (`pumice_csr.rdl:297`) | `t_phy_wrlat_i` (`pumice_top.sv:611`) to the DFI plane (`pumice_core.sv:1462`); also a term of the tRTW floor (`pumice_top.sv:425-430`) |
| PHY_TIMING.t_rddata_en | 15:8 | rw | 6 | Cycles from a RD command to read-data enable (`pumice_csr.rdl:298`) | `t_rddata_en_i` (`pumice_top.sv:612`) to the DFI plane (`pumice_core.sv:1463`); also a term of the tRTW floor (`pumice_top.sv:424`) |
| PHY_TIMING.memtype | 16 | rw | 0 | 0 = DDR2, 1 = LPDDR2 (`pumice_csr.rdl:299`) | decoded to `w_memtype` (`pumice_top.sv:373-374`), then `memtype_i` (`pumice_top.sv:489`) to the init, scheduler and training planes (`pumice_core.sv:1014`, `:1165`, `:1372`) and the dual-issue enable (`pumice_core.sv:622`) |
| PHY_TIMING.refresh_burst | 23:20 | rw | 1 | Refreshes drained per refresh request, 1 to 8 (`pumice_csr.rdl:301`) | `refresh_burst_i` (`pumice_top.sv:559`) to the scheduler plane (`pumice_core.sv:1203`) |

: Table 16.16: DFI_PHASE (0x060) and PHY_TIMING (0x064)


`DFI_PHASE.gear_ratio` reads log2 of the build's `DFI_RATE`
(`pumice_top.sv:175`, `pumice_top.sv:248`). The board top builds `DFI_RATE`
2 (`ddr2_char_top.sv:245`), so the field reads 1 on the board. The RDL
description says the board reads 2; that text is stale (open question 3).

### Power and thermal (declared, not implemented)

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| PASR_BANK_MASK_RANK0.pasr_banks | 7:0 | rw | 0 | RDL: LPDDR2 partial-array self-refresh bank mask. Drives nothing (`pumice_csr.rdl:361`) | unwired |
| PASR_SEG_MASK_RANK0.pasr_segs | 7:0 | rw | 0 | RDL: LPDDR2 partial-array self-refresh segment mask. Drives nothing (`pumice_csr.rdl:370`) | unwired |
| TEMP_DERATE_RANK0.temp_class | 1:0 | ro | live | RDL: LPDDR2 MR4 temperature class. Never driven (`pumice_csr.rdl:382`) | unwired, reads 0 (`pumice_top.sv:234`) |

: Table 16.17: PASR_BANK_MASK_RANK0 (0x030), PASR_SEG_MASK_RANK0 (0x034), TEMP_DERATE_RANK0 (0x038)


### Training, calibration and ZQ

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| CAL_CTRL.zq_en | 0 | rw | 0 | Enable periodic ZQ calibration (`pumice_csr.rdl:549`) | `zq_en_i` (`pumice_top.sv:621`) to the training plane (`pumice_core.sv:1374`) |
| CAL_CTRL.zq_defer_en | 1 | rw | 0 | Hold a due ZQ calibration while there is demand (`pumice_csr.rdl:550`) | `zq_defer_en_i` (`pumice_top.sv:622`) to the training plane (`pumice_core.sv:1375`) |
| CAL_CTRL.cal_start | 4 | rw pulse | 0 | Write 1 to start one DQ-calibration sequence; ignored while one runs. One-cycle pulse, reads back 0 (`pumice_csr.rdl:552`) | `cal_start_i` (`pumice_top.sv:630`) to the training plane (`pumice_core.sv:1380`) |
| CAL_CTRL.cal_abort | 5 | rw pulse | 0 | Write 1 to abort the running DQ-calibration sequence. One-cycle pulse, reads back 0 (`pumice_csr.rdl:553`) | `cal_abort_i` (`pumice_top.sv:631`) to the training plane (`pumice_core.sv:1381`) |
| CAL_CTRL.zq_overdue_max | 28:16 | rw | 0 | Most cycles a ZQ calibration may be deferred before it is reported overdue; 0 = no cap (`pumice_csr.rdl:555`) | `zq_overdue_max_i` (`pumice_top.sv:626`) to the training plane (`pumice_core.sv:1379`) |
| CAL_ZQ_INTERVAL.VAL | 31:0 | rw | 0 | ZQ calibration interval, MC cycles (`pumice_csr.rdl:564`) | `zq_interval_i` (`pumice_top.sv:623`) to the training plane (`pumice_core.sv:1376`) |
| CAL_ZQ_TIMING.t_zqcs | 15:0 | rw | 0 | Hold after a granted short calibration (`pumice_csr.rdl:572`) | `t_zqcs_i` (`pumice_top.sv:624`) to the training plane (`pumice_core.sv:1377`) |
| CAL_ZQ_TIMING.t_zqcl | 31:16 | rw | 0 | Hold after a granted long calibration (`pumice_csr.rdl:573`) | `t_zqcl_i` (`pumice_top.sv:625`) to the training plane (`pumice_core.sv:1378`) |
| CAL_TRAIN_TIMING.t_mrr | 15:0 | rw | 2 | Spacing between mode-register reads, MC cycles (`pumice_csr.rdl:581`) | `t_mrr_i` (`pumice_top.sv:632`) to the training plane (`pumice_core.sv:1382`) |
| CAL_TRAIN_TIMING.t_readout | 31:16 | rw | 0 | Timeout from a mode-register read to its data (`pumice_csr.rdl:582`) | `t_readout_i` (`pumice_top.sv:633`) to the training plane (`pumice_core.sv:1383`) |
| CAL_STATUS.zq_busy | 0 | ro | live | ZQ calibration in progress (`pumice_csr.rdl:610`) | `zq_busy_o` (`pumice_top.sv:330`, `:639`) from the training plane (`pumice_core.sv:1401`) |
| CAL_STATUS.cal_busy | 1 | ro | live | DQ calibration in progress (`pumice_csr.rdl:611`) | `cal_busy_o` (`pumice_top.sv:331`, `:636`), which the core drives from the training plane's `dq_cal_busy_o`: 1 while the DQ calibration runs (`pumice_core.sv:684-685`, `:1396`; `mc_training_plane.sv:327`) |
| CAL_STATUS.cal_done | 2 | ro | live | DQ calibration done (sticky in the calibrator) (`pumice_csr.rdl:612`) | `cal_done_o` (`pumice_top.sv:332`, `:637`) from the training plane (`pumice_core.sv:1397`) |
| CAL_STATUS.cal_err | 3 | ro | live | DQ calibration error (sticky in the calibrator) (`pumice_csr.rdl:613`) | `cal_err_o` (`pumice_top.sv:333`, `:638`) from the training plane (`pumice_core.sv:1398`) |
| CAL_STATUS.zq_overdue | 4 | ro | live | A ZQ interval expired without a grant (`pumice_csr.rdl:614`) | `zq_overdue_o` (`pumice_top.sv:334`, `:640`) from the training plane (`pumice_core.sv:1402`) |
| CAL_STATUS.zqcs_total | 31:16 | ro | live | ZQ calibration commands issued since reset (`pumice_csr.rdl:616`) | `zqcs_total_o` (`pumice_top.sv:335`, `:641`) from the training plane (`pumice_core.sv:1403`) |

: Table 16.18: CAL_CTRL (0x0A0), CAL_ZQ_INTERVAL (0x0A4), CAL_ZQ_TIMING (0x0A8), CAL_TRAIN_TIMING (0x0AC), CAL_STATUS (0x0F0)


All six `CAL_STATUS` fields are driven by the training plane.
`CAL_STATUS.cal_busy` is the DQ calibration's own busy. It is not the
plane's `cal_busy_o`, which is also high during a ZQ calibration and goes
only to the scheduler (`pumice_core.sv:1395`, `:1335`). The pumice test
`lpddr2_cal_checks.py` reads `CAL_STATUS.cal_busy` as 1 while a calibration
runs (`research-ip/pumice-ddr2-lpddr2/dv/tbclasses/lpddr2_cal_checks.py:279-280`).

| Register | Offsets | Field | Access | Meaning | Wiring |
|---|---|---|---|---|---|
| CAL_MRR32_DATA[0..3] | 0x0B0, 0x0B4, 0x0B8, 0x0BC | VAL.VAL [31:0] | ro | 32-bit slices of the data captured by the MR32 read (`pumice_csr.rdl:586-594`) | `w_mrr32_data[b*32 +: 32]` (`pumice_top.sv:327`, `:634`) from the training plane (`pumice_core.sv:1399`) |
| CAL_MRR40_DATA[0..3] | 0x0E0, 0x0E4, 0x0E8, 0x0EC | VAL.VAL [31:0] | ro | 32-bit slices of the data captured by the MR40 read (`pumice_csr.rdl:596-604`) | `w_mrr40_data[b*32 +: 32]` (`pumice_top.sv:328`, `:635`) from the training plane (`pumice_core.sv:1400`) |

: Table 16.19: CAL_MRR32_DATA and CAL_MRR40_DATA arrays

The loop that fills the two arrays runs for `DFI_DATA_WIDTH / 32` elements
(`pumice_top.sv:326`). The map has four elements of each. A build whose DFI
word is narrower than 128 bits leaves the upper elements at the default 0.
The board's DFI word is 64 bits (`ddr2_char_top.sv:246`), so elements 2 and
3 read 0 there. A DFI word wider than 128 bits would index past the four
elements (`pumice_top.sv:326-328`); no pumice build has one.

### Statistics and stall counters

All are read-only, 32 bits, driven from free-running counters in the
scheduler plane. None is cleared by a read or by a snap.

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| PAGE_STATS_HIT.VAL | 31:0 | ro | live | Every column command issued, read or write. Not a hit count despite the name; for row hits read `OBS_ROW_HIT` (`pumice_csr.rdl:786`) | `pumice_top.sv:242`, core port at `:510`, from the scheduler plane (`pumice_core.sv:1175`) |
| PAGE_STATS_MISS.VAL | 31:0 | ro | live | Column commands that needed PRE then ACT (`pumice_csr.rdl:791`) | `pumice_top.sv:319`, core port at `:512`, from the scheduler plane (`pumice_core.sv:1177`) |
| PAGE_STATS_EMPTY.VAL | 31:0 | ro | live | Column commands that needed ACT only (`pumice_csr.rdl:796`) | `pumice_top.sv:320`, core port at `:513`, from the scheduler plane (`pumice_core.sv:1178`) |
| SCHED_STATS_ACT.VAL | 31:0 | ro | live | ACT commands issued (`pumice_csr.rdl:801`) | `pumice_top.sv:321`, core port at `:514`, from the scheduler plane (`pumice_core.sv:1179`) |
| SCHED_STATS_PRE.VAL | 31:0 | ro | live | PRE and PREA commands issued (`pumice_csr.rdl:806`) | `pumice_top.sv:322`, core port at `:515`, from the scheduler plane (`pumice_core.sv:1180`) |
| REF_STATS_REF.VAL | 31:0 | ro | live | Refresh commands issued, free-running (`pumice_csr.rdl:811`) | `pumice_top.sv:323`, core port at `:516`, from the scheduler plane (`pumice_core.sv:1181`) |
| REF_STATS_REF_BUSY.VAL | 31:0 | ro | live | Refresh commands issued while one or more CAM entries were schedulable (`pumice_csr.rdl:871`) | `pumice_top.sv:324`, core port at `:517`, from the scheduler plane (`pumice_core.sv:1182`) |
| STALL_BP.VAL | 31:0 | ro | live | A command was picked and the DFI would not take it (`pumice_csr.rdl:835`) | `pumice_top.sv:235`, core port at `:503`, from the scheduler plane (`pumice_core.sv:1168`) |
| STALL_REFRESH.VAL | 31:0 | ro | live | Refresh pending or draining owns the bus (`pumice_csr.rdl:840`) | `pumice_top.sv:236`, core port at `:504`, from the scheduler plane (`pumice_core.sv:1169`) |
| STALL_TURNAROUND.VAL | 31:0 | ro | live | tWTR or tRTW blocked the opposite direction (`pumice_csr.rdl:845`) | `pumice_top.sv:237`, core port at `:505`, from the scheduler plane (`pumice_core.sv:1170`) |
| STALL_TCCD.VAL | 31:0 | ro | live | tCCD blocked the next column op (`pumice_csr.rdl:850`) | `pumice_top.sv:238`, core port at `:506`, from the scheduler plane (`pumice_core.sv:1171`) |
| STALL_ACTLIMIT.VAL | 31:0 | ro | live | tFAW or tRRD blocked an activate (`pumice_csr.rdl:855`) | `pumice_top.sv:239`, core port at `:507`, from the scheduler plane (`pumice_core.sv:1172`) |
| STALL_BANKTIMER.VAL | 31:0 | ro | live | tRCD / tRP / tRAS on the target bank (`pumice_csr.rdl:860`) | `pumice_top.sv:240`, core port at `:508`, from the scheduler plane (`pumice_core.sv:1173`) |
| STALL_NOREQ.VAL | 31:0 | ro | live | Both CAMs empty: the requester, not the DRAM, is the limit (`pumice_csr.rdl:865`) | `pumice_top.sv:241`, core port at `:509`, from the scheduler plane (`pumice_core.sv:1174`) |
| STORE_STATS_MERGE.VAL | 31:0 | ro | live | AWs that joined an aggregation entry. 0 unless the aggregation CAM is built (`AGG_DEPTH` above 0) (`pumice_csr.rdl:883`) | `pumice_top.sv:243`, core port at `:518`; the core's aggregation counter, or 0 (`pumice_core.sv:748`, `:751`) |
| STORE_STATS_RD_MERGE.VAL | 31:0 | ro | live | ARs that joined an aggregation entry. 0 unless the aggregation CAM is built (`pumice_csr.rdl:897`) | `pumice_top.sv:244`, core port at `:519`; the core's aggregation counter, or 0 (`pumice_core.sv:749`, `:752`) |

: Table 16.20: Statistics and stall counters (0x148 to 0x17C, 0x18C, 0x190)


| Register | Offsets | Fields | Access | Meaning | Wiring |
|---|---|---|---|---|---|
| OBS_ROW_HIT[0..7] | 0x080 to 0x09C | ROW_HIT.VAL [31:0] | ro | Row hits of bank 0 to 7, counted directly (`pumice_csr.rdl:516-539`) | `w_stat_row_hit[b]` (`pumice_top.sv:317-318`, `:511`) from the scheduler plane (`pumice_core.sv:1176`) |
| SCHED_BANK_CNT_RD0..RD3 | 0x1B0 to 0x1BC | b0 [7:0], b1 [15:8], b2 [23:16], b3 [31:24] | ro | Entries allocated in the read CAM per bank: bank 4k+i in lane i of register k (`pumice_csr.rdl:905-923`) | `f_bcnt(w_bank_cnt_rd, n)` (`pumice_top.sv:270-285`, `:527`) from the storage-plane (`pumice_core.sv:725-730`, `:939`) |
| SCHED_BANK_CNT_WR0..WR3 | 0x1C0 to 0x1CC | b0 [7:0], b1 [15:8], b2 [23:16], b3 [31:24] | ro | Entries allocated in the write CAM per bank, same layout (`pumice_csr.rdl:924-927`) | `f_bcnt(w_bank_cnt_wr, n)` (`pumice_top.sv:286-301`, `:526`) from the storage-plane (`pumice_core.sv:725-730`, `:938`) |

: Table 16.21: OBS_ROW_HIT and SCHED_BANK_CNT register arrays

The map has lanes for 16 banks. A lane of a bank at or above the built
`NUM_BANKS` reads 0 (`pumice_top.sv:198-201`); with 8 banks, registers RD2,
RD3, WR2 and WR3 read 0. `OBS_ROW_HIT` has eight elements and the loop that
fills it runs to `NUM_BANKS` (`pumice_top.sv:317`).

### Ocelus monitor (MON_*)

How the plane uses these fields is in
[the Ocelus plane chapter](../../shared_mas/ch_ocelus_plane/01_ocelus_plane.md).
With `HAS_MON` 0, which is the default and the board build, the
configuration fields hold what is written and drive nothing, and every
status field reads 0.

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| MON_CTRL.RD_EN | 0 | rw | 0 | read-port monitor enable (0 also clears its table) (`pumice_csr.rdl:1006`) | `w_mon_cfg` (`pumice_top.sv:207`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_CTRL.WR_EN | 1 | rw | 0 | write-port monitor enable (0 also clears its table) (`pumice_csr.rdl:1007`) | `w_mon_cfg` (`pumice_top.sv:208`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_CTRL.CORE_EN | 2 | rw | 0 | internal-event monitor (mc_monlite) enable (`pumice_csr.rdl:1008`) | `w_mon_cfg` (`pumice_top.sv:209`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_CTRL.ERROR_EN | 3 | rw | 1 | port monitors: error packets (response errors, orphan beats, burst length) (`pumice_csr.rdl:1009`) | `w_mon_cfg` (`pumice_top.sv:210`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_CTRL.COMPL_EN | 4 | rw | 0 | port monitors: completion packets with latency (one per transaction: trace volume) (`pumice_csr.rdl:1010`) | `w_mon_cfg` (`pumice_top.sv:211`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_CTRL.TIMEOUT_EN | 5 | rw | 1 | port monitors: timeout packets (TIMEOUT_US with no progress) (`pumice_csr.rdl:1011`) | `w_mon_cfg` (`pumice_top.sv:212`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_CTRL.THRESH_EN | 6 | rw | 0 | port monitors: threshold packets (ACTIVE_THRESH / LATENCY_THRESH) (`pumice_csr.rdl:1012`) | `w_mon_cfg` (`pumice_top.sv:213`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_CTRL.FREQ_SEL | 11:8 | rw | 0 | counter_freq_invariant table index for the microsecond tick (`pumice_csr.rdl:1013`) | `w_mon_cfg` (`pumice_top.sv:215`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_CTRL.TIMEOUT_US | 31:16 | rw | 1000 | no-progress timeout in microseconds; 0 = never (`pumice_csr.rdl:1014`) | `w_mon_cfg` (`pumice_top.sv:214`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_LATENCY_THRESH.VAL | 31:0 | rw | 4096 | Port monitors: a completion slower than this many cycles raises a Threshold packet (needs THRESH_EN) (`pumice_csr.rdl:1020`) | `w_mon_cfg` (`pumice_top.sv:217`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_ROUTE.PKT_MASK | 15:0 | rw | 0x0000 | port monitors: 1 drops the packet type (`pumice_csr.rdl:1028`) | `w_mon_cfg` (`pumice_top.sv:218`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_ROUTE.ERR_SELECT | 31:16 | rw | 0x0009 | 1 routes the packet type to the error window (`pumice_csr.rdl:1029`) | `w_mon_cfg` (`pumice_top.sv:220`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_CORE_EV.EV_EN | 15:0 | rw | 0x007F | event enables, bit = event code (`pumice_csr.rdl:1037`) | `w_mon_cfg` (`pumice_top.sv:219`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_CORE_EV.ACTIVE_THRESH | 31:16 | rw | 8 | Port monitors: more outstanding transactions than this raises a Threshold packet (`pumice_csr.rdl:1038`) | `w_mon_cfg` (`pumice_top.sv:216`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_BASE_ADDR.VAL | 31:0 | rw | 0 | First byte of the trace window (non-error packets) (`pumice_csr.rdl:1041`) | `w_mon_cfg` (`pumice_top.sv:221`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_LIMIT_ADDR.VAL | 31:0 | rw | 0 | Last byte of the trace window; the writer wraps to the base (`pumice_csr.rdl:1042`) | `w_mon_cfg` (`pumice_top.sv:222`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_ERR_BASE_ADDR.VAL | 31:0 | rw | 0 | First byte of the error window (3-beat records) (`pumice_csr.rdl:1043`) | `w_mon_cfg` (`pumice_top.sv:224`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_ERR_LIMIT_ADDR.VAL | 31:0 | rw | 0 | Last byte of the error window (`pumice_csr.rdl:1044`) | `w_mon_cfg` (`pumice_top.sv:225`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_WATERMARK.FLUSH | 15:0 | rw | 8 | Trace window: beats buffered before they are written out (`pumice_csr.rdl:1049`) | `w_mon_cfg` (`pumice_top.sv:223`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |
| MON_WATERMARK.ERR_FLUSH | 31:16 | rw | 3 | Error window: beats buffered before they are written out; 3 = every record (`pumice_csr.rdl:1050`) | `w_mon_cfg` (`pumice_top.sv:226`), `mon_cfg_i` (`pumice_top.sv:642`) to the Ocelus plane (`pumice_core.sv:1614-1633`) |

: Table 16.22: MON_CTRL to MON_WATERMARK (0x200 to 0x220)


| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| MON_ERR_STATUS.REC_COUNT | 15:0 | ro | live | error records landed (wraps) (`pumice_csr.rdl:1057`) | `w_mon_stat` (`pumice_top.sv:302`), `mon_stat_o` (`pumice_top.sv:643`) from the Ocelus plane (`pumice_core.sv:1646-1652`) |
| MON_ERR_STATUS.DROPPED | 31:16 | ro | live | events lost at the sources (saturating sum) (`pumice_csr.rdl:1058`) | `w_mon_stat` (`pumice_top.sv:303`), `mon_stat_o` (`pumice_top.sv:643`) from the Ocelus plane (`pumice_core.sv:1646-1652`) |
| MON_RD_STATS.ERRORS | 15:0 | ro | live | error + timeout packets emitted (`pumice_csr.rdl:1063`) | `w_mon_stat` (`pumice_top.sv:304`), `mon_stat_o` (`pumice_top.sv:643`) from the Ocelus plane (`pumice_core.sv:1646-1652`) |
| MON_RD_STATS.COMPLETIONS | 31:16 | ro | live | completion packets emitted (`pumice_csr.rdl:1064`) | `w_mon_stat` (`pumice_top.sv:305`), `mon_stat_o` (`pumice_top.sv:643`) from the Ocelus plane (`pumice_core.sv:1646-1652`) |
| MON_WR_STATS.ERRORS | 15:0 | ro | live | error + timeout packets emitted (`pumice_csr.rdl:1069`) | `w_mon_stat` (`pumice_top.sv:306`), `mon_stat_o` (`pumice_top.sv:643`) from the Ocelus plane (`pumice_core.sv:1646-1652`) |
| MON_WR_STATS.COMPLETIONS | 31:16 | ro | live | completion packets emitted (`pumice_csr.rdl:1070`) | `w_mon_stat` (`pumice_top.sv:307`), `mon_stat_o` (`pumice_top.sv:643`) from the Ocelus plane (`pumice_core.sv:1646-1652`) |
| MON_CORE_STATS.ERRORS | 15:0 | ro | live | mc_monlite error packets emitted (`pumice_csr.rdl:1075`) | `w_mon_stat` (`pumice_top.sv:308`), `mon_stat_o` (`pumice_top.sv:643`) from the Ocelus plane (`pumice_core.sv:1646-1652`) |

: Table 16.23: MON_ERR_STATUS to MON_CORE_STATS (0x224 to 0x230)


`MON_CTRL` leaves bit 7 and bits 15:12 undeclared (`pumice_csr.rdl:1006-1014`);
they read 0.

### Performance counters (PERF_*)

What each counter counts is in
[the performance-counter chapter](../ch07_observability/01_perf_counters.md).
With `PUMICE_PERF_CNT` 0, which is the default and the board build, every
register below reads 0.

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| PERF_CTRL.snap | 0 | wo pulse | 0 | Write 1: every live counter is copied to its shadow and restarted (`pumice_csr.rdl:1132`) | `perf_snap_i` (`pumice_top.sv:524`) to the performance counters (`pumice_core.sv:1517`) |
| PERF_INFO.built | 0 | ro | live | 1 = the counters are built (`pumice_csr.rdl:1139`) | the `PUMICE_PERF_CNT` parameter (`pumice_top.sv:246`) |
| PERF_CYCLES_LO.VAL | 31:0 | ro | live | Cycles between the last two snaps, bits 31:0 (saturates at 2^48-1) (`pumice_csr.rdl:1146`) | `w_perf` (`pumice_top.sv:249`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_CYCLES_HI.VAL | 15:0 | ro | live | Cycles between the last two snaps, bits 47:32 (`pumice_csr.rdl:1152`) | `w_perf` (`pumice_top.sv:250`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_CMD_RD.VAL | 31:0 | ro | live | Read columns issued (RD + RDA) (`pumice_csr.rdl:1159`) | `w_perf` (`pumice_top.sv:251`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_CMD_RDA.VAL | 31:0 | ro | live | Read columns with auto-precharge (RDA; also in PERF_CMD_RD) (`pumice_csr.rdl:1165`) | `w_perf` (`pumice_top.sv:252`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_CMD_WR.VAL | 31:0 | ro | live | Write columns issued (WR + WRA) (`pumice_csr.rdl:1171`) | `w_perf` (`pumice_top.sv:253`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_CMD_WRA.VAL | 31:0 | ro | live | Write columns with auto-precharge (WRA; also in PERF_CMD_WR) (`pumice_csr.rdl:1177`) | `w_perf` (`pumice_top.sv:254`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_CMD_ACT.VAL | 31:0 | ro | live | ACTs issued, both command lanes (`pumice_csr.rdl:1183`) | `w_perf` (`pumice_top.sv:255`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_CMD_PRE.VAL | 31:0 | ro | live | Precharges: PRE + PREA + every auto-precharge (RDA, WRA), both lanes (`pumice_csr.rdl:1189`) | `w_perf` (`pumice_top.sv:256`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_ROW_HIT.VAL | 31:0 | ro | live | Read columns whose first command at the pick was the column itself (row open) (`pumice_csr.rdl:1195`) | `w_perf` (`pumice_top.sv:257`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_ROW_EMPTY.VAL | 31:0 | ro | live | Read columns whose first command at the pick was an ACT of their row (bank closed) (`pumice_csr.rdl:1201`) | `w_perf` (`pumice_top.sv:258`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_ROW_CONFLICT.VAL | 31:0 | ro | live | Read columns whose first command at the pick was a PRE of another open row (`pumice_csr.rdl:1207`) | `w_perf` (`pumice_top.sv:259`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_AR_STALL.VAL | 31:0 | ro | live | Cycles with arvalid high and arready low at the core's AXI port (`pumice_csr.rdl:1213`) | `w_perf` (`pumice_top.sv:260`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_RDQ_OCC_SUM_LO.VAL | 31:0 | ro | live | Sum over cycles of the read bursts outstanding (AR handshake to RLAST), bits 31:0 (`pumice_csr.rdl:1219`) | `w_perf` (`pumice_top.sv:261`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_RDQ_OCC_SUM_HI.VAL | 15:0 | ro | live | Same sum, bits 47:32 (`pumice_csr.rdl:1225`) | `w_perf` (`pumice_top.sv:262`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_RDQ_OCC_MAX.VAL | 15:0 | ro | live | Most read bursts outstanding in any cycle (`pumice_csr.rdl:1232`) | `w_perf` (`pumice_top.sv:263`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_RD_LAT_SUM_LO.VAL | 31:0 | ro | live | Sum over cycles of the read bursts with an AR handshake and no R beat yet, bits 31:0 (Little's law: / PERF_RD_LAT_CNT = mean AR-to-first-R cycles) (`pumice_csr.rdl:1239`) | `w_perf` (`pumice_top.sv:264`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_RD_LAT_SUM_HI.VAL | 15:0 | ro | live | Same sum, bits 47:32 (`pumice_csr.rdl:1245`) | `w_perf` (`pumice_top.sv:265`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |
| PERF_RD_LAT_CNT.VAL | 31:0 | ro | live | AR handshakes (`pumice_csr.rdl:1252`) | `w_perf` (`pumice_top.sv:266`), `perf_stat_o` (`pumice_top.sv:525`) from the performance counters (`pumice_core.sv:1536-1550`) |

: Table 16.24: PERF_CTRL to PERF_RD_LAT_CNT (0x300 to 0x34C)


pumice's map has no `PERF_AGE_*` and no `PERF_QDEPTH_*` registers; the
block ends at 0x34C (`pumice_csr.md:134-135`).

## Holes and what MC-063 changed

**The holes rule.** A register is in a controller's map only where the controller builds its feature. A register a controller does not build leaves a hole: its offset stays empty in that map and nothing else is placed there, so an offset means the same register in every controller's map (the Micro Architect, 2026-12-28). No map puts a different register at an offset another map uses.

pumice's holes are the offsets below: each is used by another controller's
map and is empty in pumice's. A read of a hole returns 0 and a write is
dropped, as for any unmapped offset (see "The register interface").

| Offsets | Register in other maps | Maps that have it | Why pumice has none |
|---|---|---|---|
| 0x0C0 | INIT_TIMING2 | scoria, gabbro | DDR3 initialization timing |
| 0x0C4 to 0x0CC | ZQ_CFG, ZQ_INTERVAL, ZQ_STATUS | scoria, gabbro | DDR3 ZQ calibration; pumice's ZQ registers are `CAL_*` |
| 0x0D0 to 0x0DC | WRLVL_CFG, WRLVL_TIMING0 to WRLVL_TIMING2 | scoria, gabbro | DDR3 write leveling |
| 0x0F4, 0x0F8 | WRLVL_STATUS0, WRLVL_STATUS1 | scoria, gabbro | DDR3 write leveling |
| 0x0FC | ZQ_OBS_INTERVAL | scoria, gabbro | DDR3 ZQ calibration |
| 0x198 | REF_STATUS | scoria, gabbro | Refresh status of the DDR3 controllers |
| 0x1D8, 0x1DC | REF_STATS_POSTPONE, REF_STATS_PULLIN | scoria, gabbro | Refresh postpone and pull-in counters of the DDR3 controllers |
| 0x1E0 | STALL_ZQ | scoria | ZQ stall counter of scoria |
| 0x350 to 0x370 | PERF_AGE_RET to PERF_AGE_CYC_H2_0 (9 registers) | granite, gabbro | Age counters of `mc_store_bank_fifo`; pumice builds `mc_store_cam` |
| 0x374 to 0x384 | PERF_QDEPTH_CFG to PERF_QDEPTH_RD_OVER (5 registers) | granite, gabbro | Queue-depth counters of `mc_store_bank_fifo` |
| 0x1A8 | none | none | Empty in every map; scoria's `SCHED_BANK_DIR` was here until MC-063 |

: Table 16.25: Holes in pumice's map

MC-063 moved no pumice register. It added three registers and one field,
and with the field one reset value changed.

| Item | Before MC-063 | After MC-063 |
|---|---|---|
| Register instances in the map | 117 | 120 |
| `SCHED_DIR_RP` | not in pumice's map; 0x194 empty | 0x194, reset 0x00800200 |
| `SCHED_KNOBS` | not in pumice's map; 0x1A0 empty | 0x1A0, reset 0x00070FBD |
| `SCHED_FR_DIR` | not in pumice's map; 0x1A4 empty | 0x1A4, reset 0x20800200 |
| `SCHED_POLICY.dir_mode` | no field at bit 24; read priority fixed by the build | bit 24, rw, reset 1 |
| `SCHED_POLICY` reset | 0x00007000 | 0x01007000 |
| Source of the scheduler register fields | `pumice_csr.rdl` | `mc_sched_csr.rdl` types, instanced in `pumice_csr.rdl` |
| When a pick-knob or read-priority value takes effect | fixed at build | next quiet point (512 idle cycles) after the write |

: Table 16.26: What MC-063 changed in pumice's map

## Fields the characterization host tunes per cell

The reset values follow the Micro Architect's rule that power-up is the
most generic setting; the characterization host then programs the best
setting for a cell and the reset is not changed (`cell_tuning.py:4-8`).
For pumice the host tunes one field group.

| Field | Reset | Per-cell setting | Cells | Source |
|---|---|---|---|---|
| ADDR_MAP.hash_en | 0 | 1 | the `seq`-shape `col_major_bl4`, `col_major_bl8`, `col_major_bl16` and `col_major_bl8_multiid` cells under the `defaults`, `open_page` and `close_page` configs (12 cells) | `cell_tuning.py:96-102` |
| ADDR_MAP.hash_seed | 0 | 0 (`HASH_SEED`) | the hashed cells | `cell_tuning.py:107` |

: Table 16.27: Fields the characterization host tunes per cell on pumice

The direction-register table in the same file applies to granite only
(`cell_tuning.py:52-55`): pumice has the `SCHED_POLICY.dir_mode` field
since MC-063, resets it to read priority, and no pumice cell is tuned. `TEST_CELL_TUNE=0`
or `TEST_HASH_TUNE=0` turns the hash table off (`cell_tuning.py:140-143`).

## Registers ignored in some builds

| Build setting | Registers affected | Behaviour | Source |
|---|---|---|---|
| any build (bank-pick core, pumice's only core) | SCHED_POLICY.order_mode, prio_sub, row_sel, col_sel, access_pref, qos_en; SCHED_WR_WM.wr_high_wm, wr_low_wm; SCHED_KNOBS.fr_* (10 bits); SCHED_FR_DIR | Always inert: read only by the per-entry core | `mc_scheduler_plane.sv:1726-1729`, `pumice_core.sv:530-532` |
| `HAS_MON = 0` (default, `pumice_top.sv:80`; the board build) | MON_CTRL to MON_WATERMARK; MON_ERR_STATUS to MON_CORE_STATS | Configuration fields hold what is written and drive nothing; status fields read 0; the packet writer is idle | `pumice_core.sv:40-43`, the Ocelus plane chapter |
| `PUMICE_PERF_CNT = 0` (default, `pumice_top.sv:73`; the board build) | PERF_CTRL, PERF_CYCLES_LO to PERF_RD_LAT_CNT | Not built: `perf_stat_o` is 0, the snap is unread, `PERF_INFO.built` reads 0 | `pumice_core.sv:1552-1555`, `pumice_top.sv:246` |
| `AGG_DEPTH = 0` (default, `pumice_core.sv:76`; the board build unless `PUMICE_AGG_DEPTH` is defined) | AGG; STORE_STATS_MERGE, STORE_STATS_RD_MERGE | AGG fields unread; both counters read 0 | `pumice_core.sv:323`, `pumice_core.sv:737-753`, `ddr2_char_top.sv:325-328` |
| `HAS_LPDDR2 = 0` (the Nexys A7 board top, `ddr2_char_top.sv:348-352`; the core default is 1, `pumice_core.sv:106`) | CAL_CTRL, CAL_ZQ_INTERVAL, CAL_ZQ_TIMING, CAL_TRAIN_TIMING, CAL_MRR32_DATA, CAL_MRR40_DATA, CAL_STATUS | Neither the ZQ engine nor the DQ-calibration engine is built (`pumice_core.sv:1366-1367`); the ZQ overdue status is 0 (`mc_training_plane.sv:150`) | `mc_training_plane.sv:121`, `mc_training_plane.sv:158` |
| `RESTART_QUIESCE = 0` (default `CFG_RESTART_QUIESCE`, `pumice_core.sv:209`, `pumice_top.sv:58`; not set by the board chain) | CTRL.restart_quiesce_en | The core's quiesce counters are not built and the latched enable is 0 | `pumice_core.sv:1000-1004` |
| `CLOSE_ON_DRAIN = 0` (default `CFG_CLOSE_ON_DRAIN` 1, `pumice_top.sv:57`) | SCHED_KNOBS.close_on_drain | The top ANDs the bit with the build parameter, so the knob reaches the core as 0 | `pumice_top.sv:588` |
| `DUAL_ISSUE = 0` (default 1, `pumice_core.sv:200`; the board builds it out only with `PUMICE_DUAL_ISSUE=0`, `ddr2_char_top.sv:376-380`) | SCHED_POLICY.dual_issue | The row lane is not built | `pumice_core.sv:621-624` |
| `FAST_RD_RELEASE = 0` or `FAST_REARM_SPAN = 0` (both default 1, `pumice_core.sv:184-185`) | SCHED_POLICY.fast_rd_release, fast_rearm_span | The fast release, or its span re-arm, is not built | `pumice_core.sv:1101-1102` |
| memory type DDR2 (`PHY_TIMING.memtype` 0) | LP_MR1_OP to LP_MR3_OP; REF_CTRL.mode 2; REF_TIMING_PB | LPDDR2 operands and per-bank refresh are for LPDDR2 only; `REF_CTRL.perbank_supported` reads 0 | `pumice_top.sv:342-345` |

: Table 16.28: Registers ignored in some builds

In the `HAS_LPDDR2 = 0` build the training plane ties the ZQ status off
(`zq_busy_o`, `zq_overdue_o`, `zqcs_total_o` are 0,
`mc_training_plane.sv:149-151`) and ties the DQ-calibration engine's busy,
done, error and both MRR data words to 0 (`mc_training_plane.sv:191-202`).
The LPDDR2 registers and the LPDDR2 engines behind them are simulated
only; board work on LPDDR2 waits for an LPDDR board.

## Open questions and stale comments

1. The false-path pattern names `INIT_TUNING` (`ddr2_char_top.xdc:313`),
   which is read by nothing (`pumice_top.sv` has no reference), so that
   term covers no real path. Harmless.
2. Fields that are stored and read by nothing: `CTRL.init_start`,
   `CTRL.pwr_req_low_power`, `CTRL.pwr_req_dpd`, `CTRL.pwr_req_active`,
   `CTRL.pwr_req_self_refresh`, `CTRL.soft_reset`, `TIMINGS_CL_CWL_WR.CL`,
   `.CWL`, `.tRFCpb`, `PASR_BANK_MASK_RANK0`, `PASR_SEG_MASK_RANK0`,
   `INIT_TUNING.zq_retries` and `.init_timeout_ms`. Status fields with no
   driver, which read 0: `STATUS.init_error`, `.power_state`,
   `.pasr_active`, `.init_step_dbg`, `.version_match`, `STATUS_HISTORY`,
   `TEMP_DERATE_RANK0.temp_class`. The RDL says so for `init_start` and
   `soft_reset` only. The init state exists in the core
   (`pumice_core.sv:1038`) and is not wired to `init_step_dbg`. Software
   that writes or reads any of these fields gets no effect and no
   information.
3. `pumice_csr.rdl:249-255`, the `DFI_PHASE.gear_ratio` description, says
   the Nexys A7 PHY has 4 phases and the field "reads 2". The board top
   builds `DFI_RATE` 2 (`ddr2_char_top.sv:245`), so the field reads 1.
   Stale text.
4. `ID.n_phases` is a constant 2 and `ID.memtype` a constant 0
   (`pumice_csr.rdl:1279-1282`). Neither follows the build's `DFI_RATE` or
   the programmed memory type. Software must use `DFI_PHASE.gear_ratio` and
   `PHY_TIMING.memtype`.
5. The RDL names three files or modules that do not exist in the tree:
   `addr_mapper.sv` (`pumice_csr.rdl:428`; the module is
   `mc_addr_mapper`), `pumice_page_policy.sv` (`pumice_csr.rdl:519`,
   `:773`; the module is `mc_page_policy`), and
   `pumice_scheduler_plane` (`pumice_csr.rdl:394`; the module is
   `mc_scheduler_plane`). Stale names.
6. `SCHED_POLICY.age_thresh` is described in the shared RDL, for the
   per-entry core, as the age above which a reference is boosted in
   `order_mode` 3, "inert on BANK_PICK" (`mc_sched_csr.rdl:123`). In pumice
   it is wired to the storage-plane's two record CAMs (`pumice_top.sv:502`,
   `pumice_core.sv:908`, `mc_store_cam.sv:340`, `:437`), which form a
   per-record age-exceeded flag from it whatever `order_mode` holds
   (`mc_rec_wr_cam.sv:733-734`, `mc_rec_rd_cam.sv:594-595`). The shared
   text does not describe that use.
7. The `SCHED_BANK_CNT` description says all lanes read 0 "on a build
   without HEAD_REC_STORE" (`pumice_csr.rdl:913-914`). pumice refuses to
   elaborate without that store (`pumice_core.sv:533-535`), so the clause
   describes a build that cannot exist.
8. `CAL_STATUS` is described as cleared by soft reset (`pumice_csr.rdl:608`), and
   `CTRL.soft_reset` is unwired. The only reset of the calibration status
   is `aresetn`. Stale RDL text.
