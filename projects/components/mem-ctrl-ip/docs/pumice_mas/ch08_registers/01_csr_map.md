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
fixes of 2026-12-27 applied). Where the RDL text and the
RTL wiring disagree, this chapter follows the RTL and says so in the field's
row. A meaning that begins "RDL:" is what the register description says
about a field that the RTL does not use.

The register block is generated code, committed under
`research-ip/pumice-ddr2-lpddr2/regs/generated/`. The committed register map
agrees with the RDL at this commit: all 117 register instances (101
registers and 16 array elements) match on address, field bits and reset
value.

## Source files and citation keys

Citations are `file:line`. The short file names are in Table 16.1. Paths are
relative to `projects/components/mem-ctrl-ip/` unless they start with
`projects/`, which means relative to the repository root.

| Citation key | Path |
|---|---|
| `pumice_csr.rdl` | `research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl` |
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
`u_csr` in `pumice_top` (`pumice_top.sv:349-366`). `pumice_top_geared`
wraps `pumice_top` and passes the register interface straight through
(`pumice_top_geared.sv:150-161`, `:452-463`). The interface is the PeakRDL
passthrough ("cpuif"), not a bus protocol: request, write flag, byte
address, write data, write bit-enables, two stall outputs, and read and
write acknowledges (`pumice_top.sv:105-116`). The address is 12 bits, a
4 KB window (`pumice_csr.sv:10`, `pumice_top.sv:100`). Every register is 32
bits wide.

The block never stalls and never signals an error:

- both stall outputs are constant 0 (`pumice_csr.sv:59-60`);
- a write is acknowledged in its request cycle and `s_cpuif_wr_err` is a
  constant 0 (`pumice_csr.sv:4060`, `pumice_csr.sv:4062`);
- a read is acknowledged in its request cycle and the read error is only
  ever assigned 0 (`pumice_csr.sv:4366-4367`, `pumice_csr.sv:4373-4375`).

A read of an unmapped offset returns 0, because the read data is the OR of
the per-register readback terms and no term matches
(`pumice_csr.sv:4369-4370`). A write to an unmapped offset is dropped.

On the Nexys A7 characterization rig the host reaches the cpuif through
this chain:

- the UART host drives an AXI4-Lite crossbar, `u_bridge`
  (`ddr2_char_harness.sv:328`);
- its `ddr2_apb` slave is an APB window at base 0x0000_0000, 4 KB
  (`bridge_ddr2_char_axil.toml:10`, `bridge_ddr2_char_axil.toml:130-140`);
- `apb4_to_peakrdl` (`u_csr_shim`, `ddr2_char_macro.sv:508-532`) converts
  APB to the cpuif, and the macro connects it to `pumice_top_geared`
  (`ddr2_char_macro.sv:589-601`). The harness ties the shim's `pclk` to
  `aclk` (`ddr2_char_harness.sv:788`), so on the rig the APB side and the
  register block run on one clock.

A register's absolute address on the rig is therefore its offset. Registers
are addressed by name in this repository, through `pumice_csr_regmap.py`;
the offsets in this chapter are taken from the generated map
(`pumice_csr.md:17-133`).

### Clock

`u_csr` runs on `aclk` (`pumice_top.sv:350`), the controller clock: the
clock of the axi4-plane, the storage-plane, the scheduler plane, the init plane and the
training plane. Every CSR output enters the core in `aclk`. On the rig the
DFI clock input is tied to the controller clock (`ddr2_char_macro.sv:587`).

### Reset

`u_csr` takes `rst = ~aresetn` (`pumice_top.sv:351`). The generated storage
resets synchronously on `rst` (`always_ff @(posedge clk)` with `if(rst)`,
`pumice_csr.sv:1343-1345`). Every read-write field returns to the reset
value in its table below. Read-only fields with `hw = w` have no storage: a
read returns the live signal in the cycle of the read
(`pumice_csr.sv:4084`, the `STATUS.init_done` readback), so they have no
reset value of their own and the tables show "live". Read-only constants
(`hw = na`) always read their declared value.

There is no software reset. `CTRL.soft_reset` exists in the map and drives
nothing (the CTRL table).

### The status default

`pumice_top` builds the read-only side in one `always_comb`. Its first
statement sets every member of `hwif_in` to 0 (`pumice_top.sv:235`); the
statements after it assign the fields that have a source
(`pumice_top.sv:236-346`). A read-only field with no assignment therefore
reads 0. Those fields are marked "unwired, reads 0" in the tables.

### Glue between the register block and the core

Most fields go straight from `hwif_out` to a `pumice_core` port. Four
pieces of logic sit in between, all in `pumice_top`:

- **Memory type decode.** `PHY_TIMING.memtype` (1 bit) becomes the family
  enumeration: 0 is DDR2, 1 is LPDDR2 (`pumice_top.sv:374-375`).
- **Page-policy override decode.** `REFRESH_TUNING.page_policy_or` uses a
  software encoding (0 = build default, 1 = open, 2 = close, 3 = build
  default) and is translated to the core's enumeration; the build default
  is open page (`pumice_top.sv:381-390`).
- **tRTW floor.** The core receives the larger of `TIMINGS_RTP_RTW.tRTW`
  and `t_rddata_en + RD_EN_CYC - t_phy_wrlat`, where `RD_EN_CYC` is
  `(DRAM_BL + DFI_RATE - 1) / DFI_RATE` (`pumice_top.sv:419-435`). The sum
  is formed in 9 bits and the floor is clamped to the range 0 to 255: it is
  0 when `t_phy_wrlat` is at or above `t_rddata_en + RD_EN_CYC`
  (`pumice_top.sv:424-432`). The floor
  keeps a write off the data bus while pumice's own read window is open. It
  does not cover read-path delay added outside the controller
  (`pumice_top.sv:411-418`).
- **Ocelus configuration.** The `MON_*` fields are packed into one
  `mc_mon_cfg_t` struct (`pumice_top.sv:207-228`).

### The configuration-CSR false-path rule

The rig's constraints declare the configuration registers false paths from
their PeakRDL field storage, by the Micro Architect's ruling of 2026-11-08
(`ddr2_char_top.xdc:307-308`). The contract the rule relies on: software
writes these registers before traffic, with the controller idle, and never
while DRAM commands are queued or in flight (`ddr2_char_top.xdc:292-305`).

The pattern names these registers (`ddr2_char_top.xdc:308`): every
`TIMINGS_*`, `DFI_PHASE`, `PHY_TIMING`, `REFRESH_TUNING`, `ADDR_MAP`,
`INIT_TUNING`, `INIT_TIMING0`, `INIT_TIMING1`, `CAL_ZQ_INTERVAL`,
`CAL_ZQ_TIMING`, `CAL_TRAIN_TIMING`, `SCHED_POLICY`, `SCHED_WR_WM`,
`SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`, `AGG`,
`PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG`, `REF_CTRL`, `REF_TIMING_PB`, `MR0` to
`MR3`, `LP_MR1_OP` to `LP_MR3_OP`, `MON_LATENCY_THRESH`, `MON_ROUTE`,
`MON_CORE_EV` and the four `MON_*_ADDR` windows. An older, narrower rule covers `ADDR_MAP.bank_lsb` as well
(`ddr2_char_top.xdc:262`).

Deliberately left timed (`ddr2_char_top.xdc:302-305`): `CTRL`, `CAL_CTRL`,
`MON_CTRL`, `MON_WATERMARK`, and every status and statistics register.
`PERF_CTRL` is not in the pattern either, so the snap pulse is timed.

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
last column is the line of the register in `pumice_csr.rdl`.

| Offset | Name | Purpose | Drives or reads | RDL |
|---|---|---|---|---|
| 0x000 | CTRL | init restart, restart quiesce; unwired init, power and soft-reset requests | init plane (two fields) | `:93` |
| 0x004 | STATUS | init done; other status fields read 0 | init plane | `:144` |
| 0x008 | STATUS_HISTORY | declared power-state history; reads 0 | none | `:155` |
| 0x010 | TIMINGS_RC_RCD_RP_RAS | tRC, tRCD, tRP, tRAS | scheduler plane | `:181` |
| 0x014 | TIMINGS_RFC_REFI | tRFC, tREFI | scheduler plane (refresh) | `:193` |
| 0x018 | TIMINGS_RRD_FAW_WTR_CCD | tRRD, tFAW, tWTR, tCCD | scheduler plane | `:204` |
| 0x01C | TIMINGS_CL_CWL_WR | tWR live; CL, CWL, tRFCpb unwired | scheduler plane (one field) | `:215` |
| 0x020 | MR0 | DDR2 MR0 value for init | init plane | `:338` |
| 0x024 | MR1 | DDR2 EMR1 value | init plane | `:347` |
| 0x028 | MR2 | DDR2 EMR2 value | init plane | `:356` |
| 0x02C | MR3 | DDR2 EMR3 value | init plane | `:365` |
| 0x030 | PASR_BANK_MASK_RANK0 | declared LPDDR2 PASR bank mask | none | `:378` |
| 0x034 | PASR_SEG_MASK_RANK0 | declared LPDDR2 PASR segment mask | none | `:387` |
| 0x038 | TEMP_DERATE_RANK0 | declared LPDDR2 temperature class; reads 0 | none | `:400` |
| 0x040 | SCHED_TUNING | retired; every bit reserved | none | `:412` |
| 0x048 | REFRESH_TUNING | static page-policy override | scheduler plane | `:434` |
| 0x04C | ADDR_MAP | bank position and bank hash | axi4-plane | `:491` |
| 0x050 | INIT_TUNING | declared ZQ retries and init timeout | none | `:502` |
| 0x054 | TIMINGS_RTP_RTW | tRTP, tRTW | scheduler plane; tRTW through the floor | `:227` |
| 0x058 | INIT_TIMING0 | init settle and DLL-lock waits | init plane | `:512` |
| 0x05C | INIT_TIMING1 | init tMRD, tRP, tRFC waits | init plane | `:524` |
| 0x060 | DFI_PHASE | command sub-phases, burst length, build gear (read-only) | DFI plane, core | `:290` |
| 0x064 | PHY_TIMING | write and read data timing, memory type, refresh burst | DFI plane, top glue, scheduler plane | `:320` |
| 0x068 | SCHED_POLICY | dual issue, fast read release; six inert fields; age threshold | scheduler plane, storage-plane | `:745` |
| 0x06C | SCHED_WR_WM | write batch bound; two inert watermarks | scheduler plane | `:797` |
| 0x070 | PAGE_POLICY_CFG | runtime page-policy mode | scheduler plane | `:818` |
| 0x074 | PAGE_TIMEOUT_CFG | page idle timeout | scheduler plane | `:829` |
| 0x078 | TIMINGS_RP_AP | tRP after an auto-precharge, per column kind | scheduler plane | `:248` |
| 0x07C | AGG | aggregation CAM controls | axi4-plane | `:1390` |
| 0x080-0x09C | OBS_ROW_HIT[8] | row hits per bank | scheduler plane | `:553` |
| 0x0A0 | CAL_CTRL | ZQ enables, DQ-calibration start and abort | training plane | `:572` |
| 0x0A4 | CAL_ZQ_INTERVAL | ZQ calibration interval | training plane | `:580` |
| 0x0A8 | CAL_ZQ_TIMING | ZQ post-grant holds | training plane | `:589` |
| 0x0AC | CAL_TRAIN_TIMING | mode-register read spacing and timeout | training plane | `:598` |
| 0x0B0-0x0BC | CAL_MRR32_DATA[4] | captured MR32 read data | training plane | `:608` |
| 0x0E0-0x0EC | CAL_MRR40_DATA[4] | captured MR40 read data | training plane | `:618` |
| 0x0F0 | CAL_STATUS | calibration and ZQ status | training plane | `:632` |
| 0x140 | REF_CTRL | refresh mode, postpone and pull-in limits | scheduler plane (refresh) | `:881` |
| 0x144 | REF_TIMING_PB | per-bank refresh timing | scheduler plane (refresh) | `:891` |
| 0x148 | PAGE_STATS_HIT | column commands issued | scheduler plane | `:917` |
| 0x14C | PAGE_STATS_MISS | columns that needed PRE and ACT | scheduler plane | `:922` |
| 0x150 | PAGE_STATS_EMPTY | columns that needed ACT only | scheduler plane | `:927` |
| 0x154 | SCHED_STATS_ACT | ACT commands | scheduler plane | `:932` |
| 0x158 | SCHED_STATS_PRE | PRE and PREA commands | scheduler plane | `:937` |
| 0x15C | REF_STATS_REF | refresh commands | scheduler plane | `:942` |
| 0x160 | STALL_BP | stall cycles: DFI back-pressure | scheduler plane | `:966` |
| 0x164 | STALL_REFRESH | stall cycles: refresh | scheduler plane | `:971` |
| 0x168 | STALL_TURNAROUND | stall cycles: bus turnaround | scheduler plane | `:976` |
| 0x16C | STALL_TCCD | stall cycles: column spacing | scheduler plane | `:981` |
| 0x170 | STALL_ACTLIMIT | stall cycles: tFAW or tRRD | scheduler plane | `:986` |
| 0x174 | STALL_BANKTIMER | stall cycles: per-bank timer | scheduler plane | `:991` |
| 0x178 | STALL_NOREQ | cycles with nothing pending | scheduler plane | `:996` |
| 0x17C | REF_STATS_REF_BUSY | refresh commands issued with work pending | scheduler plane | `:1002` |
| 0x180 | LP_MR1_OP | LPDDR2 MR1 operand | init plane | `:1214` |
| 0x184 | LP_MR2_OP | LPDDR2 MR2 operand | init plane | `:1222` |
| 0x188 | LP_MR3_OP | LPDDR2 MR3 operand | init plane | `:1230` |
| 0x18C | STORE_STATS_MERGE | AWs that joined an aggregation entry | core counter | `:1014` |
| 0x190 | STORE_STATS_RD_MERGE | ARs that joined an aggregation entry | core counter | `:1028` |
| 0x1AC | SCHED_FAIR_CFG | row-hit streak cap | scheduler plane | `:1112` |
| 0x1B0 | SCHED_BANK_CNT_RD0 | read CAM entries per bank, 4 banks | storage-plane | `:1050` |
| 0x1B4 | SCHED_BANK_CNT_RD1 | read CAM entries per bank, 4 banks | storage-plane | `:1051` |
| 0x1B8 | SCHED_BANK_CNT_RD2 | read CAM entries per bank, 4 banks | storage-plane | `:1052` |
| 0x1BC | SCHED_BANK_CNT_RD3 | read CAM entries per bank, 4 banks | storage-plane | `:1053` |
| 0x1C0 | SCHED_BANK_CNT_WR0 | write CAM entries per bank, 4 banks | storage-plane | `:1054` |
| 0x1C4 | SCHED_BANK_CNT_WR1 | write CAM entries per bank, 4 banks | storage-plane | `:1055` |
| 0x1C8 | SCHED_BANK_CNT_WR2 | write CAM entries per bank, 4 banks | storage-plane | `:1056` |
| 0x1CC | SCHED_BANK_CNT_WR3 | write CAM entries per bank, 4 banks | storage-plane | `:1057` |
| 0x1D0 | SCHED_DIR_ADAPT | adaptive read / write direction switch | scheduler plane | `:1083` |
| 0x1D4 | SCHED_DIR_STARVE | direction starvation bound | scheduler plane | `:1091` |
| 0x200 | MON_CTRL | Ocelus source enables, packet classes, timeout | Ocelus plane | `:1135` |
| 0x204 | MON_LATENCY_THRESH | Ocelus latency threshold | Ocelus plane | `:1141` |
| 0x208 | MON_ROUTE | Ocelus packet mask and error routing | Ocelus plane | `:1150` |
| 0x20C | MON_CORE_EV | Ocelus internal-event enables, active threshold | Ocelus plane | `:1159` |
| 0x210 | MON_BASE_ADDR | trace window base | Ocelus plane | `:1161` |
| 0x214 | MON_LIMIT_ADDR | trace window limit | Ocelus plane | `:1162` |
| 0x218 | MON_ERR_BASE_ADDR | error window base | Ocelus plane | `:1163` |
| 0x21C | MON_ERR_LIMIT_ADDR | error window limit | Ocelus plane | `:1164` |
| 0x220 | MON_WATERMARK | flush watermarks | Ocelus plane | `:1171` |
| 0x224 | MON_ERR_STATUS | error records landed, events dropped | Ocelus plane | `:1179` |
| 0x228 | MON_RD_STATS | read monitor counts | Ocelus plane | `:1185` |
| 0x22C | MON_WR_STATS | write monitor counts | Ocelus plane | `:1191` |
| 0x230 | MON_CORE_STATS | internal-event error count | Ocelus plane | `:1197` |
| 0x300 | PERF_CTRL | snap pulse | performance counters | `:1254` |
| 0x304 | PERF_INFO | whether the counters are built | build parameter | `:1261` |
| 0x308 | PERF_CYCLES_LO | window length, bits 31:0 | performance counters | `:1267` |
| 0x30C | PERF_CYCLES_HI | window length, bits 47:32 | performance counters | `:1274` |
| 0x310 | PERF_CMD_RD | RD and RDA commands | performance counters | `:1280` |
| 0x314 | PERF_CMD_RDA | RDA commands | performance counters | `:1286` |
| 0x318 | PERF_CMD_WR | WR and WRA commands | performance counters | `:1292` |
| 0x31C | PERF_CMD_WRA | WRA commands | performance counters | `:1298` |
| 0x320 | PERF_CMD_ACT | ACT commands | performance counters | `:1304` |
| 0x324 | PERF_CMD_PRE | precharges of every kind | performance counters | `:1310` |
| 0x328 | PERF_ROW_HIT | read columns on an open row | performance counters | `:1316` |
| 0x32C | PERF_ROW_EMPTY | read columns that needed an ACT | performance counters | `:1322` |
| 0x330 | PERF_ROW_CONFLICT | read columns that needed a precharge | performance counters | `:1328` |
| 0x334 | PERF_AR_STALL | cycles AR was stalled | performance counters | `:1334` |
| 0x338 | PERF_RDQ_OCC_SUM_LO | sum of reads outstanding, bits 31:0 | performance counters | `:1340` |
| 0x33C | PERF_RDQ_OCC_SUM_HI | sum of reads outstanding, bits 47:32 | performance counters | `:1347` |
| 0x340 | PERF_RDQ_OCC_MAX | most reads outstanding | performance counters | `:1354` |
| 0x344 | PERF_RD_LAT_SUM_LO | sum of reads with no R beat, bits 31:0 | performance counters | `:1360` |
| 0x348 | PERF_RD_LAT_SUM_HI | sum of reads with no R beat, bits 47:32 | performance counters | `:1367` |
| 0x34C | PERF_RD_LAT_CNT | AR handshakes | performance counters | `:1373` |
| 0xFF0 | ID | constant identity word | none (constant) | `:1404` |
| 0xFF4 | BUILD | constant build word, reads 0 | none (constant) | `:1409` |

: Table 16.2: pumice_csr register summary (offsets from pumice_csr.md:17-133)

The map keeps the addresses used across the controller family, so one host
program reads every controller of the family by name. A feature pumice does
not use is a hole or an unwired register, not a moved one. The map occupies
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
| CTRL.init_start | 0 | rw | 0 | RDL: not wired in pumice. Stores the written value only; init runs from reset without it (`pumice_csr.rdl:37`) | unwired |
| CTRL.init_force_restart | 1 | rw | 0 | Re-run the init sequence. A stored level, not self-clearing: software writes 1, then 0 before the next restart. The core's quiesce latch uses its rising edge (`pumice_core.sv:1075-1076`) (`pumice_csr.rdl:42`) | `init_restart_i` (`pumice_top.sv:579`) to the init plane (`pumice_core.sv:1108`) |
| CTRL.pwr_req_low_power | 4 | rw | 0 | RDL: request power-down state. Drives nothing (`pumice_csr.rdl:52`) | unwired |
| CTRL.pwr_req_dpd | 5 | rw | 0 | RDL: request deep power-down (LPDDR2). Drives nothing (`pumice_csr.rdl:57`) | unwired |
| CTRL.pwr_req_active | 6 | rw | 0 | RDL: request return to active. Drives nothing (`pumice_csr.rdl:62`) | unwired |
| CTRL.pwr_req_self_refresh | 7 | rw | 0 | RDL: request self-refresh. Drives nothing (`pumice_csr.rdl:67`) | unwired |
| CTRL.restart_quiesce_en | 8 | rw | 0 | 1 = a restart first quiesces: init done drops, open banks close, issued reads return and committed writes drain, then init re-runs. Sampled at the restart edge. Acts only in a `RESTART_QUIESCE` = 1 build (default 0, `pumice_core.sv:314`); 0 = restart at once, so restart only an idle controller (`pumice_csr.rdl:81`) | `restart_quiesce_en_i` (`pumice_top.sv:580`) to the init plane (`pumice_core.sv:1110`) and, in a `RESTART_QUIESCE` build, latched at the restart edge for the scheduler plane (`pumice_core.sv:1076`, `:1194`) |
| CTRL.soft_reset | 31 | rw | 0 | RDL: not wired in pumice; a write resets nothing. Stores the written value, not self-clearing (`pumice_csr.rdl:91`) | unwired |

: Table 16.3: CTRL (0x000)


Three CTRL fields carry the PeakRDL `swmod` property in the RDL
(`init_start`, `init_force_restart`, `soft_reset`). `pumice_top` reads only
the stored value of `init_force_restart` and does not use any `swmod`
strobe (`pumice_top.sv:579`).

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| STATUS.init_done | 0 | ro | live | 1 once the init sequence has completed (`pumice_csr.rdl:102`) | `init_done_o` (`pumice_top.sv:342`, `:596`) from the init plane (`pumice_core.sv:1118`) |
| STATUS.init_error | 1 | ro | live | RDL: init error (`pumice_csr.rdl:107`) | unwired, reads 0 (`pumice_top.sv:235`) |
| STATUS.power_state | 7:4 | ro | live | RDL: power-state FSM state. pumice has no such FSM output (`pumice_csr.rdl:117`) | unwired, reads 0 (`pumice_top.sv:235`) |
| STATUS.pasr_active | 8 | ro | live | RDL: LPDDR2 PASR mask non-zero (`pumice_csr.rdl:122`) | unwired, reads 0 (`pumice_top.sv:235`) |
| STATUS.init_step_dbg | 23:16 | ro | live | RDL: current init step. The init state exists in the core as `w_ev_init_state` (`pumice_core.sv:1119`) but goes only to the Ocelus plane (`pumice_csr.rdl:132`) | unwired, reads 0 (`pumice_top.sv:235`) |
| STATUS.version_match | 31 | ro | live | RDL: build matches expected version (`pumice_csr.rdl:142`) | unwired, reads 0 (`pumice_top.sv:235`) |
| STATUS_HISTORY.history | 31:0 | ro | live | RDL: 8 x 4-bit power-state history (`pumice_csr.rdl:153`) | unwired, reads 0 (`pumice_top.sv:235`) |

: Table 16.4: STATUS (0x004) and STATUS_HISTORY (0x008)


| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| ID.version | 7:0 | ro const | 0x01 | Build version, a constant (`pumice_csr.rdl:1399`) | none (constant) |
| ID.memtype | 15:8 | ro const | 0x00 | Declared 0 = DDR2. A constant: it does not follow `PHY_TIMING.memtype` (`pumice_csr.rdl:1400`) | none (constant) |
| ID.n_phases | 23:16 | ro const | 0x02 | Declared "gear ratio (1, 2 or 4)". A constant 2 on every build; `DFI_PHASE.gear_ratio` is the live build gear (`pumice_csr.rdl:1401`) | none (constant) |
| ID.module_id | 31:24 | ro const | 0xD2 | Fixed module identifier (`pumice_csr.rdl:1402`) | none (constant) |
| BUILD.VAL | 31:0 | ro const | 0 | Declared build hash; a constant 0 (`pumice_csr.rdl:1408`) | none (constant) |

: Table 16.5: ID (0xFF0) and BUILD (0xFF4)


### Address map and hash

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| ADDR_MAP.bank_lsb | 4:0 | rw | 10 | Position of the bank field in the device-word address; the column fills below and above it. 10 = `COL_WIDTH`, row-major (`pumice_csr.rdl:473`) | `bank_lsb_i` (`pumice_top.sv:540`) to the axi4-plane (`pumice_core.sv:892`) |
| ADDR_MAP.hash_en | 8 | rw | 0 | 1 = bank = bank XOR fold(row) XOR hash_seed (`pumice_csr.rdl:480`) | `hash_en_i` (`pumice_top.sv:541`) to the axi4-plane (`pumice_core.sv:893`) |
| ADDR_MAP.hash_seed | 23:16 | rw | 0 | Hash seed; the low bank-width bits are used (`pumice_csr.rdl:487`) | `hash_seed_i` (`pumice_top.sv:542`) to the axi4-plane (`pumice_core.sv:894`) |

: Table 16.6: ADDR_MAP (0x04C)


### Scheduler policy

pumice has one scheduler core, the bank-pick core. Six `SCHED_POLICY`
fields and two `SCHED_WR_WM` fields were read only by the per-entry core
pumice no longer builds; in the bank-pick branch of the scheduler plane
they are in an unused-signal list (`mc_scheduler_plane.sv:1668-1671`,
`pumice_csr.rdl:688`). They stay in the map and hold what is written.

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| SCHED_POLICY.order_mode | 1:0 | rw | 0 | RDL: 0 = build default, 1 = in order, 2 = FR-FCFS, 3 = age threshold. Inert: read only by the retired per-entry core (`pumice_csr.rdl:693`) | `sched_order_mode_i` (`pumice_top.sv:495`) to the scheduler plane (`pumice_core.sv:1331`) |
| SCHED_POLICY.prio_sub | 3:2 | rw | 0 | RDL: priority sub-policy. Inert, as order_mode (`pumice_csr.rdl:698`) | `sched_prio_sub_i` (`pumice_top.sv:502`) to the scheduler plane (`pumice_core.sv:1341`) |
| SCHED_POLICY.row_sel | 5:4 | rw | 0 | RDL: row-arbiter select. Inert, as order_mode (`pumice_csr.rdl:703`) | `sched_row_sel_i` (`pumice_top.sv:496`) to the scheduler plane (`pumice_core.sv:1332`) |
| SCHED_POLICY.col_sel | 7:6 | rw | 0 | RDL: column-arbiter select. Inert, as order_mode (`pumice_csr.rdl:708`) | `sched_col_sel_i` (`pumice_top.sv:497`) to the scheduler plane (`pumice_core.sv:1333`) |
| SCHED_POLICY.access_pref | 9:8 | rw | 0 | RDL: command-class preference. Inert, as order_mode (`pumice_csr.rdl:713`) | `sched_access_pref_i` (`pumice_top.sv:498`) to the scheduler plane (`pumice_core.sv:1334`) |
| SCHED_POLICY.qos_en | 11 | rw | 0 | RDL: 1 = AxQOS in the pick. Inert, as order_mode (`pumice_csr.rdl:720`) | `sched_qos_en_i` (`pumice_top.sv:503`) to the scheduler plane (`pumice_core.sv:1342`) |
| SCHED_POLICY.dual_issue | 12 | rw | 1 | 1 = a ready ACT or PRE may ride the same DFI word as a column, on `DFI_PHASE.row_phase`. Takes effect only on a `DUAL_ISSUE` build, on DDR2, with row_phase different from rd_phase and wr_phase, and one column command per DFI word (`pumice_csr.rdl:725`) | `dual_issue_en_i` (`pumice_top.sv:584`); one term of the effective enable `w_dual_en` (`pumice_core.sv:702-705`) to the scheduler plane (`pumice_core.sv:1187`) |
| SCHED_POLICY.fast_rd_release | 13 | rw | 1 | 1 = after the command line has been idle long enough, commands skip the write-data lead delay until the next WRITE. 0 = the uniform delay. Acts only on a `FAST_RD_RELEASE` build (`pumice_csr.rdl:730`) | `fast_rd_en_i` (`pumice_top.sv:585`) to the scheduler plane (`pumice_core.sv:1188`) |
| SCHED_POLICY.fast_rearm_span | 14 | rw | 1 | How the fast release re-arms after a WRITE. 0 = after a full idle run. 1 = as soon as every spacing started by an earlier delayed command has expired and the line is empty. Acts only on a `FAST_REARM_SPAN` build with fast_rd_release set (`pumice_csr.rdl:735`) | `fast_rearm_span_i` (`pumice_top.sv:586`) to the scheduler plane (`pumice_core.sv:1189`) |
| SCHED_POLICY.age_thresh | 23:16 | rw | 0 | Age limit of a record, in units of 16 MC cycles; 0 = off (the reset). Each of the storage-plane's two record CAMs (`mc_store_cam.sv:340`, `:437`) sets a valid record's age-exceeded flag once its age reaches 16 x this value, and the flag then holds for as long as the record is valid and this field is non-zero (`mc_rec_wr_cam.sv:733-734`, `mc_rec_rd_cam.sv:594-595`). The RDL ties it to "age_threshold mode" of the inert `order_mode` field; the flag is formed whatever that field holds (`pumice_csr.rdl:741`) | `sched_age_thresh_i` (`pumice_top.sv:504`) to the storage-plane `mc_store_cam` (`pumice_core.sv:989`) |

: Table 16.7: SCHED_POLICY (0x068)


| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| SCHED_WR_WM.wr_high_wm | 7:0 | rw | 2 | RDL: start a write drain at this occupancy. Inert in pumice: unread by the bank-pick branch (`mc_scheduler_plane.sv:1668-1671`) (`pumice_csr.rdl:775`) | `sched_wr_high_wm_i` (`pumice_top.sv:499`) to the scheduler plane (`pumice_core.sv:1335`) |
| SCHED_WR_WM.wr_low_wm | 15:8 | rw | 1 | RDL: stop the drain at this occupancy. Inert, as wr_high_wm (`pumice_csr.rdl:780`) | `sched_wr_low_wm_i` (`pumice_top.sv:501`) to the scheduler plane (`pumice_core.sv:1337`) |
| SCHED_WR_WM.wr_batch_max | 23:16 | rw | 16 | Largest number of consecutive write columns before the pick yields a slot to reads; 0 = unbounded. Goes to the pick core's `dir_batch_max_i` (`mc_scheduler_plane.sv:1628`) (`pumice_csr.rdl:793`) | `sched_wr_batch_max_i` (`pumice_top.sv:500`) to the scheduler plane (`pumice_core.sv:1336`) |

: Table 16.8: SCHED_WR_WM (0x06C)


| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| SCHED_FAIR_CFG.streak_en | 0 | rw | 1 | 1 = the row-hit streak cap is on (`pumice_csr.rdl:1108`) | `fair_en_i` (`pumice_top.sv:531`) to the scheduler plane (`pumice_core.sv:1190`) |
| SCHED_FAIR_CFG.streak_cap | 15:8 | rw | 32 | Consecutive column commands to one (bank, row) after which waiting records of other AXI ids are served as a batch; 0 = off (`pumice_csr.rdl:1110`) | `fair_cap_i` (`pumice_top.sv:532`) to the scheduler plane (`pumice_core.sv:1191`) |
| SCHED_DIR_ADAPT.en | 0 | rw | 1 | 1 = the adaptive read / write direction switch; 0 = the pick core's plain direction register (`pumice_csr.rdl:1074`) | `dir_adapt_en_i` (`pumice_top.sv:533`) to the scheduler plane (`pumice_core.sv:1307`) |
| SCHED_DIR_ADAPT.close_excl | 1 | rw | 0 | 1 = the bus owner closes the other side's row only while it has no column request in any bank (`pumice_csr.rdl:1075`) | `dir_close_excl_i` (`pumice_top.sv:539`) to the scheduler plane (`pumice_core.sv:1313`) |
| SCHED_DIR_ADAPT.close | 7:4 | rw | 0 | Cycles without an own column after which a blocked owner may close a row the other direction holds open; 0 = at once (`pumice_csr.rdl:1077`) | `dir_close_i` (`pumice_top.sv:538`) to the scheduler plane (`pumice_core.sv:1312`) |
| SCHED_DIR_ADAPT.wr_hi | 13:8 | rw | 0 | Write queue depth that forces the writes; 0 = no watermark (`pumice_csr.rdl:1078`) | `dir_wr_hi_i` (`pumice_top.sv:534`) to the scheduler plane (`pumice_core.sv:1308`) |
| SCHED_DIR_ADAPT.wr_lo | 21:16 | rw | 4 | Write queue depth that releases a watermark drain (`pumice_csr.rdl:1080`) | `dir_wr_lo_i` (`pumice_top.sv:535`) to the scheduler plane (`pumice_core.sv:1309`) |
| SCHED_DIR_ADAPT.idle | 31:24 | rw | 32 | Cycles without an own column before the bus may switch (raised to the turnaround time) (`pumice_csr.rdl:1082`) | `dir_idle_i` (`pumice_top.sv:536`) to the scheduler plane (`pumice_core.sv:1310`) |
| SCHED_DIR_STARVE.starve | 11:0 | rw | 128 | Starvation bound in cycles: the waiting direction gets the bus after this long (`pumice_csr.rdl:1089`) | `dir_starve_i` (`pumice_top.sv:537`) to the scheduler plane (`pumice_core.sv:1311`) |

: Table 16.9: SCHED_FAIR_CFG (0x1AC), SCHED_DIR_ADAPT (0x1D0), SCHED_DIR_STARVE (0x1D4)

The resets of `streak_cap`, `SCHED_DIR_ADAPT.en`, `wr_hi`, `wr_lo`, `idle`
and `SCHED_DIR_STARVE.starve` equal `CFG_FAIR_CAP`, `CFG_DIR_ADAPT`,
`CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`, `CFG_DIR_IDLE` and `CFG_DIR_STARVE` of the
scheduler settings file
`research-ip/pumice-ddr2-lpddr2/rtl/includes/pumice_sched_cfg.svh` (32, 1,
0, 4, 32, 128), which also gives the defaults of the matching `pumice_core`
ports (`pumice_core.sv:445-449`, `:487`).
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` checks all six
resets against the file, and with them the resets of
`SCHED_POLICY.fast_rd_release` and `fast_rearm_span` (both 1) against
`CFG_FAST_RD_RELEASE` and `CFG_FAST_REARM_SPAN`. The settings files of every controller
are in the shared scheduler chapter,
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what).


`SCHED_TUNING` (0x040) has no live field: all 32 bits are one reserved
read-only field (`pumice_csr.rdl:412`).

### Aggregation CAM

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| AGG.enable | 0 | rw | 1 | 1 = gather sub-burst transactions in the aggregation CAM (`pumice_csr.rdl:1385`) | `agg_enable_i` (`pumice_top.sv:522`) to the axi4-plane (`pumice_core.sv:904`) |
| AGG.age | 6:1 | rw | 16 | Cycles an entry may wait for members, from its allocation; 0 = never wait (`pumice_csr.rdl:1386`) | `agg_age_i` (`pumice_top.sv:523`) to the axi4-plane (`pumice_core.sv:905`) |
| AGG.bypass_thresh | 11:7 | rw | 0 | An entry waits only while more than this many records of its direction are queued (`pumice_csr.rdl:1387`) | `agg_bypass_thresh_i` (`pumice_top.sv:524`) to the axi4-plane (`pumice_core.sv:906`) |
| AGG.idle | 15:12 | rw | 2 | An entry leaves once its direction's host channel has carried no request for this many cycles; 0 = off (`pumice_csr.rdl:1388`) | `agg_idle_i` (`pumice_top.sv:525`) to the axi4-plane (`pumice_core.sv:907`) |

: Table 16.10: AGG (0x07C)


The four fields reach the axi4-plane in every build, but the plane reads
them only when the aggregation CAM is built, `AGG_DEPTH` above 0
(`pumice_core.sv:428`, `pumice_core.sv:76`). The board build leaves
`AGG_DEPTH` at 0 unless the define `PUMICE_AGG_DEPTH` is set
(`ddr2_char_top.sv:325-328`).

### Page policy

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| REFRESH_TUNING.page_policy_or | 3:2 | rw | 0 | Static page-policy override in the software encoding: 0 = build default (open page), 1 = open, 2 = close, 3 = build default (`pumice_csr.rdl:428`) | decoded to `w_page_policy` (`pumice_top.sv:382-390`), then `page_policy_i` (`pumice_top.sv:492`) to the scheduler plane (`pumice_core.sv:1186`) |
| PAGE_POLICY_CFG.policy_mode | 2:0 | rw | 3 | Runtime page-policy mode: 0 = build default, 1 = static open, 2 = static close, 3 = fixed open (the reset), 4 = drain timeout; 5 to 7 fall through to the build default (`pumice_csr.rdl:806`) | `page_mode_i` (`pumice_top.sv:493`) to the scheduler plane (`pumice_core.sv:1196`) |
| PAGE_TIMEOUT_CFG.tr_init | 7:0 | rw | 0 | Idle MC cycles a row is held open before the background precharge fires; 0 = no idle timer (`pumice_csr.rdl:824`) | `page_tr_init_i` (`pumice_top.sv:494`) to the scheduler plane (`pumice_core.sv:1197`) |

: Table 16.11: REFRESH_TUNING (0x048), PAGE_POLICY_CFG (0x070), PAGE_TIMEOUT_CFG (0x074)


The reset pair is `policy_mode` 3 with `tr_init` 0: fixed open with no idle
timer. The RDL records that this is not plain open page, because the
drain-close logic still closes a row (`pumice_csr.rdl:822-824`).

### JEDEC timings

Every timing is in MC (`aclk`) cycles and is a runtime value; pumice has no
fixed-timing build option.

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| TIMINGS_RC_RCD_RP_RAS.tRC | 7:0 | rw | 60 | tRC in MC cycles (`pumice_csr.rdl:176`) | `t_rc_i` (`pumice_top.sv:548`) to the scheduler plane (`pumice_core.sv:1218`) |
| TIMINGS_RC_RCD_RP_RAS.tRCD | 15:8 | rw | 15 | tRCD in MC cycles (`pumice_csr.rdl:177`) | `t_rcd_i` (`pumice_top.sv:543`) to the scheduler plane (`pumice_core.sv:1213`) |
| TIMINGS_RC_RCD_RP_RAS.tRP | 23:16 | rw | 15 | tRP in MC cycles (`pumice_csr.rdl:178`) | `t_rp_i` (`pumice_top.sv:544`) to the scheduler plane (`pumice_core.sv:1214`) |
| TIMINGS_RC_RCD_RP_RAS.tRAS | 31:24 | rw | 40 | tRAS in MC cycles (`pumice_csr.rdl:179`) | `t_ras_i` (`pumice_top.sv:547`) to the scheduler plane (`pumice_core.sv:1217`) |
| TIMINGS_RFC_REFI.tRFC | 15:0 | rw | 16 | tRFC in MC cycles (`pumice_csr.rdl:190`) | `t_rfc_i` (`pumice_top.sv:560`) to the scheduler plane (`pumice_core.sv:1232`) |
| TIMINGS_RFC_REFI.tREFI | 31:16 | rw | 1950 | tREFI in MC cycles (`pumice_csr.rdl:191`) | `t_refi_i` (`pumice_top.sv:556`) to the scheduler plane (`pumice_core.sv:1230`) |
| TIMINGS_RRD_FAW_WTR_CCD.tRRD | 7:0 | rw | 6 | tRRD in MC cycles (`pumice_csr.rdl:199`) | `t_rrd_i` (`pumice_top.sv:552`) to the scheduler plane (`pumice_core.sv:1222`) |
| TIMINGS_RRD_FAW_WTR_CCD.tFAW | 15:8 | rw | 35 | tFAW in MC cycles: at most 4 ACTs per rank in the window (`pumice_csr.rdl:200`) | `t_faw_i` (`pumice_top.sv:551`) to the scheduler plane (`pumice_core.sv:1221`) |
| TIMINGS_RRD_FAW_WTR_CCD.tWTR | 23:16 | rw | 4 | tWTR in MC cycles (`pumice_csr.rdl:201`) | `t_wtr_i` (`pumice_top.sv:553`) to the scheduler plane (`pumice_core.sv:1223`) |
| TIMINGS_RRD_FAW_WTR_CCD.tCCD | 31:24 | rw | 4 | tCCD in MC cycles (`pumice_csr.rdl:202`) | `t_ccd_i` (`pumice_top.sv:555`); the core raises it to at least `BURST_WORDS` (`pumice_core.sv:678-679`) and passes it to the scheduler plane (`pumice_core.sv:1225`) |
| TIMINGS_CL_CWL_WR.CL | 7:0 | rw | 6 | RDL: CAS latency. Drives nothing; the latency the DRAM uses is programmed through MR0 (`pumice_csr.rdl:210`) | unwired |
| TIMINGS_CL_CWL_WR.CWL | 15:8 | rw | 4 | RDL: CAS write latency. Drives nothing (`pumice_csr.rdl:211`) | unwired |
| TIMINGS_CL_CWL_WR.tWR | 23:16 | rw | 15 | Write recovery in MC cycles, from the end of the burst (`pumice_csr.rdl:212`) | `t_wr_i` (`pumice_top.sv:549`) to the scheduler plane (`pumice_core.sv:1219`) |
| TIMINGS_CL_CWL_WR.tRFCpb | 31:24 | rw | 70 | RDL: LPDDR2 per-bank tRFC. Drives nothing; the live field is `REF_TIMING_PB.trfc_pb` (`pumice_csr.rdl:213`) | unwired |
| TIMINGS_RTP_RTW.tRTP | 7:0 | rw | 4 | Read to precharge in MC cycles (`pumice_csr.rdl:223`) | `t_rtp_i` (`pumice_top.sv:550`) to the scheduler plane (`pumice_core.sv:1220`) |
| TIMINGS_RTP_RTW.tRTW | 15:8 | rw | 6 | Read to write in MC cycles. The value the core uses is never below the tRTW floor (`pumice_csr.rdl:224`) | through the tRTW floor (`pumice_top.sv:419-435`), then `t_rtw_i` (`pumice_top.sv:554`) to the scheduler plane (`pumice_core.sv:1224`) |
| TIMINGS_RP_AP.tRP_AP_RD | 7:0 | rw | 15 | tRP after a read with auto-precharge, in MC cycles to the ACT (`pumice_csr.rdl:244`) | `t_rp_ap_rd_i` (`pumice_top.sv:545`) to the scheduler plane (`pumice_core.sv:1215`) |
| TIMINGS_RP_AP.tRP_AP_WR | 15:8 | rw | 15 | tRP after a write with auto-precharge, in MC cycles to the ACT (`pumice_csr.rdl:245`) | `t_rp_ap_wr_i` (`pumice_top.sv:546`) to the scheduler plane (`pumice_core.sv:1216`) |

: Table 16.12: TIMINGS_* (0x010 to 0x01C, 0x054, 0x078)


### Refresh

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| REF_CTRL.mode | 1:0 | rw | 0 | 0 = build default (all-bank refresh), 1 = all-bank, 2 = per-bank round-robin (LPDDR2) (`pumice_csr.rdl:860`) | `ref_mode_i` (`pumice_top.sv:564`) to the scheduler plane (`pumice_core.sv:1236`) |
| REF_CTRL.postpone_limit | 7:4 | rw | 0 | Most refreshes postponed under demand, 0 to 8; 0 = strict (`pumice_csr.rdl:867`) | `ref_postpone_i` (`pumice_top.sv:562`) to the scheduler plane (`pumice_core.sv:1234`) |
| REF_CTRL.pullin_limit | 11:8 | rw | 0 | Most refreshes pulled in while idle, 0 to 8; 0 = strict (`pumice_csr.rdl:872`) | `ref_pullin_i` (`pumice_top.sv:563`) to the scheduler plane (`pumice_core.sv:1235`) |
| REF_CTRL.perbank_supported | 12 | ro | live | 1 = per-bank refresh is available; software reads it before selecting mode 2 (`pumice_csr.rdl:877`) | 1 when the decoded memory type is LPDDR2 (`pumice_top.sv:345-346`) |
| REF_TIMING_PB.trefi_pb | 15:0 | rw | 0 | Per-bank refresh interval; 0 = derive from tREFI (`pumice_csr.rdl:887`) | `ref_trefi_pb_i` (`pumice_top.sv:565`) to the scheduler plane (`pumice_core.sv:1237`) |
| REF_TIMING_PB.trfc_pb | 23:16 | rw | 0 | Per-bank refresh recovery time (`pumice_csr.rdl:888`) | `ref_trfc_pb_i` (`pumice_top.sv:566`) to the scheduler plane (`pumice_core.sv:1238`) |

: Table 16.13: REF_CTRL (0x140) and REF_TIMING_PB (0x144)


`PHY_TIMING.refresh_burst` also belongs to refresh; it is in the PHY_TIMING
table below. The core's `refi_reload_i` input is tied to 0 in `pumice_top`
(`pumice_top.sv:557-559`); no register drives it.

### Initialization

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| INIT_TIMING0.t_init_wait | 15:0 | rw | 512 | CKE / tINIT settle wait, MC cycles (`pumice_csr.rdl:509`) | `t_init_wait_i` (`pumice_top.sv:567`) to the init plane (`pumice_core.sv:1096`) |
| INIT_TIMING0.t_dll_wait | 31:16 | rw | 256 | DLL lock wait (tDLLK), MC cycles (`pumice_csr.rdl:510`) | `t_dll_wait_i` (`pumice_top.sv:568`) to the init plane (`pumice_core.sv:1097`) |
| INIT_TIMING1.t_mrd_wait | 7:0 | rw | 8 | Wait after a mode-register write (tMRD), MC cycles (`pumice_csr.rdl:519`) | `t_mrd_wait_i` (`pumice_top.sv:569`) to the init plane (`pumice_core.sv:1098`) |
| INIT_TIMING1.t_rp_wait | 15:8 | rw | 8 | Wait after the init precharge (tRP), MC cycles (`pumice_csr.rdl:520`) | `t_rp_wait_i` (`pumice_top.sv:570`) to the init plane (`pumice_core.sv:1099`) |
| INIT_TIMING1.t_rfc_wait | 23:16 | rw | 16 | Wait after an init refresh (tRFC), MC cycles (`pumice_csr.rdl:521`) | `t_rfc_wait_i` (`pumice_top.sv:571`) to the init plane (`pumice_core.sv:1100`) |
| INIT_TUNING.zq_retries | 3:0 | rw | 3 | RDL: ZQ retries. Drives nothing (`pumice_csr.rdl:497`) | unwired |
| INIT_TUNING.init_timeout_ms | 15:8 | rw | 10 | RDL: init timeout in ms. Drives nothing (`pumice_csr.rdl:499`) | unwired |

: Table 16.14: INIT_TIMING0 (0x058), INIT_TIMING1 (0x05C), INIT_TUNING (0x050)


The init waits, the four DDR2 mode-register values and the restart level
are also connected to ports of the scheduler plane (`pumice_core.sv:1239-1248`).
pumice builds that plane with `HAS_INIT_SEQUENCER` 0 (`pumice_core.sv:1142`),
and in that build the plane lists those inputs as unused
(`mc_scheduler_plane.sv:771-773`). The init plane is their only reader.

### Mode registers

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| MR0.VAL | 15:0 | rw | 0x0433 | DDR2 MR0 value for the init sequence. Reset 0x0433: burst length 8, CAS latency 3, write recovery 3 (`pumice_csr.rdl:335`) | `mr0_i` (`pumice_top.sv:572`) to the init plane (`pumice_core.sv:1101`) |
| MR1.VAL | 15:0 | rw | 0x0000 | DDR2 EMR1 value (`pumice_csr.rdl:344`) | `mr1_i` (`pumice_top.sv:573`) to the init plane (`pumice_core.sv:1102`) |
| MR2.VAL | 15:0 | rw | 0x0000 | DDR2 EMR2 value (`pumice_csr.rdl:353`) | `mr2_i` (`pumice_top.sv:574`) to the init plane (`pumice_core.sv:1103`) |
| MR3.VAL | 15:0 | rw | 0x0000 | DDR2 EMR3 value (`pumice_csr.rdl:362`) | `mr3_i` (`pumice_top.sv:575`) to the init plane (`pumice_core.sv:1104`) |
| LP_MR1_OP.VAL | 7:0 | rw | 0x23 | LPDDR2 MR1 operand (`pumice_csr.rdl:1212`) | `lp_mr1_op_i` (`pumice_top.sv:576`) to the init plane (`pumice_core.sv:1105`) |
| LP_MR2_OP.VAL | 7:0 | rw | 0x01 | LPDDR2 MR2 operand (`pumice_csr.rdl:1220`) | `lp_mr2_op_i` (`pumice_top.sv:577`) to the init plane (`pumice_core.sv:1106`) |
| LP_MR3_OP.VAL | 7:0 | rw | 0x02 | LPDDR2 MR3 operand (`pumice_csr.rdl:1228`) | `lp_mr3_op_i` (`pumice_top.sv:578`) to the init plane (`pumice_core.sv:1107`) |

: Table 16.15: MR0 to MR3 (0x020 to 0x02C) and LP_MR1_OP to LP_MR3_OP (0x180 to 0x188)


### DFI phase, burst and latency

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| DFI_PHASE.rd_phase | 2:0 | rw | 0 | DFI sub-phase that carries a READ command (`pumice_csr.rdl:261`) | `rd_phase_i` (`pumice_top.sv:581`) to the DFI plane (`pumice_core.sv:1489`) |
| DFI_PHASE.wr_phase | 6:4 | rw | 0 | DFI sub-phase that carries a WRITE command (`pumice_csr.rdl:262`) | `wr_phase_i` (`pumice_top.sv:582`) to the DFI plane (`pumice_core.sv:1490`) |
| DFI_PHASE.gear_ratio | 8:7 | ro | live | Read-only: log2 of the build's `DFI_RATE`. Writes are ignored (`pumice_csr.rdl:269`) | the constant `GEAR_RATIO` = log2(`DFI_RATE`) (`pumice_top.sv:176`, `:249`) |
| DFI_PHASE.bl | 12:9 | rw | 8 | JEDEC burst length in device beats: 4, 8 or 16 (`pumice_csr.rdl:280`) | `bl_i` (`pumice_top.sv:592`); the core derives the sub-command count and column stride from it (`pumice_core.sv:685-695`) |
| DFI_PHASE.row_phase | 15:13 | rw | 0 | DFI sub-phase that carries a non-column (row) command (`pumice_csr.rdl:287`) | `row_phase_i` (`pumice_top.sv:583`) to the DFI plane (`pumice_core.sv:1491`) |
| PHY_TIMING.t_phy_wrlat | 7:0 | rw | 1 | Cycles from a WR command to write-data enable (`pumice_csr.rdl:311`) | `t_phy_wrlat_i` (`pumice_top.sv:587`) to the DFI plane (`pumice_core.sv:1492`); also a term of the tRTW floor (`pumice_top.sv:426-431`) |
| PHY_TIMING.t_rddata_en | 15:8 | rw | 6 | Cycles from a RD command to read-data enable (`pumice_csr.rdl:312`) | `t_rddata_en_i` (`pumice_top.sv:588`) to the DFI plane (`pumice_core.sv:1493`); also a term of the tRTW floor (`pumice_top.sv:425`) |
| PHY_TIMING.memtype | 16 | rw | 0 | 0 = DDR2, 1 = LPDDR2 (`pumice_csr.rdl:313`) | decoded to `w_memtype` (`pumice_top.sv:374-375`), then `memtype_i` (`pumice_top.sv:491`) to the init, scheduler and training planes (`pumice_core.sv:1095`, `:1195`, `:1402`) and the dual-issue enable (`pumice_core.sv:703`) |
| PHY_TIMING.refresh_burst | 23:20 | rw | 1 | Refreshes drained per refresh request, 1 to 8 (`pumice_csr.rdl:315`) | `refresh_burst_i` (`pumice_top.sv:561`) to the scheduler plane (`pumice_core.sv:1233`) |

: Table 16.16: DFI_PHASE (0x060) and PHY_TIMING (0x064)


`DFI_PHASE.gear_ratio` reads log2 of the build's `DFI_RATE`
(`pumice_top.sv:176`, `pumice_top.sv:249`). The board top builds `DFI_RATE`
2 (`ddr2_char_top.sv:245`), so the field reads 1 on the board. The RDL
description says the board reads 2; that text is stale (open question 3).

### Power and thermal (declared, not implemented)

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| PASR_BANK_MASK_RANK0.pasr_banks | 7:0 | rw | 0 | RDL: LPDDR2 partial-array self-refresh bank mask. Drives nothing (`pumice_csr.rdl:375`) | unwired |
| PASR_SEG_MASK_RANK0.pasr_segs | 7:0 | rw | 0 | RDL: LPDDR2 partial-array self-refresh segment mask. Drives nothing (`pumice_csr.rdl:384`) | unwired |
| TEMP_DERATE_RANK0.temp_class | 1:0 | ro | live | RDL: LPDDR2 MR4 temperature class. Never driven (`pumice_csr.rdl:396`) | unwired, reads 0 (`pumice_top.sv:235`) |

: Table 16.17: PASR_BANK_MASK_RANK0 (0x030), PASR_SEG_MASK_RANK0 (0x034), TEMP_DERATE_RANK0 (0x038)


### Training, calibration and ZQ

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| CAL_CTRL.zq_en | 0 | rw | 0 | Enable periodic ZQ calibration (`pumice_csr.rdl:563`) | `zq_en_i` (`pumice_top.sv:597`) to the training plane (`pumice_core.sv:1404`) |
| CAL_CTRL.zq_defer_en | 1 | rw | 0 | Hold a due ZQ calibration while there is demand (`pumice_csr.rdl:564`) | `zq_defer_en_i` (`pumice_top.sv:598`) to the training plane (`pumice_core.sv:1405`) |
| CAL_CTRL.cal_start | 4 | rw pulse | 0 | Write 1 to start one DQ-calibration sequence; ignored while one runs. One-cycle pulse, reads back 0 (`pumice_csr.rdl:566`) | `cal_start_i` (`pumice_top.sv:606`) to the training plane (`pumice_core.sv:1410`) |
| CAL_CTRL.cal_abort | 5 | rw pulse | 0 | Write 1 to abort the running DQ-calibration sequence. One-cycle pulse, reads back 0 (`pumice_csr.rdl:567`) | `cal_abort_i` (`pumice_top.sv:607`) to the training plane (`pumice_core.sv:1411`) |
| CAL_CTRL.zq_overdue_max | 28:16 | rw | 0 | Most cycles a ZQ calibration may be deferred before it is reported overdue; 0 = no cap (`pumice_csr.rdl:569`) | `zq_overdue_max_i` (`pumice_top.sv:602`) to the training plane (`pumice_core.sv:1409`) |
| CAL_ZQ_INTERVAL.VAL | 31:0 | rw | 0 | ZQ calibration interval, MC cycles (`pumice_csr.rdl:578`) | `zq_interval_i` (`pumice_top.sv:599`) to the training plane (`pumice_core.sv:1406`) |
| CAL_ZQ_TIMING.t_zqcs | 15:0 | rw | 0 | Hold after a granted short calibration (`pumice_csr.rdl:586`) | `t_zqcs_i` (`pumice_top.sv:600`) to the training plane (`pumice_core.sv:1407`) |
| CAL_ZQ_TIMING.t_zqcl | 31:16 | rw | 0 | Hold after a granted long calibration (`pumice_csr.rdl:587`) | `t_zqcl_i` (`pumice_top.sv:601`) to the training plane (`pumice_core.sv:1408`) |
| CAL_TRAIN_TIMING.t_mrr | 15:0 | rw | 2 | Spacing between mode-register reads, MC cycles (`pumice_csr.rdl:595`) | `t_mrr_i` (`pumice_top.sv:608`) to the training plane (`pumice_core.sv:1412`) |
| CAL_TRAIN_TIMING.t_readout | 31:16 | rw | 0 | Timeout from a mode-register read to its data (`pumice_csr.rdl:596`) | `t_readout_i` (`pumice_top.sv:609`) to the training plane (`pumice_core.sv:1413`) |
| CAL_STATUS.zq_busy | 0 | ro | live | ZQ calibration in progress (`pumice_csr.rdl:624`) | `zq_busy_o` (`pumice_top.sv:331`, `:615`) from the training plane (`pumice_core.sv:1431`) |
| CAL_STATUS.cal_busy | 1 | ro | live | DQ calibration in progress (`pumice_csr.rdl:625`) | `cal_busy_o` (`pumice_top.sv:332`, `:612`), which the core drives from the training plane's `dq_cal_busy_o`: 1 while the DQ calibration runs (`pumice_core.sv:765-766`, `:1426`; `mc_training_plane.sv:327`) |
| CAL_STATUS.cal_done | 2 | ro | live | DQ calibration done (sticky in the calibrator) (`pumice_csr.rdl:626`) | `cal_done_o` (`pumice_top.sv:333`, `:613`) from the training plane (`pumice_core.sv:1427`) |
| CAL_STATUS.cal_err | 3 | ro | live | DQ calibration error (sticky in the calibrator) (`pumice_csr.rdl:627`) | `cal_err_o` (`pumice_top.sv:334`, `:614`) from the training plane (`pumice_core.sv:1428`) |
| CAL_STATUS.zq_overdue | 4 | ro | live | A ZQ interval expired without a grant (`pumice_csr.rdl:628`) | `zq_overdue_o` (`pumice_top.sv:335`, `:616`) from the training plane (`pumice_core.sv:1432`) |
| CAL_STATUS.zqcs_total | 31:16 | ro | live | ZQ calibration commands issued since reset (`pumice_csr.rdl:630`) | `zqcs_total_o` (`pumice_top.sv:336`, `:617`) from the training plane (`pumice_core.sv:1433`) |

: Table 16.18: CAL_CTRL (0x0A0), CAL_ZQ_INTERVAL (0x0A4), CAL_ZQ_TIMING (0x0A8), CAL_TRAIN_TIMING (0x0AC), CAL_STATUS (0x0F0)


All six `CAL_STATUS` fields are driven by the training plane.
`CAL_STATUS.cal_busy` is the DQ calibration's own busy. It is not the
plane's `cal_busy_o`, which is also high during a ZQ calibration and goes
only to the scheduler (`pumice_core.sv:1425`, `:1365`). The pumice test
`lpddr2_cal_checks.py` reads `CAL_STATUS.cal_busy` as 1 while a calibration
runs (`research-ip/pumice-ddr2-lpddr2/dv/tbclasses/lpddr2_cal_checks.py:279-280`).

| Register | Offsets | Field | Access | Meaning | Wiring |
|---|---|---|---|---|---|
| CAL_MRR32_DATA[0..3] | 0x0B0, 0x0B4, 0x0B8, 0x0BC | VAL.VAL [31:0] | ro | 32-bit slices of the data captured by the MR32 read (`pumice_csr.rdl:600-608`) | `w_mrr32_data[b*32 +: 32]` (`pumice_top.sv:328`, `:610`) from the training plane (`pumice_core.sv:1429`) |
| CAL_MRR40_DATA[0..3] | 0x0E0, 0x0E4, 0x0E8, 0x0EC | VAL.VAL [31:0] | ro | 32-bit slices of the data captured by the MR40 read (`pumice_csr.rdl:610-618`) | `w_mrr40_data[b*32 +: 32]` (`pumice_top.sv:329`, `:611`) from the training plane (`pumice_core.sv:1430`) |

: Table 16.19: CAL_MRR32_DATA and CAL_MRR40_DATA arrays

The loop that fills the two arrays runs for `DFI_DATA_WIDTH / 32` elements
(`pumice_top.sv:327`). The map has four elements of each. A build whose DFI
word is narrower than 128 bits leaves the upper elements at the default 0.
The board's DFI word is 64 bits (`ddr2_char_top.sv:246`), so elements 2 and
3 read 0 there. A DFI word wider than 128 bits would index past the four
elements (`pumice_top.sv:327-329`); no pumice build has one.

### Statistics and stall counters

All are read-only, 32 bits, driven from free-running counters in the
scheduler plane. None is cleared by a read or by a snap.

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| PAGE_STATS_HIT.VAL | 31:0 | ro | live | Every column command issued, read or write. Not a hit count despite the name; for row hits read `OBS_ROW_HIT` (`pumice_csr.rdl:916`) | `pumice_top.sv:243`, core port at `:512`, from the scheduler plane (`pumice_core.sv:1205`) |
| PAGE_STATS_MISS.VAL | 31:0 | ro | live | Column commands that needed PRE then ACT (`pumice_csr.rdl:921`) | `pumice_top.sv:320`, core port at `:514`, from the scheduler plane (`pumice_core.sv:1207`) |
| PAGE_STATS_EMPTY.VAL | 31:0 | ro | live | Column commands that needed ACT only (`pumice_csr.rdl:926`) | `pumice_top.sv:321`, core port at `:515`, from the scheduler plane (`pumice_core.sv:1208`) |
| SCHED_STATS_ACT.VAL | 31:0 | ro | live | ACT commands issued (`pumice_csr.rdl:931`) | `pumice_top.sv:322`, core port at `:516`, from the scheduler plane (`pumice_core.sv:1209`) |
| SCHED_STATS_PRE.VAL | 31:0 | ro | live | PRE and PREA commands issued (`pumice_csr.rdl:936`) | `pumice_top.sv:323`, core port at `:517`, from the scheduler plane (`pumice_core.sv:1210`) |
| REF_STATS_REF.VAL | 31:0 | ro | live | Refresh commands issued, free-running (`pumice_csr.rdl:941`) | `pumice_top.sv:324`, core port at `:518`, from the scheduler plane (`pumice_core.sv:1211`) |
| REF_STATS_REF_BUSY.VAL | 31:0 | ro | live | Refresh commands issued while one or more CAM entries were schedulable (`pumice_csr.rdl:1001`) | `pumice_top.sv:325`, core port at `:519`, from the scheduler plane (`pumice_core.sv:1212`) |
| STALL_BP.VAL | 31:0 | ro | live | A command was picked and the DFI would not take it (`pumice_csr.rdl:965`) | `pumice_top.sv:236`, core port at `:505`, from the scheduler plane (`pumice_core.sv:1198`) |
| STALL_REFRESH.VAL | 31:0 | ro | live | Refresh pending or draining owns the bus (`pumice_csr.rdl:970`) | `pumice_top.sv:237`, core port at `:506`, from the scheduler plane (`pumice_core.sv:1199`) |
| STALL_TURNAROUND.VAL | 31:0 | ro | live | tWTR or tRTW blocked the opposite direction (`pumice_csr.rdl:975`) | `pumice_top.sv:238`, core port at `:507`, from the scheduler plane (`pumice_core.sv:1200`) |
| STALL_TCCD.VAL | 31:0 | ro | live | tCCD blocked the next column op (`pumice_csr.rdl:980`) | `pumice_top.sv:239`, core port at `:508`, from the scheduler plane (`pumice_core.sv:1201`) |
| STALL_ACTLIMIT.VAL | 31:0 | ro | live | tFAW or tRRD blocked an activate (`pumice_csr.rdl:985`) | `pumice_top.sv:240`, core port at `:509`, from the scheduler plane (`pumice_core.sv:1202`) |
| STALL_BANKTIMER.VAL | 31:0 | ro | live | tRCD / tRP / tRAS on the target bank (`pumice_csr.rdl:990`) | `pumice_top.sv:241`, core port at `:510`, from the scheduler plane (`pumice_core.sv:1203`) |
| STALL_NOREQ.VAL | 31:0 | ro | live | Both CAMs empty: the requester, not the DRAM, is the limit (`pumice_csr.rdl:995`) | `pumice_top.sv:242`, core port at `:511`, from the scheduler plane (`pumice_core.sv:1204`) |
| STORE_STATS_MERGE.VAL | 31:0 | ro | live | AWs that joined an aggregation entry. 0 unless the aggregation CAM is built (`AGG_DEPTH` above 0) (`pumice_csr.rdl:1013`) | `pumice_top.sv:244`, core port at `:520`; the core's aggregation counter, or 0 (`pumice_core.sv:829`, `:832`) |
| STORE_STATS_RD_MERGE.VAL | 31:0 | ro | live | ARs that joined an aggregation entry. 0 unless the aggregation CAM is built (`pumice_csr.rdl:1027`) | `pumice_top.sv:245`, core port at `:521`; the core's aggregation counter, or 0 (`pumice_core.sv:830`, `:833`) |

: Table 16.20: Statistics and stall counters (0x148 to 0x17C, 0x18C, 0x190)


| Register | Offsets | Fields | Access | Meaning | Wiring |
|---|---|---|---|---|---|
| OBS_ROW_HIT[0..7] | 0x080 to 0x09C | ROW_HIT.VAL [31:0] | ro | Row hits of bank 0 to 7, counted directly (`pumice_csr.rdl:530-553`) | `w_stat_row_hit[b]` (`pumice_top.sv:318-319`, `:513`) from the scheduler plane (`pumice_core.sv:1206`) |
| SCHED_BANK_CNT_RD0..RD3 | 0x1B0 to 0x1BC | b0 [7:0], b1 [15:8], b2 [23:16], b3 [31:24] | ro | Entries allocated in the read CAM per bank: bank 4k+i in lane i of register k (`pumice_csr.rdl:1035-1053`) | `f_bcnt(w_bank_cnt_rd, n)` (`pumice_top.sv:271-286`, `:529`) from the storage-plane (`pumice_core.sv:806-811`, `:1020`) |
| SCHED_BANK_CNT_WR0..WR3 | 0x1C0 to 0x1CC | b0 [7:0], b1 [15:8], b2 [23:16], b3 [31:24] | ro | Entries allocated in the write CAM per bank, same layout (`pumice_csr.rdl:1054-1057`) | `f_bcnt(w_bank_cnt_wr, n)` (`pumice_top.sv:287-302`, `:528`) from the storage-plane (`pumice_core.sv:806-811`, `:1019`) |

: Table 16.21: OBS_ROW_HIT and SCHED_BANK_CNT register arrays

The map has lanes for 16 banks. A lane of a bank at or above the built
`NUM_BANKS` reads 0 (`pumice_top.sv:199-202`); with 8 banks, registers RD2,
RD3, WR2 and WR3 read 0. `OBS_ROW_HIT` has eight elements and the loop that
fills it runs to `NUM_BANKS` (`pumice_top.sv:318`).

### Ocelus monitor (MON_*)

How the plane uses these fields is in
[the Ocelus plane chapter](../../shared_mas/ch_ocelus_plane/01_ocelus_plane.md).
With `HAS_MON` 0, which is the default and the board build, the
configuration fields hold what is written and drive nothing, and every
status field reads 0.

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| MON_CTRL.RD_EN | 0 | rw | 0 | read-port monitor enable (0 also clears its table) (`pumice_csr.rdl:1126`) | `w_mon_cfg` (`pumice_top.sv:208`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_CTRL.WR_EN | 1 | rw | 0 | write-port monitor enable (0 also clears its table) (`pumice_csr.rdl:1127`) | `w_mon_cfg` (`pumice_top.sv:209`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_CTRL.CORE_EN | 2 | rw | 0 | internal-event monitor (mc_monlite) enable (`pumice_csr.rdl:1128`) | `w_mon_cfg` (`pumice_top.sv:210`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_CTRL.ERROR_EN | 3 | rw | 1 | port monitors: error packets (response errors, orphan beats, burst length) (`pumice_csr.rdl:1129`) | `w_mon_cfg` (`pumice_top.sv:211`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_CTRL.COMPL_EN | 4 | rw | 0 | port monitors: completion packets with latency (one per transaction: trace volume) (`pumice_csr.rdl:1130`) | `w_mon_cfg` (`pumice_top.sv:212`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_CTRL.TIMEOUT_EN | 5 | rw | 1 | port monitors: timeout packets (TIMEOUT_US with no progress) (`pumice_csr.rdl:1131`) | `w_mon_cfg` (`pumice_top.sv:213`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_CTRL.THRESH_EN | 6 | rw | 0 | port monitors: threshold packets (ACTIVE_THRESH / LATENCY_THRESH) (`pumice_csr.rdl:1132`) | `w_mon_cfg` (`pumice_top.sv:214`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_CTRL.FREQ_SEL | 11:8 | rw | 0 | counter_freq_invariant table index for the microsecond tick (`pumice_csr.rdl:1133`) | `w_mon_cfg` (`pumice_top.sv:216`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_CTRL.TIMEOUT_US | 31:16 | rw | 1000 | no-progress timeout in microseconds; 0 = never (`pumice_csr.rdl:1134`) | `w_mon_cfg` (`pumice_top.sv:215`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_LATENCY_THRESH.VAL | 31:0 | rw | 4096 | Port monitors: a completion slower than this many cycles raises a Threshold packet (needs THRESH_EN) (`pumice_csr.rdl:1140`) | `w_mon_cfg` (`pumice_top.sv:218`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_ROUTE.PKT_MASK | 15:0 | rw | 0x0000 | port monitors: 1 drops the packet type (`pumice_csr.rdl:1148`) | `w_mon_cfg` (`pumice_top.sv:219`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_ROUTE.ERR_SELECT | 31:16 | rw | 0x0009 | 1 routes the packet type to the error window (`pumice_csr.rdl:1149`) | `w_mon_cfg` (`pumice_top.sv:221`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_CORE_EV.EV_EN | 15:0 | rw | 0x007F | event enables, bit = event code (`pumice_csr.rdl:1157`) | `w_mon_cfg` (`pumice_top.sv:220`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_CORE_EV.ACTIVE_THRESH | 31:16 | rw | 8 | Port monitors: more outstanding transactions than this raises a Threshold packet (`pumice_csr.rdl:1158`) | `w_mon_cfg` (`pumice_top.sv:217`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_BASE_ADDR.VAL | 31:0 | rw | 0 | First byte of the trace window (non-error packets) (`pumice_csr.rdl:1161`) | `w_mon_cfg` (`pumice_top.sv:222`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_LIMIT_ADDR.VAL | 31:0 | rw | 0 | Last byte of the trace window; the writer wraps to the base (`pumice_csr.rdl:1162`) | `w_mon_cfg` (`pumice_top.sv:223`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_ERR_BASE_ADDR.VAL | 31:0 | rw | 0 | First byte of the error window (3-beat records) (`pumice_csr.rdl:1163`) | `w_mon_cfg` (`pumice_top.sv:225`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_ERR_LIMIT_ADDR.VAL | 31:0 | rw | 0 | Last byte of the error window (`pumice_csr.rdl:1164`) | `w_mon_cfg` (`pumice_top.sv:226`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_WATERMARK.FLUSH | 15:0 | rw | 8 | Trace window: beats buffered before they are written out (`pumice_csr.rdl:1169`) | `w_mon_cfg` (`pumice_top.sv:224`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |
| MON_WATERMARK.ERR_FLUSH | 31:16 | rw | 3 | Error window: beats buffered before they are written out; 3 = every record (`pumice_csr.rdl:1170`) | `w_mon_cfg` (`pumice_top.sv:227`), `mon_cfg_i` (`pumice_top.sv:618`) to the Ocelus plane (`pumice_core.sv:1644-1663`) |

: Table 16.22: MON_CTRL to MON_WATERMARK (0x200 to 0x220)


| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| MON_ERR_STATUS.REC_COUNT | 15:0 | ro | live | error records landed (wraps) (`pumice_csr.rdl:1177`) | `w_mon_stat` (`pumice_top.sv:303`), `mon_stat_o` (`pumice_top.sv:619`) from the Ocelus plane (`pumice_core.sv:1676-1682`) |
| MON_ERR_STATUS.DROPPED | 31:16 | ro | live | events lost at the sources (saturating sum) (`pumice_csr.rdl:1178`) | `w_mon_stat` (`pumice_top.sv:304`), `mon_stat_o` (`pumice_top.sv:619`) from the Ocelus plane (`pumice_core.sv:1676-1682`) |
| MON_RD_STATS.ERRORS | 15:0 | ro | live | error + timeout packets emitted (`pumice_csr.rdl:1183`) | `w_mon_stat` (`pumice_top.sv:305`), `mon_stat_o` (`pumice_top.sv:619`) from the Ocelus plane (`pumice_core.sv:1676-1682`) |
| MON_RD_STATS.COMPLETIONS | 31:16 | ro | live | completion packets emitted (`pumice_csr.rdl:1184`) | `w_mon_stat` (`pumice_top.sv:306`), `mon_stat_o` (`pumice_top.sv:619`) from the Ocelus plane (`pumice_core.sv:1676-1682`) |
| MON_WR_STATS.ERRORS | 15:0 | ro | live | error + timeout packets emitted (`pumice_csr.rdl:1189`) | `w_mon_stat` (`pumice_top.sv:307`), `mon_stat_o` (`pumice_top.sv:619`) from the Ocelus plane (`pumice_core.sv:1676-1682`) |
| MON_WR_STATS.COMPLETIONS | 31:16 | ro | live | completion packets emitted (`pumice_csr.rdl:1190`) | `w_mon_stat` (`pumice_top.sv:308`), `mon_stat_o` (`pumice_top.sv:619`) from the Ocelus plane (`pumice_core.sv:1676-1682`) |
| MON_CORE_STATS.ERRORS | 15:0 | ro | live | mc_monlite error packets emitted (`pumice_csr.rdl:1195`) | `w_mon_stat` (`pumice_top.sv:309`), `mon_stat_o` (`pumice_top.sv:619`) from the Ocelus plane (`pumice_core.sv:1676-1682`) |

: Table 16.23: MON_ERR_STATUS to MON_CORE_STATS (0x224 to 0x230)


`MON_CTRL` leaves bit 7 and bits 15:12 undeclared (`pumice_csr.rdl:1126-1134`);
they read 0.

### Performance counters (PERF_*)

What each counter counts is in
[the performance-counter chapter](../ch07_observability/01_perf_counters.md).
With `PUMICE_PERF_CNT` 0, which is the default and the board build, every
register below reads 0.

| Field | Bits | Access | Reset | Meaning | Wiring |
|---|---|---|---|---|---|
| PERF_CTRL.snap | 0 | wo pulse | 0 | Write 1: every live counter is copied to its shadow and restarted (`pumice_csr.rdl:1252`) | `perf_snap_i` (`pumice_top.sv:526`) to the performance counters (`pumice_core.sv:1547`) |
| PERF_INFO.built | 0 | ro | live | 1 = the counters are built (`pumice_csr.rdl:1259`) | the `PUMICE_PERF_CNT` parameter (`pumice_top.sv:247`) |
| PERF_CYCLES_LO.VAL | 31:0 | ro | live | Cycles between the last two snaps, bits 31:0 (saturates at 2^48-1) (`pumice_csr.rdl:1266`) | `w_perf` (`pumice_top.sv:250`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_CYCLES_HI.VAL | 15:0 | ro | live | Cycles between the last two snaps, bits 47:32 (`pumice_csr.rdl:1272`) | `w_perf` (`pumice_top.sv:251`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_CMD_RD.VAL | 31:0 | ro | live | Read columns issued (RD + RDA) (`pumice_csr.rdl:1279`) | `w_perf` (`pumice_top.sv:252`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_CMD_RDA.VAL | 31:0 | ro | live | Read columns with auto-precharge (RDA; also in PERF_CMD_RD) (`pumice_csr.rdl:1285`) | `w_perf` (`pumice_top.sv:253`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_CMD_WR.VAL | 31:0 | ro | live | Write columns issued (WR + WRA) (`pumice_csr.rdl:1291`) | `w_perf` (`pumice_top.sv:254`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_CMD_WRA.VAL | 31:0 | ro | live | Write columns with auto-precharge (WRA; also in PERF_CMD_WR) (`pumice_csr.rdl:1297`) | `w_perf` (`pumice_top.sv:255`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_CMD_ACT.VAL | 31:0 | ro | live | ACTs issued, both command lanes (`pumice_csr.rdl:1303`) | `w_perf` (`pumice_top.sv:256`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_CMD_PRE.VAL | 31:0 | ro | live | Precharges: PRE + PREA + every auto-precharge (RDA, WRA), both lanes (`pumice_csr.rdl:1309`) | `w_perf` (`pumice_top.sv:257`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_ROW_HIT.VAL | 31:0 | ro | live | Read columns whose first command at the pick was the column itself (row open) (`pumice_csr.rdl:1315`) | `w_perf` (`pumice_top.sv:258`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_ROW_EMPTY.VAL | 31:0 | ro | live | Read columns whose first command at the pick was an ACT of their row (bank closed) (`pumice_csr.rdl:1321`) | `w_perf` (`pumice_top.sv:259`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_ROW_CONFLICT.VAL | 31:0 | ro | live | Read columns whose first command at the pick was a PRE of another open row (`pumice_csr.rdl:1327`) | `w_perf` (`pumice_top.sv:260`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_AR_STALL.VAL | 31:0 | ro | live | Cycles with arvalid high and arready low at the core's AXI port (`pumice_csr.rdl:1333`) | `w_perf` (`pumice_top.sv:261`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_RDQ_OCC_SUM_LO.VAL | 31:0 | ro | live | Sum over cycles of the read bursts outstanding (AR handshake to RLAST), bits 31:0 (`pumice_csr.rdl:1339`) | `w_perf` (`pumice_top.sv:262`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_RDQ_OCC_SUM_HI.VAL | 15:0 | ro | live | Same sum, bits 47:32 (`pumice_csr.rdl:1345`) | `w_perf` (`pumice_top.sv:263`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_RDQ_OCC_MAX.VAL | 15:0 | ro | live | Most read bursts outstanding in any cycle (`pumice_csr.rdl:1352`) | `w_perf` (`pumice_top.sv:264`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_RD_LAT_SUM_LO.VAL | 31:0 | ro | live | Sum over cycles of the read bursts with an AR handshake and no R beat yet, bits 31:0 (Little's law: / PERF_RD_LAT_CNT = mean AR-to-first-R cycles) (`pumice_csr.rdl:1359`) | `w_perf` (`pumice_top.sv:265`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_RD_LAT_SUM_HI.VAL | 15:0 | ro | live | Same sum, bits 47:32 (`pumice_csr.rdl:1365`) | `w_perf` (`pumice_top.sv:266`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |
| PERF_RD_LAT_CNT.VAL | 31:0 | ro | live | AR handshakes (`pumice_csr.rdl:1372`) | `w_perf` (`pumice_top.sv:267`), `perf_stat_o` (`pumice_top.sv:527`) from the performance counters (`pumice_core.sv:1566-1580`) |

: Table 16.24: PERF_CTRL to PERF_RD_LAT_CNT (0x300 to 0x34C)


pumice's map has no `PERF_AGE_*` and no `PERF_QDEPTH_*` registers; the
block ends at 0x34C (`pumice_csr.md:131-132`).

## Fields the characterization host tunes per cell

The reset values follow the Micro Architect's rule that power-up is the
most generic setting; the characterization host then programs the best
setting for a cell and the reset is not changed (`cell_tuning.py:4-8`).
For pumice the host tunes one field group.

| Field | Reset | Per-cell setting | Cells | Source |
|---|---|---|---|---|
| ADDR_MAP.hash_en | 0 | 1 | the `seq`-shape `col_major_bl4`, `col_major_bl8`, `col_major_bl16` and `col_major_bl8_multiid` cells under the `defaults`, `open_page` and `close_page` configs (12 cells) | `cell_tuning.py:95-101` |
| ADDR_MAP.hash_seed | 0 | 0 (`HASH_SEED`) | the hashed cells | `cell_tuning.py:106` |

: Table 16.25: Fields the characterization host tunes per cell on pumice

The direction-register table in the same file applies to granite only
(`cell_tuning.py:52-54`); pumice has no `dir_mode` field. `TEST_CELL_TUNE=0`
or `TEST_HASH_TUNE=0` turns the hash table off (`cell_tuning.py:139-142`).

## Registers ignored in some builds

| Build setting | Registers affected | Behaviour | Source |
|---|---|---|---|
| any build (bank-pick core, pumice's only core) | SCHED_POLICY.order_mode, prio_sub, row_sel, col_sel, access_pref, qos_en; SCHED_WR_WM.wr_high_wm, wr_low_wm | Always inert | `mc_scheduler_plane.sv:1668-1671`, `pumice_core.sv:606-608` |
| `HAS_MON = 0` (default, `pumice_top.sv:81`; the board build) | MON_CTRL to MON_WATERMARK; MON_ERR_STATUS to MON_CORE_STATS | Configuration fields hold what is written and drive nothing; status fields read 0; the packet writer is idle | `pumice_core.sv:40-43`, the Ocelus plane chapter |
| `PUMICE_PERF_CNT = 0` (default, `pumice_top.sv:74`; the board build) | PERF_CTRL, PERF_CYCLES_LO to PERF_RD_LAT_CNT | Not built: `perf_stat_o` is 0, the snap is unread, `PERF_INFO.built` reads 0 | `pumice_core.sv:1582-1585`, `pumice_top.sv:247` |
| `AGG_DEPTH = 0` (default, `pumice_core.sv:76`; the board build unless `PUMICE_AGG_DEPTH` is defined) | AGG; STORE_STATS_MERGE, STORE_STATS_RD_MERGE | AGG fields unread; both counters read 0 | `pumice_core.sv:428`, `pumice_core.sv:818-834`, `ddr2_char_top.sv:325-328` |
| `HAS_LPDDR2 = 0` (the Nexys A7 board top, `ddr2_char_top.sv:348-352`; the core default is 1, `pumice_core.sv:106`) | CAL_CTRL, CAL_ZQ_INTERVAL, CAL_ZQ_TIMING, CAL_TRAIN_TIMING, CAL_MRR32_DATA, CAL_MRR40_DATA, CAL_STATUS | Neither the ZQ engine nor the DQ-calibration engine is built (`pumice_core.sv:1396-1397`); the ZQ overdue status is 0 (`mc_training_plane.sv:150`) | `mc_training_plane.sv:121`, `mc_training_plane.sv:158` |
| `RESTART_QUIESCE = 0` (default, `pumice_core.sv:314`, `pumice_top.sv:59`; not set by the board chain) | CTRL.restart_quiesce_en | The core's quiesce counters are not built and the latched enable is 0 | `pumice_core.sv:1081-1085` |
| `DUAL_ISSUE = 0` (default 1, `pumice_core.sv:305`; the board builds it out only with `PUMICE_DUAL_ISSUE=0`, `ddr2_char_top.sv:379-383`) | SCHED_POLICY.dual_issue | The row lane is not built | `pumice_core.sv:702-705` |
| `FAST_RD_RELEASE = 0` or `FAST_REARM_SPAN = 0` (both default 1, `pumice_core.sv:211-212`) | SCHED_POLICY.fast_rd_release, fast_rearm_span | The fast release, or its span re-arm, is not built | `pumice_core.sv:1173-1174` |
| memory type DDR2 (`PHY_TIMING.memtype` 0) | LP_MR1_OP to LP_MR3_OP; REF_CTRL.mode 2; REF_TIMING_PB | LPDDR2 operands and per-bank refresh are for LPDDR2 only; `REF_CTRL.perbank_supported` reads 0 | `pumice_top.sv:343-346` |

: Table 16.26: Registers ignored in some builds

In the `HAS_LPDDR2 = 0` build the training plane ties the ZQ status off
(`zq_busy_o`, `zq_overdue_o`, `zqcs_total_o` are 0,
`mc_training_plane.sv:149-151`) and ties the DQ-calibration engine's busy,
done, error and both MRR data words to 0 (`mc_training_plane.sv:191-202`).
The LPDDR2 registers and the LPDDR2 engines behind them are simulated
only; board work on LPDDR2 waits for an LPDDR board.

## Open questions and stale comments

1. The false-path pattern names `INIT_TUNING` (`ddr2_char_top.xdc:308`),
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
   (`pumice_core.sv:1119`) and is not wired to `init_step_dbg`. Software
   that writes or reads any of these fields gets no effect and no
   information.
3. `pumice_csr.rdl:263-269`, the `DFI_PHASE.gear_ratio` description, says
   the Nexys A7 PHY has 4 phases and the field "reads 2". The board top
   builds `DFI_RATE` 2 (`ddr2_char_top.sv:245`), so the field reads 1.
   Stale text.
4. `ID.n_phases` is a constant 2 and `ID.memtype` a constant 0
   (`pumice_csr.rdl:1399-1402`). Neither follows the build's `DFI_RATE` or
   the programmed memory type. Software must use `DFI_PHASE.gear_ratio` and
   `PHY_TIMING.memtype`.
5. The RDL names three files or modules that do not exist in the tree:
   `addr_mapper.sv` (`pumice_csr.rdl:442`; the module is
   `mc_addr_mapper`), `pumice_page_policy.sv` (`pumice_csr.rdl:533`,
   `:824`, `:903`; the module is `mc_page_policy`), and
   `pumice_scheduler_plane` (`pumice_csr.rdl:408`; the module is
   `mc_scheduler_plane`). Stale names.
6. The `SCHED_WR_WM` register description (`pumice_csr.rdl:750`) says
   "default 2/1 = ON" and
   quotes board gains for the write watermarks. In pumice's bank-pick
   build `wr_high_wm` and `wr_low_wm` are unread
   (`mc_scheduler_plane.sv:1668-1671`); only `wr_batch_max` is live. The
   description is stale for those two fields.
7. `SCHED_POLICY.age_thresh` is described as part of "age_threshold mode",
   a mode of the inert `order_mode` field (`pumice_csr.rdl:741`). In pumice
   it is wired to the storage-plane's two record CAMs (`pumice_top.sv:504`,
   `pumice_core.sv:989`, `mc_store_cam.sv:340`, `:437`), which form a
   per-record age-exceeded flag from it whatever `order_mode` holds
   (`mc_rec_wr_cam.sv:733-734`, `mc_rec_rd_cam.sv:594-595`). The RDL text
   is stale on the mode.
8. The `SCHED_BANK_CNT` description says all lanes read 0 "on a build
   without HEAD_REC_STORE" (`pumice_csr.rdl:1043-1044`). pumice refuses to
   elaborate without that store (`pumice_core.sv:609-611`), so the clause
   describes a build that cannot exist.
9. `CAL_STATUS` is described as cleared by soft reset (`pumice_csr.rdl:622`), and
   `CTRL.soft_reset` is unwired. The only reset of the calibration status
   is `aresetn`. Stale RDL text.
