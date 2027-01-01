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

# The gabbro_csr Register Block

## Block diagram

### Figure 16.1: gabbro CSR block: host bus in, register groups, configuration out, status back, and the board false-path groups

![gabbro CSR block: host bus in, register groups, configuration out, status back, and the board false-path groups](../assets/graphviz/85_gabbro_csr.png)

**Source:** [85_gabbro_csr.dot](../assets/graphviz/85_gabbro_csr.dot)

Read the centre column top to bottom: the host register bus, the address decode and write strobes, the register map (the table), the top-level glue in `gabbro_top_geared`, and the core's configuration inputs at the bar. The table is the block's storage: read-write fields are flops that drive `hwif_out`; read-only fields have no storage and read `hwif_in`. Its rows group the 90 registers by what they drive, and its last column says how the Genesys2 constraints treat each group: a configuration group written before traffic is a false path from its field storage (shaded), a pulse, an enable or a status group stays timed.

The return climbs the right in green: status from the core is mapped by name into `hwif_in`, and the readback mux returns stored fields and status in the request cycle. The PERF_* rows read the shadows loaded by the last snap; `PERF_INFO.built` is the parameter `GABBRO_PERF_CNT`, which the board Makefile sets to 1, so on the board build the counters are built and read back.

This section is the complete register reference for gabbro. For every
register it gives the offset, every field, the field's reset value, the
`gabbro_core` port the field drives (traced through `gabbro_top_geared`),
and whether the field does anything in gabbro at all. Every statement is
read from the documented tree, commit ae51a748f with the fixes of
2026-12-27 applied and the scheduler settings file and the scheduler convergence (memory-controllers MC-063) of 2026-12-28 added
([Document information](../ch00_front_matter/00_document_info.md)).
Where the RDL text and the RTL wiring disagree, this section follows the RTL,
says so in the field's row, and lists the disagreement under "Open questions
and stale comments" at the end.

The map has 90 registers. The RDL source, the generated register reference
and the generated register map agree on all 90 names and offsets (checked by
script against `gabbro_csr.rdl`, `gabbro_csr.md:17-106` and
`gabbro_csr_regmap.py`).

## Source files and citation keys

Citations are `file:line`. The short file names in the citations are the
files in Table 16.1. Paths are relative to `projects/components/mem-ctrl-ip/`
unless they start with `projects/`, which means they are relative to the
repository root. Line numbers are those of the documented tree.

| Citation key | Path |
|---|---|
| `gabbro_csr.rdl` | `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl` |
| `mc_sched_csr.rdl` | `common-ip/regs/mc_sched_csr.rdl` (the scheduler register block: register types shared by every controller's map) |
| `gabbro_csr.md` | `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/generated/docs/gabbro_csr.md` (PeakRDL output, the offset authority) |
| `gabbro_csr.sv` | `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/generated/rtl/gabbro_csr.sv` (PeakRDL output) |
| `gabbro_csr_regmap.py` | `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/generated/gabbro_csr_regmap.py` (by-name map for host and test code) |
| `gabbro_top_geared.sv` | `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv` |
| `gabbro_core.sv` | `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv` |
| `gabbro_sched_cfg.svh` | `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_sched_cfg.svh` (the scheduler settings file) |
| `gabbro_pkg.sv` | `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv` |
| `product_config.md` | `perf-efficient-ip/gabbro-ddr3-lpddr3/config/product_config.md` |
| `mc_scheduler_plane.sv` | `common-ip/rtl/macro/mc_scheduler_plane.sv` |
| `mc_xddr3_training_plane.sv` | `common-ip/rtl/macro/mc_xddr3_training_plane.sv` |
| `mc_page_policy.sv` | `common-ip/rtl/fub/mc_page_policy.sv` |
| `mc_bank_fifo_store.sv` | `common-ip/rtl/fub/mc_bank_fifo_store.sv` |
| `mc_age_perf_counters.sv` | `common-ip/rtl/fub/mc_age_perf_counters.sv` |
| `mc_xddr3_init_sequencer.sv` | `common-ip/rtl/fub/mc_xddr3_init_sequencer.sv` |
| `mc_xddr3_mode_register.sv` | `common-ip/rtl/fub/mc_xddr3_mode_register.sv` |
| `mc_xddr3_refresh_ctrl.sv` | `common-ip/rtl/fub/mc_xddr3_refresh_ctrl.sv` |
| `mc_xddr3_zq_ctrl.sv` | `common-ip/rtl/fub/mc_xddr3_zq_ctrl.sv` |
| `mc_xddr3_wrlvl_ifc.sv` | `common-ip/rtl/fub/mc_xddr3_wrlvl_ifc.sv` |
| `timing.xdc` | `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/fpga/constraints/timing.xdc` |
| `gabbro_char_macro.sv` | `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv` |
| `gabbro_char_harness.sv` | `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_harness.sv` |
| `gabbro_device.py` | `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/host/gabbro_device.py` |

: Table 16.1: Source files and citation keys

## How the map is built

### Source and generation

The register block is generated from `gabbro_csr.rdl` by the repository's
PeakRDL wrapper, into `regs/generated/` (`product_config.md:41-43`):

```bash
python3 bin/peakrdl_generate.py \
    projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl \
    -o projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/regs/generated --no-html
```

The outputs are `rtl/gabbro_csr.sv` and `rtl/gabbro_csr_pkg.sv` (the block
and its `hwif` structs), `docs/gabbro_csr.md` (the register reference) and
`gabbro_csr_regmap.py` (the by-name map). The generated files are never
edited by hand; a change to the RDL regenerates all of them. In the
documented tree all four agree with the RDL on every register.

### Where the registers come from, and the addressing rule

gabbro's map is the map of its sibling granite, narrowed to the fields
`gabbro_core` has a port for, plus the DDR3 registers (the second init
timing word, ZQ calibration, write leveling, the elastic refresh control
and the refresh counters) (`gabbro_csr.rdl:6-8`). The scheduler registers
are not written in `gabbro_csr.rdl`: the map includes the shared register
types of `mc_sched_csr.rdl` (`gabbro_csr.rdl:47`) and places six of them
(see "Scheduler policy" below). The RDL header states the addressing rule
(`gabbro_csr.rdl:10-21`):

- an offset means the same register in every controller's map;
- a register gabbro shares with another controller sits at that
  controller's offset;
- an offset another map uses for a register gabbro does not build stays
  empty in gabbro's map (a hole);
- the host reads the map by name through the generated register map.

The rule is the Micro Architect's of 2026-12-28 (memory-controllers
MC-063). It replaced the earlier rule, under which a carried register kept
its parent's address and offsets were "not a contract"; under that rule
five gabbro registers sat on offsets where granite's map has a different
register, and `TIMINGS_RP_AP` sat on the offset of the research maps'
`INIT_TUNING`. MC-063 moved those six registers. The holes rule, gabbro's
holes and the six moves are in "The holes rule and the registers MC-063
moved" (Tables 16.36 and 16.37). `REF_STATUS` is at 0x198, where scoria's map
has the same register and the two DDR2 maps have a hole. The common-ip test
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds the rule
across the four maps.

### What granite's map has that gabbro's does not

Dropped because `gabbro_core` has no port for them
(`gabbro_csr.rdl:23-27`):

| Dropped from granite's map | Why |
|---|---|
| `CTRL.init_start`, `CTRL.pwr_req_*`, `CTRL.soft_reset` | no start request (init starts on `dfi_init_complete`), no power-state logic, no soft reset |
| `STATUS.init_error`, `power_state`, `pasr_active`, `init_step_dbg`, `version_match` | the core exports only `init_done_o` |
| `TIMINGS_CL_CWL_WR.tRFCpb` | no per-bank refresh on DDR3 |
| `INIT_TIMING1.t_rp_wait`, `t_rfc_wait` | DDR2-only init waits; the DDR3 sequencer's ports for them are tied to 0 (`gabbro_core.sv:872-873`) |
| `CAL_*` (0x0A0 to 0x0F0) | the LPDDR2 calibration block; gabbro's training is ZQCS and write leveling |
| `LP_MR1_OP` to `LP_MR3_OP` (0x180 to 0x188) | LPDDR2 mode-register operands |

: Table 16.2: Registers and fields of granite's map that gabbro does not carry

The RDL header lists a second group, registers of the DDR3 register set
that gabbro does not carry because `gabbro_core` exports nothing for them:
history status, partial-array self refresh, temperature derating, scheduler
and init tuning words, the refresh mode and per-bank-refresh fields and
timing, and the page, scheduler, stall and refresh-busy statistics
(`gabbro_csr.rdl:28-31`).

### Reset values

Every reset value is the Genesys2 board point: 100 MHz controller clock,
400 MHz DRAM clock (DDR3-800, 4 DRAM clocks per controller cycle), two
MT41J256M16 devices (`gabbro_csr.rdl:33-34`). Each JEDEC timing reset equals
the matching `gabbro_core` `T_*` parameter default: the nanosecond minimum
rounded up with a (1 - 1/4) controller-cycle phase margin
(`gabbro_csr.rdl:34-36`, `gabbro_core.sv:141-159`). Every reset is also safe
on the 80 MHz build, because a count derived at a 10 ns cycle is at least as
long at 12.5 ns. tREFI is the one maximum, so its reset is the 80 MHz count,
624; at 100 MHz that refreshes every 6.24 us rather than every 7.8 us, and a
host that derives timings from the build clock writes 780
(`gabbro_csr.rdl:36-40`). The mode-register resets are the board-proven
LiteDRAM Genesys2 DDR3 values, with MR0's write-recovery field re-derived
(`gabbro_csr.rdl:41-43`).

Two groups of reset values are placeholders, not board values: the DFI
command phases (`DFI_PHASE`) and the PHY data timings (`PHY_TIMING`). The
host programs both before traffic. See Tables 16.24 and 16.25.

## Access path, clock and reset

### The register interface

The block is the PeakRDL-generated module `gabbro_csr`, instantiated as
`u_csr` in `gabbro_top_geared` (`gabbro_top_geared.sv:588-605`). It presents
the PeakRDL passthrough ("cpuif") interface, not a bus protocol: request,
write flag, byte address, write data, write bit-enables, two stall outputs,
and read and write acknowledges (`gabbro_top_geared.sv:136-147`,
`gabbro_top_geared.sv:591-602`). The address is `CSR_ADDR_W` = 12 bits, a
4 KB window (`gabbro_top_geared.sv:124`, `gabbro_csr.rdl:45`). Every register
is 32 bits wide and 32-bit aligned (`gabbro_csr.rdl:53-55`).

The block never signals an error. `s_cpuif_wr_err` is a constant 0
(`gabbro_csr.sv:3366`) and `s_cpuif_rd_err` is `readback_err`, which is only
ever assigned 0 (`gabbro_csr.sv:3609`, `gabbro_csr.sv:3617`). A read of an
unmapped offset returns 0, and a write to one is dropped.

On the Genesys2 characterization rig the host reaches the cpuif through an
APB slave port of the char macro and the shared `apb4_to_peakrdl` shim
(`u_csr_shim`, `gabbro_char_macro.sv:623-647`), whose cpuif side connects to
`gabbro_top_geared` (`gabbro_char_macro.sv:693-704`). The shim is built with
a clock-domain crossing, but the harness ties its `pclk` to the controller
clock (`gabbro_char_harness.sv:541-544`), so on the rig the APB side and the
register block run on one clock. Registers are addressed by name in this
repository; the offsets in this section are taken from the generated
reference (`gabbro_csr.md:17-106`).

### Clock

`u_csr` runs on `aclk` (`gabbro_top_geared.sv:589`), the controller clock:
the same clock as the axi4-plane, the store, the scheduler, the init
sequencer, the refresh controller and the training plane. On a build with
`DFI_CDC_EN = 1` the DFI plane's PHY side runs on `dfi_clk`; every CSR output
still enters the core in `aclk`. On the rig `dfi_clk` is tied to the
controller clock and the crossing is compiled out
(`gabbro_char_macro.sv:681`, `gabbro_char_macro.sv:691`).

Two CSR-driven values are used in the `dfi_clk` domain without a
synchronizer of their own, as quasi-static levels:
`PHY_TIMING.t_phy_wrdata`, the tap select of the write-data delay line
(`gabbro_core.sv:1429-1445`), and, on a build with the crossing, the
`PHY_TIMING` and `DFI_PHASE` values the DFI plane takes
(`gabbro_core.sv:1353-1357`). `PHY_TIMING.odt_static` is the exception: it
is ANDed with `init_done` and then synchronized on a crossing build, or
registered once on a one-clock build (`gabbro_core.sv:1399-1416`).

### Reset

`u_csr` takes `rst = ~w_aresetn` (`gabbro_top_geared.sv:590`), the output of
the top's `aclk` reset synchronizer (`gabbro_top_geared.sv:322-333`). The
generated storage resets synchronously on `rst` (`always_ff @(posedge clk)`
with `if(rst)`, `gabbro_csr.sv:1135-1137`). Every `rw` field returns to the
reset value in its table below. Read-only fields with `hw = w` have no
storage: a read returns the live core signal in the cycle of the read
(`gabbro_csr.sv:3381`, the STATUS readback), so they have no reset value of
their own. Read-only constants (`hw = na`) always read their declared value.

There is no software reset. The one software-driven restart is
`CTRL.init_force_restart`, which re-runs the DRAM init sequence and leaves
every register as written.

### The configuration-CSR false-path rule

The rig's constraints declare the configuration registers false paths from
their PeakRDL field storage, by the Micro Architect's ruling of 2026-11-08
(`timing.xdc:19-38`). The contract the rule relies on: the host programs the
configuration before traffic and never during it (`timing.xdc:23-27`). The
registers covered are every `TIMINGS_*`, `DFI_PHASE`, `PHY_TIMING`,
`REFRESH_TUNING`, `ADDR_MAP`, `INIT_TIMING0/1/2`, `MR0`-`MR3`, `ZQ_CFG`,
`ZQ_INTERVAL`, `WRLVL_TIMING0/1/2`, `SCHED_POLICY`, `SCHED_WR_WM`,
`SCHED_DIR_RP`, `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG`, `REF_CTRL`,
`PERF_QDEPTH_CFG`, `MON_LATENCY_THRESH`, `MON_ROUTE`, `MON_CORE_EV` and the
four `MON_*_ADDR` windows (`timing.xdc:38`).

Deliberately left timed (`timing.xdc:29-34`): `CTRL` (a pulse), `WRLVL_CFG`
(`wrlvl_strobe` is a pulse), `MON_CTRL` (enables that also clear tables),
`MON_WATERMARK`, and every status and statistics register.

The constraint file's own rule is that a new configuration register joins
the list in the change that adds it (`timing.xdc:33-35`). `PERF_QDEPTH_CFG`,
the newest configuration register, is in the list: it holds two measurement
thresholds that software writes while the controller is idle.

The consequence for software: a write to any false-path register while
traffic runs is outside the timing contract, whether or not the RTL would
tolerate it functionally.

## Register summary

Table 16.3 lists every register in address order. "Access" is `rw` when the
register holds any software-writable storage, `ro` when every field is a live
read of a core signal, `const` when every field is a constant, and `wo pulse`
or `rw pulse` when its only live field is a single-cycle pulse. "Drives"
names the block the register configures or is read from, with that block's
chapter.

| Offset | Name | Access | Purpose | Drives (chapter) |
|---|---|---|---|---|
| 0x000 | CTRL | rw pulse | init restart | init sequencer (9) |
| 0x004 | STATUS | ro | init done | init sequencer (9) |
| 0x010 | TIMINGS_RC_RCD_RP_RAS | rw | tRC, tRCD, tRP, tRAS | scheduler, bank timers (8) |
| 0x014 | TIMINGS_RFC_REFI | rw | tRFC, tREFI | scheduler (8), refresh control (10) |
| 0x018 | TIMINGS_RRD_FAW_WTR_CCD | rw | tRRD, tFAW, tWTR, tCCD | scheduler, global timers (8) |
| 0x01C | TIMINGS_CL_CWL_WR | rw | tWR; CL, CWL and burst length read back from the mode-register shadow | scheduler, bank timers (8); mode register (9) |
| 0x020 | MR0 | rw | DDR3 MR0 value for the init MRS chain | init sequencer (9) |
| 0x024 | MR1 | rw | DDR3 MR1 value | init sequencer (9) |
| 0x028 | MR2 | rw | DDR3 MR2 value | init sequencer (9) |
| 0x02C | MR3 | rw | DDR3 MR3 value | init sequencer (9) |
| 0x048 | REFRESH_TUNING | rw | static page-policy override (open / close) | scheduler, pick core (8) |
| 0x04C | ADDR_MAP | rw | bank field position, bank XOR hash | axi4-plane, the address mappers of the two record intakes (6) |
| 0x054 | TIMINGS_RTP_RTW | rw | tRTP, tRTW | scheduler, bank and global timers (8) |
| 0x058 | INIT_TIMING0 | rw | init waits: the three 500 us windows, tDLLK | init sequencer (9) |
| 0x05C | INIT_TIMING1 | rw | init wait after each MRS | init sequencer (9) |
| 0x060 | DFI_PHASE | rw | command sub-phases, JEDEC burst length, the build's gear (read-only) | DFI 3.1 plane (12), core (5), scheduler row lane (8) |
| 0x064 | PHY_TIMING | rw | PHY write and read-enable latency, write-data offset, static ODT, refresh burst, memory-type constant | DFI 3.1 plane and core DFI stages (12, 5), refresh control (10) |
| 0x068 | SCHED_POLICY | rw | direction mode, row lane enable, fast read release and its re-arm rule, store age threshold; per-entry pick modes inert | scheduler (8), store (7) |
| 0x06C | SCHED_WR_WM | rw | write watermarks (inert), batch cap constant | none (scheduler ports, unused) |
| 0x070 | PAGE_POLICY_CFG | rw | runtime page-policy mode | scheduler, page policy (8) |
| 0x074 | PAGE_TIMEOUT_CFG | rw | idle timeout before background precharge | scheduler, page policy (8) |
| 0x078 | TIMINGS_RP_AP | rw | tRP after an auto-precharge, per column path | scheduler, bank timers (8) |
| 0x0C0 | INIT_TIMING2 | rw | DDR3 init waits: tXPR, tZQinit | init sequencer (9) |
| 0x0C4 | ZQ_CFG | rw | periodic ZQCS enable, placement, deferral cap, tZQCS | training plane (11), scheduler ZQ port (8) |
| 0x0C8 | ZQ_INTERVAL | rw | ZQCS interval | training plane (11) |
| 0x0CC | ZQ_STATUS | ro | ZQCS count, busy, overdue | training plane (11) |
| 0x0D0 | WRLVL_CFG | rw | write-leveling strobe pulse, chip-select under leveling | training plane (11) |
| 0x0D4 | WRLVL_TIMING0 | rw | tWLDQSEN, tWLMRD | training plane (11) |
| 0x0D8 | WRLVL_TIMING1 | rw | tWLMRD timeout, tWLO | training plane (11) |
| 0x0DC | WRLVL_TIMING2 | rw | tWLOE (inert) | training plane (11) |
| 0x0F4 | WRLVL_STATUS0 | ro | strobes emitted, result transitions | training plane (11) |
| 0x0F8 | WRLVL_STATUS1 | ro | sampled result, outcome bits, interface state, MR0 write recovery and MR1 leveling-mode decode | training plane (11), mode register (9) |
| 0x0FC | ZQ_OBS_INTERVAL | ro | live countdown to the next ZQCS | training plane (11) |
| 0x140 | REF_CTRL | rw | elastic refresh: postpone and pull-in limits, streaks, tREFI derate | refresh control (10) |
| 0x15C | REF_STATS_REF | ro | REF commands granted | refresh control (10) |
| 0x18C | STORE_STATS_MERGE | ro | write-merge count; reads 0 (no combining is built) | core tie-off (5) |
| 0x190 | STORE_STATS_RD_MERGE | ro | read-merge count; reads 0 (no combining is built) | core tie-off (5) |
| 0x194 | SCHED_DIR_RP | rw | read-priority direction register knobs | scheduler, pick core (8) |
| 0x198 | REF_STATUS | ro | refreshes owed, drain in progress, pull-in credit, tREFI countdown | refresh control (10) |
| 0x1D8 | REF_STATS_POSTPONE | ro | tREFI expiries withheld by postpone | refresh control (10) |
| 0x1DC | REF_STATS_PULLIN | ro | early grants under pull-in credit | refresh control (10) |
| 0x200 | MON_CTRL | rw | ocelus source enables, packet classes, timeout | ocelus plane (14) |
| 0x204 | MON_LATENCY_THRESH | rw | completion latency threshold | ocelus plane (14) |
| 0x208 | MON_ROUTE | rw | packet-type drop mask, error-window routing | ocelus plane (14) |
| 0x20C | MON_CORE_EV | rw | internal event enables, outstanding threshold | ocelus plane (14) |
| 0x210 | MON_BASE_ADDR | rw | trace window base | ocelus plane (14) |
| 0x214 | MON_LIMIT_ADDR | rw | trace window limit | ocelus plane (14) |
| 0x218 | MON_ERR_BASE_ADDR | rw | error window base | ocelus plane (14) |
| 0x21C | MON_ERR_LIMIT_ADDR | rw | error window limit | ocelus plane (14) |
| 0x220 | MON_WATERMARK | rw | flush watermarks | ocelus plane (14) |
| 0x224 | MON_ERR_STATUS | ro | error records landed, events dropped | ocelus plane (14) |
| 0x228 | MON_RD_STATS | ro | read-port monitor packet counts | ocelus plane (14) |
| 0x22C | MON_WR_STATS | ro | write-port monitor packet counts | ocelus plane (14) |
| 0x230 | MON_CORE_STATS | ro | internal-event monitor error packets | ocelus plane (14) |
| 0x300 | PERF_CTRL | wo pulse | snapshot-and-clear strobe | perf counters (13) |
| 0x304 | PERF_INFO | ro | counters built flag | top (build parameter) (4) |
| 0x308 | PERF_CYCLES_LO | ro | window cycles, bits 31:0 | perf counters (13) |
| 0x30C | PERF_CYCLES_HI | ro | window cycles, bits 47:32 | perf counters (13) |
| 0x310 | PERF_CMD_RD | ro | read columns (RD + RDA) | perf counters (13) |
| 0x314 | PERF_CMD_RDA | ro | read columns with auto-precharge | perf counters (13) |
| 0x318 | PERF_CMD_WR | ro | write columns (WR + WRA) | perf counters (13) |
| 0x31C | PERF_CMD_WRA | ro | write columns with auto-precharge | perf counters (13) |
| 0x320 | PERF_CMD_ACT | ro | ACTs, both command lanes | perf counters (13) |
| 0x324 | PERF_CMD_PRE | ro | precharges of every kind | perf counters (13) |
| 0x328 | PERF_ROW_HIT | ro | read columns that found their row open | perf counters (13) |
| 0x32C | PERF_ROW_EMPTY | ro | read columns that found the bank closed | perf counters (13) |
| 0x330 | PERF_ROW_CONFLICT | ro | read columns that found another row open | perf counters (13) |
| 0x334 | PERF_AR_STALL | ro | cycles AR valid and not ready | perf counters (13) |
| 0x338 | PERF_RDQ_OCC_SUM_LO | ro | read-burst occupancy sum, bits 31:0 | perf counters (13) |
| 0x33C | PERF_RDQ_OCC_SUM_HI | ro | read-burst occupancy sum, bits 47:32 | perf counters (13) |
| 0x340 | PERF_RDQ_OCC_MAX | ro | peak read bursts outstanding | perf counters (13) |
| 0x344 | PERF_RD_LAT_SUM_LO | ro | AR-to-first-R occupancy sum, bits 31:0 | perf counters (13) |
| 0x348 | PERF_RD_LAT_SUM_HI | ro | AR-to-first-R occupancy sum, bits 47:32 | perf counters (13) |
| 0x34C | PERF_RD_LAT_CNT | ro | AR handshakes | perf counters (13) |
| 0x350 | PERF_AGE_RET | ro | retirements (bank-queue pops) | pool-age counters (13) |
| 0x354 | PERF_AGE_RET_OOO | ro | retirements of a head not at age 0 while another head was at age 0 | pool-age counters (13) |
| 0x358 | PERF_AGE_RET_TIE | ro | retirements of a head at age 0 with two or more heads there | pool-age counters (13) |
| 0x35C | PERF_AGE_CYC_ANY0 | ro | cycles with one or more heads at age 0 | pool-age counters (13) |
| 0x360 | PERF_AGE_CYC_MULTI0 | ro | cycles with two or more heads at age 0 | pool-age counters (13) |
| 0x364 | PERF_AGE_HEADS0_MAX | ro | most heads at age 0 in a cycle | pool-age counters (13) |
| 0x368 | PERF_AGE_RET_NONE0 | ro | retirements while no head was at age 0 | pool-age counters (13) |
| 0x36C | PERF_AGE_RET_H2_0 | ro | retirements whose queue's second record was at age 0 | pool-age counters (13) |
| 0x370 | PERF_AGE_CYC_H2_0 | ro | cycles with one or more second records at age 0 | pool-age counters (13) |
| 0x374 | PERF_QDEPTH_CFG | rw | bank-queue depth under test, write and read | pool-age counters (13) |
| 0x378 | PERF_QDEPTH_WR_MAX | ro | deepest write bank queue in the window | pool-age counters (13) |
| 0x37C | PERF_QDEPTH_RD_MAX | ro | deepest read bank queue in the window | pool-age counters (13) |
| 0x380 | PERF_QDEPTH_WR_OVER | ro | write pushes at or over the depth under test | pool-age counters (13) |
| 0x384 | PERF_QDEPTH_RD_OVER | ro | read pushes at or over the depth under test | pool-age counters (13) |
| 0xFF0 | ID | const | constant identity word | none (constant) |
| 0xFF4 | BUILD | const | constant build word (reads 0) | none (constant) |

: Table 16.3: gabbro_csr register summary, 90 registers (offsets from gabbro_csr.md:17-106)

## Field tables

### Conventions

Access codes: `rw` is read-write storage; `ro` is a live read of a core
signal (`sw = r; hw = w`, no storage, no reset); `ro const` is a constant
(`sw = r; hw = na`); `rw pulse` is a PeakRDL `singlepulse` field: a write of 1
drives the core for one cycle and the field reads back 0; `wo pulse` is the
same with no read access. There are no `w1c` fields in this map. Reserved
fields (`RSVD*`) are `ro const` 0 and are omitted from the tables.

"Core port" is the `gabbro_core` port the field connects to in
`gabbro_top_geared.sv`, with the line. Every `hw = w` field of the map is
driven in `gabbro_top_geared.sv:511-586`, on top of a default of 0
(`gabbro_top_geared.sv:512`), and every `hw = r` field is read there: the map
has no unwired field. "inert" means the field reaches a core port but
nothing behind that port uses it in gabbro's build.

### Control, status and identity

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| CTRL.init_force_restart | 1 | rw pulse | 0 | Write 1 to re-run the DDR3 init sequence with the current `INIT_*` and `MR0`-`MR3` values. A single pulse; reads 0 (`gabbro_csr.rdl:69-91`). The sequencer restarts on the rising edge (`mc_xddr3_init_sequencer.sv:273-277`). `STATUS.init_done` drops, no new ACT, RD or WR is issued, host requests keep being accepted and wait in the queues. Before RESET# falls the controller quiesces: every open bank is closed by a PRE, every read issued has returned, every write committed has handed over its data (`gabbro_core.sv:816-850`). Array contents are not promised across RESET# | `init_restart_i` (`gabbro_top_geared.sv:777`) to the init sequencer (`gabbro_core.sv:878`) and to the scheduler plane's port, which is unused in external-init mode (`gabbro_core.sv:1126`) |
| STATUS.init_done | 0 | ro | live | 1 once the init sequence has completed | `init_done_o` (`gabbro_top_geared.sv:513`, `gabbro_top_geared.sv:783`), from the init sequencer (`gabbro_core.sv:892`) |

: Table 16.4: CTRL (0x000) and STATUS (0x004)

Bit 0 of CTRL is reserved: it is granite's `init_start`, which gabbro does
not need because init starts by itself when the PHY raises
`dfi_init_complete` (`gabbro_csr.rdl:63-67`). Software must program every
init-time register (`INIT_TIMING0/1/2`, `MR0`-`MR3`) before that, or pulse
`init_force_restart` after changing them.

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| ID.version | 7:0 | ro const | 0x01 | Build version (`gabbro_csr.rdl:925`) | none |
| ID.memtype | 15:8 | ro const | 0x00 | 0 = DDR3 | none |
| ID.n_phases | 23:16 | ro const | 0x04 | DFI phases per controller cycle. A constant 4 on every build, whatever `DFI_RATE` the build sets | none |
| ID.module_id | 31:24 | ro const | 0xD3 | Fixed module identifier of gabbro (granite's is 0xD2, `gabbro_csr.rdl:928`) | none |
| BUILD.VAL | 31:0 | ro const | 0x0 | Declared build hash; reads 0 (`gabbro_csr.rdl:934`) | none |

: Table 16.5: ID (0xFF0) and BUILD (0xFF4)

### Address map and hash

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| ADDR_MAP.bank_lsb | 4:0 | rw | 10 | Position of the bank field in the device-word address; the column fills below and above it. 10 = `COL_WIDTH`, row-major. Must be at least log2(`DRAM_BL`) so a burst stays in one bank; the RTL clamps (`gabbro_csr.rdl:337-345`) | `bank_lsb_i` (`gabbro_top_geared.sv:731`) to the axi4-plane (`gabbro_core.sv:608`) |
| ADDR_MAP.hash_en | 8 | rw | 0 | 1 = bank = bank XOR fold(row) XOR hash_seed | `hash_en_i` (`gabbro_top_geared.sv:732`, `gabbro_core.sv:609`) |
| ADDR_MAP.hash_seed | 23:16 | rw | 0x00 | Hash seed; the low bank-width bits are used (`gabbro_csr.rdl:349`) | `hash_seed_i` (`gabbro_top_geared.sv:733`, `gabbro_core.sv:610`) |

: Table 16.6: ADDR_MAP (0x04C)

### Scheduler policy

The scheduler registers are one block, defined once in `common-ip/regs/mc_sched_csr.rdl` and placed at the same offsets in every controller's map. The block, its rules, every field and every reset are described in the shared chapter [The scheduler register block](../../shared_mas/ch_sched_registers/01_sched_registers.md). This section gives what is particular to gabbro: which fields are live in this build and where each is wired.

gabbro's map places six of the block's registers, each as an instance of
the shared type with gabbro's reset values as the type's parameters:
`SCHED_POLICY` 0x068 (`gabbro_csr.rdl:507-513`), `SCHED_WR_WM` 0x06C
(`gabbro_csr.rdl:515-520`), `PAGE_POLICY_CFG` 0x070
(`gabbro_csr.rdl:522-524`), `PAGE_TIMEOUT_CFG` 0x074
(`gabbro_csr.rdl:526-528`), `TIMINGS_RP_AP` 0x078
(`gabbro_csr.rdl:175-178`) and `SCHED_DIR_RP` 0x194
(`gabbro_csr.rdl:595-598`). The other five registers of the block,
`SCHED_KNOBS` 0x1A0, `SCHED_FR_DIR` 0x1A4, `SCHED_FAIR_CFG` 0x1AC,
`SCHED_DIR_ADAPT` 0x1D0 and `SCHED_DIR_STARVE` 0x1D4, control the knob
latch, the per-entry core's direction register, the streak cap and the
adaptive direction switch. gabbro builds none of those
(`CFG_RUNTIME_POLICY_KNOBS`, `CFG_HAS_STREAK_CAP` and `CFG_DIR_ADAPT` are
0, `gabbro_sched_cfg.svh:63`, `:48`, `:42`), so the five offsets are holes
in gabbro's map (Table 16.35). `SCHED_POLICY` and `SCHED_WR_WM` are in this
section, the page-policy pair is under "Page policy" and `TIMINGS_RP_AP` is
under "JEDEC timings".

gabbro builds the per-bank pick core (`CFG_SCHED_CORE` = 1,
`MC_SCHED_BANK_PICK`, `gabbro_sched_cfg.svh:17`, bound at
`gabbro_core.sv:997`). That core reads only some of the scheduler inputs:
`mc_scheduler_plane` marks `sched_order_mode_i`, `sched_row_sel_i`,
`sched_col_sel_i`, `sched_access_pref_i`, `sched_wr_high_wm_i`,
`sched_wr_low_wm_i`, `sched_prio_sub_i` and `sched_qos_en_i` unused on the
bank-pick branch (`mc_scheduler_plane.sv:1726-1729`). They feed only the
per-entry (FR-FCFS) pick core. In gabbro these fields are therefore inert even
though they are wired to core ports.

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| SCHED_POLICY.order_mode | 1:0 | rw | 0 | RDL: 0 build default, 1 in-order, 2 FR-FCFS, 3 age threshold | `sched_order_mode_i` (`gabbro_top_geared.sv:716`). Inert on the bank-pick core |
| SCHED_POLICY.prio_sub | 3:2 | rw | 0 | RDL: priority sub-policy | `sched_prio_sub_i` (`gabbro_top_geared.sv:727`). Inert |
| SCHED_POLICY.row_sel | 5:4 | rw | 0 | RDL: row-arbiter select | `sched_row_sel_i` (`gabbro_top_geared.sv:717`). Inert |
| SCHED_POLICY.col_sel | 7:6 | rw | 0 | RDL: column-arbiter select | `sched_col_sel_i` (`gabbro_top_geared.sv:718`). Inert |
| SCHED_POLICY.access_pref | 9:8 | rw | 0 | RDL: column / row / precharge class preference | `sched_access_pref_i` (`gabbro_top_geared.sv:719`). Inert |
| SCHED_POLICY.qos_en | 11 | rw | 0 | RDL: factor AxQOS into the pick | `sched_qos_en_i` (`gabbro_top_geared.sv:728`). Inert |
| SCHED_POLICY.dual_issue | 12 | rw | 1 | Row lane: a ready demand ACT or PRE to another bank rides the same DFI word as a column, on `DFI_PHASE.row_phase`. Effective only when all of these hold: the build has `DUAL_ISSUE = 1`, `row_phase` differs from both `rd_phase` and `wr_phase`, and there is one column command per DFI word (`gabbro_core.sv:518-521`). Reset 1 = `CFG_DUAL_ISSUE` (`gabbro_sched_cfg.svh:23`, `gabbro_csr.rdl:508`); the reset was 0 until MC-063. The lane is still inert out of reset: `DFI_PHASE` resets all three phases to 0, so `row_phase` equals both column phases until the host writes the board phases (`mc_sched_csr.rdl:104-107`). Static: change only while idle | `dual_issue_en_i` (`gabbro_top_geared.sv:788`), gated into `w_dual_en` (`gabbro_core.sv:519`) and sent to the scheduler (`gabbro_core.sv:1060`) |
| SCHED_POLICY.fast_rd_release | 13 | rw | 1 | Fast read release: after the command line has been idle for `CMD_DELAY` plus the largest programmed timing, commands skip the `CMD_DELAY` write-data lead until the next WRITE, which takes the full delay again. 0 = the uniform delay. Effective only in a build with the release path (`CFG_FAST_RD_RELEASE` = 1, `gabbro_sched_cfg.svh:24`, bound at `gabbro_core.sv:1004`). Reset 1 = `CFG_FAST_RD_RELEASE` (`gabbro_csr.rdl:509`). May be changed at any time: clearing it only returns the stream to the uniform delay (`mc_sched_csr.rdl:109-112`). New in gabbro's map with MC-063; before it the core tied the plane input to `CFG_FAST_RD_RELEASE` | `fast_rd_en_i` (`gabbro_top_geared.sv:789`, `gabbro_core.sv:272`) to the scheduler plane (`gabbro_core.sv:1067`) |
| SCHED_POLICY.fast_rearm_span | 14 | rw | 1 | Re-arm rule of the fast read release. 0 = the idle-run rule: after a WRITE the release re-arms only once the command line has been idle `CMD_DELAY` plus the largest programmed timing. 1 = the span rule: it re-arms as soon as every spacing an earlier delayed command started has expired at the DFI (memory-controllers BUG-009). Effective only in a build with `FAST_REARM_SPAN = 1` (the core parameter, default `CFG_FAST_REARM_SPAN`, `gabbro_core.sv:80`, `gabbro_sched_cfg.svh:25`). Reset 1 = `CFG_FAST_REARM_SPAN` (`gabbro_csr.rdl:510`, `mc_sched_csr.rdl:114-117`). New in gabbro's map with MC-063; before it the core tied the plane input to `CFG_FAST_REARM_SPAN` | `fast_rearm_span_i` (`gabbro_top_geared.sv:790`, `gabbro_core.sv:273`) to the scheduler plane (`gabbro_core.sv:1068`) |
| SCHED_POLICY.age_thresh | 23:16 | rw | 4 | Aged-head threshold of the store's pool age, in cycles. An entry is pushed at the largest live age across all 16 bank queues plus one (unless a retirement lands on the same edge; 0 into an empty pool), and every age steps toward 0 on each retirement, so age 0 marks the pool's oldest. A bank-queue head that has sat at age 0 for `age_thresh` - 1 cycles is aged (`mc_bank_fifo_store.sv:1536-1537`), and the pick core takes aged heads first inside a class, round-robin among them. 0 = off (`mc_bank_fifo_store.sv:1519`). It is the tie-break only: the row lane and the precharge courtesy ignore it (`CFG_LANE_AGED` = 0, `CFG_PRE_COURTESY_AGED` = 0, `gabbro_sched_cfg.svh:32-33`, bound at `gabbro_core.sv:1012-1013`). Reset 4, granite's value (`gabbro_csr.rdl:511`). The bandwidth and latency ratios quoted in the shared description (`mc_sched_csr.rdl:121-124`) were measured on granite. On gabbro the Genesys2 board pass of 2026-12-26 (`sku100mc058`) ran at this reset, 0 mismatched (Chapter 18); no other threshold has been measured on gabbro. Inert in a build with `HAS_AGE = 0` | `sched_age_thresh_i` (`gabbro_top_geared.sv:729`) to the store (`gabbro_core.sv:759`) |
| SCHED_POLICY.dir_mode | 24 | rw | 0 | Direction register mode. 0 = symmetric. 1 = read priority, using `SCHED_DIR_RP` (`mc_sched_csr.rdl:126-129`). The read-priority logic is built (`CFG_HAS_RD_PRIO` = 1, `gabbro_sched_cfg.svh:36`; `gabbro_core.sv:1016`). The reset 0 equals `CFG_RD_PRIO_EN` (`gabbro_sched_cfg.svh:37`, `gabbro_csr.rdl:512`). Change only while idle | `sched_rd_prio_en_i` (`gabbro_top_geared.sv:724`, `gabbro_core.sv:1194`) |

: Table 16.7: SCHED_POLICY (0x068)

Bits 10, 15 and 31:25 are reserved and read 0. The register resets to
0x00047000: `dual_issue`, `fast_rd_release` and `fast_rearm_span` at 1 and
`age_thresh` at 4. Until MC-063 it reset to 0x00040000.

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| SCHED_DIR_RP.wr_starve | 11:0 | rw | 512 | Read-priority write-starvation bound, cycles. 0 = never. Read only when `dir_mode = 1` (`mc_sched_csr.rdl:249-264`). Reset = `CFG_WR_STARVE` (`gabbro_sched_cfg.svh:38`, `gabbro_csr.rdl:596`) | `sched_wr_starve_i` (`gabbro_top_geared.sv:725`, `gabbro_core.sv:1195`) |
| SCHED_DIR_RP.wr_burst | 23:16 | rw | 128 | Read-priority write hold cap, columns. 0 = no cap (`mc_sched_csr.rdl:268-271`). Reset = `CFG_WR_BURST` (`gabbro_sched_cfg.svh:39`, `gabbro_csr.rdl:597`) | `sched_wr_burst_i` (`gabbro_top_geared.sv:726`, `gabbro_core.sv:1196`) |

: Table 16.8: SCHED_DIR_RP (0x194)

Six resets of this block are scheduler settings: `SCHED_POLICY.dual_issue` (1), `fast_rd_release` (1), `fast_rearm_span` (1) and `dir_mode` (0), and `SCHED_DIR_RP.wr_starve` (512) and `wr_burst` (128) must equal `CFG_DUAL_ISSUE`, `CFG_FAST_RD_RELEASE`, `CFG_FAST_REARM_SPAN`, `CFG_RD_PRIO_EN`, `CFG_WR_STARVE` and `CFG_WR_BURST` in gabbro's settings file (`gabbro_sched_cfg.svh:23-25`, `:37-39`). The tests `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` and `perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tests/macro/test_gabbro_csr_map.py` fail if they do not. The file and its settings are in Chapter 17; the comparison across controllers is in the common MAS, [Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what).

The shared descriptions tell software to change `dual_issue`, `dir_mode`
and `SCHED_DIR_RP` only while the controller is idle
(`mc_sched_csr.rdl:104-107`, `mc_sched_csr.rdl:126-129`,
`mc_sched_csr.rdl:249-257`). gabbro does not enforce that. Its scheduler
plane is built without the knob latch (`CFG_RUNTIME_POLICY_KNOBS` = 0,
`gabbro_sched_cfg.svh:63`, bound at `gabbro_core.sv:1037`), so the values
pass straight through rather than being latched at a quiet point
(`mc_scheduler_plane.sv:1200`). The idle rule is a software obligation and
also the condition of the false-path rule.

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| SCHED_WR_WM.wr_high_wm | 7:0 | rw | 0x02 | Write-drain start watermark. Inert in gabbro (`mc_sched_csr.rdl:145-149`) | `sched_wr_high_wm_i` (`gabbro_top_geared.sv:720`), unused on the bank-pick core |
| SCHED_WR_WM.wr_low_wm | 15:8 | rw | 0x01 | Write-drain stop watermark. Inert | `sched_wr_low_wm_i` (`gabbro_top_geared.sv:723`), unused |
| SCHED_WR_WM.wr_batch_max | 23:16 | ro const | 0xFF | Reports the direction batch cap, `GABBRO_DIR_BATCH_MAX` = 255 (`gabbro_pkg.sv:68`). The shared type makes the field read-only here through its `WR_BATCH_MAX_SW` parameter (`gabbro_csr.rdl:518-519`); it is read-write on the research class. The core's cap does not come from this field: `sched_wr_batch_max_i` is tied to the top's build parameter `DIR_BATCH_MAX` (`gabbro_top_geared.sv:722`, `gabbro_top_geared.sv:102`). A build that overrides `DIR_BATCH_MAX` runs a different cap while this field still reads 0xFF | none (constant); the cap reaches the pick core at `mc_scheduler_plane.sv:1686` |

: Table 16.9: SCHED_WR_WM (0x06C)

### Page policy

Two separate mechanisms set the page policy. `REFRESH_TUNING.page_policy_or`
picks the static policy the pick core uses for its own auto-precharge
decision. `PAGE_POLICY_CFG` selects the runtime page-policy engine
(`mc_page_policy`) inside the scheduler plane. The register name
`REFRESH_TUNING` is historical (the address is granite's,
`gabbro_csr.rdl:324-326`); no field of it touches refresh.

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| REFRESH_TUNING.page_policy_or | 3:2 | rw | 0 | Static page policy. 1 = open, 2 = close; 0 and 3 select the build default, which is open (`gabbro_top_geared.sv:608-615`) | decoded to `w_page_policy`, then `page_policy_i` (`gabbro_top_geared.sv:713`) to the scheduler plane (`gabbro_core.sv:1059`) |

: Table 16.10: REFRESH_TUNING (0x048)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| PAGE_POLICY_CFG.policy_mode | 2:0 | rw | 4 | 0 build default, 1 static open, 2 static close, 3 fixed open (idle-timeout background precharge), 4 hybrid (RTL name `MODE_DRAIN_TIMEOUT`, `mc_page_policy.sv:236`): auto-precharge on the column when a different row is queued behind it, otherwise the idle timeout. 5 to 7 are retired and fall through to the build default (`mc_sched_csr.rdl:191-194`). Mode decode at `mc_page_policy.sv:272-297`. Reset 4 is granite's default, chosen on DDR2 and not re-measured on DDR3 (`gabbro_csr.rdl:522-524`) | `page_mode_i` (`gabbro_top_geared.sv:714`, `gabbro_core.sv:1070`) to `mc_page_policy.policy_mode_i` (`mc_scheduler_plane.sv:893`) |

: Table 16.11: PAGE_POLICY_CFG (0x070)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| PAGE_TIMEOUT_CFG.tr_init | 7:0 | rw | 2 | Idle cycles a row is held open before the background precharge, for fixed open (mode 3) and for the rows hybrid (mode 4) does not auto-precharge. 0 disables the timeout entirely (`mc_sched_csr.rdl:209-212`). Reset 2 (`gabbro_csr.rdl:526-528`) | `page_tr_init_i` (`gabbro_top_geared.sv:715`, `gabbro_core.sv:1071`) to `mc_page_policy.tr_init_i` (`mc_scheduler_plane.sv:895`) |

: Table 16.12: PAGE_TIMEOUT_CFG (0x074)

### JEDEC timings

All JEDEC windows are counts of controller (`aclk`) cycles of command
spacing, enforced as exactly N (`gabbro_csr.rdl:112-118`). The per-bank
windows (tRC, tRCD, tRP, tRAS, tWR, tRTP, tRP_AP_RD, tRP_AP_WR) run in 5-bit
per-bank timers (`BANK_TW = 5`, `gabbro_top_geared.sv:86`,
`gabbro_core.sv:119-121`). A value above 31 is still enforced in full but
arms the bank timers' out-of-range guard, which costs a large amount of
throughput; every reset value is far below 31 (`gabbro_csr.rdl:119-129`).
Under `FIXED_TIMINGS = 1` every field in this group except tREFI is replaced by a build
constant (see "Registers ignored in some builds").

Table 16.13 decodes the resets. The "JEDEC source" column is the value the
RDL states for the Genesys2 part at 100 MHz (10 ns per controller cycle,
4 DRAM clocks per cycle).

| Field | Reset (cycles) | JEDEC source stated in the RDL | Equal `T_*` default |
|---|---|---|---|
| tRC | 6 | 48.75 ns (`gabbro_csr.rdl:131`) | `T_RC` 6 (`gabbro_core.sv:156`) |
| tRCD | 3 | 13.75 ns (`gabbro_csr.rdl:132`) | `T_RCD` 3 (`gabbro_core.sv:155`) |
| tRP | 3 | 13.75 ns (`gabbro_csr.rdl:133`) | `T_RP` 3 (`gabbro_core.sv:155`) |
| tRAS | 5 | 35 ns (`gabbro_csr.rdl:134`) | `T_RAS` 5 (`gabbro_core.sv:155`) |
| tRFC | 27 | 260 ns, 4 Gb part (`gabbro_csr.rdl:143`) | `T_RFC` 27 (`gabbro_core.sv:159`) |
| tREFI | 624 | 7.8 us at the 80 MHz build's cycle; 780 at 100 MHz (`gabbro_csr.rdl:144`) | none: a register in every build |
| tRRD | 2 | not stated (`gabbro_csr.rdl:152`) | `T_RRD` 2 (`gabbro_core.sv:157`) |
| tFAW | 6 | 50 ns (`gabbro_csr.rdl:153`) | `T_FAW` 6 (`gabbro_core.sv:157`) |
| tWTR | 4 | command to command: WL + BL/2 + tWTR (`gabbro_csr.rdl:154`) | `T_WTR` 4 (`gabbro_core.sv:157`) |
| tCCD | 1 | floored at one burst's DQ occupancy (`gabbro_csr.rdl:155`) | `T_CCD` 1 (`gabbro_core.sv:158`) |
| tWR | 5 | command to command: WL + BL/2 + tWR (`gabbro_csr.rdl:169`) | `T_WR` 5 (`gabbro_core.sv:156`) |
| tRTP | 2 | not stated (`gabbro_csr.rdl:187`) | `T_RTP` 2 (`gabbro_core.sv:156`) |
| tRTW | 8 | the PHY read window floor (`gabbro_csr.rdl:188`, `gabbro_core.sv:150-151`) | `T_RTW` 8 (`gabbro_core.sv:158`) |
| tRP_AP_RD, tRP_AP_WR | 3, 3 | tRP's reset (`gabbro_csr.rdl:178`) | `T_RP` 3 (`gabbro_core.sv:417-418`) |

: Table 16.13: JEDEC timing resets in controller cycles (the Genesys2 100 MHz point)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| TIMINGS_RC_RCD_RP_RAS.tRC | 7:0 | rw | 6 | ACT to ACT, same bank | `t_rc_i` (`gabbro_top_geared.sv:738`) |
| TIMINGS_RC_RCD_RP_RAS.tRCD | 15:8 | rw | 3 | ACT to column | `t_rcd_i` (`gabbro_top_geared.sv:735`) |
| TIMINGS_RC_RCD_RP_RAS.tRP | 23:16 | rw | 3 | PRE to ACT | `t_rp_i` (`gabbro_top_geared.sv:736`) |
| TIMINGS_RC_RCD_RP_RAS.tRAS | 31:24 | rw | 5 | ACT to PRE | `t_ras_i` (`gabbro_top_geared.sv:737`) |

: Table 16.14: TIMINGS_RC_RCD_RP_RAS (0x010)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| TIMINGS_RFC_REFI.tRFC | 15:0 | rw | 27 | REF to the next ACT or REF; the full 16 bits are used (`gabbro_csr.rdl:143`) | `t_rfc_i` (`gabbro_top_geared.sv:751`) to the scheduler plane (`gabbro_core.sv:1109`) |
| TIMINGS_RFC_REFI.tREFI | 31:16 | rw | 624 | Average refresh interval, a maximum | `t_refi_i` (`gabbro_top_geared.sv:749`) to the refresh controller (`gabbro_core.sv:941`) |

: Table 16.15: TIMINGS_RFC_REFI (0x014)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| TIMINGS_RRD_FAW_WTR_CCD.tRRD | 7:0 | rw | 2 | ACT to ACT, different banks | `t_rrd_i` (`gabbro_top_geared.sv:744`) |
| TIMINGS_RRD_FAW_WTR_CCD.tFAW | 15:8 | rw | 6 | Four-activate window: at most four ACTs per rank in it | `t_faw_i` (`gabbro_top_geared.sv:743`) |
| TIMINGS_RRD_FAW_WTR_CCD.tWTR | 23:16 | rw | 4 | Write to read, command to command | `t_wtr_i` (`gabbro_top_geared.sv:745`) |
| TIMINGS_RRD_FAW_WTR_CCD.tCCD | 31:24 | rw | 1 | Column to column. Floored in the core: a value below `BURST_WORDS` is raised to `BURST_WORDS` (`gabbro_core.sv:431-434`), so the enforced value is max(tCCD, BURST_WORDS), not exactly N | `t_ccd_i` (`gabbro_top_geared.sv:747`), floored to `w_t_ccd_eff` (`gabbro_core.sv:1100`) |

: Table 16.16: TIMINGS_RRD_FAW_WTR_CCD (0x018)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| TIMINGS_CL_CWL_WR.CL | 7:0 | ro | live | CAS latency, decoded by the mode-register shadow from the MR0 value the init sequence wrote (CL = MR0[6:4] + 4, plus 8 when MR0[2] is set, `mc_xddr3_mode_register.sv:191`). Reads 0 from reset until the first init MRS (`mc_xddr3_mode_register.sv:256`); 6 with the reset MR0 | `cl_o` (`gabbro_top_geared.sv:515`, `gabbro_top_geared.sv:778`), from `u_mode_reg` (`gabbro_core.sv:910`) |
| TIMINGS_CL_CWL_WR.CWL | 15:8 | ro | live | CAS write latency, decoded from MR2 (CWL = MR2[5:3] + 5, `mc_xddr3_mode_register.sv:202`). Reads 0 until the first init MRS; 5 with the reset MR2 | `cwl_o` (`gabbro_top_geared.sv:516`, `gabbro_top_geared.sv:779`, `gabbro_core.sv:911`) |
| TIMINGS_CL_CWL_WR.tWR | 23:16 | rw | 5 | WR to PRE, command to command | `t_wr_i` (`gabbro_top_geared.sv:739`) |
| TIMINGS_CL_CWL_WR.bl_dec | 27:24 | ro | live | Burst length in device beats, decoded from MR0[1:0] (`mc_xddr3_mode_register.sv:139-146`). Reads 4 from reset until the first init MRS (`mc_xddr3_mode_register.sv:258`); 8 with the reset MR0 | `bl_o` (`gabbro_top_geared.sv:517`, `gabbro_top_geared.sv:780`, `gabbro_core.sv:912`) |

: Table 16.17: TIMINGS_CL_CWL_WR (0x01C)

CL, CWL and `bl_dec` are a cross-check of what the init sequence loaded,
not a control: the DRAM's latencies are whatever `MR0` and `MR2` encode, the
read path's latency is `PHY_TIMING.t_rddata_en` and the write path's is
`PHY_TIMING.t_phy_wrlat` (`gabbro_csr.rdl:159-165`). No logic in the core
reads the three decoded values; they go only to these fields.

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| TIMINGS_RP_AP.tRP_AP_RD | 7:0 | rw | 3 | Cycles from an RDA's self-close fire to the next ACT to that bank (`mc_sched_csr.rdl:224-238`). Reset 3, tRP's reset (`gabbro_csr.rdl:175-178`). The register was at 0x050 until MC-063 | `t_rp_ap_rd_i` (`gabbro_top_geared.sv:741`) |
| TIMINGS_RP_AP.tRP_AP_WR | 15:8 | rw | 3 | Same for a WRA | `t_rp_ap_wr_i` (`gabbro_top_geared.sv:742`) |

: Table 16.18: TIMINGS_RP_AP (0x078)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| TIMINGS_RTP_RTW.tRTP | 7:0 | rw | 2 | Read to precharge | `t_rtp_i` (`gabbro_top_geared.sv:740`) |
| TIMINGS_RTP_RTW.tRTW | 15:8 | rw | 8 | Read to write turnaround. Floored in the top: the core receives max(tRTW, `t_rddata_en` + `RD_EN_CYC_TOP` - `t_phy_wrlat`), with the floor clamped to 0 to 255 (`gabbro_top_geared.sv:617-636`). `RD_EN_CYC_TOP` is one read's DQ occupancy in DFI cycles, 1 on the Genesys2 geometry (`gabbro_top_geared.sv:240-248`). A value below the floor is not enforced as written | `t_rtw_i` = `w_t_rtw_eff` (`gabbro_top_geared.sv:746`) |

: Table 16.19: TIMINGS_RTP_RTW (0x054)

### Refresh

gabbro builds the elastic DDR3 refresh controller, `mc_xddr3_refresh_ctrl`
(`u_refresh`, `gabbro_core.sv:936-973`), outside the scheduler plane. It is
all-bank refresh only: the per-bank inputs are tied off
(`gabbro_core.sv:942-944`). The scheduler plane's own postpone, pull-in
and mode inputs are tied to 0 (`gabbro_core.sv:1111-1115`); the plane keeps
only tRFC, for the recovery after a REF. The test input `refi_reload_i`
(`gabbro_top_geared.sv:152`, `gabbro_top_geared.sv:750`) is a port, not a
register.

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| REF_CTRL.postpone_limit | 7:4 | rw | 0 | Refreshes that may be postponed under demand. 0 = strict: request as soon as one is owed. The RDL gives the range as 0 to 8 (`gabbro_csr.rdl:539`); the RTL clamps the value to 6 (`mc_xddr3_refresh_ctrl.sv:192-195`) | `ref_postpone_i` (`gabbro_top_geared.sv:753`) to `postpone_limit_i` (`gabbro_core.sv:947`) |
| REF_CTRL.pullin_limit | 11:8 | rw | 0 | Refreshes that may be pulled in while idle, banked as credit. 0 = never. Clamped to 8 (`mc_xddr3_refresh_ctrl.sv:196`) | `ref_pullin_i` (`gabbro_top_geared.sv:754`) to `pullin_limit_i` (`gabbro_core.sv:948`) |
| REF_CTRL.elastic_en | 13 | rw | 0 | 1 = demand-aware elastic refresh (mode A): the two streak fields below take effect. 0 = the idle test uses a fixed 16 cycles (`mc_xddr3_refresh_ctrl.sv:216`) | `ref_elastic_en_i` (`gabbro_top_geared.sv:755`, `gabbro_core.sv:950`) |
| REF_CTRL.tcr_en | 14 | rw | 0 | 1 = temperature-compensated refresh (mode B): `trefi_derate` shortens the interval | `ref_tcr_en_i` (`gabbro_top_geared.sv:758`, `gabbro_core.sv:953`) |
| REF_CTRL.trefi_derate | 16:15 | rw | 0 | Refresh-rate derate: 0 = 1x, 1 = 2x, 2 = 4x; 3 is clamped to 4x (`mc_xddr3_refresh_ctrl.sv:154-156`). Read only when `tcr_en` = 1 | `ref_trefi_derate_i` (`gabbro_top_geared.sv:759`, `gabbro_core.sv:954`) |
| REF_CTRL.pullin_idle_streak | 24:17 | rw | 16 | Idle cycles before a pull-in may start (mode A) | `ref_pullin_idle_streak_i` (`gabbro_top_geared.sv:756`, `gabbro_core.sv:951`) |
| REF_CTRL.postpone_demand_streak | 31:25 | rw | 1 | Demand cycles before the postpone engages (mode A) | `ref_postpone_demand_streak_i` (`gabbro_top_geared.sv:757`, `gabbro_core.sv:952`) |
| PHY_TIMING.refresh_burst | 23:20 | rw | 1 | REF commands drained per refresh request, 1 to 8. The drain loads min(`refresh_burst`, refreshes owed), and a load of 0 is raised to 1 (`mc_xddr3_refresh_ctrl.sv:310-311`, `mc_xddr3_refresh_ctrl.sv:328-329`), so a value of 0 behaves as 1 | `refresh_burst_i` (`gabbro_top_geared.sv:752`) to the refresh controller (`gabbro_core.sv:943`) and the scheduler plane (`gabbro_core.sv:1110`) |

: Table 16.20: REF_CTRL (0x140) and the refresh field of PHY_TIMING (0x064)

With every `REF_CTRL` field at its reset the refresh is strict
(`gabbro_csr.rdl:532-536`). Bits 3:0 and bit 12 are reserved: they are the
refresh-mode and per-bank-refresh fields of the DDR3 register set, which
gabbro does not carry (`gabbro_csr.rdl:538`, `gabbro_csr.rdl:541`).

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| REF_STATUS.ref_pending | 3:0 | ro | live | Refreshes owed | `ref_pending_o` (`gabbro_top_geared.sv:534`, `gabbro_top_geared.sv:760`), from `pending_refreshes_o` (`gabbro_core.sv:962`) |
| REF_STATUS.drain_remaining | 7:4 | ro | live | REFs left in the current drain | `obs_ref_drain_remaining_o` (`gabbro_top_geared.sv:535`, `gabbro_top_geared.sv:762`, `gabbro_core.sv:967`) |
| REF_STATUS.pullin_credit | 11:8 | ro | live | Pull-in credit held | `obs_ref_pullin_credit_o` (`gabbro_top_geared.sv:536`, `gabbro_top_geared.sv:764`, `gabbro_core.sv:970`) |
| REF_STATUS.refi_cnt | 31:16 | ro | live | tREFI countdown, cycles | `obs_ref_refi_cnt_o` (`gabbro_top_geared.sv:537`, `gabbro_top_geared.sv:761`, `gabbro_core.sv:966`) |
| REF_STATS_REF.VAL | 31:0 | ro | live | REF commands granted since reset; the counter is 16 bits and wraps, zero-extended into the 32-bit field. Read as a delta around a run | `obs_ref_grants_total_o` (`gabbro_top_geared.sv:538`, `gabbro_top_geared.sv:763`, `gabbro_core.sv:969`) |
| REF_STATS_POSTPONE.VAL | 31:0 | ro | live | Mode A: tREFI expiries withheld by the postpone. A 32-bit field since 2026-12-28 (scoria's layout; it was `15:0`); the counter behind it is 16 bits and saturates at `0xFFFF`, so bits 31:16 read 0 (`gabbro_csr.rdl:559-566`) | `obs_ref_postpone_events_o` (`gabbro_top_geared.sv:539`, `gabbro_top_geared.sv:765`, `gabbro_core.sv:971`) |
| REF_STATS_PULLIN.VAL | 31:0 | ro | live | Mode A: early grants taken under pull-in credit. A 32-bit field since 2026-12-28 (scoria's layout; it was `15:0`); the counter is 16 bits and saturates at `0xFFFF`, so bits 31:16 read 0 (`gabbro_csr.rdl:569-576`) | `obs_ref_pullin_events_o` (`gabbro_top_geared.sv:540`, `gabbro_top_geared.sv:766`, `gabbro_core.sv:972`) |

: Table 16.21: REF_STATUS (0x198), REF_STATS_REF (0x15C), REF_STATS_POSTPONE (0x1D8), REF_STATS_PULLIN (0x1DC)

### Initialization

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| INIT_TIMING0.t_init_wait | 15:0 | rw | 50000 | Used three times, back to back: (1) after the PHY reports `dfi_init_complete`, before RESET# is driven low; (2) RESET# held low; (3) CKE held low after RESET# rises. 500 us at 100 MHz = 50000 (625 us on the 80 MHz build) (`gabbro_csr.rdl:360-370`). On a runtime restart window (1) runs with RESET# still high while the command and write-data path drains, so the value must be at least 64 cycles (`gabbro_csr.rdl:79-82`) | `t_init_wait_i` (`gabbro_top_geared.sv:768`) to the init sequencer (`gabbro_core.sv:867`) |
| INIT_TIMING0.t_dll_wait | 31:16 | rw | 128 | tDLLK, 512 DRAM clocks; waited together with `t_zqinit_wait` after the ZQCL | `t_dll_wait_i` (`gabbro_top_geared.sv:769`, `gabbro_core.sv:868`) |
| INIT_TIMING1.t_mrd_wait | 7:0 | rw | 4 | Wait after each init MRS. One value serves every gap, so it must cover the larger of tMRD (MRS to MRS, 4 DRAM clocks) and tMOD (MRS to any other command, the larger of 12 DRAM clocks and 15 ns): 12 DRAM clocks = 3 cycles, plus the phase margin = 4 (`gabbro_csr.rdl:377-383`) | `t_mrd_wait_i` (`gabbro_top_geared.sv:770`, `gabbro_core.sv:871`) |
| INIT_TIMING2.t_xpr_wait | 15:0 | rw | 28 | tXPR, CKE high to the first MRS: the larger of 5 DRAM clocks and tRFC + 10 ns = 270 ns (`gabbro_csr.rdl:391`) | `t_xpr_wait_i` (`gabbro_top_geared.sv:771`, `gabbro_core.sv:869`) |
| INIT_TIMING2.t_zqinit_wait | 31:16 | rw | 128 | tZQinit, 512 DRAM clocks; waited with tDLLK (`gabbro_csr.rdl:392`) | `t_zqinit_wait_i` (`gabbro_top_geared.sv:772`, `gabbro_core.sv:870`) |

: Table 16.22: INIT_TIMING0 (0x058), INIT_TIMING1 (0x05C), INIT_TIMING2 (0x0C0)

The same init waits and mode-register values also reach the scheduler plane
(`gabbro_core.sv:1117-1126`), which is built without its own init sequencer
or mode register (`HAS_INIT_SEQUENCER = 0`, `HAS_MODE_REGISTER = 0`,
`gabbro_core.sv:988-989`). The init sequencer `u_init` is the only
consumer.

### Mode registers

The init sequencer loads these values in its MRS chain, in the order MR2,
MR3, MR1, MR0, followed by a ZQCL (`gabbro_csr.rdl:277-278`). A change takes
effect at the next init, started by `CTRL.init_force_restart` or by reset.
Chapter 10 has the full bit-level decode.

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| MR0.VAL | 15:0 | rw | 0x0420 | DDR3 MR0: fixed BL8 (A1:A0 = 00), CL 6 (A6:A4 = 010, A2 = 0), write recovery 6 (A11:A9 = 010). The init sequencer ORs in A8, the DLL reset, so the command carries VAL OR 0x100 (`mc_xddr3_init_sequencer.sv:196`, `mc_xddr3_init_sequencer.sv:470`). The RDL description says "Reset 0x0220" (`gabbro_csr.rdl:279`); the field's reset is 0x0420 (`gabbro_csr.rdl:285`), which is what the listed bit fields give | `mr0_i` (`gabbro_top_geared.sv:773`, `gabbro_core.sv:874`) |
| MR1.VAL | 15:0 | rw | 0x0006 | DDR3 MR1: DLL enabled (A0 = 0), output drive RZQ/7 (A5, A1 = 0, 1), RTT_nom RZQ/4 (A9, A6, A2 = 0, 0, 1), write leveling off (A7 = 0), additive latency 0 (`gabbro_csr.rdl:292-294`) | `mr1_i` (`gabbro_top_geared.sv:774`, `gabbro_core.sv:875`) |
| MR2.VAL | 15:0 | rw | 0x0200 | DDR3 MR2: CWL 5 (A5:A3 = 000), RTT_WR RZQ/4 (A10:A9 = 01), no auto self-refresh, normal self-refresh temperature range (`gabbro_csr.rdl:303-304`) | `mr2_i` (`gabbro_top_geared.sv:775`, `gabbro_core.sv:876`) |
| MR3.VAL | 15:0 | rw | 0x0000 | DDR3 MR3: multi-purpose register off (`gabbro_csr.rdl:313`) | `mr3_i` (`gabbro_top_geared.sv:776`, `gabbro_core.sv:877`) |

: Table 16.23: MR0-MR3 (0x020-0x02C)

The termination values in MR1 and MR2 act only when the controller drives
ODT, which is `PHY_TIMING.odt_static` (Table 16.25). Setting MR1 bit 7 puts
the DRAM in write-leveling mode at the next init; the mode-register shadow
reports it in `WRLVL_STATUS1.wrlvl_en`, and the write-leveling interface is
gated on it (Table 16.27).

### DFI phase, burst and PHY timing

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| DFI_PHASE.rd_phase | 2:0 | rw | 0 | DFI sub-phase that carries a READ command. Three bits since 2026-12-28, the layout of the pumice, scoria and granite maps (it was `1:0`). A value above `DFI_RATE` - 1 is not legal (0 to 3 on the 4-phase board build); the top clamps such a value to the build's last phase and never wraps it (`gabbro_top_geared.sv:638-654`). The reset is a placeholder, not derived for the Genesys2 PHY (`gabbro_csr.rdl:203-208`, `gabbro_csr.rdl:216`); the host derives and writes it (2 at the 100 MHz board point: `gabbro_device.py:123-146`, `gabbro_device.py:349`; `gabbro_csr.rdl:229`) | `rd_phase_i` (`gabbro_top_geared.sv:785`) to the DFI plane (`gabbro_core.sv:1353`) and the row-lane gate (`gabbro_core.sv:520`) |
| DFI_PHASE.wr_phase | 6:4 | rw | 0 | DFI sub-phase that carries a WRITE command; three bits since 2026-12-28 (it was `5:4`), same legal range and clamp. Reset is a placeholder (`gabbro_csr.rdl:217`); the host writes 3 at the 100 MHz board point | `wr_phase_i` (`gabbro_top_geared.sv:786`, `gabbro_core.sv:1354`, `gabbro_core.sv:520`) |
| DFI_PHASE.gear_ratio | 8:7 | ro | live (2 on the board build) | log2 of the DFI phases per controller cycle. Read-only and driven by the build since 2026-12-28 (`sw = r; hw = w`, `gabbro_csr.rdl:218-221`), the form pumice and granite have: the top drives the field from its parameter `GEAR_RATIO` = log2(`DFI_RATE`) (`gabbro_top_geared.sv:128`, `gabbro_top_geared.sv:541`), the same constant the core's gear input takes (`gabbro_top_geared.sv:795`), so the two cannot disagree. A write is ignored. It was a map constant 2 | none: reports the top's `GEAR_RATIO` |
| DFI_PHASE.bl | 12:9 | rw | 8 | JEDEC burst length the controller frames DFI words with; 8 on DDR3. The core derives from it the sub-command count per DFI word, the column stride and the phase stride (`gabbro_core.sv:441-450`). It must equal the burst length `MR0` programs into the DRAM | `bl_i` (`gabbro_top_geared.sv:796`) |
| DFI_PHASE.row_phase | 15:13 | rw | 0 | DFI sub-phase of every non-column command (ACT, PRE, REF, MRS, ZQ) and of the row lane; three bits since 2026-12-28 (it was `14:13`), same legal range and clamp. The row lane turns on only when it differs from both `rd_phase` and `wr_phase` (`gabbro_core.sv:520`). Reset 0 is the single-issue placement and is legal for the lane at the board point (read phase 2, write phase 3) (`gabbro_csr.rdl:223-230`). On a `DUAL_ISSUE = 1` build the value travels with each command word to the DFI plane (`gabbro_core.sv:505-507`); on a `DUAL_ISSUE = 0` build the port is unused (`gabbro_core.sv:508-511`). Static: change only while idle | `row_phase_i` (`gabbro_top_geared.sv:787`) |

: Table 16.24: DFI_PHASE (0x060)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| PHY_TIMING.t_phy_wrlat | 7:0 | rw | 1 | WRITE command to `dfi_wrdata_en`, DFI cycles. Also subtracted in the tRTW floor (`gabbro_top_geared.sv:627-632`). Reset is a placeholder, not derived for the Genesys2 PHY (`gabbro_csr.rdl:237-242`, `gabbro_csr.rdl:259`); the host writes its derived value (`gabbro_device.py:139`, `gabbro_device.py:350`) | `t_phy_wrlat_i` (`gabbro_top_geared.sv:791`, `gabbro_core.sv:1355`) |
| PHY_TIMING.t_rddata_en | 15:8 | rw | 6 | READ command to the `dfi_rddata_en` window, DFI cycles. Also added in the tRTW floor (`gabbro_top_geared.sv:626`). Reset is a placeholder (`gabbro_csr.rdl:260`); the host writes its derived value (`gabbro_device.py:138`, `gabbro_device.py:351`). The core's `T_RTW` default is derived from this placeholder (`gabbro_core.sv:150-151`) | `t_rddata_en_i` (`gabbro_top_geared.sv:792`, `gabbro_core.sv:1356`) |
| PHY_TIMING.memtype | 16 | ro const | 0 | 0 = DDR3. A constant: gabbro is DDR3 only and the core has no memory-type port and no LPDDR3 path (`gabbro_csr.rdl:243-249`, `gabbro_core.sv:396-397`). The bit is read-write in the pumice, scoria and granite maps; the 2026-12-28 register convergence left gabbro's read-only because there is nothing in the RTL for a written 1 to select | none (constant) |
| PHY_TIMING.refresh_burst | 23:20 | rw | 1 | See Table 16.20 | `refresh_burst_i` (`gabbro_top_geared.sv:752`) |
| PHY_TIMING.t_phy_wrdata | 25:24 | rw | 0 | DFI 3.1 tphy_wrdata: the DFI cycles `dfi_wrdata` and `dfi_wrdata_mask` trail `dfi_wrdata_en`, 0 to 3. 0 = data with its enable, taken unregistered from the DFI plane. 1 to 3 select a tap of a three-deep delay line in the core; the enable is not delayed (`gabbro_core.sv:1418-1445`). The Genesys2 PHY needs 1 (`gabbro_csr.rdl:250-253`); the host writes it (`gabbro_device.py:115-119`, `gabbro_device.py:144`) | `t_phy_wrdata_i` (`gabbro_top_geared.sv:793`) |
| PHY_TIMING.odt_static | 28 | rw | 1 | 1 = static ODT: DFI ODT is driven high on every rank and phase once init is done, low through power-up and the init MRS chain, and low again from the cycle a restart drops `init_done` (`gabbro_core.sv:1392-1416`). Without it the MR1 RTT_nom and MR2 RTT_WR values never act (`gabbro_csr.rdl:253-257`). 0 = ODT follows only the DFI plane's own ODT output | `odt_static_i` (`gabbro_top_geared.sv:794`, `gabbro_core.sv:1400`) |

: Table 16.25: PHY_TIMING (0x064)

### ZQ calibration and write leveling

These registers configure and report the DDR3 training plane,
`mc_xddr3_training_plane` (`u_train_plane`, `gabbro_core.sv:1244-1283`):
periodic ZQCS through the scheduler's ZQ port, and the write-leveling
interface. The init-time ZQCL is an init command and runs whatever these
registers hold (`gabbro_csr.rdl:401-403`).

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| ZQ_CFG.zq_enable | 0 | rw | 0 | 1 = issue periodic ZQCS. Runs only after init is done (`mc_xddr3_training_plane.sv:98`) | `zq_en_i` (`gabbro_top_geared.sv:798`, `gabbro_core.sv:1252`) |
| ZQ_CFG.placement | 2:1 | rw | 0 | 0 = request on interval expiry; 1 = defer while demand is queued. In the ZQ controller only the value 1 defers: 2 and 3 behave as 0 (`mc_xddr3_zq_ctrl.sv:152`, `mc_xddr3_zq_ctrl.sv:194`). In gabbro the value 1 also behaves as 0, because the training plane ties the ZQ controller's demand input to 0 (`mc_xddr3_training_plane.sv:106`; memory-controllers BUG-008, open). The field is inert in the current RTL | `zq_placement_i` (`gabbro_top_geared.sv:801`, `gabbro_core.sv:1255`) |
| ZQ_CFG.overdue_max | 15:3 | rw | 0 | Cap on the deferral, cycles; 0 = uncapped (`mc_xddr3_zq_ctrl.sv:197-198`). Inert in the current RTL: nothing is deferred while the demand input is tied to 0 (see `placement`) | `zq_overdue_max_i` (`gabbro_top_geared.sv:802`, `gabbro_core.sv:1256`) |
| ZQ_CFG.t_zqcs | 31:16 | rw | 16 | tZQCS, the bus-quiet hold after a ZQCS grant: 64 DRAM clocks = 16 cycles; the full 16 bits are used (`gabbro_csr.rdl:407`) | `t_zqcs_i` (`gabbro_top_geared.sv:800`) to the training plane (`gabbro_core.sv:1254`) and the scheduler's ZQ port (`gabbro_core.sv:1238`) |
| ZQ_INTERVAL.zq_interval | 31:0 | rw | 0 | Cycles between calibrations; 0 = disabled (`mc_xddr3_zq_ctrl.sv:105`) | `zq_interval_i` (`gabbro_top_geared.sv:799`, `gabbro_core.sv:1253`) |
| ZQ_STATUS.zqcs_total | 15:0 | ro | live | ZQCS issued since reset | `zq_total_o` (`gabbro_top_geared.sv:519`, `gabbro_top_geared.sv:804`, `gabbro_core.sv:1260`) |
| ZQ_STATUS.zq_busy | 16 | ro | live | In the tZQCS window after a grant | `zq_busy_o` (`gabbro_top_geared.sv:520`, `gabbro_top_geared.sv:803`, `gabbro_core.sv:1259`) |
| ZQ_STATUS.zq_overdue | 17 | ro | live | Interval expired with no grant yet. Also an ocelus event (`gabbro_core.sv:1570`) | `zq_overdue_o` (`gabbro_top_geared.sv:521`, `gabbro_top_geared.sv:806`, `gabbro_core.sv:1262`) |
| ZQ_OBS_INTERVAL.zq_interval_cnt | 31:0 | ro | live | Live countdown to the next ZQCS, cycles. Read twice and subtract to confirm the interval runs (`gabbro_csr.rdl:425-429`) | `zq_interval_cnt_o` (`gabbro_top_geared.sv:522`, `gabbro_top_geared.sv:805`, `gabbro_core.sv:1261`) |

: Table 16.26: ZQ_CFG (0x0C4), ZQ_INTERVAL (0x0C8), ZQ_STATUS (0x0CC), ZQ_OBS_INTERVAL (0x0FC)

Periodic ZQCS is off at reset in two independent ways: `zq_enable` is 0 and
`zq_interval` is 0.

Write leveling is an enable-plus-strobe interface. The search runs in host
software: the host puts the DRAM in leveling mode through MR1 bit 7 and an
init restart, then pulses the strobe once per step and reads the sampled
result (`gabbro_csr.rdl:438-442`). The timings are counts of controller
cycles derived from DRAM-clock minimums, so the same count serves the 80 and
100 MHz builds (`gabbro_csr.rdl:432-435`).

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| WRLVL_CFG.wrlvl_strobe | 0 | wo pulse | 0 | Write 1 to emit one DQS edge. A single pulse: a level would emit a train of strobes (`gabbro_csr.rdl:440-443`) | `wrlvl_strobe_i` (`gabbro_top_geared.sv:808`, `gabbro_core.sv:1264`) |
| WRLVL_CFG.wrlvl_cs_sel | 7:4 | rw | 0 | Chip select under leveling. The plane keeps only the low `CSW` bits (1 bit on gabbro's one-rank build, `gabbro_core.sv:1246`, `mc_xddr3_training_plane.sv:125`) and selects a chip select only for a value below `NUM_CS` (`mc_xddr3_wrlvl_ifc.sv:228-237`): on gabbro an even value selects chip select 0 and an odd value selects none | `wrlvl_cs_sel_i` (`gabbro_top_geared.sv:809`, `gabbro_core.sv:1265`) |
| WRLVL_TIMING0.t_wldqsen | 15:0 | rw | 7 | tWLDQSEN, 25 DRAM clocks minimum (`gabbro_csr.rdl:451-452`) | `t_wldqsen_i` (`gabbro_top_geared.sv:810`, `gabbro_core.sv:1266`) |
| WRLVL_TIMING0.t_wlmrd | 31:16 | rw | 11 | tWLMRD, 40 DRAM clocks minimum (`gabbro_csr.rdl:453`) | `t_wlmrd_i` (`gabbro_top_geared.sv:811`, `gabbro_core.sv:1267`) |
| WRLVL_TIMING1.t_wlmrd_max | 15:0 | rw | 4096 | The controller's own timeout on tWLMRD, which JEDEC leaves unbounded; 0 disables it (`gabbro_csr.rdl:458-461`, `mc_xddr3_wrlvl_ifc.sv:124`) | `t_wlmrd_max_i` (`gabbro_top_geared.sv:812`, `gabbro_core.sv:1268`) |
| WRLVL_TIMING1.t_wlo | 31:16 | rw | 2 | tWLO, the delay before the result is sampled: 7.5 ns maximum (`gabbro_csr.rdl:459-462`) | `t_wlo_i` (`gabbro_top_geared.sv:813`, `gabbro_core.sv:1269`) |
| WRLVL_TIMING2.t_wloe | 15:0 | rw | 1 | tWLOE. Inert: only the prime DQ bit is sampled; the field exists so a wider implementation needs no map change (`gabbro_csr.rdl:467-469`, `mc_xddr3_wrlvl_ifc.sv:82`) | `t_wloe_i` (`gabbro_top_geared.sv:814`, `gabbro_core.sv:1270`) |
| WRLVL_STATUS0.wrlvl_attempts | 15:0 | ro | live | Strobes emitted | `wrlvl_attempts_o` (`gabbro_top_geared.sv:524`, `gabbro_top_geared.sv:817`, `gabbro_core.sv:1278`) |
| WRLVL_STATUS0.wrlvl_flips | 31:16 | ro | live | Result transitions seen | `wrlvl_flips_o` (`gabbro_top_geared.sv:525`, `gabbro_top_geared.sv:818`, `gabbro_core.sv:1279`) |
| WRLVL_STATUS1.wrlvl_result | 0 | ro | live | The sampled prime DQ bit | `wrlvl_result_o` (`gabbro_top_geared.sv:526`, `gabbro_top_geared.sv:816`, `gabbro_core.sv:1277`) |
| WRLVL_STATUS1.wrlvl_result_valid | 1 | ro | live | The result is valid | `wrlvl_result_valid_o` (`gabbro_top_geared.sv:527`, `gabbro_top_geared.sv:815`, `gabbro_core.sv:1276`) |
| WRLVL_STATUS1.wrlvl_timeout | 2 | ro | live | The tWLMRD timeout expired | `wrlvl_timeout_o` (`gabbro_top_geared.sv:528`, `gabbro_top_geared.sv:819`, `gabbro_core.sv:1280`) |
| WRLVL_STATUS1.wrlvl_ever_done | 3 | ro | live | A leveling pass has completed | `wrlvl_ever_done_o` (`gabbro_top_geared.sv:529`, `gabbro_top_geared.sv:820`, `gabbro_core.sv:1281`) |
| WRLVL_STATUS1.wrlvl_state | 6:4 | ro | live | Interface state: 0 off, 1 tWLDQSEN wait, 2 tWLMRD wait, 3 ready for a strobe, 4 waiting tWLO, 5 timed out (`mc_xddr3_wrlvl_ifc.sv:107-112`) | `wrlvl_state_o` (`gabbro_top_geared.sv:530`, `gabbro_top_geared.sv:821`, `gabbro_core.sv:1282`) |
| WRLVL_STATUS1.mr_wr | 12:8 | ro | live | Write recovery in DRAM clocks, decoded by the mode-register shadow from MR0[11:9] (`mc_xddr3_mode_register.sv:224-236`); 6 with the reset MR0, 0 until the first init MRS | `mr_wr_o` (`gabbro_top_geared.sv:531`, `gabbro_top_geared.sv:781`, `gabbro_core.sv:916`) |
| WRLVL_STATUS1.wrlvl_en | 16 | ro | live | MR1 bit 7 as the mode-register shadow holds it: the DRAM is in write-leveling mode (`mc_xddr3_mode_register.sv:243`) | `wrlvl_en_o` (`gabbro_top_geared.sv:532`, `gabbro_top_geared.sv:782`, `gabbro_core.sv:534`) |

: Table 16.27: WRLVL_CFG (0x0D0), WRLVL_TIMING0-2 (0x0D4-0x0DC), WRLVL_STATUS0-1 (0x0F4-0x0F8)

The four outcomes the status fields must tell apart are: never attempted,
converged, timed out, and swept with no transition
(`gabbro_csr.rdl:475-476`).

### Store combining statistics

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| STORE_STATS_MERGE.VAL | 31:0 | ro | 0 | Always reads 0. The register is described in the RDL as the count of writes merged into a live write entry with the same {bank, row, col} (`gabbro_csr.rdl:581-585`); the single axi4-plane builds no combining and the core ties the source to 0 | `stat_wr_merge_o` (`gabbro_top_geared.sv:543`, `gabbro_top_geared.sv:828`), tied 0 in the core (`gabbro_core.sv:789`) |
| STORE_STATS_RD_MERGE.VAL | 31:0 | ro | 0 | Always reads 0. Described in the RDL as the count of reads combined into a live read entry with the same {bank, row, col}; no combining is built and the core ties the source to 0 | `stat_rd_merge_o` (`gabbro_top_geared.sv:544`, `gabbro_top_geared.sv:829`), tied 0 in the core (`gabbro_core.sv:790`) |

: Table 16.28: STORE_STATS_MERGE (0x18C) and STORE_STATS_RD_MERGE (0x190)

### Ocelus monitor (MON_*)

The `MON_*` configuration fields are collected into the `mc_mon_cfg_t`
struct `w_mon_cfg` (`gabbro_top_geared.sv:488-509`) and sent to `mon_cfg_i`
(`gabbro_top_geared.sv:831`), which feeds `mc_ocelus_plane`
(`gabbro_core.sv:1534`, `gabbro_core.sv:1587-1606`). The status fields come
back in `w_mon_stat` (`gabbro_top_geared.sv:579-585`,
`gabbro_top_geared.sv:832`). Both windows reset to 0, so software must
program them before it enables a source. The whole block is inert at
`HAS_MON = 0`, the default (`gabbro_csr.rdl:613`).

| Field | Bits | Access | Reset | Meaning | Core port (`w_mon_cfg` member) |
|---|---|---|---|---|---|
| MON_CTRL.RD_EN | 0 | rw | 0 | Read-port monitor enable; 0 also clears its table | `rd_enable` (`gabbro_top_geared.sv:489`) |
| MON_CTRL.WR_EN | 1 | rw | 0 | Write-port monitor enable; 0 also clears its table | `wr_enable` (`gabbro_top_geared.sv:490`) |
| MON_CTRL.CORE_EN | 2 | rw | 0 | Internal-event monitor (`mc_monlite`) enable | `core_enable` (`gabbro_top_geared.sv:491`) |
| MON_CTRL.ERROR_EN | 3 | rw | 1 | Port monitors emit error packets | `error_enable` (`gabbro_top_geared.sv:492`) |
| MON_CTRL.COMPL_EN | 4 | rw | 0 | Port monitors emit a completion packet per transaction, with latency | `compl_enable` (`gabbro_top_geared.sv:493`) |
| MON_CTRL.TIMEOUT_EN | 5 | rw | 1 | Port monitors emit timeout packets | `timeout_enable` (`gabbro_top_geared.sv:494`) |
| MON_CTRL.THRESH_EN | 6 | rw | 0 | Port monitors emit threshold packets | `threshold_enable` (`gabbro_top_geared.sv:495`) |
| MON_CTRL.FREQ_SEL | 11:8 | rw | 0 | Microsecond-tick table index | `freq_sel` (`gabbro_top_geared.sv:497`) |
| MON_CTRL.TIMEOUT_US | 31:16 | rw | 1000 | No-progress timeout, microseconds; 0 = never | `timeout_us` (`gabbro_top_geared.sv:496`) |
| MON_LATENCY_THRESH.VAL | 31:0 | rw | 4096 | Completion latency, cycles, above which a threshold packet is raised | `latency_threshold` (`gabbro_top_geared.sv:499`) |
| MON_ROUTE.PKT_MASK | 15:0 | rw | 0x0000 | Bit per packet type: 1 drops that type at the port monitors | `axi_pkt_mask` (`gabbro_top_geared.sv:500`) |
| MON_ROUTE.ERR_SELECT | 31:16 | rw | 0x0009 | Bit per packet type: 1 sends it to the error window. Reset selects Error (0) and Timeout (3) | `err_select` (`gabbro_top_geared.sv:502`) |
| MON_CORE_EV.EV_EN | 15:0 | rw | 0x007F | `mc_monlite` event enables, bit = event code | `core_ev_en` (`gabbro_top_geared.sv:501`) |
| MON_CORE_EV.ACTIVE_THRESH | 31:16 | rw | 8 | Outstanding transactions above which a threshold packet is raised | `active_threshold` (`gabbro_top_geared.sv:498`) |
| MON_BASE_ADDR.VAL | 31:0 | rw | 0 | First byte of the trace window | `base_addr` (`gabbro_top_geared.sv:503`) |
| MON_LIMIT_ADDR.VAL | 31:0 | rw | 0 | Last byte of the trace window; the writer wraps to the base | `limit_addr` (`gabbro_top_geared.sv:504`) |
| MON_ERR_BASE_ADDR.VAL | 31:0 | rw | 0 | First byte of the error window (3-beat records) | `err_base_addr` (`gabbro_top_geared.sv:506`) |
| MON_ERR_LIMIT_ADDR.VAL | 31:0 | rw | 0 | Last byte of the error window | `err_limit_addr` (`gabbro_top_geared.sv:507`) |
| MON_WATERMARK.FLUSH | 15:0 | rw | 8 | Trace beats buffered before a write-out | `flush_watermark` (`gabbro_top_geared.sv:505`) |
| MON_WATERMARK.ERR_FLUSH | 31:16 | rw | 3 | Error beats buffered before a write-out; 3 = every record | `err_flush_watermark` (`gabbro_top_geared.sv:508`) |

: Table 16.29: MON_CTRL to MON_WATERMARK (0x200-0x220)

| Field | Bits | Access | Reset | Meaning | Core port (`w_mon_stat` member) |
|---|---|---|---|---|---|
| MON_ERR_STATUS.REC_COUNT | 15:0 | ro | live | Error records landed in the error window (wraps) | `err_rec_count` (`gabbro_top_geared.sv:579`) |
| MON_ERR_STATUS.DROPPED | 31:16 | ro | live | Events lost at the sources to a busy monitor bus (saturating) | `dropped_count` (`gabbro_top_geared.sv:580`) |
| MON_RD_STATS.ERRORS | 15:0 | ro | live | Read monitor error and timeout packets | `rd_error_count` (`gabbro_top_geared.sv:581`) |
| MON_RD_STATS.COMPLETIONS | 31:16 | ro | live | Read monitor completion packets | `rd_compl_count` (`gabbro_top_geared.sv:582`) |
| MON_WR_STATS.ERRORS | 15:0 | ro | live | Write monitor error and timeout packets | `wr_error_count` (`gabbro_top_geared.sv:583`) |
| MON_WR_STATS.COMPLETIONS | 31:16 | ro | live | Write monitor completion packets | `wr_compl_count` (`gabbro_top_geared.sv:584`) |
| MON_CORE_STATS.ERRORS | 15:0 | ro | live | `mc_monlite` error packets | `core_error_count` (`gabbro_top_geared.sv:585`) |

: Table 16.30: MON_ERR_STATUS to MON_CORE_STATS (0x224-0x230)

### Performance counters (PERF_*)

The counters are `mc_perf_counters` (`u_perf`, `gabbro_core.sv:1467-1511`)
and `mc_age_perf_counters` (`u_age_perf`, `gabbro_core.sv:1514-1522`), both
built only with `GABBRO_PERF_CNT = 1` (`gabbro_core.sv:1466`). Software
writes `PERF_CTRL.snap`. In one cycle that copies every live counter into
its read-only shadow and restarts the live counters from 0, so a `_LO` /
`_HI` pair cannot tear. Every counter saturates. Snap once to open a window
(discard what it returns) and again to close it (`gabbro_csr.rdl:691-701`).

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| PERF_CTRL.snap | 0 | wo pulse | 0 | Snapshot and clear | `perf_snap_i` (`gabbro_top_geared.sv:823`) to `u_perf.snap_i` and `u_age_perf.snap_i` (`gabbro_core.sv:1477`, `gabbro_core.sv:1517`) |
| PERF_INFO.built | 0 | ro | live | 1 when the counters are built | the parameter `GABBRO_PERF_CNT` (`gabbro_top_geared.sv:546`) |
| PERF_CYCLES_LO / _HI.VAL | 31:0 / 15:0 | ro | live | Cycles in the window, 48 bits | `perf_stat_o.cycles` (`gabbro_top_geared.sv:547-548`) |
| PERF_CMD_RD.VAL | 31:0 | ro | live | Read columns, RD + RDA | `cmd_rd` (`gabbro_top_geared.sv:549`) |
| PERF_CMD_RDA.VAL | 31:0 | ro | live | RDA only (also in PERF_CMD_RD) | `cmd_rda` (`gabbro_top_geared.sv:550`) |
| PERF_CMD_WR.VAL | 31:0 | ro | live | Write columns, WR + WRA | `cmd_wr` (`gabbro_top_geared.sv:551`) |
| PERF_CMD_WRA.VAL | 31:0 | ro | live | WRA only (also in PERF_CMD_WR) | `cmd_wra` (`gabbro_top_geared.sv:552`) |
| PERF_CMD_ACT.VAL | 31:0 | ro | live | ACTs, both command lanes | `cmd_act` (`gabbro_top_geared.sv:553`) |
| PERF_CMD_PRE.VAL | 31:0 | ro | live | PRE + PREA + every auto-precharge, both lanes | `cmd_pre` (`gabbro_top_geared.sv:554`) |
| PERF_ROW_HIT.VAL | 31:0 | ro | live | Read columns whose first command at the pick was the column | `row_hit` (`gabbro_top_geared.sv:555`) |
| PERF_ROW_EMPTY.VAL | 31:0 | ro | live | Read columns whose first command was an ACT | `row_empty` (`gabbro_top_geared.sv:556`) |
| PERF_ROW_CONFLICT.VAL | 31:0 | ro | live | Read columns whose first command was a PRE of another row | `row_conflict` (`gabbro_top_geared.sv:557`) |
| PERF_AR_STALL.VAL | 31:0 | ro | live | Cycles with ARVALID high and ARREADY low at the core | `ar_stall` (`gabbro_top_geared.sv:558`) |
| PERF_RDQ_OCC_SUM_LO / _HI.VAL | 31:0 / 15:0 | ro | live | Sum over cycles of read bursts outstanding (AR to RLAST), 48 bits | `rdq_occ_sum` (`gabbro_top_geared.sv:559-560`) |
| PERF_RDQ_OCC_MAX.VAL | 15:0 | ro | live | Most read bursts outstanding in any cycle | `rdq_occ_max` (`gabbro_top_geared.sv:561`) |
| PERF_RD_LAT_SUM_LO / _HI.VAL | 31:0 / 15:0 | ro | live | Sum over cycles of read bursts with an AR handshake and no R beat yet, 48 bits; divided by PERF_RD_LAT_CNT gives mean AR-to-first-R cycles | `rd_lat_sum` (`gabbro_top_geared.sv:562-563`) |
| PERF_RD_LAT_CNT.VAL | 31:0 | ro | live | AR handshakes | `rd_lat_cnt` (`gabbro_top_geared.sv:564`) |

: Table 16.31: PERF_CTRL to PERF_RD_LAT_CNT (0x300-0x34C), mc_perf_counters

The pool-age and bank-queue-depth counters came to gabbro with the pool age
itself (`gabbro_csr.rdl:830-831`). They use the same build parameter and the
same snap as the block above. Their events come
from the FIFO store (`age_evt_o`, `gabbro_core.sv:787`). What each one means for the
store's age rule is in
[the performance-counter chapter](../../shared_mas/ch_perf_counters/01_perf_counters.md).
The Genesys2 host reads all of them in each counter window
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/host/gabbro_perf.py:51-60`,
`:82-86`); the board pass of 2026-12-26 recorded them (Chapter 18).

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| PERF_AGE_RET.VAL | 31:0 | ro | live | Retirements: bank-queue pops, one per column command | `perf_age_stat_o.ret` (`gabbro_top_geared.sv:565`) |
| PERF_AGE_RET_OOO.VAL | 31:0 | ro | live | Retirements of a queue head that was not at age 0 while another head was at age 0 (out of age order); also counted in PERF_AGE_RET | `ret_ooo` (`gabbro_top_geared.sv:566`) |
| PERF_AGE_RET_TIE.VAL | 31:0 | ro | live | Retirements of a head at age 0 while two or more heads were at age 0; also counted in PERF_AGE_RET | `ret_tie` (`gabbro_top_geared.sv:567`) |
| PERF_AGE_CYC_ANY0.VAL | 31:0 | ro | live | Cycles with one or more queue heads at age 0 | `cyc_any0` (`gabbro_top_geared.sv:568`) |
| PERF_AGE_CYC_MULTI0.VAL | 31:0 | ro | live | Cycles with two or more queue heads at age 0; also counted in PERF_AGE_CYC_ANY0 | `cyc_multi0` (`gabbro_top_geared.sv:569`) |
| PERF_AGE_HEADS0_MAX.VAL | 7:0 | ro | live | Most queue heads at age 0 in any cycle (0 to 16) | `heads0_max` (`gabbro_top_geared.sv:570`) |
| PERF_AGE_RET_NONE0.VAL | 31:0 | ro | live | Retirements while no queue head was at age 0: the store's registered retirement strobe had not stepped the ages yet (back-to-back columns); also counted in PERF_AGE_RET | `ret_none0` (`gabbro_top_geared.sv:571`) |
| PERF_AGE_RET_H2_0.VAL | 31:0 | ro | live | Retirements of a queue whose second record (head2) was at age 0 as well; also counted in PERF_AGE_RET | `ret_h2_0` (`gabbro_top_geared.sv:572`) |
| PERF_AGE_CYC_H2_0.VAL | 31:0 | ro | live | Cycles with one or more second records (head2) at age 0: two entries of one bank queue at age 0 | `cyc_h2_0` (`gabbro_top_geared.sv:573`) |
| PERF_QDEPTH_CFG.wr_thresh | 7:0 | rw | 8 | Write bank-queue depth under test. Measurement only: it changes no behaviour (`gabbro_csr.rdl:887-890`) | `perf_qd_wr_thresh_i` (`gabbro_top_geared.sv:824`) to `u_age_perf.wr_thresh_i` (`gabbro_core.sv:1518`) |
| PERF_QDEPTH_CFG.rd_thresh | 15:8 | rw | 8 | Read bank-queue depth under test. Measurement only | `perf_qd_rd_thresh_i` (`gabbro_top_geared.sv:825`) to `u_age_perf.rd_thresh_i` (`gabbro_core.sv:1519`) |
| PERF_QDEPTH_WR_MAX.VAL | 7:0 | ro | live | Entries in the deepest write bank queue in the window | `wq_depth_max` (`gabbro_top_geared.sv:574`) |
| PERF_QDEPTH_RD_MAX.VAL | 7:0 | ro | live | Entries in the deepest read bank queue in the window | `rq_depth_max` (`gabbro_top_geared.sv:575`) |
| PERF_QDEPTH_WR_OVER.VAL | 31:0 | ro | live | Write pushes into a queue already holding `wr_thresh` entries or more: the pushes a write queue of that depth would have refused (`mc_age_perf_counters.sv:117`) | `wq_over` (`gabbro_top_geared.sv:576`) |
| PERF_QDEPTH_RD_OVER.VAL | 31:0 | ro | live | Read pushes into a queue already holding `rd_thresh` entries or more (`mc_age_perf_counters.sv:118`) | `rq_over` (`gabbro_top_geared.sv:577`) |

: Table 16.32: PERF_AGE_RET to PERF_QDEPTH_RD_OVER (0x350-0x384), mc_age_perf_counters

## Fields the host programs before traffic

The reset values follow the Micro Architect's rule that power-up is the most
generic setting. Two groups of fields have no usable generic value on the
Genesys2 PHY and are written by the host before the first transaction.

| Field | Reset | Host value on the Genesys2 rig | Source |
|---|---|---|---|
| DFI_PHASE.rd_phase | 0 (placeholder) | ceil(CL / 4) x 4 - CL; 2 at the 100 MHz board point (CL 6) | `gabbro_device.py:132-136`, `gabbro_device.py:349` |
| DFI_PHASE.wr_phase | 0 (placeholder) | ceil(CWL / 4) x 4 - CWL; 3 at the 100 MHz board point (CWL 5) | `gabbro_device.py:133-137`, `gabbro_device.py:349` |
| PHY_TIMING.t_rddata_en | 6 (placeholder) | 0 | `gabbro_device.py:138`, `gabbro_device.py:350-351` |
| PHY_TIMING.t_phy_wrlat | 1 (placeholder) | the harness command delay (0 by default) | `gabbro_device.py:123-124`, `gabbro_device.py:139` |
| PHY_TIMING.t_phy_wrdata | 0 | ceil(CWL / 4) - 1; 1 at the 100 MHz board point | `gabbro_device.py:115-119`, `gabbro_device.py:144` |
| PHY_TIMING.odt_static | 1 | 1 | `gabbro_device.py:120`, `gabbro_device.py:145` |

: Table 16.33: Fields the Genesys2 host programs before traffic

At the reset values `rd_phase`, `wr_phase` and `row_phase` are all 0, so the
row lane is off although `SCHED_POLICY.dual_issue` resets to 1: the lane
needs the row phase off both column phases (`gabbro_core.sv:519-521`). Once
the host has written the board phases (read 2, write 3) the reset
`row_phase` of 0 is legal for the lane.

## Registers ignored in some builds

| Build setting | Registers affected | Behaviour | Source |
|---|---|---|---|
| `FIXED_TIMINGS = 1` | every TIMINGS_* field that has a core port: tRC, tRCD, tRP, tRAS, tRFC, tRRD, tFAW, tWTR, tCCD, tWR, tRTP, tRTW, tRP_AP_RD, tRP_AP_WR | The core replaces each CSR value with its `T_*` build constant; the registers read back the constants and ignore writes (`hw=rw; we`, driven by the top). tREFI is not affected: it is a register in every build. `T_CCD` still goes through the BURST_WORDS floor; `T_RTW` replaces the top's floored tRTW, so the floor does not apply. | `gabbro_core.sv:141-159`, `gabbro_core.sv:409-434`. Default 0 in the RTL; the board build passes 1 (`build-gabbro/fpga/tcl/create_project.tcl`), `GABBRO_FIXED_TIMINGS=0` turns it off |
| `HAS_MON = 0` (the top's default, `gabbro_top_geared.sv:93`, and the rig, `gabbro_char_macro.sv:89`) | MON_CTRL to MON_WATERMARK; MON_ERR_STATUS to MON_CORE_STATS | Configuration fields hold what is written and drive nothing; the block is inert | `gabbro_csr.rdl:613`, `gabbro_core.sv:1534-1535` |
| `GABBRO_PERF_CNT = 0` (the top's default, `gabbro_top_geared.sv:91`, and the rig macro's own default, `gabbro_char_macro.sv:92`; not the board build, which sets 1) | PERF_CTRL, PERF_CYCLES_* to PERF_RD_LAT_CNT, PERF_AGE_*, PERF_QDEPTH_* | Not built: `perf_stat_o` and `perf_age_stat_o` are 0, the snap and both depth thresholds are unread, and PERF_INFO.built reads 0. PERF_QDEPTH_CFG still holds what is written | `gabbro_core.sv:1523-1528`, `gabbro_top_geared.sv:546` |
| `STORE_BACKEND = 0` (archived 2026-12-27) | none | Not buildable: an elaboration error | `gabbro_core.sv:806-811` |
| Every build (`STORE_MERGE_EN` must be 0; 1 stops elaboration, `gabbro_core.sv:581-583`) | STORE_STATS_MERGE, STORE_STATS_RD_MERGE | No combining is built; the core ties both sources to 0 (`gabbro_core.sv:789-790`), so both read 0 | `gabbro_csr.rdl:581-592` |
| `HAS_PAGE_POLICY = 0` | PAGE_POLICY_CFG, PAGE_TIMEOUT_CFG | No runtime page-policy engine; both inputs unused | `mc_scheduler_plane.sv:947` |
| `PP_TIMEOUT_CLOSE = 0` | PAGE_TIMEOUT_CFG.tr_init | The idle-timeout timers are compiled out | `gabbro_top_geared.sv:85`, `mc_scheduler_plane.sv:882` |
| `HAS_AGE = 0` (not the default) | SCHED_POLICY.age_thresh | Inert: the aged flag is gated on `HAS_AGE` | `gabbro_top_geared.sv:84`, `mc_bank_fifo_store.sv:1519` |
| `DUAL_ISSUE = 0` | SCHED_POLICY.dual_issue, DFI_PHASE.row_phase | The row lane is not built and both core inputs are unused | `gabbro_core.sv:508-521` |
| `FAST_REARM_SPAN = 0` (not the default) | SCHED_POLICY.fast_rearm_span | The span re-arm is not built; the release re-arms on the idle-run rule whatever the field holds | `gabbro_core.sv:80`, `gabbro_core.sv:1005`, `mc_sched_csr.rdl:114-117` |
| any build (bank-pick core) | SCHED_POLICY.order_mode, prio_sub, row_sel, col_sel, access_pref, qos_en; SCHED_WR_WM.wr_high_wm, wr_low_wm | Always inert in gabbro | `mc_scheduler_plane.sv:1726-1729` |
| any build | WRLVL_TIMING2.t_wloe | Always inert: only the prime DQ bit is sampled | `mc_xddr3_wrlvl_ifc.sv:82` |

: Table 16.34: Registers ignored in some builds

On the Genesys2 rig the char harness and macro carry `GABBRO_PERF_CNT` as a
parameter with default 0 and hand it to `gabbro_top_geared`
(`gabbro_char_harness.sv:91`, `gabbro_char_harness.sv:536`,
`gabbro_char_macro.sv:92`, `gabbro_char_macro.sv:685`). The board build does
override it: the board Makefile defaults `GABBRO_PERF_CNT` to 1 and exports
it, and the Vivado project script passes it as `gabbro_char_top`'s generic
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/Makefile:48-49`,
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/fpga/tcl/create_project.tcl:75-77`),
so the board bitstream builds both counter blocks, `PERF_INFO.built`
reads 1, and the board pass of 2026-12-26 read the counters
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/csv/char_gabbro_sku100mc058_*_perf.csv`).
Only a build made with `GABBRO_PERF_CNT=0` reads every PERF_* register as 0.

## The holes rule and the registers MC-063 moved

**The holes rule.** A register is in a controller's map only where the controller builds its feature. A register a controller does not build leaves a hole: its offset stays empty in that map and nothing else is placed there, so an offset means the same register in every controller's map (the Micro Architect, 2026-12-28). No map puts a different register at an offset another map uses.

Table 16.35 lists every offset below 0x200 that is a hole in gabbro's map:
an offset where pumice, scoria or granite has a register and gabbro has
none. The list was made by script from the four generated register maps. A
read of a hole returns 0 and a write is ignored, as for any unmapped offset
of the block.

| Offsets (hole in gabbro) | Register there in other maps | Maps that have it | Why gabbro does not build it |
|---|---|---|---|
| 0x008 | `STATUS_HISTORY` | pumice, scoria | the core exports no history status |
| 0x030 to 0x038 | `PASR_BANK_MASK_RANK0`, `PASR_SEG_MASK_RANK0`, `TEMP_DERATE_RANK0` | pumice, scoria | no partial-array self refresh, no temperature derating |
| 0x040 | `SCHED_TUNING` | pumice, scoria | research-class scheduler tuning word |
| 0x050 | `INIT_TUNING` | pumice, scoria | research-class init tuning word. gabbro's `TIMINGS_RP_AP` was here until MC-063 |
| 0x07C | `AGG` | pumice | pumice only |
| 0x080 to 0x09C | `OBS_ROW_HIT0_ROW_HIT` to `OBS_ROW_HIT7_ROW_HIT` | pumice, scoria | no row-hit observation counters |
| 0x0A0 to 0x0BC | `CAL_CTRL`, `CAL_ZQ_INTERVAL`, `CAL_ZQ_TIMING`, `CAL_TRAIN_TIMING`, `CAL_MRR32_DATA0_VAL` to `CAL_MRR32_DATA3_VAL` | pumice, granite | the LPDDR2 calibration block; gabbro's training is ZQCS and write leveling |
| 0x0E0 to 0x0F0 | `CAL_MRR40_DATA0_VAL` to `CAL_MRR40_DATA3_VAL`, `CAL_STATUS` | pumice, granite | the same block. gabbro's `WRLVL_STATUS0`, `WRLVL_STATUS1` and `ZQ_OBS_INTERVAL` were at 0x0E0 to 0x0E8 until MC-063 |
| 0x144 | `REF_TIMING_PB` | pumice, scoria | per-bank refresh is LPDDR; gabbro is DDR3 only |
| 0x148 to 0x158 | `PAGE_STATS_HIT`, `PAGE_STATS_MISS`, `PAGE_STATS_EMPTY`, `SCHED_STATS_ACT`, `SCHED_STATS_PRE` | pumice, scoria | page-policy telemetry is not built (`CFG_PP_TELEMETRY` 0) |
| 0x160 to 0x178 | `STALL_BP`, `STALL_REFRESH`, `STALL_TURNAROUND`, `STALL_TCCD`, `STALL_ACTLIMIT`, `STALL_BANKTIMER`, `STALL_NOREQ` | pumice, scoria | the stall counters are not built (`CFG_HAS_STALL_STATS` 0) |
| 0x17C | `REF_STATS_REF_BUSY` | pumice, scoria | the core exports no refresh-busy count |
| 0x180 to 0x188 | `LP_MR1_OP`, `LP_MR2_OP`, `LP_MR3_OP` | pumice, granite | LPDDR2 mode-register operands. gabbro's `REF_STATS_POSTPONE` and `REF_STATS_PULLIN` were at 0x184 and 0x188 until MC-063 |
| 0x1A0 | `SCHED_KNOBS` | pumice, scoria | the knob latch is not built (`CFG_RUNTIME_POLICY_KNOBS` 0) |
| 0x1A4 | `SCHED_FR_DIR` | pumice, scoria | direction register of the per-entry core; with the knob latch |
| 0x1AC | `SCHED_FAIR_CFG` | pumice, scoria | the streak cap is not built (`CFG_HAS_STREAK_CAP` 0) |
| 0x1B0 to 0x1CC | `SCHED_BANK_CNT_RD0` to `SCHED_BANK_CNT_RD3`, `SCHED_BANK_CNT_WR0` to `SCHED_BANK_CNT_WR3` | pumice, scoria | no per-bank occupancy counters |
| 0x1D0, 0x1D4 | `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` | pumice, scoria | the adaptive direction switch is not built (`CFG_DIR_ADAPT` 0) |
| 0x1E0 | `STALL_ZQ` | scoria | with the stall counters |

: Table 16.35: Holes in gabbro's map: offsets another controller's map uses for a register gabbro does not build

0x1A8 is empty in every map: scoria's `SCHED_BANK_DIR` was there until
MC-063 and is now `SCHED_DIR_RP` at 0x194. The reverse direction holds as
well: gabbro's DDR3 registers at 0x0C0 to 0x0DC, 0x0F4 to 0x0FC, 0x198,
0x1D8 and 0x1DC are holes in pumice's map, and its pool-age and queue-depth
counters at 0x350 to 0x384 are holes in pumice's and scoria's.

Table 16.36 lists what MC-063 changed in gabbro's map. Six registers moved
and one reset changed. The count of registers is unchanged at 90. A host
that reads through the generated register map (`gabbro_csr_regmap.py`)
needs no change; a host that holds an offset as a number does.

| Register or field | Before MC-063 | After MC-063 | Why |
|---|---|---|---|
| `TIMINGS_RP_AP` | 0x050 | 0x078 | 0x050 is `INIT_TUNING` in the research maps; 0x078 is the register's offset in every map |
| `WRLVL_STATUS0` | 0x0E0 | 0x0F4 | 0x0E0 is `CAL_MRR40_DATA0_VAL` in pumice's and granite's maps |
| `WRLVL_STATUS1` | 0x0E4 | 0x0F8 | 0x0E4 is `CAL_MRR40_DATA1_VAL` |
| `ZQ_OBS_INTERVAL` | 0x0E8 | 0x0FC | 0x0E8 is `CAL_MRR40_DATA2_VAL` |
| `REF_STATS_POSTPONE` | 0x184 | 0x1D8 | 0x184 is `LP_MR2_OP` in pumice's and granite's maps |
| `REF_STATS_PULLIN` | 0x188 | 0x1DC | 0x188 is `LP_MR3_OP` |
| `SCHED_POLICY` reset | 0x00040000 | 0x00047000 | the three rows below |
| `SCHED_POLICY.dual_issue` [12] reset | 0 | 1 | the reset is `CFG_DUAL_ISSUE`, on where the lane is built; inert until the host moves the column phases off `row_phase` |
| `SCHED_POLICY.fast_rd_release` [13] | reserved, reads 0; the core tied the plane's input to `CFG_FAST_RD_RELEASE` (1) | rw, reset 1 | the run-time enable is a register in every map |
| `SCHED_POLICY.fast_rearm_span` [14] | reserved, reads 0; the core tied the plane's input to `CFG_FAST_REARM_SPAN` (1) | rw, reset 1 | the run-time select is a register in every map |

: Table 16.36: What MC-063 changed in gabbro's map

No other register of gabbro's map moved and no other reset changed
(compared by script: the generated register map of the documented tree
against that of commit 28a9e041e). Out of reset the scheduler behaves as
before MC-063: the three new 1s are the values the core tied or, for the
row lane, are gated off by the reset phases.

## Open questions and stale comments

Each item below is a place where the RDL text, a comment or a constraint
disagrees with the RTL of the documented tree, or where the behaviour is
not obvious from the map. Item 12 is memory-controllers BUG-008 (open); the
others have no tracker item.

| # | Item | Where | What the RTL does |
|---|---|---|---|
| 1 | MR0's description says "Reset 0x0220" | `gabbro_csr.rdl:279` | The field resets to 0x0420 (`gabbro_csr.rdl:285`), which is the value the description's own bit fields give (CL 6 at A6:A4, write recovery 6 at A11:A9). The description's number is wrong |
| 2 | CTRL's description says the `t_init_wait` reset is 40000 | `gabbro_csr.rdl:82` | `INIT_TIMING0.t_init_wait` resets to 50000 (`gabbro_csr.rdl:370`) |
| 3 | Closed by MC-063 (2026-12-28). Until then five gabbro registers sat on offsets where granite's map has a different register | `gabbro_csr.rdl:10-21` | `WRLVL_STATUS0`, `WRLVL_STATUS1` and `ZQ_OBS_INTERVAL` moved from 0x0E0, 0x0E4 and 0x0E8 (granite's captured MRR data words) to 0x0F4, 0x0F8 and 0x0FC; `REF_STATS_POSTPONE` and `REF_STATS_PULLIN` moved from 0x184 and 0x188 (granite's LPDDR2 mode-register operands) to 0x1D8 and 0x1DC. No offset of gabbro's map now carries a different register in another map (Table 16.36) |
| 4 | `REF_CTRL.postpone_limit` is documented as 0 to 8 | `gabbro_csr.rdl:539` | The refresh controller clamps it to 6 (`MAX_PENDING` - 2, `mc_xddr3_refresh_ctrl.sv:192-195`). The controller's own header and port comments say 7 (`mc_xddr3_refresh_ctrl.sv:33`, `mc_xddr3_refresh_ctrl.sv:86`). Three numbers for one limit |
| 5 | `DFI_PHASE` and `PHY_TIMING` resets are placeholders, "board measurement pending" | `gabbro_csr.rdl:203-208`, `gabbro_csr.rdl:237-242` | The host derives and writes board values (Table 16.33), and the same RDL quotes the board phases in the `row_phase` comment (`gabbro_csr.rdl:229`). The resets were not updated to those values. The core's `T_RTW` default is derived from the placeholder `t_rddata_en` (`gabbro_core.sv:150-151`). Open: should the resets become the board values |
| 6 | `PHY_TIMING.t_phy_wrdata` resets to 0 although the Genesys2 PHY needs 1 | `gabbro_csr.rdl:250-253`, `gabbro_csr.rdl:264` | Works only because the host writes 1 (`gabbro_device.py:144`). At reset a write's data leads the PHY's expectation by one cycle |
| 7 | Closed 2026-12-28 for `DFI_PHASE.gear_ratio`: it was a map constant 2 that did not follow the build | `gabbro_csr.rdl:218-221` | The field is now driven from the top's `GEAR_RATIO` = log2(`DFI_RATE`) (`gabbro_top_geared.sv:128`, `gabbro_top_geared.sv:541`), the constant the core's gear input takes (`gabbro_top_geared.sv:795`). Still open: `ID.n_phases` is a constant 4 on every build, whatever `DFI_RATE` is |
| 8 | `SCHED_WR_WM.wr_batch_max` is a map constant 0xFF | `gabbro_csr.rdl:518-519` | The cap the pick core uses is the top's `DIR_BATCH_MAX` parameter (`gabbro_top_geared.sv:102`, `gabbro_top_geared.sv:722`). A build that overrides the parameter would report 0xFF and run another cap |
| 9 | `SCHED_POLICY.age_thresh`'s description quotes bandwidth and latency ratios | `mc_sched_csr.rdl:121-124` | The numbers were measured on granite (DDR2); the shared description gives them for "the perf-efficient class" and does not say which controller. gabbro has one board pass at the reset value 4 and no comparison of thresholds |
| 10 | `WRLVL_CFG.wrlvl_cs_sel` is 4 bits against one chip select | `gabbro_csr.rdl:445` | The plane truncates the value to 1 bit and guards the index (`mc_xddr3_training_plane.sv:125`, `mc_xddr3_wrlvl_ifc.sv:228-237`): even values select chip select 0, odd values select none, silently |
| 11 | `ZQ_CFG.placement` is 2 bits with two defined values | `gabbro_csr.rdl:405` | Values 2 and 3 behave as 0 (`mc_xddr3_zq_ctrl.sv:152`, `mc_xddr3_zq_ctrl.sv:194`); the RDL does not say so |
| 12 | `ZQ_CFG.placement` = 1 does not defer, and `ZQ_CFG.overdue_max` does nothing | `mc_xddr3_training_plane.sv:106` | The training plane ties the ZQ controller's `demand_i` to 0, so the deferral condition is never true and a ZQCS is requested on interval expiry whatever the placement (memory-controllers BUG-008, open). Consequence: a ZQCS can take the bus while reads and writes are queued |
| 13 | `TIMINGS_CL_CWL_WR.CL`, `CWL`, `bl_dec` and `WRLVL_STATUS1.mr_wr` before init | `gabbro_csr.rdl:167-170`, `gabbro_csr.rdl:491` | From reset until the init sequence writes the mode registers they read the shadow's reset values: 0, 0, 4 and 0 (`mc_xddr3_mode_register.sv:256-262`). `bl_dec` = 4 is not the reset `MR0`'s burst length. A reserved CL encoding decodes as 4, by design (`mc_xddr3_mode_register.sv:186-191`) |
| 14 | `REFRESH_TUNING` holds only the page-policy override | `gabbro_csr.rdl:324-335` | The name is inherited with granite's address; nothing in the register concerns refresh. The refresh controls are `REF_CTRL`, `TIMINGS_RFC_REFI` and `PHY_TIMING.refresh_burst` |
| 15 | `PERF_QDEPTH_WR_MAX` and `PERF_QDEPTH_RD_MAX` declare no reserved field for bits 31:8 | `gabbro_csr.rdl:894-904` | Every other partial register of the map declares its reserved bits. The generated block reads the undeclared bits as 0; cosmetic |
| 16 | A port-group comment in the top reads "store combining telemetry" above the performance-counter ports | `gabbro_top_geared.sv:822-827` | The comment belongs two lines above `stat_wr_merge_o` (`gabbro_top_geared.sv:828`); cosmetic |
| 17 | `BUILD.VAL` is declared a build hash | `gabbro_csr.rdl:932-935` | A constant 0 on every build; nothing stamps it |
| 18 | The idle rule for `SCHED_POLICY.dir_mode`, `dual_issue`, `SCHED_DIR_RP` and `DFI_PHASE.row_phase` | `gabbro_csr.rdl:230`, `mc_sched_csr.rdl:104-107`, `mc_sched_csr.rdl:126-129`, `mc_sched_csr.rdl:249-257` | Not enforced: the scheduler plane is built without its knob latch (`CFG_RUNTIME_POLICY_KNOBS` = 0, `gabbro_sched_cfg.svh:63`, `gabbro_core.sv:1037`). A software obligation only |
| 19 | `STORE_STATS_MERGE` and `STORE_STATS_RD_MERGE` are described as free-running merge counts, "0 when STORE_MERGE_EN = 0" | `gabbro_csr.rdl:581-592` | Both read 0 on every build: the single axi4-plane builds no combining, `STORE_MERGE_EN` 1 stops elaboration (`gabbro_core.sv:581-583`) and the core ties both sources to 0 (`gabbro_core.sv:789-790`). The registers and their addresses are kept |
| 20 | `MON_CORE_EV.EV_EN` bit 3 enables the event named AW_RAGGED | `gabbro_core.sv:689`, `gabbro_core.sv:1572` | The event input is now driven by the axi4-plane's `dbg_aw_slverr_o`: an AW answered SLVERR (a FIXED or WRAP burst). The event code and name are unchanged |

: Table 16.37: Open questions and stale comments in the register map
