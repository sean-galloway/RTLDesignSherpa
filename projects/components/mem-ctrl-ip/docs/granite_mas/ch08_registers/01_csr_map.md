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

# The granite_csr Register Block

This section is the complete register reference for granite. For every
register it gives the offset, every field, the field's reset value, the
`granite_core` port the field drives (traced through `granite_top_geared`),
and whether the field does anything in granite at all. Every statement is
read from commit acdf31cdd with the memory-controllers MC-058 change set applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)). Where the RDL text and the RTL wiring disagree,
this section follows the RTL and says so in the field's row.

## Source files and citation keys

Citations are `file:line`. The short file names in the citations are the
files in Table 14.1. Paths are relative to `projects/components/mem-ctrl-ip/`
unless they start with `projects/`, which means they are relative to the
repository root. Line numbers are those of the documented tree (commit
acdf31cdd with the memory-controllers MC-058 change set applied).

| Citation key | Path |
|---|---|
| `granite_csr.rdl` | `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl` |
| `granite_csr.md` | `perf-efficient-ip/granite-ddr2-lpddr2/regs/generated/docs/granite_csr.md` (PeakRDL output, the offset authority) |
| `granite_csr.sv` | `perf-efficient-ip/granite-ddr2-lpddr2/regs/generated/rtl/granite_csr.sv` (PeakRDL output) |
| `granite_top_geared.sv` | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv` |
| `granite_core.sv` | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv` |
| `granite_pkg.sv` | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv` |
| `mc_scheduler_plane.sv` | `common-ip/rtl/macro/mc_scheduler_plane.sv` |
| `mc_training_plane.sv` | `common-ip/rtl/macro/mc_training_plane.sv` |
| `mc_ocelus_plane.sv` | `common-ip/rtl/macro/mc_ocelus_plane.sv` |
| `mc_cmd_arb_bank.sv` | `common-ip/rtl/fub/mc_cmd_arb_bank.sv` |
| `mc_page_policy.sv` | `common-ip/rtl/fub/mc_page_policy.sv` |
| `mc_bank_fifo_store.sv` | `common-ip/rtl/fub/mc_bank_fifo_store.sv` |
| `mc_xddr2_init_sequencer.sv` | `common-ip/rtl/fub/mc_xddr2_init_sequencer.sv` |
| `ddr2_char_top.xdc` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/fpga/constraints/ddr2_char_top.xdc` |
| `granite_char_top.sv` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv` |
| `granite_char_harness.sv` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_harness.sv` |
| `granite_char_macro.sv` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_macro.sv` |
| `bridge_ddr2_char_axil.toml` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/rtl/bridges/configs/bridge_ddr2_char_axil.toml` |
| `cell_tuning.py` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host/cell_tuning.py` |

: Table 14.1: Source files and citation keys

## Access path, clock and reset

### The register interface

The block is the PeakRDL-generated module `granite_csr`, instantiated as
`u_csr` in `granite_top_geared` (`granite_top_geared.sv:458`). It presents
the PeakRDL passthrough ("cpuif") interface, not a bus protocol: request,
write flag, byte address, write data, write bit-enables, two stall outputs,
and read and write acknowledges (`granite_top_geared.sv:116-128`,
`granite_top_geared.sv:461-472`). The address is `CSR_ADDR_W` = 12 bits,
a 4 KB window (`granite_top_geared.sv:104`, `granite_csr.rdl:37`). Every
register is 32 bits wide and 32-bit aligned (`granite_csr.rdl:49-51`).

The block never signals an error. `s_cpuif_wr_err` is a constant 0
(`granite_csr.sv:3352`) and `s_cpuif_rd_err` is `readback_err`, which is
only ever assigned 0 (`granite_csr.sv:3584`, `granite_csr.sv:3592`). A read
of an unmapped offset (a retired hole such as 0x044, 0x078, 0x07C, 0x080)
returns 0, and a write to one is dropped.

On the Nexys A7 characterization rig the host reaches the cpuif through
this chain:

- the UART host drives an AXI4-Lite crossbar, `u_bridge`
  (`granite_char_harness.sv:345`);
- its `ddr2_apb` slave is an APB window at base 0x0000_0000, 4 KB
  (`bridge_ddr2_char_axil.toml:10`, `bridge_ddr2_char_axil.toml:130-140`);
  the host names it `DDR2_APB_BASE = 0x0000_0000`;
- `apb4_to_peakrdl` (`u_csr_shim`, `granite_char_macro.sv:641-666`)
  converts APB to the cpuif. It is built with a clock-domain crossing, but
  the harness ties its `pclk` to `aclk` (`granite_char_harness.sv:732-734`), so on the rig the APB side and the register block run on one clock.

A register's absolute address on the rig is therefore its offset. Registers
are addressed by name in this repository; the offsets in this section are
taken from the generated map (`granite_csr.md:15-101`).

### Clock

`u_csr` runs on `aclk` (`granite_top_geared.sv:459`), the controller clock:
the same clock as the AXI4 plane, the store, the scheduler, the init plane
and the training plane. On a build with `DFI_CDC_EN = 1` the DFI plane's PHY
side runs on `dfi_clk`; every CSR output still enters the core in `aclk`.
On the rig `dfi_clk` is tied to the controller clock (`granite_char_macro.sv:749-752`).

### Reset

`u_csr` takes `rst = ~aresetn` (`granite_top_geared.sv:460`). The generated
storage resets synchronously on `rst` (`always_ff @(posedge clk)` with
`if (rst)`, `granite_csr.sv:1116-1118`). Every `rw` field returns to the
reset value in its table below. Read-only fields with `hw = w` have no
storage: a read returns the live core signal in the cycle of the read
(`granite_csr.sv:3373-3376`, the STATUS readback), so they have no reset
value of their own. Read-only constants (`hw = na`) always read their
declared value.

There is no software reset. `CTRL.soft_reset` exists in the map but drives
nothing (see the CTRL table).

### The configuration-CSR false-path rule

The rig's constraints declare the configuration registers false paths
from their PeakRDL field storage, by the Micro Architect's ruling of
2026-11-08 (`ddr2_char_top.xdc:336-355`). The contract the rule relies on:
software writes these registers before traffic, with the controller idle,
and never while DRAM commands are queued or in flight
(`ddr2_char_top.xdc:264-274`). The registers covered are every `TIMINGS_*`,
`DFI_PHASE`, `PHY_TIMING`, `REFRESH_TUNING`, `ADDR_MAP`, `INIT_TIMING0/1`,
`CAL_ZQ_INTERVAL`, `CAL_ZQ_TIMING`, `CAL_TRAIN_TIMING`, `SCHED_POLICY`,
`SCHED_WR_WM`, `SCHED_DIR_RP`, `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG`,
`MR0`-`MR3`, `LP_MR1_OP`-`LP_MR3_OP`, `MON_LATENCY_THRESH`, `MON_ROUTE`,
`MON_CORE_EV` and the four `MON_*_ADDR` windows (`ddr2_char_top.xdc:354-355`).
The rule also covers the registers one flop downstream in the bank timers
(`ddr2_char_top.xdc:284`). Two older, narrower rules cover the same storage
(`ddr2_char_top.xdc:262`, `ddr2_char_top.xdc:274`).

Deliberately left timed (`ddr2_char_top.xdc:349-351`): `CTRL` (live
pulses), `CAL_CTRL` (calibration kick), `MON_CTRL` (enables that also clear
tables), `MON_WATERMARK`, and every status and statistics register. The
pattern also names `SCHED_TUNING`, `INIT_TUNING`, `REF_CTRL` and
`REF_TIMING_PB`, which granite's map does not contain; those terms match
nothing on granite.

The consequence for software: a write to any false-path register while
traffic runs is outside the timing contract, whether or not the RTL would
tolerate it functionally.

## Register summary

Table 14.2 lists every register in address order. "Drives" names the block
the register configures or is read from. A register marked "none" exists in
the map and is reachable, but no field of it reaches the core.

| Offset | Name | Purpose | Drives |
|---|---|---|---|
| 0x000 | CTRL | init restart; unwired init/power/soft-reset requests | init (one field) |
| 0x004 | STATUS | init done; other status fields read 0 | init |
| 0x010 | TIMINGS_RC_RCD_RP_RAS | tRC, tRCD, tRP, tRAS | scheduler (bank timers) |
| 0x014 | TIMINGS_RFC_REFI | tRFC, tREFI | scheduler (refresh) |
| 0x018 | TIMINGS_RRD_FAW_WTR_CCD | tRRD, tFAW, tWTR, tCCD | scheduler (global timers) |
| 0x01C | TIMINGS_CL_CWL_WR | tWR live; CL, CWL, tRFCpb unwired | scheduler (bank timers) |
| 0x020 | MR0 | DDR2 MR0 value for the init MRS chain | init |
| 0x024 | MR1 | DDR2 EMR1 value | init |
| 0x028 | MR2 | DDR2 EMR2 value | init |
| 0x02C | MR3 | DDR2 EMR3 value | init |
| 0x048 | REFRESH_TUNING | static page-policy override (open / close) | scheduler (pick core) |
| 0x04C | ADDR_MAP | bank field position, bank XOR hash | AXI4 plane (address mapper) |
| 0x050 | TIMINGS_RP_AP | tRP after an auto-precharge, per column path | scheduler (bank timers) |
| 0x054 | TIMINGS_RTP_RTW | tRTP, tRTW | scheduler (bank and global timers) |
| 0x058 | INIT_TIMING0 | init waits: tINIT settle, tDLLK | init |
| 0x05C | INIT_TIMING1 | init waits: tMRD, tRP, tRFC | init |
| 0x060 | DFI_PHASE | command sub-phases, JEDEC BL, build gear (read-only) | DFI, scheduler, top |
| 0x064 | PHY_TIMING | PHY write / read-enable latency, memory type, refresh burst | DFI, all planes, scheduler |
| 0x068 | SCHED_POLICY | direction mode, row lane enable, store age threshold; research fields inert | scheduler, store |
| 0x06C | SCHED_WR_WM | write watermarks (inert), batch cap readback | none (scheduler port, unused) |
| 0x070 | PAGE_POLICY_CFG | runtime page-policy mode | scheduler (page policy) |
| 0x074 | PAGE_TIMEOUT_CFG | idle timeout before background precharge | scheduler (page policy) |
| 0x0A0 | CAL_CTRL | ZQ enables, DQ-cal start / abort | training |
| 0x0A4 | CAL_ZQ_INTERVAL | ZQCS interval | training |
| 0x0A8 | CAL_ZQ_TIMING | ZQCS / ZQCL post-grant hold | training |
| 0x0AC | CAL_TRAIN_TIMING | MRR spacing, MRR readout timeout | training |
| 0x0B0-0x0BC | CAL_MRR32_DATA[0..3] | captured MRR MR32 data | training |
| 0x0E0-0x0EC | CAL_MRR40_DATA[0..3] | captured MRR MR40 data | training |
| 0x0F0 | CAL_STATUS | ZQ / DQ-cal busy, done, error, overdue, ZQ count | training |
| 0x180 | LP_MR1_OP | LPDDR2 MR1 OP value for the init MRW chain | init |
| 0x184 | LP_MR2_OP | LPDDR2 MR2 OP value | init |
| 0x188 | LP_MR3_OP | LPDDR2 MR3 OP value | init |
| 0x18C | STORE_STATS_MERGE | write-merge count | store |
| 0x190 | STORE_STATS_RD_MERGE | read-merge count | store |
| 0x194 | SCHED_DIR_RP | read-priority direction register knobs | scheduler (pick core) |
| 0x200 | MON_CTRL | ocelus source enables, packet classes, timeout | ocelus |
| 0x204 | MON_LATENCY_THRESH | completion latency threshold | ocelus |
| 0x208 | MON_ROUTE | packet-type drop mask, error-window routing | ocelus |
| 0x20C | MON_CORE_EV | internal event enables, outstanding threshold | ocelus |
| 0x210 | MON_BASE_ADDR | trace window base | ocelus |
| 0x214 | MON_LIMIT_ADDR | trace window limit | ocelus |
| 0x218 | MON_ERR_BASE_ADDR | error window base | ocelus |
| 0x21C | MON_ERR_LIMIT_ADDR | error window limit | ocelus |
| 0x220 | MON_WATERMARK | flush watermarks | ocelus |
| 0x224 | MON_ERR_STATUS | error records landed, events dropped | ocelus |
| 0x228 | MON_RD_STATS | read-port monitor packet counts | ocelus |
| 0x22C | MON_WR_STATS | write-port monitor packet counts | ocelus |
| 0x230 | MON_CORE_STATS | internal-event monitor error packets | ocelus |
| 0x300 | PERF_CTRL | snapshot-and-clear strobe | perf counters |
| 0x304 | PERF_INFO | counters built flag | top (build parameter) |
| 0x308 | PERF_CYCLES_LO | window cycles, bits 31:0 | perf counters |
| 0x30C | PERF_CYCLES_HI | window cycles, bits 47:32 | perf counters |
| 0x310 | PERF_CMD_RD | read columns (RD + RDA) | perf counters |
| 0x314 | PERF_CMD_RDA | read columns with auto-precharge | perf counters |
| 0x318 | PERF_CMD_WR | write columns (WR + WRA) | perf counters |
| 0x31C | PERF_CMD_WRA | write columns with auto-precharge | perf counters |
| 0x320 | PERF_CMD_ACT | ACTs, both command lanes | perf counters |
| 0x324 | PERF_CMD_PRE | precharges of every kind | perf counters |
| 0x328 | PERF_ROW_HIT | read columns that found their row open | perf counters |
| 0x32C | PERF_ROW_EMPTY | read columns that found the bank closed | perf counters |
| 0x330 | PERF_ROW_CONFLICT | read columns that found another row open | perf counters |
| 0x334 | PERF_AR_STALL | cycles AR valid and not ready | perf counters |
| 0x338 | PERF_RDQ_OCC_SUM_LO | read-burst occupancy sum, bits 31:0 | perf counters |
| 0x33C | PERF_RDQ_OCC_SUM_HI | read-burst occupancy sum, bits 47:32 | perf counters |
| 0x340 | PERF_RDQ_OCC_MAX | peak read bursts outstanding | perf counters |
| 0x344 | PERF_RD_LAT_SUM_LO | AR-to-first-R occupancy sum, bits 31:0 | perf counters |
| 0x348 | PERF_RD_LAT_SUM_HI | AR-to-first-R occupancy sum, bits 47:32 | perf counters |
| 0x34C | PERF_RD_LAT_CNT | AR handshakes | perf counters |
| 0x350 | PERF_AGE_RET | retirements (bank-queue pops) | pool-age counters |
| 0x354 | PERF_AGE_RET_OOO | retirements of a head not at age 0 while another head was at age 0 | pool-age counters |
| 0x358 | PERF_AGE_RET_TIE | retirements of a head at age 0 with two or more heads there | pool-age counters |
| 0x35C | PERF_AGE_CYC_ANY0 | cycles with one or more heads at age 0 | pool-age counters |
| 0x360 | PERF_AGE_CYC_MULTI0 | cycles with two or more heads at age 0 | pool-age counters |
| 0x364 | PERF_AGE_HEADS0_MAX | most heads at age 0 in a cycle | pool-age counters |
| 0x368 | PERF_AGE_RET_NONE0 | retirements while no head was at age 0 | pool-age counters |
| 0x36C | PERF_AGE_RET_H2_0 | retirements whose queue's second record was at age 0 | pool-age counters |
| 0x370 | PERF_AGE_CYC_H2_0 | cycles with one or more second records at age 0 | pool-age counters |
| 0x374 | PERF_QDEPTH_CFG | bank-queue depth under test, write and read | pool-age counters |
| 0x378 | PERF_QDEPTH_WR_MAX | deepest write bank queue in the window | pool-age counters |
| 0x37C | PERF_QDEPTH_RD_MAX | deepest read bank queue in the window | pool-age counters |
| 0x380 | PERF_QDEPTH_WR_OVER | write pushes at or over the depth under test | pool-age counters |
| 0x384 | PERF_QDEPTH_RD_OVER | read pushes at or over the depth under test | pool-age counters |
| 0xFF0 | ID | constant identity word | none (constant) |
| 0xFF4 | BUILD | constant build word (reads 0) | none (constant) |

: Table 14.2: granite_csr register summary (offsets from granite_csr.md:15-101)

The map keeps pumice's addresses so one host program reads both controllers
by name; features granite does not build are holes rather than moved
registers (`granite_csr.rdl:6-9`, `granite_csr.rdl:39-44`).

## Field tables

### Conventions

Access codes: `rw` is read-write storage; `ro` is a live read of a core
signal (`sw = r; hw = w`, no storage, no reset); `ro const` is a constant
(`sw = r; hw = na`); `rw pulse` is a PeakRDL `singlepulse` field: a write of 1
drives the core for one cycle and the field reads back 0; `wo pulse` is the
same with no read access. There are no `w1c` fields in this map. Reserved
fields (`RSVD*`) are `ro const` 0 and are omitted from the tables.

"Core port" is the `granite_core` port the field connects to in
`granite_top_geared.sv`, with the line. "unwired" means no logic in
`granite_top_geared.sv` reads the field (`hwif_out`) or drives it
(`hwif_in`, which defaults every field to 0, `granite_top_geared.sv:399`).
"inert" means the field reaches a core port but nothing behind that port
uses it in granite's build.

### Identity and status

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| CTRL.init_start | 0 | rw | 0 | RDL: write 1 to start init (`granite_csr.rdl:61-64`) | unwired. Init runs from reset without it: the sequencer leaves `S_RESET` unconditionally (`mc_xddr2_init_sequencer.sv:266`) |
| CTRL.init_force_restart | 1 | rw | 0 | Re-run the init sequence. A level, not a pulse: the sequencer restarts on its rising edge (`mc_xddr2_init_sequencer.sv:233-238`), so software writes 1, then 0 before the next restart | `init_restart_i` (`granite_top_geared.sv:613`) to the init plane (`granite_core.sv:1036`) |
| CTRL.pwr_req_low_power | 4 | rw | 0 | RDL: power-down request (`granite_csr.rdl:76-79`) | unwired |
| CTRL.pwr_req_dpd | 5 | rw | 0 | RDL: deep power-down request, LPDDR2 (`granite_csr.rdl:81-84`) | unwired |
| CTRL.pwr_req_active | 6 | rw | 0 | RDL: return to active (`granite_csr.rdl:86-89`) | unwired |
| CTRL.pwr_req_self_refresh | 7 | rw | 0 | RDL: self-refresh request (`granite_csr.rdl:91-94`) | unwired |
| CTRL.soft_reset | 31 | rw | 0 | RDL: self-clearing internal soft reset (`granite_csr.rdl:101-104`). Not self-clearing in the generated block (`sw = rw`, no singlepulse) and drives nothing | unwired |

: Table 14.3: CTRL (0x000)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| STATUS.init_done | 0 | ro | live | 1 once the init sequence has completed | `init_done_o` (`granite_top_geared.sv:401`, `granite_top_geared.sv:625`) |
| STATUS.init_error | 1 | ro | live | RDL: init error | unwired, reads 0 (`granite_top_geared.sv:399`) |
| STATUS.power_state | 7:4 | ro | live | RDL: power-state FSM state | unwired, reads 0; granite has no power-state FSM |
| STATUS.pasr_active | 8 | ro | live | RDL: LPDDR2 PASR mask non-zero | unwired, reads 0 |
| STATUS.init_step_dbg | 23:16 | ro | live | RDL: current init step | unwired, reads 0. The init state does exist as `w_ev_init_state` (`granite_core.sv:1045`) but goes only to ocelus |
| STATUS.version_match | 31 | ro | live | RDL: build matches expected version | unwired, reads 0 |

: Table 14.4: STATUS (0x004)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| ID.version | 7:0 | ro const | 0x01 | Build version (`granite_csr.rdl:1259`) | none |
| ID.memtype | 15:8 | ro const | 0x00 | Declared 0 = DDR2. A constant: it does not follow `PHY_TIMING.memtype` | none |
| ID.n_phases | 23:16 | ro const | 0x02 | Declared "gear ratio (1, 2 or 4)". A constant 2 on every build, including `DFI_RATE = 4` builds; `DFI_PHASE.gear_ratio` is the live build gear | none |
| ID.module_id | 31:24 | ro const | 0xD2 | Fixed module identifier | none |
| BUILD.VAL | 31:0 | ro const | 0x0 | Declared build hash; reads 0 (`granite_csr.rdl:1268`) | none |

: Table 14.5: ID (0xFF0) and BUILD (0xFF4)

### Address map and hash

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| ADDR_MAP.bank_lsb | 4:0 | rw | 10 | Position of the bank field in the device-word address; the column fills below and above it. 10 = `COL_WIDTH`, row-major. Must be at least log2(`DRAM_BL`) so a burst stays in one bank; the RTL clamps (`granite_csr.rdl:429-458`) | `bank_lsb_i` (`granite_top_geared.sv:577`) to the AXI4 plane (`granite_core.sv:526`) |
| ADDR_MAP.hash_en | 8 | rw | 0 | 1 = bank = bank XOR fold(row) XOR hash_seed | `hash_en_i` (`granite_top_geared.sv:578`, `granite_core.sv:527`) |
| ADDR_MAP.hash_seed | 23:16 | rw | 0x00 | Hash seed; the low bank-width bits are used (`granite_csr.rdl:469-472`) | `hash_seed_i` (`granite_top_geared.sv:579`, `granite_core.sv:528`) |

: Table 14.6: ADDR_MAP (0x04C)

### Scheduler policy

granite builds the per-bank pick core (`SCHED_CORE = MC_SCHED_BANK_PICK`,
`granite_core.sv:48`). That core reads only some of the scheduler inputs:
`mc_scheduler_plane` marks `sched_order_mode_i`, `sched_row_sel_i`,
`sched_col_sel_i`, `sched_access_pref_i`, `sched_wr_high_wm_i`,
`sched_wr_low_wm_i`, `sched_prio_sub_i` and `sched_qos_en_i` unused on the
bank-pick branch (`mc_scheduler_plane.sv:1668-1671`). They feed only the
FR-FCFS research arbiter. In granite these fields are therefore inert even
though they are wired to core ports.

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| SCHED_POLICY.order_mode | 1:0 | rw | 0 | RDL: 0 build default, 1 in-order, 2 FR-FCFS, 3 age threshold | `sched_order_mode_i` (`granite_top_geared.sv:561`). Inert on the bank-pick core |
| SCHED_POLICY.prio_sub | 3:2 | rw | 0 | RDL: priority sub-policy | `sched_prio_sub_i` (`granite_top_geared.sv:574`). Inert |
| SCHED_POLICY.row_sel | 5:4 | rw | 0 | RDL: row-arbiter select | `sched_row_sel_i` (`granite_top_geared.sv:562`). Inert |
| SCHED_POLICY.col_sel | 7:6 | rw | 0 | RDL: column-arbiter select | `sched_col_sel_i` (`granite_top_geared.sv:563`). Inert |
| SCHED_POLICY.access_pref | 9:8 | rw | 0 | RDL: column / row / precharge class preference | `sched_access_pref_i` (`granite_top_geared.sv:564`). Inert |
| SCHED_POLICY.qos_en | 11 | rw | 0 | RDL: factor AxQOS into the pick | `sched_qos_en_i` (`granite_top_geared.sv:575`). Inert |
| SCHED_POLICY.dual_issue | 12 | rw | 1 | Row lane: a ready ACT or PRE to another bank rides the same DFI word as a column, on `DFI_PHASE.row_phase`. Effective only when all of these hold: the build has `DUAL_ISSUE = 1`, `PHY_TIMING.memtype` = DDR2, `row_phase` differs from both `rd_phase` and `wr_phase`, and one column command per DFI word (`granite_core.sv:429-431`). At reset `row_phase` equals the column phases, so the lane is off until software moves it | `dual_issue_en_i` (`granite_top_geared.sv:617`), gated into `w_dual_en` (`granite_core.sv:429`) and sent to the scheduler (`granite_core.sv:1097`) |
| SCHED_POLICY.age_thresh | 23:16 | rw | 4 | Aged-head threshold of the store's pool age, in cycles: a bank-queue head that has sat at age 0 (the pool's oldest, over all 16 queues) for `age_thresh` - 1 cycles is aged, and BANK_PICK takes aged heads first inside a class, round-robin among them. 0 = off. Reset 4 (memory-controllers MC-058, the Micro Architect 2026-12-25: 0.999x bandwidth, 0.955x mean read latency against 0 on the 285-cell suite). The RDL description (`granite_csr.rdl:678`) matches the RTL. The store builds the age with `HAS_AGE = 1` (`granite_top_geared.sv:56`) and gates the aged flag on a non-zero field (`mc_bank_fifo_store.sv:1335`) | `sched_age_thresh_i` (`granite_top_geared.sv:576`) to the store (`granite_core.sv:818`) |
| SCHED_POLICY.dir_mode | 24 | rw | 0 | Direction register mode. 0 = symmetric: both directions capped at the build batch cap, the bus turns when a direction drains or hits the cap. 1 = read priority: reads uncapped, writes capped at `SCHED_DIR_RP.wr_burst`, and the bus turns to writes after `SCHED_DIR_RP.wr_starve` cycles with no write column (`granite_csr.rdl:681-684`). The read-priority logic is built (`GRANITE_SCHED_RD_PRIO = 1`, `granite_pkg.sv:125`; `granite_core.sv:1073`) | `sched_rd_prio_en_i` (`granite_top_geared.sv:571`) |

: Table 14.7: SCHED_POLICY (0x068)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| SCHED_DIR_RP.wr_starve | 11:0 | rw | 512 | Read-priority write-starvation bound, cycles. The bus turns to writes when a write head has waited this long with no write column. 0 = never. Read only when `dir_mode = 1` | `sched_wr_starve_i` (`granite_top_geared.sv:572`) |
| SCHED_DIR_RP.wr_burst | 23:16 | rw | 128 | Read-priority write hold cap, columns. 0 = no cap | `sched_wr_burst_i` (`granite_top_geared.sv:573`) |

: Table 14.8: SCHED_DIR_RP (0x194)

The RDL tells software to change `dir_mode` and `SCHED_DIR_RP` only while
the controller is idle (`granite_csr.rdl:683`, `granite_csr.rdl:810`).
granite does not enforce that. Its scheduler plane is built without
`RUNTIME_POLICY_KNOBS` (default 0, `mc_scheduler_plane.sv:150`; not
overridden in `granite_core.sv:1054-1079`), so the three values pass straight
through (`mc_scheduler_plane.sv:1141-1145`) rather than being latched at a
quiet point. The idle rule is a software obligation and also the condition
of the false-path rule.

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| SCHED_WR_WM.wr_high_wm | 7:0 | rw | 0x02 | Write-drain start watermark. Inert in granite (`granite_csr.rdl:692-702`) | `sched_wr_high_wm_i` (`granite_top_geared.sv:565`), unused on the bank-pick core |
| SCHED_WR_WM.wr_low_wm | 15:8 | rw | 0x01 | Write-drain stop watermark. Inert | `sched_wr_low_wm_i` (`granite_top_geared.sv:570`), unused |
| SCHED_WR_WM.wr_batch_max | 23:16 | ro const | 0xFF | Reports the direction batch cap, `GRANITE_DIR_BATCH_MAX` = 255 (`granite_pkg.sv:60`). The core's cap does NOT come from this field: `sched_wr_batch_max_i` is tied to the build parameter `DIR_BATCH_MAX` (`granite_top_geared.sv:569`, `granite_top_geared.sv:77`). A build that overrides `DIR_BATCH_MAX` (the board top can, `granite_char_top.sv:543-545`) runs a different cap while this field still reads 0xFF | none (constant); the cap reaches the pick core at `mc_scheduler_plane.sv:1628` |

: Table 14.9: SCHED_WR_WM (0x06C)

### Page policy

Two separate mechanisms set the page policy. `REFRESH_TUNING.page_policy_or`
picks the static policy the pick core uses for its own auto-precharge
decision. `PAGE_POLICY_CFG` selects the runtime page-policy engine
(`mc_page_policy`) inside the scheduler plane.

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| REFRESH_TUNING.page_policy_or | 3:2 | rw | 0 | Static page policy. 1 = open, 2 = close; 0 and 3 select the build default, which is open (`granite_top_geared.sv:484-490`). Close makes the pick core set auto-precharge on the column, except where the same-row sibling hold applies (`mc_cmd_arb_bank.sv:1525`, `mc_cmd_arb_bank.sv:2210`) | decoded to `w_page_policy`, then `page_policy_i` (`granite_top_geared.sv:558`) to the scheduler plane (`granite_core.sv:1096`) |

: Table 14.10: REFRESH_TUNING (0x048)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| PAGE_POLICY_CFG.policy_mode | 2:0 | rw | 4 | 0 build default, 1 static open, 2 static close, 3 fixed open (idle-timeout background precharge), 4 hybrid (RTL name `MODE_DRAIN_TIMEOUT`, `mc_page_policy.sv:236`): auto-precharge on the column when a different row is queued behind it, otherwise the idle timeout. 5 to 7 are retired and fall through to the build default (`granite_csr.rdl:758`). Mode decode at `mc_page_policy.sv:272-297` | `page_mode_i` (`granite_top_geared.sv:559`, `granite_core.sv:1101`) to `mc_page_policy.policy_mode_i` (`mc_scheduler_plane.sv:878`) |

: Table 14.11: PAGE_POLICY_CFG (0x070)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| PAGE_TIMEOUT_CFG.tr_init | 7:0 | rw | 2 | Idle cycles a row is held open before the background precharge, for fixed open (mode 3) and for the rows hybrid (mode 4) does not auto-precharge. 0 disables the timeout entirely; it is not a "build default" code (`granite_csr.rdl:777`) | `page_tr_init_i` (`granite_top_geared.sv:560`, `granite_core.sv:1102`) to `mc_page_policy.tr_init_i` (`mc_scheduler_plane.sv:880`) |

: Table 14.12: PAGE_TIMEOUT_CFG (0x074)

### JEDEC timings

All JEDEC windows are counts of controller (`aclk`) cycles of command
spacing, enforced as exactly N (`granite_csr.rdl:166-175`). The per-bank
windows (tRC, tRCD, tRP, tRAS, tWR, tRTP, tRP_AP_RD, tRP_AP_WR) run in 5-bit
per-bank timers (`BANK_TW = 5`, `granite_top_geared.sv:58`). A value above
31 is still enforced in full but arms the bank timers' out-of-range guard,
which costs a large amount of throughput; every reset value is 31 or less
(`granite_csr.rdl:176-193`). Under `FIXED_TIMINGS = 1` every field in this
group is replaced by a build constant (see "Registers ignored in some
builds").

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| TIMINGS_RC_RCD_RP_RAS.tRC | 7:0 | rw | 31 | ACT to ACT, same bank | `t_rc_i` (`granite_top_geared.sv:585`) |
| TIMINGS_RC_RCD_RP_RAS.tRCD | 15:8 | rw | 15 | ACT to column | `t_rcd_i` (`granite_top_geared.sv:580`) |
| TIMINGS_RC_RCD_RP_RAS.tRP | 23:16 | rw | 15 | PRE to ACT | `t_rp_i` (`granite_top_geared.sv:581`) |
| TIMINGS_RC_RCD_RP_RAS.tRAS | 31:24 | rw | 31 | ACT to PRE | `t_ras_i` (`granite_top_geared.sv:584`) |

: Table 14.13: TIMINGS_RC_RCD_RP_RAS (0x010)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| TIMINGS_RFC_REFI.tRFC | 15:0 | rw | 16 | Mission-mode REF to ACT/REF recovery; the full 16 bits are used. Init-time refreshes use `INIT_TIMING1.t_rfc_wait` instead (`granite_csr.rdl:206-209`) | `t_rfc_i` (`granite_top_geared.sv:595`) |
| TIMINGS_RFC_REFI.tREFI | 31:16 | rw | 1950 | Average refresh interval | `t_refi_i` (`granite_top_geared.sv:593`) to the refresh controller (`granite_core.sv:1136`) |

: Table 14.14: TIMINGS_RFC_REFI (0x014)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| TIMINGS_RRD_FAW_WTR_CCD.tRRD | 7:0 | rw | 6 | ACT to ACT, different banks | `t_rrd_i` (`granite_top_geared.sv:589`) |
| TIMINGS_RRD_FAW_WTR_CCD.tFAW | 15:8 | rw | 35 | Four-activate window | `t_faw_i` (`granite_top_geared.sv:588`) |
| TIMINGS_RRD_FAW_WTR_CCD.tWTR | 23:16 | rw | 4 | Write to read turnaround | `t_wtr_i` (`granite_top_geared.sv:590`) |
| TIMINGS_RRD_FAW_WTR_CCD.tCCD | 31:24 | rw | 4 | Column to column. Floored in the core: a value below `BURST_WORDS` is raised to `BURST_WORDS` (`granite_core.sv:347-348`), so the enforced value is max(tCCD, BURST_WORDS), not exactly N | `t_ccd_i` (`granite_top_geared.sv:592`), floored to `w_t_ccd_eff` (`granite_core.sv:1131`) |

: Table 14.15: TIMINGS_RRD_FAW_WTR_CCD (0x018)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| TIMINGS_CL_CWL_WR.CL | 7:0 | rw | 6 | RDL: CAS latency | unwired. The read path's latency is `PHY_TIMING.t_rddata_en`; the DRAM's CL is whatever `MR0` encodes. The core's decoded `cl_o` is left open (`granite_top_geared.sv:622`) |
| TIMINGS_CL_CWL_WR.CWL | 15:8 | rw | 4 | RDL: CAS write latency | unwired. The write path uses `PHY_TIMING.t_phy_wrlat`; `cwl_o` is open (`granite_top_geared.sv:623`) |
| TIMINGS_CL_CWL_WR.tWR | 23:16 | rw | 15 | Write recovery from end of burst | `t_wr_i` (`granite_top_geared.sv:586`) |
| TIMINGS_CL_CWL_WR.tRFCpb | 31:24 | rw | 70 | RDL: LPDDR2 per-bank tRFC | unwired. The core's per-bank refresh ports are tied to 0 (`granite_top_geared.sv:599-600`) and granite builds no per-bank refresh (`REF_HAS_REFPB = 0`, `granite_core.sv:1087`) |

: Table 14.16: TIMINGS_CL_CWL_WR (0x01C)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| TIMINGS_RP_AP.tRP_AP_RD | 7:0 | rw | 15 | Cycles from an RDA's self-close fire to the next ACT to that bank (`granite_csr.rdl:249-266`) | `t_rp_ap_rd_i` (`granite_top_geared.sv:582`) |
| TIMINGS_RP_AP.tRP_AP_WR | 15:8 | rw | 15 | Same for a WRA | `t_rp_ap_wr_i` (`granite_top_geared.sv:583`) |

: Table 14.17: TIMINGS_RP_AP (0x050)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| TIMINGS_RTP_RTW.tRTP | 7:0 | rw | 4 | Read to precharge | `t_rtp_i` (`granite_top_geared.sv:587`) |
| TIMINGS_RTP_RTW.tRTW | 15:8 | rw | 6 | Read to write turnaround. Floored in the top: the core receives max(tRTW, `t_rddata_en` + ceil(`DRAM_BL` / `DFI_RATE`) - `t_phy_wrlat`) (`granite_top_geared.sv:493-501`), so a value below the floor is not enforced as written | `t_rtw_i` = `w_t_rtw_eff` (`granite_top_geared.sv:591`) |

: Table 14.18: TIMINGS_RTP_RTW (0x054)

### Refresh

granite builds REFab only. The postpone, pull-in, mode and per-bank inputs of
the refresh controller are tied off in the core (`granite_core.sv:1140-1142`,
`granite_core.sv:1085-1087`) and in the top (`granite_top_geared.sv:597-600`).
The live refresh controls are `TIMINGS_RFC_REFI` (Table 14.14) and the field
below. The test input `refi_reload_i` (`granite_top_geared.sv:137`,
`granite_top_geared.sv:594`) is a port, not a register.

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| PHY_TIMING.refresh_burst | 23:20 | rw | 1 | REF commands issued per refresh request, 1 to 8 | `refresh_burst_i` (`granite_top_geared.sv:596`) to the refresh controller (`mc_scheduler_plane.sv:821`) |

: Table 14.19: Refresh control (PHY_TIMING.refresh_burst; the rest of PHY_TIMING is in Table 14.25)

### Initialization

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| INIT_TIMING0.t_init_wait | 15:0 | rw | 512 | CKE / tINIT settle wait | `t_init_wait_i` (`granite_top_geared.sv:601`) to the init plane (`granite_core.sv:1024`) |
| INIT_TIMING0.t_dll_wait | 31:16 | rw | 256 | DLL lock wait (tDLLK) | `t_dll_wait_i` (`granite_top_geared.sv:602`, `granite_core.sv:1025`) |
| INIT_TIMING1.t_mrd_wait | 7:0 | rw | 8 | Wait after each mode-register command (tMRD) | `t_mrd_wait_i` (`granite_top_geared.sv:603`, `granite_core.sv:1026`) |
| INIT_TIMING1.t_rp_wait | 15:8 | rw | 8 | Wait after the init precharge | `t_rp_wait_i` (`granite_top_geared.sv:604`, `granite_core.sv:1027`) |
| INIT_TIMING1.t_rfc_wait | 23:16 | rw | 16 | Wait after each init refresh | `t_rfc_wait_i` (`granite_top_geared.sv:605`, `granite_core.sv:1028`) |

: Table 14.20: INIT_TIMING0 (0x058) and INIT_TIMING1 (0x05C)

The same init and mode-register values also reach the scheduler plane
(`granite_core.sv:1145-1154`), which is built without its own init
sequencer or mode register (`HAS_INIT_SEQUENCER = 0`,
`HAS_MODE_REGISTER = 0`, `granite_core.sv:1077-1078`). The init plane is the
only consumer.

### Mode registers

The init plane loads these values in its MRS chain (DDR2) or MRW chain
(LPDDR2). A change takes effect at the next init, started by
`CTRL.init_force_restart` or by reset (`granite_csr.rdl:349-354`,
`granite_csr.rdl:884-888`).

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| MR0.VAL | 15:0 | rw | 0x0433 | DDR2 MR0: BL8, CL3, tWR3. The init sequence ORs in the DLL-reset bit for the first MR0 load (`granite_csr.rdl:349-356`) | `mr0_i` (`granite_top_geared.sv:606`, `granite_core.sv:1029`) |
| MR1.VAL | 15:0 | rw | 0x0000 | DDR2 EMR1 | `mr1_i` (`granite_top_geared.sv:607`) |
| MR2.VAL | 15:0 | rw | 0x0000 | DDR2 EMR2 | `mr2_i` (`granite_top_geared.sv:608`) |
| MR3.VAL | 15:0 | rw | 0x0000 | DDR2 EMR3 | `mr3_i` (`granite_top_geared.sv:609`) |
| LP_MR1_OP.VAL | 7:0 | rw | 0x23 | LPDDR2 MR1 OP: nWR3, WC0, BT0, BL8 | `lp_mr1_op_i` (`granite_top_geared.sv:610`, `granite_core.sv:1033`) |
| LP_MR2_OP.VAL | 7:0 | rw | 0x01 | LPDDR2 MR2 OP: RL3, WL1 | `lp_mr2_op_i` (`granite_top_geared.sv:611`) |
| LP_MR3_OP.VAL | 7:0 | rw | 0x02 | LPDDR2 MR3 OP: 40 ohm drive strength | `lp_mr3_op_i` (`granite_top_geared.sv:612`) |

: Table 14.21: MR0-MR3 (0x020-0x02C) and LP_MR1_OP-LP_MR3_OP (0x180-0x188)

### DFI phase, burst and latency

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| DFI_PHASE.rd_phase | 2:0 | rw | 0 | DFI sub-phase that carries a READ command. Only the low `PHW` = log2(`DFI_RATE`) bits are used (`granite_top_geared.sv:105`) | `rd_phase_i` (`granite_top_geared.sv:614`) to the DFI plane (`granite_core.sv:1391`) |
| DFI_PHASE.wr_phase | 6:4 | rw | 0 | DFI sub-phase that carries a WRITE command; low `PHW` bits used | `wr_phase_i` (`granite_top_geared.sv:615`, `granite_core.sv:1392`) |
| DFI_PHASE.gear_ratio | 8:7 | ro | live | The build's gear, log2(`DFI_RATE`): 1 for `DFI_RATE` 2, 2 for `DFI_RATE` 4 | driven from the parameter `GEAR_RATIO` (`granite_top_geared.sv:402`, `granite_top_geared.sv:112`); the same constant drives `gear_i` (`granite_top_geared.sv:620`) |
| DFI_PHASE.bl | 12:9 | rw | 8 | JEDEC burst length, 4, 8 or 16. The core derives from it the sub-word count per DFI word, the column stride and the phase stride (`granite_core.sv:354-363`). It must match the burst length `MR0` programs into the DRAM | `bl_i` (`granite_top_geared.sv:621`) |
| DFI_PHASE.row_phase | 15:13 | rw | 0 | DFI sub-phase of every non-column command (ACT, PRE, REF, MRS); low `PHW` bits used. Must differ from `rd_phase` and `wr_phase` for the row lane to turn on (`granite_core.sv:430`) | `row_phase_i` (`granite_top_geared.sv:616`, `granite_core.sv:1393`) |

: Table 14.22: DFI_PHASE (0x060)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| PHY_TIMING.t_phy_wrlat | 7:0 | rw | 1 | WRITE command to `dfi_wrdata_en`. Also subtracted in the tRTW floor (`granite_top_geared.sv:498`) | `t_phy_wrlat_i` (`granite_top_geared.sv:618`, `granite_core.sv:1394`) |
| PHY_TIMING.t_rddata_en | 15:8 | rw | 6 | READ command to `dfi_rddata_en`. Also added in the tRTW floor (`granite_top_geared.sv:496`) | `t_rddata_en_i` (`granite_top_geared.sv:619`, `granite_core.sv:1395`) |
| PHY_TIMING.memtype | 16 | rw | 0 | 0 = DDR2, 1 = LPDDR2. Selects the init sequence, the training plane's behaviour, the DFI formatter and the row-lane gate | decoded to `w_memtype` (`granite_top_geared.sv:481-482`), then `memtype_i` (`granite_top_geared.sv:557`) to the init plane, scheduler, training plane and DFI plane (`granite_core.sv:1023`, `granite_core.sv:1100`, `granite_core.sv:1282`, `granite_core.sv:1390`) and the row-lane gate (`granite_core.sv:429`) |
| PHY_TIMING.refresh_burst | 23:20 | rw | 1 | See Table 14.19 | `refresh_burst_i` (`granite_top_geared.sv:596`) |

: Table 14.23: PHY_TIMING (0x064)

### Training, calibration and ZQ

All of these registers configure or report the LPDDR2 training plane
(`u_train_plane`, `granite_core.sv:1270-1278`). Its ZQ engine and its
DQ-calibration engine are built only when `HAS_LPDDR2 = 1`
(`granite_core.sv:1276-1277`).

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| CAL_CTRL.zq_en | 0 | rw | 0 | Enable periodic ZQCS / ZQCL | `zq_en_i` (`granite_top_geared.sv:626`) |
| CAL_CTRL.zq_defer_en | 1 | rw | 0 | Hold ZQ off while demand is queued | `zq_defer_en_i` (`granite_top_geared.sv:627`) |
| CAL_CTRL.cal_start | 4 | rw pulse | 0 | Write 1 to start one DQ-calibration sequence; ignored while one runs; reads 0 (`granite_csr.rdl:513`) | `cal_start_i` (`granite_top_geared.sv:635`) |
| CAL_CTRL.cal_abort | 5 | rw pulse | 0 | Write 1 to abort the running DQ-calibration sequence; reads 0 | `cal_abort_i` (`granite_top_geared.sv:636`) |
| CAL_CTRL.zq_overdue_max | 28:16 | rw | 0 | Most ZQ deferral cycles before overdue; 0 = no cap | `zq_overdue_max_i` (`granite_top_geared.sv:631`) |
| CAL_ZQ_INTERVAL.VAL | 31:0 | rw | 0 | ZQCS interval in cycles; 0 = disabled | `zq_interval_i` (`granite_top_geared.sv:628`) |
| CAL_ZQ_TIMING.t_zqcs | 15:0 | rw | 0 | Bus-quiet hold after a ZQCS grant | `t_zqcs_i` (`granite_top_geared.sv:629`) |
| CAL_ZQ_TIMING.t_zqcl | 31:16 | rw | 0 | Bus-quiet hold after a ZQCL grant | `t_zqcl_i` (`granite_top_geared.sv:630`) |
| CAL_TRAIN_TIMING.t_mrr | 15:0 | rw | 2 | MRR to MRR spacing | `t_mrr_i` (`granite_top_geared.sv:637`) |
| CAL_TRAIN_TIMING.t_readout | 31:16 | rw | 0 | MRR issue to data timeout | `t_readout_i` (`granite_top_geared.sv:638`) |

: Table 14.24: CAL_CTRL (0x0A0), CAL_ZQ_INTERVAL (0x0A4), CAL_ZQ_TIMING (0x0A8), CAL_TRAIN_TIMING (0x0AC)

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| CAL_MRR32_DATA[n].VAL, n = 0..3 | 31:0 | ro | live | Slice n (bits 32n+31:32n) of the first captured DFI read word for MRR MR32 | `mrr32_data_o` (`granite_top_geared.sv:639`), sliced at `granite_top_geared.sv:451-454` |
| CAL_MRR40_DATA[n].VAL, n = 0..3 | 31:0 | ro | live | Same for MRR MR40 | `mrr40_data_o` (`granite_top_geared.sv:640`), sliced at `granite_top_geared.sv:451-454` |
| CAL_STATUS.zq_busy | 0 | ro | live | ZQ calibration in progress | `zq_busy_o` (`granite_top_geared.sv:403`, `granite_top_geared.sv:644`) |
| CAL_STATUS.cal_busy | 1 | ro | live | DQ calibration in progress (or ZQ busy) (`mc_training_plane.sv:326`) | `cal_busy_o` (`granite_top_geared.sv:404`, `granite_top_geared.sv:641`) |
| CAL_STATUS.cal_done | 2 | ro | live | DQ calibration done; sticky inside the plane | `cal_done_o` (`granite_top_geared.sv:405`, `granite_top_geared.sv:642`) |
| CAL_STATUS.cal_err | 3 | ro | live | DQ calibration error; sticky inside the plane | `cal_err_o` (`granite_top_geared.sv:406`, `granite_top_geared.sv:643`) |
| CAL_STATUS.zq_overdue | 4 | ro | live | ZQ interval expired with no grant | `zq_overdue_o` (`granite_top_geared.sv:407`, `granite_top_geared.sv:645`) |
| CAL_STATUS.zqcs_total | 31:16 | ro | live | ZQCS / ZQCL commands issued since reset | `zqcs_total_o` (`granite_top_geared.sv:408`, `granite_top_geared.sv:646`) |

: Table 14.25: CAL_MRR32_DATA (0x0B0-0x0BC), CAL_MRR40_DATA (0x0E0-0x0EC), CAL_STATUS (0x0F0)

The slice loop runs `DFI_DATA_WIDTH / 32` times (`granite_top_geared.sv:451`).
At the default width of 128 bits all four slices are driven. At 64 bits
slices 2 and 3 read 0. The RDL says the sticky `cal_done` and `cal_err` are
"cleared by soft reset" (`granite_csr.rdl:569`), but granite has no soft
reset (Table 14.3); only `aresetn` clears them.

### Store combining statistics

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| STORE_STATS_MERGE.VAL | 31:0 | ro | live | Writes merged into a live, uncommitted write entry with the same {bank, row, col}. Free-running from `aresetn`; read as a delta | `stat_wr_merge_o` (`granite_top_geared.sv:409`, `granite_top_geared.sv:652`), counted at `mc_bank_fifo_store.sv:997` |
| STORE_STATS_RD_MERGE.VAL | 31:0 | ro | live | Reads combined into a live, unissued read entry with the same {bank, row, col} | `stat_rd_merge_o` (`granite_top_geared.sv:410`, `granite_top_geared.sv:653`), counted at `mc_bank_fifo_store.sv:998` |

: Table 14.26: STORE_STATS_MERGE (0x18C) and STORE_STATS_RD_MERGE (0x190)

### Ocelus monitor (MON_*)

The `MON_*` configuration fields are collected into the `mc_mon_cfg_t`
struct `w_mon_cfg` (`granite_top_geared.sv:375-396`) and sent to
`mon_cfg_i` (`granite_top_geared.sv:654`), which feeds `mc_ocelus_plane`
(`granite_core.sv:1503`, `granite_core.sv:1556-1575`). The status fields come
back in `w_mon_stat` (`granite_top_geared.sv:444-450`, `granite_top_geared.sv:655`).
Both windows reset to 0, so software must program them before it enables a
source (`granite_csr.rdl:945-946`).

| Field | Bits | Access | Reset | Meaning | Core port (`w_mon_cfg` member) |
|---|---|---|---|---|---|
| MON_CTRL.RD_EN | 0 | rw | 0 | Read-port monitor enable; 0 also clears its table | `rd_enable` (`granite_top_geared.sv:376`) |
| MON_CTRL.WR_EN | 1 | rw | 0 | Write-port monitor enable; 0 also clears its table | `wr_enable` (`granite_top_geared.sv:377`) |
| MON_CTRL.CORE_EN | 2 | rw | 0 | Internal-event monitor (`mc_monlite`) enable | `core_enable` (`granite_top_geared.sv:378`) |
| MON_CTRL.ERROR_EN | 3 | rw | 1 | Port monitors emit error packets | `error_enable` (`granite_top_geared.sv:379`) |
| MON_CTRL.COMPL_EN | 4 | rw | 0 | Port monitors emit a completion packet per transaction | `compl_enable` (`granite_top_geared.sv:380`) |
| MON_CTRL.TIMEOUT_EN | 5 | rw | 1 | Port monitors emit timeout packets | `timeout_enable` (`granite_top_geared.sv:381`) |
| MON_CTRL.THRESH_EN | 6 | rw | 0 | Port monitors emit threshold packets | `threshold_enable` (`granite_top_geared.sv:382`) |
| MON_CTRL.FREQ_SEL | 11:8 | rw | 0 | Microsecond-tick table index | `freq_sel` (`granite_top_geared.sv:384`) |
| MON_CTRL.TIMEOUT_US | 31:16 | rw | 1000 | No-progress timeout, microseconds; 0 = never | `timeout_us` (`granite_top_geared.sv:383`) |
| MON_LATENCY_THRESH.VAL | 31:0 | rw | 4096 | Completion latency, cycles, above which a threshold packet is raised | `latency_threshold` (`granite_top_geared.sv:386`) |
| MON_ROUTE.PKT_MASK | 15:0 | rw | 0x0000 | Bit per packet type: 1 drops that type at the port monitors | `axi_pkt_mask` (`granite_top_geared.sv:387`) |
| MON_ROUTE.ERR_SELECT | 31:16 | rw | 0x0009 | Bit per packet type: 1 sends it to the error window. Reset selects Error (0) and Timeout (3) | `err_select` (`granite_top_geared.sv:389`) |
| MON_CORE_EV.EV_EN | 15:0 | rw | 0x007F | `mc_monlite` event enables, bit = event code; reset = every error event, no debug event | `core_ev_en` (`granite_top_geared.sv:388`) |
| MON_CORE_EV.ACTIVE_THRESH | 31:16 | rw | 8 | Outstanding transactions above which a threshold packet is raised | `active_threshold` (`granite_top_geared.sv:385`) |
| MON_BASE_ADDR.VAL | 31:0 | rw | 0 | First byte of the trace window | `base_addr` (`granite_top_geared.sv:390`) |
| MON_LIMIT_ADDR.VAL | 31:0 | rw | 0 | Last byte of the trace window; the writer wraps to the base | `limit_addr` (`granite_top_geared.sv:391`) |
| MON_ERR_BASE_ADDR.VAL | 31:0 | rw | 0 | First byte of the error window (3-beat records) | `err_base_addr` (`granite_top_geared.sv:393`) |
| MON_ERR_LIMIT_ADDR.VAL | 31:0 | rw | 0 | Last byte of the error window | `err_limit_addr` (`granite_top_geared.sv:394`) |
| MON_WATERMARK.FLUSH | 15:0 | rw | 8 | Trace beats buffered before a write-out | `flush_watermark` (`granite_top_geared.sv:392`) |
| MON_WATERMARK.ERR_FLUSH | 31:16 | rw | 3 | Error beats buffered before a write-out; 3 = every record | `err_flush_watermark` (`granite_top_geared.sv:395`) |

: Table 14.27: MON_CTRL to MON_WATERMARK (0x200-0x220)

| Field | Bits | Access | Reset | Meaning | Core port (`w_mon_stat` member) |
|---|---|---|---|---|---|
| MON_ERR_STATUS.REC_COUNT | 15:0 | ro | live | Error records landed in the error window (wraps) | `err_rec_count` (`granite_top_geared.sv:444`) |
| MON_ERR_STATUS.DROPPED | 31:16 | ro | live | Events lost at the sources to a busy monitor bus (saturating) | `dropped_count` (`granite_top_geared.sv:445`) |
| MON_RD_STATS.ERRORS | 15:0 | ro | live | Read monitor error and timeout packets | `rd_error_count` (`granite_top_geared.sv:446`) |
| MON_RD_STATS.COMPLETIONS | 31:16 | ro | live | Read monitor completion packets | `rd_compl_count` (`granite_top_geared.sv:447`) |
| MON_WR_STATS.ERRORS | 15:0 | ro | live | Write monitor error and timeout packets | `wr_error_count` (`granite_top_geared.sv:448`) |
| MON_WR_STATS.COMPLETIONS | 31:16 | ro | live | Write monitor completion packets | `wr_compl_count` (`granite_top_geared.sv:449`) |
| MON_CORE_STATS.ERRORS | 15:0 | ro | live | `mc_monlite` error packets | `core_error_count` (`granite_top_geared.sv:450`) |

: Table 14.28: MON_ERR_STATUS to MON_CORE_STATS (0x224-0x230)

### Performance counters (PERF_*)

The counters are `mc_perf_counters` (`u_perf`, `granite_core.sv:1435-1443`).
Software writes `PERF_CTRL.snap`. In one cycle that copies every live counter
into its read-only shadow and restarts the live counters from 0, so a
`_LO` / `_HI` pair cannot tear. Every counter saturates. Snap once to open a
window (discard what it returns) and again to close it
(`granite_csr.rdl:1025-1034`).

| Field | Bits | Access | Reset | Meaning | Core port |
|---|---|---|---|---|---|
| PERF_CTRL.snap | 0 | wo pulse | 0 | Snapshot and clear | `perf_snap_i` (`granite_top_geared.sv:647`) to `u_perf.snap_i` (`granite_core.sv:1446`) |
| PERF_INFO.built | 0 | ro | live | 1 when the counters are built | the parameter `GRANITE_PERF_CNT` (`granite_top_geared.sv:412`) |
| PERF_CYCLES_LO / _HI.VAL | 31:0 / 15:0 | ro | live | Cycles in the window, 48 bits | `perf_stat_o.cycles` (`granite_top_geared.sv:413-414`) |
| PERF_CMD_RD.VAL | 31:0 | ro | live | Read columns, RD + RDA | `cmd_rd` (`granite_top_geared.sv:415`) |
| PERF_CMD_RDA.VAL | 31:0 | ro | live | RDA only (also in PERF_CMD_RD) | `cmd_rda` (`granite_top_geared.sv:416`) |
| PERF_CMD_WR.VAL | 31:0 | ro | live | Write columns, WR + WRA | `cmd_wr` (`granite_top_geared.sv:417`) |
| PERF_CMD_WRA.VAL | 31:0 | ro | live | WRA only (also in PERF_CMD_WR) | `cmd_wra` (`granite_top_geared.sv:418`) |
| PERF_CMD_ACT.VAL | 31:0 | ro | live | ACTs, both command lanes | `cmd_act` (`granite_top_geared.sv:419`) |
| PERF_CMD_PRE.VAL | 31:0 | ro | live | PRE + PREA + every auto-precharge, both lanes | `cmd_pre` (`granite_top_geared.sv:420`) |
| PERF_ROW_HIT.VAL | 31:0 | ro | live | Read columns whose first command at the pick was the column | `row_hit` (`granite_top_geared.sv:421`) |
| PERF_ROW_EMPTY.VAL | 31:0 | ro | live | Read columns whose first command was an ACT | `row_empty` (`granite_top_geared.sv:422`) |
| PERF_ROW_CONFLICT.VAL | 31:0 | ro | live | Read columns whose first command was a PRE of another row | `row_conflict` (`granite_top_geared.sv:423`) |
| PERF_AR_STALL.VAL | 31:0 | ro | live | Cycles with ARVALID high and ARREADY low at the core | `ar_stall` (`granite_top_geared.sv:424`) |
| PERF_RDQ_OCC_SUM_LO / _HI.VAL | 31:0 / 15:0 | ro | live | Sum over cycles of read bursts outstanding (AR to RLAST), 48 bits | `rdq_occ_sum` (`granite_top_geared.sv:425-426`) |
| PERF_RDQ_OCC_MAX.VAL | 15:0 | ro | live | Most read bursts outstanding in any cycle | `rdq_occ_max` (`granite_top_geared.sv:427`) |
| PERF_RD_LAT_SUM_LO / _HI.VAL | 31:0 / 15:0 | ro | live | Sum over cycles of read bursts with an AR handshake and no R beat yet, 48 bits; divided by PERF_RD_LAT_CNT gives mean AR-to-first-R cycles | `rd_lat_sum` (`granite_top_geared.sv:428-429`) |
| PERF_RD_LAT_CNT.VAL | 31:0 | ro | live | AR handshakes | `rd_lat_cnt` (`granite_top_geared.sv:430`) |
| PERF_AGE_RET.VAL | 31:0 | ro | live | Retirements: bank-queue pops, one per column command | `perf_age_stat_o.ret` (`granite_top_geared.sv:431`) |
| PERF_AGE_RET_OOO.VAL | 31:0 | ro | live | Retirements of a queue head that was not at age 0 while another head was at age 0 (out of age order); also counted in PERF_AGE_RET | `ret_ooo` (`granite_top_geared.sv:432`) |
| PERF_AGE_RET_TIE.VAL | 31:0 | ro | live | Retirements of a head at age 0 while two or more heads were at age 0; also counted in PERF_AGE_RET | `ret_tie` (`granite_top_geared.sv:433`) |
| PERF_AGE_CYC_ANY0.VAL | 31:0 | ro | live | Cycles with one or more queue heads at age 0 | `cyc_any0` (`granite_top_geared.sv:434`) |
| PERF_AGE_CYC_MULTI0.VAL | 31:0 | ro | live | Cycles with two or more queue heads at age 0; also counted in PERF_AGE_CYC_ANY0 | `cyc_multi0` (`granite_top_geared.sv:435`) |
| PERF_AGE_HEADS0_MAX.VAL | 7:0 | ro | live | Most queue heads at age 0 in any cycle (0 to 16) | `heads0_max` (`granite_top_geared.sv:436`) |
| PERF_AGE_RET_NONE0.VAL | 31:0 | ro | live | Retirements while no queue head was at age 0: the registered retirement strobe had not stepped the ages yet (back-to-back columns); also counted in PERF_AGE_RET | `ret_none0` (`granite_top_geared.sv:437`) |
| PERF_AGE_RET_H2_0.VAL | 31:0 | ro | live | Retirements of a queue whose second record (head2) was at age 0 as well; also counted in PERF_AGE_RET | `ret_h2_0` (`granite_top_geared.sv:438`) |
| PERF_AGE_CYC_H2_0.VAL | 31:0 | ro | live | Cycles with one or more second records (head2) at age 0: two entries of one bank queue at age 0 | `cyc_h2_0` (`granite_top_geared.sv:439`) |
| PERF_QDEPTH_CFG.wr_thresh | 7:0 | rw | 8 | Write bank-queue depth under test; measurement only | `perf_qd_wr_thresh_i` (`granite_top_geared.sv:648`) |
| PERF_QDEPTH_CFG.rd_thresh | 15:8 | rw | 8 | Read bank-queue depth under test; measurement only | `perf_qd_rd_thresh_i` (`granite_top_geared.sv:649`) |
| PERF_QDEPTH_WR_MAX.VAL | 7:0 | ro | live | Entries in the deepest write bank queue in the window | `wq_depth_max` (`granite_top_geared.sv:440`) |
| PERF_QDEPTH_RD_MAX.VAL | 7:0 | ro | live | Entries in the deepest read bank queue in the window | `rq_depth_max` (`granite_top_geared.sv:441`) |
| PERF_QDEPTH_WR_OVER.VAL | 31:0 | ro | live | Write pushes into a queue already holding wr_thresh entries or more | `wq_over` (`granite_top_geared.sv:442`) |
| PERF_QDEPTH_RD_OVER.VAL | 31:0 | ro | live | Read pushes into a queue already holding rd_thresh entries or more | `rq_over` (`granite_top_geared.sv:443`) |

: Table 14.29: PERF_CTRL to PERF_QDEPTH_RD_OVER (0x300-0x384)

The nine PERF_AGE_* registers are the pool-age counters,
`mc_age_perf_counters` (`u_age_perf`, `granite_core.sv:1483-1491`; added
2026-12-26, memory-controllers MC-058). They use the same build parameter and
the same snap as the block above, and they are granite-only: gabbro and
pumice share only 0x300 to 0x34F (`granite_csr.rdl:1163-1169`). What each
one means for the store's age rule is in
[the performance-counter chapter](../ch07_observability/01_perf_counters.md).

## Fields the characterization host tunes per cell

The reset values follow the Micro Architect's rule that power-up is the most
generic setting. The characterization host then programs the best setting
for each cell; the reset is not changed (`cell_tuning.py:4-8`). The host
tunes two groups of fields.

| Field | Reset | Per-cell setting | Cells | Source |
|---|---|---|---|---|
| SCHED_POLICY.dir_mode | 0 (symmetric) | 1 (read priority) | the 14 cells of `CELL_DIR_TUNE`: the mixed_bl8 windows and selected concurrent and multigen cells | `cell_tuning.py:10-14`, `cell_tuning.py:57-92` |
| SCHED_DIR_RP.wr_burst | 128 | 32 | the same cells | `cell_tuning.py:68-69` |
| SCHED_DIR_RP.wr_starve | 512 | 512 or 1024, per cell | the same cells | `cell_tuning.py:68-92` |
| ADDR_MAP.hash_en | 0 | 1 | the col_major bl4 / bl8 / bl16 / bl8_multiid cells under the defaults, open_page and close_page configs; on granite only, also defaults/cache_seq_cp_bl8_gap0 and gap24 | `cell_tuning.py:30-38`, `cell_tuning.py:94-105` |
| ADDR_MAP.hash_seed | 0 | 0 (`HASH_SEED`) | the hashed cells | `cell_tuning.py:106` |

: Table 14.30: Fields the characterization host tunes per cell

The direction table applies only to granite (`cell_tuning.py:52-54`). The
hash table applies to granite and pumice (`cell_tuning.py:95`).
`TEST_CELL_TUNE=0` turns both tables off and runs every cell at the reset
values; any whole-run `TEST_READ_PRIORITY`, `TEST_WR_BURST` or
`TEST_WR_STARVE` override also turns the direction table off; and
`TEST_HASH_TUNE=0` turns off only the hash table
(`cell_tuning.py:119-144`). Every other field runs at the value the host's
configuration programs, which is the same for every cell.

## Registers ignored in some builds

| Build setting | Registers affected | Behaviour | Source |
|---|---|---|---|
| `FIXED_TIMINGS = 1` | every TIMINGS_* field that has a core port: tRC, tRCD, tRP, tRAS, tRFC, tREFI, tRRD, tFAW, tWTR, tCCD, tWR, tRTP, tRTW, tRP_AP_RD, tRP_AP_WR | The core replaces each CSR value with its `T_*` build constant; the registers stay readable and writable but have no effect. Both tRP_AP_* fields take `T_RP`. `T_CCD` still goes through the BURST_WORDS floor; `T_RTW` replaces the top's floored tRTW, so the floor does not apply | `granite_core.sv:326-348`. The board top sets it only under the `GRANITE_FIXED_TIMINGS` define (`granite_char_top.sv:537-539`) |
| `HAS_MON = 0` (the top's default, `granite_top_geared.sv:65`) | MON_CTRL to MON_WATERMARK; MON_ERR_STATUS to MON_CORE_STATS | Configuration fields hold what is written and drive nothing; every status field reads 0; the packet writer is idle and `mon_irq_o` is 0 | `mc_ocelus_plane.sv:526-541` |
| `GRANITE_PERF_CNT = 0` (the top's default, `granite_top_geared.sv:63`) | PERF_CTRL, PERF_CYCLES_* to PERF_RD_LAT_CNT, PERF_AGE_* | Not built: `perf_stat_o` and `perf_age_stat_o` are 0, the snap is unread, and PERF_INFO.built reads 0 | `granite_core.sv:1492-1496`, `granite_top_geared.sv:412` |
| `STORE_MERGE_EN = 0` (the top's default and the FPGA SKU, `granite_top_geared.sv:60`) | STORE_STATS_MERGE, STORE_STATS_RD_MERGE | No combining is built, so neither counter increments; both read 0 | `granite_csr.rdl:919`, `granite_core.sv:760`, `mc_bank_fifo_store.sv:994-998` |
| `HAS_LPDDR2 = 0` (the Nexys A7 board top, `granite_char_top.sv:536`) | CAL_CTRL, CAL_ZQ_INTERVAL, CAL_ZQ_TIMING, CAL_TRAIN_TIMING, CAL_MRR32_DATA, CAL_MRR40_DATA, CAL_STATUS | Neither the ZQ engine nor the DQ-calibration engine is built; the ZQ status outputs are 0 (`mc_training_plane.sv:149-153`) and the DQ-cal status and captured data are 0 (`mc_training_plane.sv:190-202`) | `granite_core.sv:1276-1277` |
| `HAS_PAGE_POLICY = 0` | PAGE_POLICY_CFG, PAGE_TIMEOUT_CFG | No runtime page-policy engine; both inputs unused | `mc_scheduler_plane.sv:932` |
| `PP_TIMEOUT_CLOSE = 0` | PAGE_TIMEOUT_CFG.tr_init | The idle-timeout timers are compiled out | `granite_top_geared.sv:57`, `mc_scheduler_plane.sv:867` |
| `HAS_AGE = 0` (not the default since MC-058) | SCHED_POLICY.age_thresh | Inert in a build that sets `HAS_AGE` to 0 | `granite_top_geared.sv:56`, `mc_bank_fifo_store.sv:1335` |
| `DUAL_ISSUE = 0` | SCHED_POLICY.dual_issue, DFI_PHASE.row_phase as a lane control | The row lane is not built; `row_phase` still places non-column commands | `granite_core.sv:418-431` |
| any build (bank-pick core) | SCHED_POLICY.order_mode, prio_sub, row_sel, col_sel, access_pref, qos_en; SCHED_WR_WM.wr_high_wm, wr_low_wm | Always inert in granite | `mc_scheduler_plane.sv:1668-1671` |

: Table 14.31: Registers ignored in some builds

On the Nexys A7 rig the char harness and macro carry `GRANITE_PERF_CNT` as a
parameter with default 0 and hand it to `granite_top_geared`
(`granite_char_macro.sv:62`, `granite_char_macro.sv:733`; added 2026-12-26
so the perf proxy can read the counters). No board file overrides it, so the
board build runs with `GRANITE_PERF_CNT = 0` and every PERF_* and PERF_AGE_*
register reads 0 on the board. The perf proxy in simulation sets it to 1.
