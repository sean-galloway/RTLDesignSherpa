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

# The Settled Planes and the Interfaces

The research class changes storage, arbitration and scheduling. Everything
around those is settled and shared with the other classes. This chapter
describes that frame: the host edge, the PHY edge, the register block, and
the observability options. It is read from the member tops and from
`common-ip/rtl/macro/` at commit ae51a748f with the fixes of 2026-12-27 and
the single axi4-plane of the same date applied. Paths are relative to
`projects/components/mem-ctrl-ip/`.

## The controller in its system

### Figure 7.1: The interfaces of a research-class controller

![The interfaces of a research-class controller](../assets/graphviz/08_interfaces.png)

**Source:** [08_interfaces.dot](../assets/graphviz/08_interfaces.dot)

Read the figure top to bottom. Two masters sit above the controller:
software, which programs the registers, and the host, which reads and
writes memory over AXI4. The PHY sits below, on the DFI pin bus. The
dashed block on the left is the memory the optional monitor writes its
packets to. The note gives the two clocks.

The controller has four interfaces. The family doctrine fixes the shape of
the first two for every controller: an AXI4 slave for the data path and a
register block generated from RDL, with registers named and not
offset-numbered (`common-ip/docs/02_family_doctrine.md:56-63`, doctrine
3). The doctrine names the register port APB. The member tops at this
commit present the PeakRDL register interface itself (`s_cpuif_*`); an APB
adapter, where a system wants one, sits outside the top. Chapter 13
records the difference.

| Interface | Direction | What crosses it | Where |
|---|---|---|---|
| Host AXI4 | Slave | INCR bursts of full width; FIXED and WRAP answer SLVERR | `common-ip/rtl/macro/mc_axi4_plane.sv:38` |
| Register port | Slave | The PeakRDL register interface of the member's CSR block | `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top_geared.sv:149-160` |
| DFI | Master | DRAM commands, write data, read data, the init and training handshakes | the member's DFI plane |
| Monitor (optional) | AXI-Lite master | Monitor packets written to memory | `common-ip/rtl/macro/mc_ocelus_plane.sv:8-12` |

: Table 7.1: The interfaces of a research-class controller

## The host edge

The axi4-plane is where host bursts become the unit the store takes. Since
2026-12-27 it is one module for the whole family, `mc_axi4_plane`, by
ruling of the Micro Architect: every controller builds the same plane, and
the plane presents the same interface to whichever storage-plane follows
(`common-ip/rtl/macro/mc_axi4_plane.sv:8-12`). It does four jobs
(`mc_axi4_plane.sv:14-25`):

- it cuts each AW and each AR into records, one per page chunk
  (Chapter 4), and hands them to the storage-plane;
- it pads a partial write burst with zero-strobe beats, so the
  storage-plane receives whole DRAM bursts;
- it returns one B per AW;
- it returns R, through a ring of tickets or through an issue-order FIFO.
  This is its one parameter that follows the store (`RD_RETURN_RING`,
  `mc_axi4_plane.sv:27-37`; Chapter 6).

The research therefore begins one step below the host edge, in the
storage-plane. pumice builds the plane with the FIFO return and the record
store `mc_store_cam` under it
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:773-790`,
`:860-881`). scoria and andesite build the same pair since 2026-12-27
(memory-controllers MC-060;
`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:712`, `:799`;
`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:565`, `:689`;
Chapters 9 and 10). The former per-burst plane, which cut host bursts
into DRAM bursts at the door, is archived
(`common-ip/rtl/macro/archive/mc_axi4_plane.sv`). The single plane does not build snarf, read or write combining,
or the shared address mapper (`mc_axi4_plane.sv:50`).

Two facts about the host edge hold for every member:

- **The core's data width is the DFI word.** A member core takes host
  data at the width of one DFI word. A geared top places the repository's
  verified width converters in front of it for a host of another width,
  at a power-of-two ratio
  (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top_geared.sv:12`).
- **Narrow transfers are not supported on the record store.** The narrow
  pack replays R in AR order, which the record store's FIFO return does
  not do. The axi4-plane refuses the narrow pack without the return ring,
  and pumice and scoria refuse the parameter
  (`mc_axi4_plane.sv:197-199`;
  `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:542-544`;
  `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:512-513`).
  scoria supported narrow transfers on the ring until 2026-12-27 and
  lost them with the move (Chapter 9).

## The PHY edge

The DFI plane is the controller's one data clock crossing (beside it only
single-bit synchronizers exist, on scoria's static ODT enable and on the
leveling inputs of the DDR3 and DDR4 training planes). The scheduler side
runs on the controller clock; the plane's command, write-data and
read-data FIFOs carry everything to and from the DFI clock. When both
clocks are the same the crossing is compiled out (`DFI_CDC_EN` 0).

The family builds one DFI plane per DFI generation. Each plane owns its
command path; the crossing, the write serializer and the read aligner are
shared
(`docs/family_has/ch03_dfi_generations/01_dfi_planes.md:31-44`).

| Technology | DFI version | Plane | Command formatter |
|---|---|---|---|
| DDR2, LPDDR2 | 2.1 | `mc_dfi_2p1_plane` | `mc_xddr2_cmd_formatter` |
| DDR3, LPDDR3 | 3.1 | `mc_dfi_3p1_plane` | `mc_xddr3_dfi_cmd_formatter` |
| DDR4, LPDDR4 | 4.0 | `mc_dfi_4p0_plane` | `mc_xddr4_dfi_cmd_formatter` (since 2026-12-29 in `common-ip/rtl/fub/`, inside `mc_dfi_4p0_cmd_path`) |

: Table 7.2: The DFI plane per technology (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:1409`; `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:1472`; `research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:1133`)

### The gear ratio

`DFI_RATE` is the number of DRAM clock phases in one controller clock
cycle: one DFI word carries that many command slots and that many data
beats. It must equal the PHY's phase count and is set identically on both
sides. The ratio matters to the research in two ways:

- it sets how many DRAM bursts fit one DFI word. When a word holds more
  than one burst the core issues several consecutive-column commands per
  word (`N_SUBCMD`,
  `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:239-249`);
- it decides whether a command word has a spare phase for the row lane
  (Chapter 5).

### The command release line

A write command and its data take different paths to the DFI. The
scheduler plane's release line (Chapter 5) holds commands so that the
data is there first. It is part of the scheduler plane and is settled; a
research change to the pick does not touch it.

## The register block

Each member with a top has a PeakRDL register block generated from one
`.rdl` file (`research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl`;
scoria's `scoria_csr.rdl`). The top connects every field to the core by
name. andesite has one since 2026-12-29: `regs/andesite_csr.rdl`, 4 KB,
instantiated as `u_csr` in `andesite_top` (`andesite_top.sv:324`), which
drives the core's configuration and run-time scheduler ports by name
(`andesite_core.sv:149`, `:795`).

The class rule is that a setting is a runtime register field wherever
that is safe, and that it resets to the recommended value. The tracker
records it in the Micro Architect's words: "We should use config bits as
much as possible for settings"
(`vault/tracking/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/task/open/TASK-012.md:3-4`,
2026-12-06). The doctrine draws the line on what "safe" means: "Safety is
structure, policy is a CSR, and the two never mix"
(`docs/family_has/ch04_doctrine/01_new_doctrines.md:67`). A
JEDEC spacing is enforced by a timer whatever the policy fields say.

What the register block of pumice holds, by group:

| Group | Registers | What they set |
|---|---|---|
| Control and status | `CTRL`, `STATUS`, `STATUS_HISTORY` | Init start, restart, init done, sticky errors |
| JEDEC timings | `TIMINGS_*`, `PHY_TIMING`, `DFI_PHASE` | Every enforced spacing, in controller clock cycles; the DFI phases |
| Mode registers | `MR0` to `MR3`, `LP_MR*_OP` | The values the init sequencer programs |
| Init | `INIT_TUNING`, `INIT_TIMING0`, `INIT_TIMING1` | The waits of the init sequence |
| Low power and temperature | `PASR_BANK_MASK_RANK0`, `PASR_SEG_MASK_RANK0`, `TEMP_DERATE_RANK0` | LPDDR2 partial-array self-refresh masks and the temperature derating |
| Address map | `ADDR_MAP` | `bank_lsb`, the bank hash enable and seed |
| Scheduling policy | `SCHED_POLICY`, `SCHED_TUNING`, `SCHED_WR_WM`, `SCHED_DIR_RP`, `SCHED_KNOBS`, `SCHED_FR_DIR`, `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`, `SCHED_FAIR_CFG` | Order mode, age threshold, row lane enable, fast release, read priority and its write bounds, the pick knobs, direction thresholds, streak cap. Since memory-controllers MC-063 all but `SCHED_TUNING` are the shared scheduler register block, at the same offsets on pumice and scoria (`docs/shared_mas/ch_sched_registers/01_sched_registers.md`) |
| Page policy | `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG` | Page mode and idle timeout |
| Refresh | `REFRESH_TUNING`, `REF_CTRL`, `REF_TIMING_PB` | Refresh placement, per-bank refresh |
| Calibration | `CAL_*` | ZQ interval and timing, DQ calibration, captured data |
| Aggregation | `AGG` | Enable, age, backlog threshold, idle evict |
| Statistics | `PAGE_STATS_*`, `SCHED_STATS_*`, `REF_STATS_*`, `STORE_STATS_*`, `STALL_*`, `OBS_ROW_HIT` | Always-built event counters |
| Performance | `PERF_*` | The snap counters, when built |
| Monitor | `MON_*` | The monitor plane's control and status, when built |
| Identity | `ID`, `BUILD` | Identity and build hash |

: Table 7.3: The register groups of the pumice register block (`research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl`, register definitions at lines 30 to 1409)

## Observability

Two observability blocks are build options. Neither can stall the
controller, and with either one not built the controller is unchanged.

**Performance counters** (`mc_perf_counters`). Live counters that one snap
pulse copies into read-only shadows and clears in the same cycle, so a
measurement window has exact edges. They count cycles, column, activate
and precharge commands, row hits, empties and conflicts per read column,
AR stall cycles, the read queue occupancy and the read latency sum
(`common-ip/rtl/fub/mc_perf_counters.sv:8-27`). A member builds them
behind its own parameter (`PUMICE_PERF_CNT`, default 0,
`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:170`); when not
built the `PERF_*` registers read 0.

**The Ocelus plane** (`mc_ocelus_plane`). Two passive monitors on the host
AXI4 port (read and write), one on the controller's internal events, an
arbiter, and a writer that puts every packet into memory over one
AXI-Lite master port. It is observation only: an event it cannot deliver
is dropped and counted (`common-ip/rtl/macro/mc_ocelus_plane.sv:8-12`,
`:20-26`). It is built behind `HAS_MON`, default 0
(`pumice_core.sv:43`). pumice and scoria instantiate it
(`pumice_core.sv:1561`;
`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:1608`); andesite
does not (`andesite_top.sv:36-37`: "No Ocelus").

The board builds in this book have both off (Chapter 8).
