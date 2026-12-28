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

# DDR3 and LPDDR3: gabbro

## How the class lands on DDR3

gabbro is the class on DDR3. The class core is the same blocks with the same
values as granite: the same store, 16 slots per direction, the same queues,
the pool age, BANK_PICK and the row lane (BC:72, BC:86, BC:110, BC:703,
BC:707-727). That is why the two MAS books share their store, counter and
monitor chapters. What changes is everything DDR3 itself changes: the init
sequence, where refresh lives, ZQ, write leveling, ODT and the DFI revision.

gabbro was added without editing the working DDR2 controller. Its blocks are
new files (`mc_xddr3_*`, `mc_dfi_3p1_plane`) or shared blocks used through
parameters. This is a rule of the class (Chapter 13).

### Figure 10.1: gabbro (DDR3): the technology blocks placed around the class core

![gabbro: the technology blocks around the class core](../assets/graphviz/08_ddr3_member.png)

**Source:** [08_ddr3_member.dot](../assets/graphviz/08_ddr3_member.dot)

The centre column is the class, as in Figure 9.1. The three blocks beside
the class core at the top are DDR3's: the init sequencer with the
mode-register record on the left, and on the right the refresh controller and
the training plane. All three reach the DRAM only through the scheduler
plane. The refresh controller sits outside the plane here, where granite's
sat inside it. At the bottom right is a small stage granite does not have:
ODT held from a register field.

## Init sequence

`mc_xddr3_init_sequencer` (BC:858) runs the DDR3 power-up sequence once
after reset and again when software asks. Unlike DDR2 it drives two device
pins itself, RESET# and CKE, and it issues four mode-register sets and one
ZQCL. `mc_xddr3_mode_register` (BC:894) records each value as it is issued
so software can read the set back; no datapath timing is taken from it. The
scheduler plane is built in external-init mode, as in granite.

Re-running init while the scheduler holds state needs care that DDR2 did not:
gabbro builds the scheduler plane's restart quiesce, which quiets the plane
for the re-init (`RESTART_QUIESCE`, BC:857, BC:995); granite does not
build it. A formal property on that restart fails
at its base case and is open (memory-controllers ISSUE-015,
`TRK/memory-controllers/issue/open/ISSUE-015.md`).

## Timings

As in granite, every enforced timing is a register field in controller
cycles. The DFI 3.1 write-data offset is a stage in the core behind the DFI
plane.

## Refresh

DDR3 lets a controller run up to eight refreshes late or early
(`common-ip/rtl/fub/mc_xddr3_refresh_ctrl.sv:10`, `:31`).
`mc_xddr3_refresh_ctrl` (BC:935) keeps that account and raises a request to
the scheduler; the plane's internal refresh controller is not built
(BC:999). With the reset register values it behaves strictly: every
interval is requested at once. Postponing under demand, pulling in when idle
and the temperature derate are runtime options.

## ZQ

The long calibration at power-up (ZQCL) is an init command. The periodic
short calibration (ZQCS) is a client in the training plane
(`mc_xddr3_training_plane`, BC:1194) that asks the scheduler once per
interval and waits; the scheduler plane is built with the ZQ client on
(BC:996). ZQCS is off at reset. One defect is open: the training plane ties
the ZQ controller's demand input to 0, so the "defer under demand" placement
behaves as the plain placement (memory-controllers BUG-008,
`TRK/memory-controllers/bug/open/BUG-008.md`).

## Write leveling

DDR3 introduces write leveling. gabbro builds the interface only: the
training plane sequences the leveling windows, drives the DFI 3.1 leveling
request, emits one strobe per host pulse and samples the DRAM's answer. The
search over delay taps is host software's. The Genesys2 rig does not connect
the leveling pins, so this path is simulated only.

## ODT

gabbro holds ODT static from a register field once init is done
(BC:1347-1363). It is not switched per write.

## Gear ratio, PHY and burst length

The DFI 3.1 plane is built 1:4 with DRAM burst 8 (`gabbro_pkg.sv:35`, `:41`),
matching the Genesys2 PHY's four phases. The
controller and PHY run on one clock in the board build; the crossing is a
build option (`DFI_CDC_EN`, BC:98).

## LPDDR3

gabbro does not build LPDDR3. The core has no memory-type port; the type is
the constant `MEMTYPE_DDR3` (BC:394), and the package states LPDDR3 is out of
scope (`gabbro_pkg.sv:100`). The shared init sequencer contains LPDDR3 states
(`common-ip/rtl/fub/mc_xddr3_init_sequencer.sv:251-255`, branch at `:311`),
but gabbro can never enter them. The directory name
`gabbro-ddr3-lpddr3` therefore names more than the member builds.

Ruling of the Micro Architect, 2026-12-27: LPDDR work is taken up only once
there is a board for it. LPDDR3 on gabbro is therefore not started and is
not an open question of this book.

## Status

| Technology or feature | Status | Evidence |
|---|---|---|
| DDR3 data path | Board-proven. Genesys2, 100 MHz, DDR3-800, pool age included, 2026-12-26 | `sku100mc058`, 189 cells, 0 mismatched; `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/csv/char_gabbro_board_mc058_old_vs_new_2026-12-26.csv` |
| DDR3 at 80 MHz | Board-proven, first silicon only, 2026-12-03 | write / read 1,209.4 / 1,209.6 MB/s at burst 64 |
| Periodic ZQCS | Simulated only | off at reset; no board measurement on record |
| Write leveling | Simulated only | rig does not connect the leveling pins |
| LPDDR3 | Not built. Waits for an LPDDR board (ruling of 2026-12-27) | BC:394, `gabbro_pkg.sv:100` |

: Table 10.1: gabbro status by technology and feature at commit ae51a748f with the fixes of 2026-12-27 applied

## Measured results

Board, Genesys2, 100 MHz, DDR3-800. "Before" is `sku100b21` (2026-12-21);
"after" is `sku100mc058`, built at commit b8c1131c8 (2026-12-26). Source:
MC-058 and the results file above.

| Measure | 2026-12-21 | 2026-12-26 |
|---|---|---|
| Total throughput | 2616.0 MB/s | 2614.4 MB/s |
| Mean read latency | 101.1 cycles | 100.2 cycles |
| Maximum read latency, mean over cells | 173.3 cycles | 170.1 cycles |

: Table 10.2: gabbro on the board before and after the pool age

Throughput is the mean over the 189 cells of write plus read; the latency
rows are means over the 186 cells that read in both passes. The pool age
leaves gabbro's throughput where it was (2616.0 against 2614.4 MB/s; cells
on this board moved by -5.3% to +7.4% between two runs of one bitstream,
memory-controllers ISSUE-019) and shortens read latency slightly. The
`sku100mc058` build, which has the performance counters:

| Item | Value |
|---|---|
| Setup slack (WNS) | +0.676 ns at a 10.000 ns period |
| Hold slack (WHS) | +0.031 ns |
| Controller | 15,721 LUT / 11,827 FF |
| of which: store | 6,433 LUT / 4,042 FF |
| Clock uncertainty budgeted | 0.200 ns (`build-gabbro/fpga/constraints/timing.xdc:53`) |

: Table 10.3: gabbro `sku100mc058` build, Genesys2, 2026-12-26

An earlier build without the pool age and counters was 9,768 LUT / 8,007 FF
at +0.494 ns (2026-12-04). Tests on 2026-12-26: gabbro top suite 39 passed,
the Genesys2 harness suite 8 passed, the gate level 24 passed (MC-058).

Every board, timing and area figure in this chapter was taken before the
single axi4-plane of 2026-12-27; no board run or build of gabbro with it is
on record in this book. With it, on 2026-12-27 from a clean build, the
gabbro top suite ran 39 passed.
