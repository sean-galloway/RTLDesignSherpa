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

# The Build

## One board top, two builds

The basalt build is the gabbro build with one define and three generics.
Every source, the tcl, the generated PHY and the XDCs are gabbro's, read by
reference; the basalt area adds the client's filelist, one XDC and a
`create_project.tcl` that sources gabbro's and then sets the generics and
reads the XDC. It has its own Vivado project, reports, bitstream and build
lock under `cache-ip/basalt/build-gabbro/fpga/`, so it never collides with a
gabbro build.

### Figure 3.1: One board top, two builds

![The gabbro build and the basalt build](../assets/graphviz/05_build_variants.png)

**Source:** [05_build_variants.dot](../assets/graphviz/05_build_variants.dot)

| Knob | gabbro build | basalt build | Why |
|---|---|---|---|
| `GABBRO_EXT_CLIENT` | undefined | defined (`rtl/filelists/basalt_gabbro.f`) | builds `gabbro_ext_client` and sets `EXT_AXI` 1 |
| `EXT_AXI` | 0 | 1 | the engines leave the macro; the controller is fed by the client |
| `AXI_DATA_WIDTH` | 256 | 64 | basalt elaborates only at `BUS_WIDTH` 64 (MAS 6.1) |
| `NARROW_EN` | 1 | 0 | see "The gearing" |
| `CLK_HZ` | 100 MHz | 100 MHz | gabbro's board point |
| `obs_apb` | tied off in the harness | the client's registers | Figure 2.3 |
| Extra constraints | none | `basalt_client.xdc` | the client's configuration CSRs are false paths |
| Bitstream | `gabbro_ddr3.bit` | `basalt_gabbro.bit` | |

: The basalt build against the gabbro build

`EXT_AXI` 0 leaves the gabbro build functionally unchanged: the engines are
wired straight to the controller as before, and the only other difference in
that build is the configuration bridge -- gabbro's own generated 1x4 in place
of scoria's 1x3, with the three windows at the same bases and `obs_apb`
answered in the harness. gabbro's sim gate passes on it (Chapter 4).

## The gearing

gabbro's controller works in DFI words: 256 bits at the Genesys 2's shape
(32-bit DQ x 2 edges x 4 phases), one word per DRAM BL8 burst. The gabbro
build runs its engines at 256 bits and `gabbro_top_geared` generate-bypasses
its width converters. basalt only builds at 64, so the basalt build runs the
engines, the client and basalt at 64 bits and lets `gabbro_top_geared`'s own
`axi4_dwidth_converter_wr` / `_rd` gear 64 to 256. The insertion point is at
the host width, before the converters, so both sides of the A/B -- basalt's
fills and victim drains, and the bypassed engine traffic -- cross the same
converters and the comparison stays like for like.

What the converters do with this traffic: a full-size INCR burst (AxSIZE 3,
eight bytes a beat) is packed into full 256-bit beats (`CM_PACK`); a 64-byte
line in an 8-beat burst becomes two 256-bit beats, two BL8 bursts on the DRAM.
The read converter holds one burst per ID in flight, which caps same-ID read
overlap on both sides alike.

`NARROW_EN` 0: `mc_axi4_narrow_pack` exists to rewrite narrow INCR bursts
arriving at the controller. On this build every burst the A/B issues is
full-size, basalt's fills and victims are full-size, and the upsizer delivers
them to the controller as full 256-bit beats, so the pack would be a
pass-through costing area. rig (b)'s granite build is `NARROW_EN` 0 as well.
A sub-8-byte AxSIZE would cross the upsizer unpacked (`CM_PASS`) and would
need the pack; nothing on this rig issues one.

## basalt's geometry

basalt's geometry is set per build. `gabbro_ext_client` takes
`BASALT_CACHE_KB`, `BASALT_WAYS`, `BASALT_MSHR_COUNT` and
`BASALT_VICTIM_DEPTH` and `BASALT_WR_SLOTS` as defines, because gabbro's harness instantiates it
with no parameters. `create_project.tcl` sets them from the make variables
of the same names, and lint passes them too. The client's `GEOM` register
(0x40: `[31:20]` cache KiB, `[19:12]` ways, `[11:6]` MSHRs, `[5:0]` victim
entries) and `GEOM2` register (0x44: `[3:0]` write slots) report what was
built, and `run_basalt_ab.py` records them in every result file.

The rig's default is the PRD default except the victim buffer: 128 KiB,
8 ways, one bank, MSHR 8, an **8-entry** victim buffer (basalt's maximum),
**3 write slots**, LRU replacement, 64-byte lines, `USE_MONITOR` 1. The
third write slot is basalt TASK-003; see Chapter 4. Victim 4 came from the
2026-12-06 perf pass (Chapter 4): over-capacity write passes run 13-19%
faster for +97 LUTs; victim 8 from basalt TASK-004 (2026-12-07, Chapter 4). Rig (b) keeps 2. The larger configurations this rig
exists for are later builds (`make bitstream BASALT_CACHE_KB=...`); which of
them move here is an open TASK-002 item.

| Knob | Values tried 2026-12-06 | Outcome |
|---|---|---|
| `BASALT_VICTIM_DEPTH` | 2, 4, 8 | 4 adopted 2026-12-06 (8 then failed basalt's elaboration check, 1 to 4); 8 adopted 2026-12-07 with basalt TASK-004 (range 1 to 8): over-capacity write passes at the W channel's bound for +367 LUTs |
| `BASALT_MSHR_COUNT` | 8, 16 | 16 helps only the two over-capacity depth-16 counter-ID read rows (6%) for +4,350 LUTs; not adopted |
| `BASALT_WR_SLOTS` | 2, 3, 4 | 3 adopted (fit write passes at the W channel's 8 cycles a line, -27..-29% over capacity, +492 LUTs); 4 adds 1-3% for +258 LUTs more |

: Geometry tried on the board

## The client's configuration CSRs are false paths

The client's `CTRL` fields that steer the datapath (`r_l2_en`, `r_cache_ovr`,
`r_cache_ovr_en`) and basalt's observer configuration (`r_mon_*`) are
declared false paths in `build-gabbro/fpga/constraints/basalt_client.xdc`,
the same set rig (b) declares in granite's XDC, each with `-quiet`. The host
changes them only with the engines idle and basalt flushed. The counters, the
counter select, the tally's clear and freeze and its ports stay timed. The
file is read only by this build, so gabbro's `timing.xdc` is unchanged.

## The bitstream

### Three write slots (2026-12-06, night)

The current build adds basalt's third write slot (TASK-003) to the tuned
build below: kept as
`build-gabbro/results/wrslots_2026-12-06/basalt_gabbro_ws3_2026-12-06.bit`
(sha256 `f6ba2df9...`, the `AltSpreadLogic_high` placement, run on the
board). Built from a clean worktree of b5752eb70 with only the cache-ip
changes.

| Place directive | WNS (ns) | WHS (ns) | Worst setup path |
|---|---|---|---|
| AltSpreadLogic_high | +0.831 | +0.048 | reset synchronizer to a read engine's reset |
| Explore | +0.981 | +0.037 | basalt's victim set compare into the read table's wait vector |
| ExtraNetDelay_high | +0.962 | +0.040 | basalt's write slot way into the read table's wait vector |

: The three-slot build across three placements (sys 100 MHz, 0.200 ns setup uncertainty, TNS and THS 0)

basalt is 9,323 LUTs and 5,936 FFs, against 8,831 and 5,785 with two slots.

### The tuned build (2026-12-06, evening)

(The current build is basalt TASK-005's, 3 write slots and victim 8:
`build-gabbro/results/readmiss_2026-12-08/basalt_gabbro_t5v8_2026-12-08.bit`,
built the same way from a worktree of 014d7964b with only basalt_ctrl.sv
changed; before it, TASK-004's
`build-gabbro/results/dirty_2026-12-07/basalt_gabbro_t4v8_2026-12-07.bit`;
Chapter 4.) This build added basalt's copy-start trim (basalt ISSUE-006) and the
4-entry victim buffer to the build below. It was built from a clean worktree
of 8dc8f841e with only the cache-ip changes applied, so in-flight mem-ctrl
edits stayed out. Kept as
`build-gabbro/results/perf_2026-12-06/basalt_gabbro_tv4_2026-12-06.bit`
(sha256 `f072028c...`, the `AltSpreadLogic_high` placement, run on the board).

| Place directive | WNS (ns) | WHS (ns) | Worst setup path |
|---|---|---|---|
| AltSpreadLogic_high | +0.910 | +0.024 | reset synchronizer to the k7ddrphy reset |
| Explore | +0.565 | +0.053 | reset recovery in the controller's read width converter; then basalt's data RAM address (+0.832) |
| ExtraNetDelay_high | +0.946 | +0.038 | reset synchronizer to `u_led` |

: The tuned build across three placements (sys 100 MHz, 0.200 ns setup uncertainty, 175,568 endpoints, TNS and THS 0)

basalt is 8,831 LUTs and 5,785 FFs, against 8,734 and 5,669 for the same
tree at victim 2.

### The first build

The first build is from 2026-12-06 (Vivado 2025.1). It has the engines'
read checker matching R to AR by RID (rtl/amba BUG-043, Chapter 4). The same
netlist was placed with three placer directives, one at a time, each routed
with `Explore`. The directive is set through `PLACE_DIRECTIVE` in gabbro's
`build_all.tcl`. Reports are in
`build-gabbro/results/checker_rid_2026-12-06/reports_sys100_budget_<directive>_2026-12-06/`.
It was first run on the board on 2026-12-06 (Chapter 4, "Board results").

| Place directive | WNS (ns) | TNS (ns) | WHS (ns) | THS (ns) | Worst setup path |
|---------------------|----------|----------|----------|----------|----------------------------|
| AltSpreadLogic_high | +0.735 | 0.000 | +0.010 | 0.000 | chargen CSR write (RD_GEN[5] STRIDE_1 field) |
| ExtraTimingOpt | +0.735 | 0.000 | +0.010 | 0.000 | the same path |
| Explore | +0.804 | 0.000 | +0.050 | 0.000 | reset recovery, synchronizer to u_led |

: The bitstream across three placements (sys 100 MHz, 0.200 ns setup uncertainty, 175,167 endpoints)

The build closes with +0.735 to +0.804 ns of margin beyond the 0.200 ns
uncertainty budget. No path through the read checker is in any placement's
worst 20. The `ExtraTimingOpt` log confirms that directive ran, but its
result matches `AltSpreadLogic_high` path for path. That is two of the three
placements landing on the same answer, so the band rests on two distinct
results. The kept bitstream, `fpga/bitstream/basalt_gabbro.bit`, is the
`Explore` placement.

The same `AltSpreadLogic_high` directive gave only +0.111 ns one netlist
revision earlier, before the two review fixes to the checker (reset recovery
in the controller's read width converter). That build's reports are kept as
`reports_sys100_prereview_AltSpreadLogic_high_2026-12-06/`. A swing of 0.6 ns
from a small netlist change on a reset path is placement spread, which is why
the band is measured over three placements and not one.

| Measure | 2026-12-06 (`Explore`) | first build 2026-12-05 |
|---|---|---|
| Slice LUTs | 60,526 of 203,800 (29.70 %) | 59,290 (29.09 %) |
| Slice registers | 60,272 of 407,600 (14.79 %) | 57,296 (14.06 %) |
| Block RAM tiles | 76: 72 RAMB36 + 8 RAMB18 | 76 |
| DSPs | 24 of 840 | 32 |

: Utilization (routed) against the first build

| Instance | Module | LUTs | FFs | RAMB36 / RAMB18 |
|---|---|---:|---:|---|
| `u_client` | `gabbro_ext_client` (`granite_ext_client`) | 11,346 | 9,331 | 64 / 8 |
| `u_client/u_client/u_l2` | `basalt_top` | 8,744 | 5,669 | 64 / 8 |
| `u_harness/u_macro/u_ctrl` | `gabbro_top_geared` | 17,787 | 18,463 | 8 / 0 |
| `u_harness/u_macro/u_engines` | `char_engine_block` | 24,329 | 23,563 | 0 / 0 |
| `u_k7ddrphy` | `k7ddrphy` | 1,126 | 1,274 | 0 / 0 |

: Where the area is (routed, hierarchical, `Explore`)

The growth is in the engines. Each of the four read checkers now keeps a
32-entry table of outstanding ARs: about +305 LUT and +735 FF per reader. The
checker's R-side address generator is gone, so each reader uses 2 DSPs
instead of 4. basalt, the client and the controller are within a dozen LUTs
of the first build.

The first build (2026-12-05, `build-gabbro/results/first_build_2026-12-05/`)
closed at +0.837 ns on `AltSpreadLogic_high`, one placement only. Synthesis
reported 52 undriven nets, all in `char_engine_block`: the chargen register
fields of generators 4 to 7, which `NUM_GEN` 4 does not build. gabbro's own
full builds report the same 52, so they do not come from the client.
