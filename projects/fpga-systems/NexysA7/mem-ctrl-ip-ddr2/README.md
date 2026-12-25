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

# pumice on Nexys A7 -- DDR2/LPDDR2 controller characterization

Board-campaign area for the **pumice** DDR2/LPDDR2 memory controller on the
Digilent **Nexys A7-100T** (Artix-7 xc7a100tcsg324-1, 100 MHz oscillator, Micron
MT47H64M16HR-25E DDR2 x16). The area contains three bitstream builds that share
one measurement harness so their results compare directly:

- **`build-perf/`** -- pumice as the DUT, plus LiteDRAM's generated `a7ddrphy`,
  at the 75 MHz system-clock design point.
- **`ddr2-characterization/flows-litedram-uart/`** -- **LiteDRAM**'s generated
  `litedram_core` dropped into the same harness socket, as an apples-to-apples
  baseline.
- **`targets/granite/`** -- **granite**, the DDR2 product SKU
  (`perf-efficient-ip/granite-ddr2-lpddr2`, `granite_char_top`), in the same
  harness. Granite runs the per-bank FIFO store (`mc_bank_fifo_store`; back
  on it since 2026-12-18, after the MC-045 record-store build was
  reverted); pumice runs the record store.

Current results for all three controllers (performance at 75 and 100 MHz,
routed area): `ddr2-characterization/char_results/compare_three_way_2026-12-22.md`
and its PDF `docs/LiteDRAM_granite_pumice_Comparison_2026-12-22.pdf`. At
75 MHz granite is 7,982 LUT / 5,715 FF against pumice's 26,836 / 10,155, and
its board geomean over 285 cells is 0.995x pumice's.

The deeper documentation lives in two books under `docs/`:

- `docs/pumice_fpga_system/` -- the FPGA-system book (block diagrams, build
  variants, host flow, and the pumice address map).
- `ddr2-characterization/docs/ddr2_char_guide/` -- the operator/developer guide
  (architecture, register map, and the LiteDRAM address map).

Method details that cross build areas live in the vault:
[[fpga/cmn-infra/boards]], [[fpga/cmn-infra/host-stack]],
[[fpga/cmn-infra/sequences]], [[fpga/cmn-infra/uart-harness]],
[[fpga/cmn-infra/build-flows]].

## What each build contains

| Piece | `build-perf/` | `flows-litedram-uart/` | Shared |
|---|---|---|---|
| Board / pin-level top | `rtl/ddr2_char_top.sv` | `rtl/litedram_char_top.sv` | Nexys A7 XDC in `fpga/constraints/` |
| DUT | `pumice_top_geared` inside `ddr2_char_macro` | `litedram_core` (generated) | - |
| UART→AXIL bridge | `uart_axil_bridge` | `uart_axil_bridge` | `projects/components/utility-ip/converters/rtl/` |
| Address decode | `bridge_ddr2_char_axil` (generated) | same generated bridge | `ddr2_char_framework/rtl/bridges/` |
| Harness CSR | `harness_csr` | `harness_csr` | `projects/fpga-systems/rtl/mem_char_framework/rtl/` |
| Engine spine | `char_engine_block` | `char_engine_block` | same shared RTL |
| Host driver | `host/ddr2_char.py`, `pumice_char.py` | `host/host_litedram_char.py` | transport in `projects/fpga-systems/bin/` |
| FPGA flow | `fpga/tcl/`, `fpga/constraints/` | `fpga/tcl/`, `fpga/constraints/` | driven by `make/fpga_flow.mk` |

: Components of the two builds

Both builds use the same generated 1×6 bridge (`bridge_ddr2_char_axil`) and the
same `char_engine_harness` front-end. The host sees the same address map; the
LiteDRAM flow terminates the pumice CSR window and ignores the controller-tuning
registers because LiteDRAM's BIOS handles DRAM initialization and leveling. See
the address-map figures:

- pumice build: `docs/pumice_fpga_system/ch02_harness/02_address_map.md`
- LiteDRAM flow: `ddr2-characterization/docs/ddr2_char_guide/ch05_harness_csr/02_address_map.md`

## Directory map

```
pumice/
  rtl/          board-level blocks shared by every build, FLAT
    filelists/  one .f per module, registered in bin/filelists.toml
  dv/           sim for THIS directory's rtl/ only
    tb/           tb_top wrappers
    tbclasses/    TB classes + generated regmaps
    tests/        cocotb/pytest
  bin/          test sequences + run_<test>.py  (transport-agnostic)

  build-perf/       BUILD 1 - pumice on real DDR2 (the subject)
    rtl/              whole harness: char top + wiring to the controller
      filelists/      this build's compile closure
    rtl-vivado/       vendor/Vivado-generated RTL (a7ddrphy)
    dv/tb/ dv/tests/  sim of the FULL harness
    host/             drivers / regmap accessors
    bin/              build-side tooling (PHY gen/elaboration)
    fpga/             bitstream flow: tcl/ constraints/ bitstream/ reports/
    results/          csv, plots, findings

  ddr2-characterization/flows-litedram-uart/  BUILD 2 - LiteDRAM in pumice's place (the yardstick)
    rtl/ rtl/filelists/  board top wiring litedram_core to the same harness
    gen/              GENERATED cores from regen.sh (gitignored)
      board/            real A7DDRPHY, for silicon
      sim/              SDRAMPHYModel, verilatable
    dv/tb/ dv/tests/  sim against the sim core
    host/             perf host minus the pumice-CSR config calls
    fpga/             tcl/ constraints/ bitstream/ reports/
    results/          the A/B against build-perf
```

Further builds are `build-<variant>/` siblings with the same shape.

## Running it

You should never need a tcl script name, a Vivado command line or a pytest path.
All flow logic is in the global `make/fpga_flow.mk`; a build's Makefile is
variables only.

```
make                          # what this area offers
make -C build-perf help       # full target list for the pumice build
make -C ddr2-characterization/flows-litedram-uart help
                              # full target list for the LiteDRAM build

make lint                     # verilator lint of build-perf (default)
make -C ddr2-characterization/flows-litedram-uart lint
                              # verilator lint of the LiteDRAM harness
make bitstream                # build-perf (pumice) bitstream
make -C ddr2-characterization/flows-litedram-uart bitstream
                              # LiteDRAM yardstick bitstream
make program                  # program build-perf; BOARD=genesys2 to switch
make -C ddr2-characterization/flows-litedram-uart program
make ports                    # which ttyUSB is this board on right now?
make seq-list                 # what sequences exist
make run SEQUENCES="init write_read"
make sim                      # build-perf harness sim, no board
make blocks-sim               # the shared rtl/ blocks only
make ab                       # program+run BOTH builds, back to back
```

The LiteDRAM flow (`ddr2-characterization/flows-litedram-uart`) adds `make regen`;
`synth`/`bitstream` there refuse to start if no core has been generated, because
the alternative is an obscure Vivado failure a long way in.

**Note:** the top-level `Makefile` dispatcher currently maps `BUILD=litedram` to
`build-litedram/`, which does not exist; the LiteDRAM build lives under
`ddr2-characterization/flows-litedram-uart/`. Use `make -C` for that build until
the dispatcher is updated.

## The two builds

They exist to be compared. `build-perf` measures pumice; `flows-litedram-uart` drops
LiteDRAM's DDR2 controller into the same socket so **the same pattern generator,
the same perf taps, the same timer and the same UART/CSR path** measure both --
an apples-to-apples benchmark rather than two numbers from two harnesses. That
only holds while the shared half really is shared, which is what `rtl/` below is
for.

LiteDRAM brings its own PLL, PHY and DDR2 init (BIOS), so it replaces
pumice + DFI + a7ddrphy wholesale and its host driver drops the pumice-CSR
config calls. Its core is *generated* into `gen/` and gitignored -- delete and
regenerate, never hand-edit (CRITICAL RULE #0).

## What goes where

**`rtl/` vs `build-*/rtl/`** -- a block reusable across builds belongs in
`rtl/`. The top that wires a specific harness together belongs to that build.
The DUT-agnostic `char_engine_harness` (engines + perf meters + bandwidth timer
+ harness_csr + UART bridge) is the clearest `rtl/` candidate: it is what makes
the two builds comparable, and today it sits inside the litedram flow.

**`dv/` vs `build-perf/dv/`** -- `dv/` tests the blocks in `rtl/`.
`build-perf/dv/` simulates the *whole* harness, real UART bridge included; per
[[fpga/cmn-infra/uart-harness]] wrapping the inner macro instead makes the two
flows "vaguely similar", not equivalent.

**`bin/` vs `build-perf/host/`** -- drivers (how to talk to registers) are build
collateral; sequences (what to do with them) are not, because they must run
unchanged against silicon and sim. Sequences take an injected bus, never a port.

**No `program_fpga.tcl` under `fpga/tcl/`.** Board programming is the global
`make/fpga_flow.mk` plus the `projects/fpga-systems/bin/boards/` registry.

## Block diagrams and figures

All block and address-map diagrams are Graphviz `dot` sources rendered to PNG.
Edit the `.dot` and run the directory's `regenerate_all_graphviz.sh`; never
hand-edit a PNG.

| Book / location | Figure | Subject |
|---|---|---|
| `docs/pumice_fpga_system/` | 1.1 | bench, host, USB, FPGA, DDR2 pads |
| `docs/pumice_fpga_system/` | 2.1 | harness blocks and data/DFI flows |
| `docs/pumice_fpga_system/` | **2.2** | **pumice UART/AXI4-Lite address map** |
| `docs/pumice_fpga_system/` | 3.1 | one harness source, five targets |
| `docs/pumice_fpga_system/` | 4.1 | host command → CSV row |
| `ddr2-characterization/docs/ddr2_char_guide/` | 2.1 | harness spine (same as Figure 2.1) |
| `ddr2-characterization/docs/ddr2_char_guide/` | **5.1** | **LiteDRAM UART/AXI4-Lite address map** |

: Figures in the two build documentation books

## Status

**`build-perf` is live** -- the whole harness (rtl, rtl-vivado, fpga/tcl,
fpga/constraints, host, bin) moved here from the former
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/flows-ours-uart/`, which no longer
exists. It lints clean at this location, and `bin/filelist_registry.py --check`
passes. `bin/` holds the sequences.

Two things have NOT moved yet, so they are still referenced in place:

- `ddr2_char_framework/rtl/` (harness_csr, DFI shims, displays) -- the shared
  blocks that belong in this area's `rtl/`. `build-perf/rtl/filelists/` `-f`
  includes them where they sit, which is legal, so nothing is broken.
- `ddr2_char_framework/dv/` -- the whole-harness sim. `build-perf` points
  `SIM_TESTS` at it; `build-perf/dv/` stays scaffold until it moves.

The LiteDRAM flow is wired but not yet board-brought-up (pumice TASK-027 (was PUMICE-026)). Remaining migrations are NEXYS-003 in
the retired `vault/tracking/nexysa7/` area (deleted 2026-09-27; see
`vault/tracking/MIGRATION_MAP.md`). NEXYS-002 moved the rest of `projects/NexysA7/`
under `projects/fpga-systems/`.

Nothing here has been run against a board yet.
