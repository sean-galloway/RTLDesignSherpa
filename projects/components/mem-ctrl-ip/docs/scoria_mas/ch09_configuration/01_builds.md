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


# Configuration, Builds and Verification

This chapter says how a scoria build is put together, which parameters a
build sets, how the Genesys2 rig wraps the controller, and what the suites
run. Board and timing numbers are in the area and timing chapter.

### Figure 18.1: scoria build assembly: common-ip filelists into scoria_core.f, the two tops, and the Genesys2 rig around scoria_top_geared

![scoria build assembly: common-ip filelists into scoria_core.f, the two tops, and the Genesys2 rig around scoria_top_geared](../assets/graphviz/91_scoria_build_assembly.png)

**Source:** [91_scoria_build_assembly.dot](../assets/graphviz/91_scoria_build_assembly.dot)

Figure 18.1 shows the assembly. Each level's filelist includes the level
below with `-f`; no level lists another area's sources by hand.

## Filelists

All under `research-ip/scoria-ddr3-lpddr3/rtl/filelists/`.

| Filelist | Contents |
|---|---|
| `includes/scoria_pkg.f` | `scoria_pkg`, a shim over `mc_common_pkg` that also holds the Genesys2 board-point constants (`rtl/includes/scoria_pkg.sv:40-50`) |
| `top/scoria_core.f` | `scoria_pkg.f`, `cdc_synchronizer.f`, `mc_axi4_plane.f`, `mc_store_cam.f`, `mc_xddr3_init_sequencer.f`, `mc_xddr3_mode_register.f`, `mc_xddr3_refresh_ctrl.f`, `mc_scheduler_plane.f`, `mc_xddr3_training_plane.f`, `mc_dfi_3p1_plane.f`, `mc_ocelus_plane.f`, then `scoria_core.sv` |
| `scoria_csr.f` | the generated register block |
| `top/scoria_top.f` | `scoria_core.f`, `scoria_csr.f`, `reset_sync`, then `scoria_top.sv` |
| `top/scoria_top_geared.f` | `scoria_top.f`, the four AXI4 width-converter filelists, then `scoria_top_geared.sv` |
| `scoria_all.f` | everything |

: Table 18.1: scoria filelists

The register block is generated from `scoria_csr.rdl` through
`bin/peakrdl_generate.py`; after any change to the `.rdl`, every generated
file is deleted and regenerated.

## The scheduler settings file

scoria's scheduler settings are in one file,
`research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_sched_cfg.svh`. It is
not in a filelist: `scoria_core`, `scoria_top` and `scoria_top_geared`
include it at the head of their parameter lists, and `scoria_pkg.f` puts
its directory on the include path. It declares the same 29 `CFG_*` names,
in the same order, as every other controller's file, so
`diff pumice_sched_cfg.svh scoria_sched_cfg.svh` shows scoria's drift from
the research reference and nothing else. On 2026-12-28 that drift is one
line: `CFG_RESTART_QUIESCE` 1 (pumice 0), because a DDR3 restart drops
RESET# and the banks must be closed first. The values are listed in the
scheduler chapter and the CSR map; the shared scheduler chapter's section
["Which controller sets what"](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md)
(Tables SP.2a, SP.2b and SP.2) compares the controllers.
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds three
rules: the same names in every file, a `DRIFT` comment on every value that
differs from the reference, and the resets of `SCHED_KNOBS`,
`SCHED_BANK_DIR` and `SCHED_FAIR_CFG` equal to the file.

Values set to pumice's on 2026-12-28: `NUM_ENTRIES` default 8 to 16 in the
core and both tops; `FAST_REARM_SPAN` 0 to 1; the resets of
`SCHED_KNOBS.bank_ap_drain_armed`, `bank_ap_sibling_hold` and
`bank_row_fire_stale` 0 to 1 (commit `af9e16a18`); the reset of
`SCHED_KNOBS.bank_rd_prio` 0 to 1; the reset of `SCHED_FAIR_CFG.streak_cap`
16 to 32.

## The board point

`scoria_pkg` holds the Genesys2 values (`scoria_pkg.sv:40-50`).

| Constant | Value |
|---|---|
| `SCORIA_G2_NUM_RANKS` | 1 |
| `SCORIA_G2_NUM_BANKS` | 8 |
| `SCORIA_G2_ROW_WIDTH` | 15 |
| `SCORIA_G2_COL_WIDTH` | 10 |
| `SCORIA_G2_DFI_RATE` | 4 |
| `SCORIA_G2_DRAM_BEAT_WIDTH` | 64 |
| `SCORIA_G2_DRAM_DEVICE_WIDTH` | 32 |
| `SCORIA_G2_DRAM_BL` | 8 |
| `SCORIA_G2_ACLK_MHZ` | 100 |
| `SCORIA_G2_NUM_ENTRIES` | 16 |

: Table 18.2: The Genesys2 board point in scoria_pkg

At this point DW is 256 bits: one AXI beat is one DFI word of four phases
of 64 bits.

## The Genesys2 rig

The rig is `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/`.

| Piece | File | What it sets |
|---|---|---|
| Board top | `build-scoria/rtl/scoria_char_top.sv` | `CLK_HZ` 100_000_000 (`:50`), the geometry (`:54-61`), the clock generator (`:101-103`) |
| Harness | `rtl/scoria_char_harness.sv` | traffic engines and the host path; `NARROW_EN` 0 (`:79`), `CLK_HZ` (`:82`) |
| Controller macro | `rtl/scoria_char_macro.sv` | `scoria_top_geared u_ctrl` (`:357-377`): `HOST_AXI_DATA_WIDTH` 256 so no width converter is built, `DFI_CDC_EN` 0 (`:370`), `HAS_MON` 0, `NUM_ENTRIES` = `SCORIA_G2_NUM_ENTRIES` (`:372`; 16, now also the default), `DUAL_ISSUE` 1, `NARROW_EN` 0 (default at `:81`) |
| PHY adapter | `dfi_flat_to_k7ddrphy.sv` | the flat DFI bus to the generated PHY's per-phase ports |
| PHY | generated per clock by `bin/gen_k7ddrphy.py` into `build-scoria/rtl/generated/k7ddrphy_<MHz>mhz/` | a build refuses a PHY generated for another clock |
| Build | `build-scoria/Makefile` | `TOP` `scoria_char_top` (`:25`), `FILELIST` `rtl/filelists/scoria_char_board.f` (`:26`), `SYS_CLK_HZ ?= 100000000`; targets `sim`, `lint`, `phy`, `bitstream`, `program` |
| Host programs | `host/` | the same UART host program drives the simulation and the board, using the generated register map by name |

: Table 18.3: The Genesys2 rig around scoria

The harness's `NARROW_EN` was 1 by default before this build and is now 0:
the controller cannot be built with narrow support.

The rig builds with the generated configuration bridge checked against its
description, not regenerated; `REGEN_BRIDGES=1` takes a new bridge
deliberately.

## Running the suites

Every suite is run through its Makefile from clean, never as a bare pytest:

```
cd projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/dv/tests
make clean-all && make run-all-func-parallel

cd projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/build-scoria
make sim
```

The method is in `vault/handbook/dv/running-regressions.md`.

## What the suites cover

Results below are the runs of 2026-12-27 from clean, at the functional
level. On the RTL of 2026-12-28, with the settings file and pumice's
values, `dv/tests/top` was run again from clean: 13 passed, 11 skipped.
The common-ip macro suite, which holds `test_mc_sched_cfg_alignment.py`,
gave 111 passed, 1 skipped, 6 expected failures. Lint of the core and the
tops reported 0 errors. The other rows of Table 18.4 were not re-run on
2026-12-28 as far as this edition records.

| Suite | Result | What it runs |
|---|---|---|
| `dv/tests/top` | 13 passed, 11 skipped (the two added cells `multigen_row_major` and `multigen_incremental` hold the streak cap at its reset under the board's `multigen` traffic shape: no fairness batch may end on the escape) | `test_scoria_core.py`: seven cells on `scoria_core_tb` at the board geometry (init then write and read round trip; a write lands where the DRAM model holds it; random traffic; a read of preloaded data; several banks; traffic with the row lane on; refresh under traffic). `test_scoria_core_modes.py`: four cells (the streak cap, restart with quiesce, restart without it, the alternate knob set). Each cell is parametrized over BANK_PICK and FR-FCFS; the 11 skipped cells are the FR-FCFS cells, which cannot be built |
| `dv/tests/macro` | 12 passed | `test_scoria_dram_config_consistency.py`: the DRAM configurations against the model's |
| `dv/tests/fub` | 75 passed, 3 failed, 1 skipped | block tests of the DFI command path, read aligner and write serializer, the global timers, a logic-parity check against pumice, and tests of `mc_axi_burst_chopper` and `mc_wr_splitter` |
| Genesys2 rig, `make sim` | 7 passed | `test_scoria_char_uart.py`: the UART host program against the board top in simulation |

: Table 18.4: Suites and results, 2026-12-27

The three failures in `dv/tests/fub` are random-soak cells of
`mc_axi_burst_chopper` and `mc_wr_splitter`. Both are common-ip blocks of
the archived per-burst host side; scoria no longer instantiates either. The
failures have not been root-caused. They do not exercise anything this
build contains, but they are failures of the suite as it stands and are
listed in the last chapter.

## What is not covered

- No scoria test builds `HAS_MON` = 1.
- The component tests run the board geometry (`DFI_RATE` 4). The core's
  default `DFI_RATE` of 2 is not run.
- The training and DFI chapters found no ZQ, write-leveling or
  LPDDR3 stimulus in `dv/tests/top`.
- `HOST_AXI_DATA_WIDTH` other than DW (the width converters in
  `scoria_top_geared`) is not run by a scoria suite as far as this edition
  checked.
- Formal: no scoria-level proof is cited in this edition.

## Open questions

- The scoria fub suite still holds tests of the two archived blocks.
  Whether they move with the blocks or are removed is not decided.
- Several comments and documents beside the code describe the controller
  before this build; the last chapter lists them.
