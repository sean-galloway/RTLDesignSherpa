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


# Configuration and Verification

## Build parameters

andesite has one configuration: `andesite_core` with its parameters. There
is no package of build variants and no board knob. The scheduler settings
are build constants in one file,
`research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_sched_cfg.svh`
(the scheduler plane chapter, "The scheduler settings file"; the shared
chapter, section
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what)). The parameters and their
defaults are Table 4.1 of the core chapter. The top test builds the core
with `NUM_BANKS` 8, `NUM_BG` 4, row width 14, column width 10, and the
command-history checker on
(`research-ip/andesite-ddr4-lpddr4/dv/tests/top/test_andesite_core.py:35`,
`:250-263`).

`andesite_pkg`
(`research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_pkg.sv:30-35`)
imports and re-exports the family package `mc_common_pkg`. It defines
nothing of its own.

## Filelists

| Filelist | What it compiles |
|---|---|
| `rtl/filelists/top/andesite_core.f` | The whole controller: `mc_common_pkg`, `andesite_pkg`, the `rtl/common`, `rtl/cdc` and `rtl/amba` primitives, andesite's fubs, `andesite_training_plane.f`, then the common macros `mc_axi4_plane.f`, `mc_store_cam.f`, `mc_dfi_4p0_plane.f`, then `andesite_scheduler_plane.f` and `andesite_core.sv` |
| `rtl/filelists/macro/andesite_scheduler_plane.f` | The scheduler plane and what it instantiates |
| `rtl/filelists/macro/andesite_training_plane.f` | The training plane, its three interfaces and the common shell |
| `rtl/filelists/fub/*.f` | One per andesite fub, 16 files, including the fubs nothing instantiates |
| `rtl/filelists/andesite_all.f` | Every andesite source |
| `dv/filelists/andesite_core_tb.f` | `andesite_core.f` plus the testbench top `dv/tb/andesite_core_tb.sv` |

: Table 13.1: Filelists (paths under `research-ip/andesite-ddr4-lpddr4/`)

`andesite_core.f` compiles `andesite_addr_mapper.sv`, which nothing
instantiates, under the comment "# pumice fubs".

## How to run the suites

Each suite directory has a four-line Makefile that includes the
repository's `make/tests.mk`. Run a suite from its directory, clean first:

```bash
cd projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/dv/tests/top
make clean-all && make run-all-func-parallel

cd ../macro
make clean-all && make run-all-func-parallel
```

The method (why clean first, the levels, why never a bare pytest) is the
handbook note `vault/handbook/dv/running-regressions.md`.

## Results on the documented tree

| Suite | Directory | Result, from clean, func level |
|---|---|---|
| top | `dv/tests/top` | 6 passed |
| macro | `dv/tests/macro` | 18 passed |
| fub | `dv/tests/fub` | not run for this book |

: Table 13.2: Simulation results of 2026-12-28, on the final RTL of that day

The same counts were recorded on 2026-12-27, before the scheduler settings
were set to pumice's values. Lint reports 0 errors on the core. These runs
are the only evidence for the settings: there is no DDR4 model and no DDR4
board, so the values are unmeasured on andesite.

## What the top suite covers

One test file, `test_andesite_core.py`, on the testbench top
`andesite_core_tb`. Six cells at the func level (`:225-229`):

| Cell | Level | What it does |
|---|---|---|
| `init_then_write_read_roundtrip` | gate | Runs the power-up sequence, writes, reads back |
| `write_lands_where_the_dram_thinks_it_lives` | gate | Checks the address the DRAM model saw against the address map |
| `read_returns_preloaded_data` | func | Reads data placed in the DRAM model |
| `several_banks_round_trip` | func | Writes and reads across banks |
| `multi_burst_records_land_and_read_back` | func | Records of more than one DRAM burst |
| `concurrent_ids_across_banks` | func | Several AXI ids at once, across banks |

: Table 13.3: Cells of the top suite

This suite is the only one that exercises andesite with the record store:
`REC_STORE` 1, `mc_axi4_plane`, `mc_store_cam` and BANK_PICK.

## What the macro suite covers

Four test files in `dv/tests/macro`: the scheduler plane, the training
plane, a DFI plane smoke test and an init slice. The scheduler-plane test
(`test_andesite_scheduler_plane.py`) checks the init sequence in JEDEC
order, an ACT-then-read with real timers, ACT spacing, a refresh that
closes banks first, ZQCS in traffic, mixed traffic audited by the
command-history checker, and elastic refresh in traffic (`:528-532`).

**The scheduler-plane macro test does not set `REC_STORE`.** It builds the
plane with the module default, 0: the first-ready first-come-first-served
form over per-slot vectors. It therefore does not exercise the
configuration `andesite_core` builds.

## What is not covered

| Not covered | Detail |
|---|---|
| The record configuration below the top | `REC_STORE` 1 is exercised only by the six top cells |
| The bank-group pin | No test checks `cmd_bg_o` or `dfi_bg_o`. The top testbench programs `t_ccd_i`, `t_ccd_l_i` and `t_ccd_s_i` to one value, and the three tRRD values to one value (`dv/tbclasses/andesite_core_tb.py:217-224`), so the adapter's compare never sees two different values. The testbench's address decode skips the bank-group field (`:327-335`), which mirrors the RTL and so cannot see the field being dropped |
| The bank-group checks of the command-history checker | Off: the scheduler plane does not pass the four windows |
| Training in the integrated core | The top suite starts no training flow. The training plane has its own macro test |
| LPDDR4 | The init sequencer accepts only DDR4 |
| More than one rank | The defaults and the top test use one rank |
| Any hardware | No board, no synthesized build |
| The fub suite on this tree | Not run for this book. Several test files in `dv/tests/fub` are named after blocks andesite no longer builds (`axi_burst_chopper`, `bank_timer`, `wr_splitter`, `global_timers`, `dfi_cmd_path`, `dfi_rd_aligner`, `dfi_wr_serializer`) |

: Table 13.4: Coverage gaps
