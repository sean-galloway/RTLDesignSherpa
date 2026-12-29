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

## Verification suites

andesite has three suite directories under
`research-ip/andesite-ddr4-lpddr4/dv/tests/`: `top`, `macro` and `fub`.

| Suite | Directory | Result, from clean, func level |
|---|---|---|
| top | `dv/tests/top` | 6 passed, 0 failed |
| macro | `dv/tests/macro` | 11 passed, 1 skipped. The skip is `test_andesite_csr_map`: andesite has no register map |
| fub | `dv/tests/fub` | not run for this book |
| common-ip macro (the family's shared tests, which also cover andesite) | `common-ip/dv/tests/macro` | 252 passed, 1 skipped, 6 expected failures |

: Table 13.2: Simulation results of 2026-12-28, after MC-063

Before MC-063 the macro suite was 18 passed and the top suite 6 passed
(2026-12-27 and 2026-12-28, before the convergence). The macro count fell
from 18 to 11 because the 10 cells of `test_andesite_scheduler_plane.py`
went to the archive and three test files were added; see "Wrapper-level
cases in the archive" below. These runs are the only evidence for the
scheduler settings: there is no DDR4 model and no DDR4 board, so the
values are unmeasured on andesite.

### The macro suite

Six test files in `dv/tests/macro`.

| Test file | What it checks |
|---|---|
| `test_andesite_store_sched_planes.py` | The controller's store (`mc_store_cam` or `mc_store_bank_fifo`) feeding `mc_scheduler_plane`, bound as the core binds it, on the shared bench `common-ip/dv/rtl/mc_store_sched_planes_tb_top.sv` with `common-ip/dv/tbclasses/mc_store_sched_planes_tb.py`. Checkers: once (every burst pushed is issued exactly once), order (the order the store promises), timing (the command stream against the JEDEC timing checker), starve (no burst waits past the starvation bound), and for andesite bg (`cmd_bg_o` equals the upper bits of the command's bank). andesite's store is `mc_store_cam` |
| `test_andesite_sched_binding.py` | Pure Python. The instance binds every policy parameter of the plane from the settings file, the file includes the settings file, and the shared bench builds this controller's store and plane with the core's values. |
| `test_andesite_csr_map.py` | Pure Python. The scheduler register block in the generated map: offsets, fields, bits and resets against the block's table and the settings file; unbuilt registers absent and their offsets empty. Skipped for andesite: it has no register map |
| `test_andesite_training_plane.py` | `andesite_training_plane`: write leveling, read leveling, CA training, the one-active lockout, the timeout paths and a random soak (six cells at the func level) |
| `test_andesite_dfi_plane_smoke.py` | `mc_dfi_4p0_plane`: one ACT, RD and WR through the plane against a trivial PHY model |
| `test_andesite_init_slice.py` | The testbench top `andesite_init_tb` (the init sequencer, the mode register and the DFI command formatter): the init order at the DFI pins against the DDR4 BFM, and the gear-down configuration |

: Table 13.3: Test files of the macro suite

The shared bench of the first row builds `mc_store_cam` and
`mc_scheduler_plane` directly. It does not build `andesite_scheduler_plane`,
so it does not contain andesite's init sequencer, mode register, refresh
control, ZQ control or page-policy counters.

Two tests of the common-ip macro suite also hold andesite's scheduler
build:

- `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py`: the settings
  files of the controllers against each other and against their class
  reference, and the `.X(CFG_X)` form of every instance.
- `common-ip/dv/tests/macro/test_mc_store_sched_planes_faults.py`: 9
  injected bench faults per controller, each of which must be reported by
  the checker named for it.

### The top suite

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

: Table 13.4: Cells of the top suite

This suite is the only one that runs `andesite_scheduler_plane` itself,
with andesite's own children inside it, behind `mc_axi4_plane` and
`mc_store_cam`. Its result after MC-063, 6 passed, is in Table 13.2 of
this chapter.

### Wrapper-level cases in the archive

Until MC-063 the macro suite had a test of the wrapper on its own,
`test_andesite_scheduler_plane.py`, with the testbench class
`andesite_scheduler_plane_tb.py`. It built the wrapper with the module
default `REC_STORE` 0 and drove the per-entry arbiter through the per-slot
vectors. MC-063 removed that branch, so the test can no longer be built.
The two files were moved, not deleted:

- `dv/tests/macro/archive/test_andesite_scheduler_plane.py`
- `dv/tbclasses/archive/andesite_scheduler_plane_tb.py`

The test had 10 cells at the func level
(`dv/tests/macro/archive/test_andesite_scheduler_plane.py:528-535`).
**None of the 10 has been ported to the BANK_PICK form.** No test drives
`andesite_scheduler_plane` on its own today.

| Archived cell | What it checked at the wrapper | What still touches it |
|---|---|---|
| `init_sequence_in_jedec_order` | The init order through the wrapper's arbiter and release FIFO | The order itself: `test_andesite_init_slice.py`, on `andesite_init_tb`, without the wrapper and without a pick core. Through the wrapper: the top cells wait for `init_done_o` and do not check the order |
| `wrong_memtype_latches_init_err` | A memory type other than DDR4 raises `init_err` and never `init_done` | No test that was run. The top testbench sets DDR4 only (`dv/tbclasses/andesite_core_tb.py:198`). A fub test of the init sequencer has the case; the fub suite was not run for this book |
| `refresh_closes_banks_then_refreshes` | A refresh closes the open banks before REF | The top suite runs with refresh on and the command-history checker's "REFab with a row open" check armed; no case forces the situation. The shared bench programs a refresh interval; it does not build `andesite_refresh_ctrl` |
| `zqcs_maintenance_in_traffic` | ZQCS issued between traffic | None. The top testbench holds `zq_enable_i` at 0 (`dv/tbclasses/andesite_core_tb.py:255`) |
| `zqcs_defer_under_demand` | The ZQ control's defer state under demand | None at the wrapper. A fub test of `andesite_zq_ctrl` exists; not run for this book |
| `elastic_refresh_in_traffic` | The elastic postpone mode of `andesite_refresh_ctrl` in traffic | None at the wrapper. A fub test of `andesite_refresh_ctrl` exists; not run for this book |
| `tcr_doubles_rate` | The temperature derate (TCR) doubles the refresh rate, on andesite's own refresh control | None at the wrapper. A fub test of `andesite_refresh_ctrl` exists; not run for this book |
| `act_then_read_with_real_timers` | ACT, then RD, on the real timers | The top cells and the timing checker of `test_andesite_store_sched_planes.py` |
| `probe_act_spacing` | ACT-to-ACT spacing | The timing checker of `test_andesite_store_sched_planes.py` |
| `mixed_traffic_audited_by_the_checker` | Mixed traffic under `andesite_cmd_history_checker` | The top cells build the checker (`CMD_HISTORY_EN` 1) with the tRFC, tWTR and tRTW windows |

: Table 13.5: The 10 archived wrapper-level cells and what still touches each case

The first seven rows are the gap: init order through the arbiter, the
wrong-memtype `init_err`, refresh closing banks, ZQCS in traffic (two
cells), elastic refresh, and TCR. Each concerns andesite's own children
inside the wrapper, which only the top suite builds, and the top suite
checks none of them directly.

## What is not covered

| Not covered | Detail |
|---|---|
| The wrapper on its own | No macro test drives `andesite_scheduler_plane`; the 10 archived cells are not ported (Table 13.5) |
| andesite's init, refresh and ZQ blocks under the BANK_PICK core | Only the top suite builds them, with ZQ off, DDR4 only, and no refresh, TCR or init-order check of its own |
| The run-time side of the knob latch | The latch is built and its inputs are tied to the settings; no andesite test changes a knob, because there is no register map |
| The bank-group timing values | The `bg` checker of `test_andesite_store_sched_planes.py` checks `cmd_bg_o` against the bank, and the shared bench sets tCCD_L and tRRD_L one above the plain values. `dfi_bg_o` at the pins is not checked. The top testbench programs `t_ccd_i`, `t_ccd_l_i` and `t_ccd_s_i` to one value, and the three tRRD values to one value (`dv/tbclasses/andesite_core_tb.py:217-224`), so in the top suite the stand-in's compare never sees two different values. The testbench's address decode skips the bank-group field (`:327-335`), which mirrors the RTL and so cannot see the field being dropped |
| The bank-group checks of the command-history checker | Off: the scheduler plane does not pass the four windows |
| Training in the integrated core | The top suite starts no training flow. The training plane has its own macro test |
| LPDDR4 | The init sequencer accepts only DDR4 |
| More than one rank | The defaults and the top test use one rank |
| Any hardware | No board, no synthesized build |
| The fub suite on this tree | Not run for this book. Several test files in `dv/tests/fub` are named after blocks andesite no longer builds (`axi_burst_chopper`, `bank_timer`, `wr_splitter`, `global_timers`, `dfi_cmd_path`, `dfi_rd_aligner`, `dfi_wr_serializer`) |

: Table 13.6: Coverage gaps
