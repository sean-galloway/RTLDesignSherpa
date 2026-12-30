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

andesite has one configuration per top: `andesite_top_geared` (a host-width
parameter `HOST_AXI_DATA_WIDTH`, default 128, in front), `andesite_top` (the
core's parameters repeated, plus `CSR_ADDR_W` 12) and `andesite_core`. There
is no package of build variants and no board knob. The only geometry the
three accept is 16 flat banks and 4 bank groups: any other value is an
`$error` at elaboration (`g_bad_geo`, BUG-026; `andesite_core.sv:412-414`,
`andesite_top.sv:177`, `andesite_top_geared.sv:179`); a host-to-core width
ratio that is not a power of two is another (`g_bad_width`,
`andesite_top_geared.sv:190`). The scheduler settings are build constants in
one file, `research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_sched_cfg.svh`;
since the register block exists they are also the reset values of the
scheduler registers (the scheduler plane chapter; the CSR map chapter, "Knob
resets"). The parameters and their defaults are Table 4.1 of the core chapter.

`andesite_top` does not expose `REC_MAX_BURSTS` and `REC_FAIR_AGE`; a build
through it gets the core defaults, 255 and 2048.

`andesite_pkg` (`rtl/includes/andesite_pkg.sv:30-35`) imports and re-exports
the family package `mc_common_pkg`. It defines nothing of its own.

## Filelists

| Filelist | What it compiles |
|---|---|
| `rtl/filelists/top/andesite_core.f` | The core: `mc_common_pkg`, `andesite_pkg`, the `rtl/common`, `rtl/cdc` and `rtl/amba` primitives, the common-ip `mc_xddr4_*` fubs (refresh, ZQ, init sequencer, mode register, command formatter), andesite's `andesite_page_policy` and `andesite_cmd_history_checker`, then the common macros (`mc_axi4_plane`, `mc_store_cam`, `mc_xddr4_training_plane`, `mc_dfi_4p0_plane`), `andesite_scheduler_plane` and `andesite_core.sv` |
| `rtl/filelists/top/andesite_csr.f` | The generated register block and its package |
| `rtl/filelists/top/andesite_top.f` | `andesite_core.f`, `andesite_csr.f`, `reset_sync` and `andesite_top.sv` |
| `rtl/filelists/top/andesite_top_geared.f` | `andesite_top.f`, the AXI4 width converters and `andesite_top_geared.sv` |
| `rtl/filelists/macro/andesite_scheduler_plane.f` | The scheduler plane and what it instantiates |
| `rtl/filelists/fub/*.f` | One per andesite fub still in the tree, 8 files (page policy, command-history checker and the six blocks nothing instantiates) |
| `rtl/filelists/andesite_all.f` | Every andesite source |
| `dv/filelists/andesite_core_tb.f`, `andesite_top_tb.f`, `andesite_init_tb.f` | The testbench tops: the core, the top with the DFI bus aliased for the DDR4 PHY model, and the init slice |

: Table 13.1: Filelists (paths under `research-ip/andesite-ddr4-lpddr4/`)

`andesite_core.f` compiles `andesite_addr_mapper.sv`, which nothing
instantiates, under the comment "# pumice fubs"
(`rtl/filelists/top/andesite_core.f:25-26`).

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
`research-ip/andesite-ddr4-lpddr4/dv/tests/`: `top`, `macro` and `fub`. The
DDR4 technology blocks are tested in the common-ip suites.

| Suite | Directory | Result, from clean, func level, 2026-12-29 |
|---|---|---|
| andesite top | `dv/tests/top` | 16 passed (13 before BUG-031 and BUG-032 were fixed) |
| andesite macro | `dv/tests/macro` | 8 passed |
| andesite fub | `dv/tests/fub` | 142 passed, 15 failed: standing failures (ISSUE-037) |
| common-ip fub (holds the `mc_xddr4_*` block tests) | `common-ip/dv/tests/fub` | 350 passed |
| common-ip macro (the family's shared tests, which also cover andesite) | `common-ip/dv/tests/macro` | 336 passed, 1 skipped, 6 expected failures |

: Table 13.2: Simulation results of 2026-12-29

**Lint:** 0 errors on `mc_xddr4_dfi_cmd_formatter`, `andesite_core`,
`andesite_top` and `andesite_top_geared` (and on diorite's two tops).

**Not run:** the FULL test level, formal proofs, synthesis, timing and any
board; no DDR4 board target exists. Nothing in this book has been seen by a
PHY or a device. `andesite_top_geared` is linted and has never been
simulated (ISSUE-041, andesite note).

The 15 fub failures are ISSUE-037 (open): `test_andesite_bank_timer` 9
cells (the testbench drives port names the block no longer has),
`test_andesite_burst_chopper` 2 and `test_andesite_wr_splitter` 1 (the blocks
were archived and the tests still build them) and `test_andesite_cmd_arbiter`
3 (not diagnosed). The count is the same before and after the 2026-12-29
DDR4 changes: they are pre-existing and neither caused nor fixed by them.
The block-level tests there also build 8-bank geometries, which the core now
refuses.

### The macro suite

Five test files in `dv/tests/macro`: eight tests at the func level.

| Test file | What it checks |
|---|---|
| `test_andesite_store_sched_planes.py` | The controller's store (`mc_store_cam`) feeding `mc_scheduler_plane`, bound as the core binds it, on the shared bench `common-ip/dv/rtl/mc_store_sched_planes_tb_top.sv` with `common-ip/dv/tbclasses/mc_store_sched_planes_tb.py`. Checkers: once (every burst pushed is issued exactly once), order, timing (the command stream against the JEDEC timing checker), starve (no burst waits past the starvation bound), and for andesite bg (`cmd_bg_o` equals the upper bits of the command's bank). Two cells (the level grid) |
| `test_andesite_sched_binding.py` | Pure Python. The instance binds every policy parameter of the plane from the settings file, the file includes the settings file, and the shared bench builds this controller's store and plane with the core's values |
| `test_andesite_csr_map.py` | Pure Python, three tests. The scheduler register block in the generated map (offsets, fields, bits, resets against the block's table and the settings file; unbuilt registers absent and their offsets empty); the DDR4 register shape (MR4 to MR6, bank-group timings, the leveling and training blocks present); the mode-register resets are a valid DDR4-1600 set (data mask on, no DBI, CL 11, WR 12) |
| `test_andesite_dfi_plane_smoke.py` | `mc_dfi_4p0_plane`: one ACT, RD and WR through the plane against a trivial PHY model; the DFI slave model checks every ACT's pin row against its address row |
| `test_andesite_init_slice.py` | The testbench top `andesite_init_tb` (the init sequencer, the mode register and the DFI command formatter): the init order at the DFI pins against the DDR4 BFM, and the gear-down configuration |

: Table 13.3: Test files of the macro suite

The shared bench of the first row builds `mc_store_cam` and
`mc_scheduler_plane` directly. It does not build `andesite_scheduler_plane`,
so it does not contain the init sequencer, mode register, refresh control,
ZQ control or page-policy counters.

Two tests of the common-ip macro suite also hold andesite's scheduler
build:

- `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py`: the settings
  files of the controllers against each other and against their class
  reference, and the `.X(CFG_X)` form of every instance.
- `common-ip/dv/tests/macro/test_mc_store_sched_planes_faults.py`: 9
  injected bench faults per controller, each of which must be reported by
  the checker named for it.

### The top suite

Four test files, 16 cells at the func level.

| Test file | Device under test | Cells |
|---|---|---|
| `test_andesite_core.py` | `andesite_core_tb` (the core, DDR4 PHY model) | 9: `init_then_write_read_roundtrip` and `write_lands_where_the_dram_thinks_it_lives` (gate); `bank_group_and_bank_address_do_not_alias`, `read_returns_preloaded_data`, `several_banks_round_trip`, `multi_burst_records_land_and_read_back`, `concurrent_ids_across_banks`, `tinit3_is_twice_t_init_wait` (t_init_wait 200: RESET# high to CKE high is 400 cycles, more than the old 8-bit field; BUG-032) and `odt_static_follows_init_done` (DFI ODT low through power-up and init, high within the synchronizer of init done, through a write's `dfi_wrdata_en`, low and high again with `odt_static_i`; BUG-031) (func) |
| `test_andesite_top.py` | `andesite_top_tb` (`andesite_top` with the DFI bus aliased for the PHY model), configuration through the CSR port only | 4: `reset_values_init_round_trip` (gate; the init runs from the register resets alone, which now takes 100000 cycles of tINIT3 (`RESET_INIT_CYCLES` 152000, was 52000), then a write / read pair and the counters `SCHED_STATS_ACT`, `PAGE_STATS_HIT` through the CSR); `restart_takes_new_init_timings`; `odt_static_from_phy_timing` (DFI ODT follows `PHY_TIMING.odt_static`, reset 1, through the CSR port); `lpddr4_memtype_is_an_init_error` |
| `test_andesite_top_csr.py` | `andesite_top` on its CSR port only | 1: every field of the scheduler block, by name: reset, a write arrives at the core's port, no neighbour moves, the knob latch takes the value |
| `test_andesite_top_dfi_gear.py` | `andesite_top` on its CSR port only | 2 (`DFI_RATE` 2 and 4): `DFI_PHASE.gear_ratio` is read-only and equals log2(`DFI_RATE`); the phase fields stay writable |

: Table 13.4: Cells of the top suite

The core suite is the only one that runs `andesite_scheduler_plane` itself,
with the common-ip DDR4 blocks inside it, behind `mc_axi4_plane` and
`mc_store_cam`. `bank_group_and_bank_address_do_not_alias` is the BUG-026
regression. No test runs `andesite_top_geared`.

### Wrapper-level cases in the archive

Until MC-063 the macro suite had a test of the wrapper on its own,
`test_andesite_scheduler_plane.py`, with the testbench class
`andesite_scheduler_plane_tb.py`. It built the wrapper with the module
default `REC_STORE` 0 and drove the per-entry arbiter through the per-slot
vectors. MC-063 removed that branch, so the test can no longer be built. The
two files were moved, not deleted:

- `dv/tests/macro/archive/test_andesite_scheduler_plane.py`
- `dv/tbclasses/archive/andesite_scheduler_plane_tb.py`

The test had 10 cells at the func level. **None of the 10 has been ported to
the BANK_PICK form.** No test drives `andesite_scheduler_plane` on its own
today. The blocks the cells concerned are now common-ip modules with their
own fub tests (350 passed in the common-ip fub suite), but what the cells
checked was the wiring in the wrapper:

| Archived cell | What it checked at the wrapper | What still touches it |
|---|---|---|
| `init_sequence_in_jedec_order` | The init order through the wrapper's arbiter and release FIFO | The order itself: `test_andesite_init_slice.py`, without the wrapper and without a pick core; the core and top cells wait for `init_done_o` and do not check the order |
| `wrong_memtype_latches_init_err` | A memory type other than DDR4 raises `init_err` and never `init_done` | `lpddr4_memtype_is_an_init_error` of the top suite, through the registers |
| `refresh_closes_banks_then_refreshes` | A refresh closes the open banks before REF | The core cells run with refresh on and the command-history checker's "REFab with a row open" check armed; no case forces the situation |
| `zqcs_maintenance_in_traffic` | ZQCS issued between traffic | None: the core testbench holds `zq_enable_i` at 0 |
| `zqcs_defer_under_demand` | The ZQ control's defer state under demand | None at the wrapper; the block's own test is in the common-ip fub suite |
| `elastic_refresh_in_traffic` | The elastic postpone mode in traffic | None at the wrapper; the block's own test is in the common-ip fub suite |
| `tcr_doubles_rate` | The temperature derate doubles the refresh rate | None at the wrapper; the block's own test is in the common-ip fub suite |
| `act_then_read_with_real_timers` | ACT, then RD, on the real timers | The core cells and the timing checker of `test_andesite_store_sched_planes.py` |
| `probe_act_spacing` | ACT-to-ACT spacing | The timing checker of `test_andesite_store_sched_planes.py` |
| `mixed_traffic_audited_by_the_checker` | Mixed traffic under `andesite_cmd_history_checker` | The core cells build the checker (`CMD_HISTORY_EN` 1) with the tRFC, tWTR and tRTW windows |

: Table 13.5: The 10 archived wrapper-level cells and what still touches each case

## What is not covered

| Not covered | Detail |
|---|---|
| The wrapper on its own | No macro test drives `andesite_scheduler_plane`; the 10 archived cells are not ported (Table 13.5) |
| `andesite_top_geared` | Linted at three widths, never simulated (ISSUE-041) |
| FULL level, formal, synthesis, timing | Not run |
| Any hardware | No board, no synthesized build; no DDR4 board target exists |
| The bank-group timing values | The `bg` checker checks `cmd_bg_o` against the bank, and the shared bench sets tCCD_L and tRRD_L one above the plain values. `dfi_bg_o` at the pins is checked only by the BUG-026 alias cell, and the core testbench programs `t_ccd_i`, `t_ccd_l_i`, `t_ccd_s_i` to one value (and the three tRRD values to one value), so in the core suite the stand-in's compare never sees two different values |
| The bank-group checks of the command-history checker | Off: the scheduler plane does not pass the four windows |
| Training in the integrated core | The core and top suites start no training flow. The training plane has its own tests in the common-ip suites |
| LPDDR4 | The init sequencer accepts only DDR4; `lpddr4_memtype_is_an_init_error` checks the error |
| More than one rank | The defaults and the tests use one rank |
| The mode-register resets on a device | A simulation design point at DDR4-1600, 200 MHz; `test_andesite_mr_resets_are_a_valid_ddr4_1600_set` checks it against JESD79-4 bit by bit, no device has seen it |

: Table 13.6: Coverage gaps
