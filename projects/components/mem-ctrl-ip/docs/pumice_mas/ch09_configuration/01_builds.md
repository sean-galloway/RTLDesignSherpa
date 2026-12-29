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


# Configuration and Builds

This chapter states what each pumice build contains and where every value
comes from: the package, the top-level parameters, the board rig on the
Nexys A7, its make variables, the host run-time settings and the constraints.

## Block diagram

### Figure 17.1: pumice board build on the Nexys A7 at 75 MHz, build inputs down to the planes

![pumice board build on the Nexys A7 at 75 MHz, build inputs down to the planes](../assets/graphviz/91_pumice_build_assembly.png)

**Source:** [91_pumice_build_assembly.dot](../assets/graphviz/91_pumice_build_assembly.dot)

Read the centre column top to bottom. Make variables become Verilog defines
in the project script; the board top turns the defines into parameters; the
parameters pass unchanged through the harness, the engine macro, the width
wrapper and `pumice_top` to `pumice_core`, which fans them out to the planes.
The values on each arrow are those of the default board build, every make
variable unset.

The three notes at the top are build inputs. The host PC on the right is the
only run-time input: it writes the pumice CSRs through the UART bridge in the
harness. The dashed box at the bottom right is what the board build does not
contain. The bar at the bottom is the DRAM side.

## Sources

All files are read in the documented tree: commit ae51a748f with the fixes
of 2026-12-27 applied
([Document information](../ch00_front_matter/00_document_info.md)). Table 17.1
gives the short names used in this chapter. `<pumice>` stands for
`projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2`, `<common>`
for `projects/components/mem-ctrl-ip/common-ip`, `<rig>` for
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2` and `<bp>` for
`<rig>/build-perf`.

| Short name | File |
|---|---|
| `pkg` | `<pumice>/rtl/includes/pumice_pkg.sv` |
| `core` | `<pumice>/rtl/top/pumice_core.sv` |
| `ptop` | `<pumice>/rtl/top/pumice_top.sv` |
| `geared` | `<pumice>/rtl/top/pumice_top_geared.sv` |
| `rdl` | `<pumice>/rtl/macro/pumice_csr.rdl` |
| `cpkg` | `<common>/rtl/includes/mc_common_pkg.sv` |
| `char_top` | `<bp>/rtl/ddr2_char_top.sv` |
| `harness` | `<bp>/rtl/ddr2_char_harness.sv` |
| `macro` | `<rig>/ddr2_char_framework/rtl/ddr2_char_macro.sv` |
| `tcl` | `<bp>/fpga/tcl/create_project.tcl` |
| `build_tcl` | `<bp>/fpga/tcl/build_all.tcl` |
| `xdc` | `<bp>/fpga/constraints/ddr2_char_top.xdc` |
| `area_xdc` | `<bp>/fpga/constraints/ddr2_char_harness_area.xdc` |
| `char_py` | `<bp>/host/pumice_char.py` |
| `tune_py` | `<bp>/host/cell_tuning.py` |

: Table 17.1: Source files for this chapter

## `pumice_pkg`

`pumice_pkg` imports and re-exports `mc_common_pkg` (`pkg:30-31`) and adds two
enumerated types. It declares no constants. This is the difference from
granite, whose package holds the SKU's structural choices: pumice's structural
choices live in the parameter defaults of `pumice_top_geared` and in the
localparams of `pumice_core` (see "The fixed SKU").

| Type | Values | Meaning | Read by |
|---|---|---|---|
| `addr_map_scheme_e` (`pkg:42-47`) | `ROW_MAJOR` 0, `BANK_INTERLEAVE` 1, `XOR_HASH` 2, `RSVD` 3 | Address map scheme of the retired mapper. The comment at `pkg:36-40` says the live mapper does not use it | No file under `mem-ctrl-ip` or the board project |
| `odt_rule_e` (`pkg:54-59`) | `DEFAULT` 0, `JEDEC_DDR2` 1, `JEDEC_LPDDR2` 2, `OFF` 3 | On-die termination rule | No file under `mem-ctrl-ip` or the board project |

: Table 17.2: `pumice_pkg` contents

`pumice_top_geared`, `pumice_top` and the board harness import the package
(`geared:62`; `ptop:19`; `harness:26`). What they use from it is the
re-exported `mc_common_pkg`: the scheduler core codes `MC_SCHED_FRFCFS` 0 and
`MC_SCHED_BANK_PICK` 1 (`cpkg:136-137`) and the lookup codes `MC_LU_ROW_HIT` 0
and `MC_LU_N` 1 (`cpkg:225-226`).

## The builds pumice has

| Build | Top | Clock | Use | Where |
|---|---|---|---|---|
| Board SKU, 75 MHz | `ddr2_char_top` | system 75 MHz, DDR2 clock 150 MHz (DDR2-300) | The board point: smoke, soak and characterization | `tcl:165-168`; `char_top:141-146` |
| Board fallback, 66.67 MHz | `ddr2_char_top` | system 66.67 MHz, DDR2 clock 133.3 MHz | Built with `PUMICE_SYS_75=0` | `char_top:147-152` |
| Board bring-up, 50 MHz | `ddr2_char_top` | system 50 MHz, DDR2 clock 100 MHz, below the JEDEC minimum | Bring-up only | `tcl:179-182`; `char_top:129-140` |
| Timing build, 100 MHz | `ddr2_char_top` | system 100 MHz, DDR2 clock 200 MHz | Timing study, not a board point | `tcl:172-175`; `char_top:118-128` |
| Simulation, default geometry | `pumice_top_geared` and the test tops under `<pumice>/dv/tb/` | simulator | Regression | `<pumice>/dv/tests/Makefile` |
| Simulation, board geometry | same | simulator | Regression at DRAM beat 32, `DRAM_BL` 4, device x16, in its own build root | `<pumice>/dv/tests/Makefile:156-159` |
| Simulation, performance | board harness under cocotb | simulator | `make perf`: the characterization cells in simulation | `<pumice>/dv/tests/Makefile:209` |
| Lint closure | `pumice_all.f` | none | Lint of every pumice file | `<pumice>/rtl/filelists/pumice_all.f` |

: Table 17.3: pumice builds

When more than one clock variable is set the precedence is 100, then 50, then
75, then 66.67 MHz (`tcl:183-194`). There is one board SKU. The project
script refuses the research configuration that once existed beside it
(Table 17.7).

### The fixed SKU

`pumice_core` accepts one structural configuration, the record store with
the bank-pick scheduler core, and rejects the rest at elaboration
(`core:529-548`). pumice is the only controller that builds the record
store; the other controllers are taken one at a time. Table 17.4 lists the guards; Table 17.5 lists
the values the core derives by localparam whatever is passed.

| Condition that stops elaboration | Line |
|---|---|
| `SCHED_CORE` is not `MC_SCHED_BANK_PICK` | `core:530-532` |
| `HEAD_REC_STORE` is 0, or `BANK_CAM_DEPTH` is not 0, or `BANK_CAM_WR_POOL` is not 0, or `HEAD_HIT_FIRST` is 1 | `core:533-535` |
| `WR_MERGE_EN` or `RD_MERGE_EN` is 1 | `core:536-538` |
| `HAS_SNARF` is 1 | `core:539-541` |
| `NARROW_EN` is 1 | `core:542-544` |
| `RD_PER_ID` is 0, or `RD_RET_BYPASS` is 1, or `RD_RET_FALLTHRU` is 1 | `core:545-547` |

: Table 17.4: `pumice_core` elaboration guards

| Localparam | Value | Line |
|---|---|---|
| `CAM_N` | `NUM_ENTRIES` | `core:527` |
| `CAM_SRAM_N` | `N_SRAM_SLOTS` | `core:528` |
| `SCHED_CORE_EFF` | `CFG_SCHED_CORE`, `MC_SCHED_BANK_PICK`; read by the performance counters | `core:565` |
| `HR_LOOKUP` | `CAM_LOOKUP` | `core:566` |
| `CMD_DELAY_EFF` | `CMD_DELAY` when not 0, else 5 + 2 x `BURST_WORDS`; 7 on the board | `core:591` |

: Table 17.5: Knobs `pumice_core` fixes by localparam

Until the scheduler convergence (memory-controllers MC-063, 2026-12-28)
Table 17.5 also held `HR_EXACT` and six `BP_*` localparams that stood
between the settings file and the scheduler plane. They are gone: the plane
instance binds each policy parameter straight from the scheduler settings
file `<pumice>/rtl/includes/pumice_sched_cfg.svh` (`core:1093-1151`). The
file holds 57 `CFG_*` localparams (29 before MC-063; no value changed) and
is included at the head of the parameter list of `pumice_core`,
`pumice_top` and `pumice_top_geared` (`core:38`, `ptop:23`, `geared:65`).
51 settings are the plane's policy parameters: 43 are bound as
`.X(CFG_X)`, and 8 keep a core and top parameter whose default is the
setting, so a build or a test can override them (`NUM_ENTRIES`,
`CAM_LOOKUP`, `DUAL_ISSUE`, `FAST_RD_RELEASE`, `FAST_REARM_SPAN`,
`CLOSE_ON_DRAIN`, `RESTART_QUIESCE`, `RUNTIME_PICK_MODES`). The other 6
give the defaults of the core's `dir_*` and `fair_cap_i` ports and of
`REC_FAIR_AGE` (`core:340-344`, `core:382`, `core:71`). The values are
Table 8.2c of the common-ip MAS (the shared scheduler chapter); Tables 8.2d
and 8.2e there give the bindings.

`CFG_RUNTIME_POLICY_KNOBS` is 1: pumice builds the plane's knob latch, and
the pick knobs and the read priority are registers (`SCHED_KNOBS`,
`SCHED_FR_DIR`, `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP`) whose resets are
the settings. The settings file therefore fixes what the build does out of
reset, and a host can change these values at run time; a write takes
effect at the next quiet point, 512 idle cycles (chapter 16).
To change a pumice scheduler setting for a build, edit that file; pumice is
the research class reference, so a value changed there is the value scoria
and andesite are compared against
(`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py`). The file
changed no value when it was introduced, and pumice has no drift to declare. The other
controllers' files and the declared drift:
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what).

## Build hierarchy and parameter trace

The board build nests as Figure 17.1 shows: `ddr2_char_top` holds
`ddr2_char_harness` (`char_top:297-396`), which holds `ddr2_char_macro` as
`u_dut` (`harness:735-780`), which holds `pumice_top_geared` as `u_ctrl`
(`macro:544-582`), which holds `pumice_top` as `u_core` (`geared:397-445`),
which holds `pumice_csr` as `u_csr` (`ptop:348`) and `pumice_core` as `u_core`
(`ptop:436-484`). The core holds the axi4-plane `mc_axi4_plane` (`core:773-790`), the
storage-plane `mc_store_cam` (`core:860-881`), the init
plane (`core:1006-1011`), the scheduler plane (`core:1077-1152`), the training
plane (`core:1360-1368`) and the DFI plane (`core:1409-1440`). The performance
counters (`core:1505-1514`) and the ocelus plane (`core:1561-1571`) are
generate-gated.

Table 17.6 traces each parameter of the default 75 MHz board build from the
place that sets it. "geared default" means no level of the rig passes the
parameter, so the default in `pumice_top_geared` stands.

| Parameter | Board value | Set at | Notes |
|---|---|---|---|
| `HOST_AXI_DATA_WIDTH` | 64 | `char_top:239`, passed `macro:562` | Equals the core width, so the width converters are bypassed |
| `DRAM_BEAT_WIDTH` | 32 | `char_top:240` | |
| `DRAM_DEVICE_WIDTH` | 16 | `char_top:244` | The MT47H64M16 is an x16 part |
| `DFI_RATE` | 2 | `char_top:245` | Core data width 64 (`geared:131`) |
| `DRAM_BL` | 4 | `char_top:257-261` | `PUMICE_DRAM_BL` overrides |
| `ROW_WIDTH` | 13 | `char_top:37`, `:361` | |
| `COL_WIDTH` | 10 | `macro:106` | |
| `NUM_BANKS` | 8 | `macro:100` | |
| `NUM_RANKS` | 1 | `macro:99` | |
| `AXI_ID_WIDTH` | 8 | `harness:76` | |
| `AXI_ADDR_WIDTH` | 32 | `harness:71` | |
| `NUM_ENTRIES` | 16 | `harness:42` (`WR_CAM_DEPTH`), passed `macro:573` | Records per direction |
| `N_SRAM_SLOTS` | 16 | `harness:43` | |
| `RD_RET_DEPTH` | 64 | `char_top:320-324` | `PUMICE_RD_RET_DEPTH` overrides; geared default is 32 (`geared:122`) |
| `AGG_DEPTH` | 0 | `harness:138` | `PUMICE_AGG_DEPTH` overrides (`char_top:326-328`) |
| `RD_ISS_PIPE` | 0 | `harness:139` | `PUMICE_RD_ISS_PIPE` overrides (`char_top:331-333`) |
| `SCHED_CORE` | 1 (`MC_SCHED_BANK_PICK`) | `char_top:365` | A constant in the board top; any other value stops elaboration |
| `HEAD_REC_STORE` | 1 | `harness:37` | Derived from `SCHED_CORE` |
| `CAM_LOOKUP` | 1 (`MC_LU_N`) | `harness:38` | `PUMICE_CAM_LOOKUP` overrides (`char_top:372-374`) |
| `BANK_CAM_DEPTH` | 0 | `harness:39` | The board top does not pass it; any other value stops elaboration |
| `CLOSE_ON_DRAIN` | 1 | `harness:40` | |
| `DUAL_ISSUE` | 1 | `harness:41` | The row lane. `PUMICE_DUAL_ISSUE` overrides (`char_top:379-381`) |
| `WR_MERGE_EN`, `RD_MERGE_EN`, `HAS_SNARF`, `NARROW_EN`, `RUNTIME_PICK_MODES` | 0 | `harness:47-51` | |
| `RD_PER_ID` | 1 | `harness:140` | The board top does not pass it |
| `RD_RET_BYPASS`, `RD_RET_FALLTHRU` | 0 | `harness:141-142` | |
| `HAS_LPDDR2` | 0 | `char_top:348-352` | 1 only under the define `CHAR_LPDDR2` |
| `CMD_HISTORY_EN` | 0 | `harness:35` | Nonzero (simulation only) builds both command-history checkers (chapter 5) |
| `DFI_CDC_EN` | 0 | `macro:67` | The harness does not pass it; the DFI clock is the controller clock (`macro:585-586`). Geared default is 1 (`geared:83`) |
| `CSR_ADDR_W` | 12 | `harness:85`, passed `macro:581` | |
| `PUMICE_PERF_CNT` | 0 | geared default (`geared:90`) | No board bitstream carries the performance counters |
| `HAS_MON` | 0 | geared default (`geared:93`) | No ocelus plane |
| `RESTART_QUIESCE` | 0 | geared default (`geared:78`), `CFG_RESTART_QUIESCE` | |
| `FAST_RD_RELEASE` | 1 | geared default (`geared:80`), `CFG_FAST_RD_RELEASE` | |
| `FAST_REARM_SPAN` | 1 | geared default (`geared:81`), `CFG_FAST_REARM_SPAN` | |
| `REC_MAX_BURSTS` | 255 | geared default (`geared:120`) | |
| `CMD_DELAY` | 0 | geared default (`geared:128`) | Core uses 7 (`core:591`) |
| `REC_FAIR_AGE` | 2048 | core default (`core:71`), `CFG_REC_FAIR_AGE` | `mc_store_cam` `FAIR_OLD_AGE` (`core:873`) |
| `DFI_CMD_FIFO_DEPTH` | 32 | core default (`core:183`) | DFI plane command FIFO (`core:1433`) |
| DFI write-data FIFO depth | 32 | literal (`core:1432`) | |
| DFI read FIFO depth | 64 | `RD_RET_DEPTH` x `BURST_WORDS` (`core:1428`) | `BURST_WORDS` is 1 on the board (`core:248`) |

: Table 17.6: Parameter trace of the 75 MHz board build

The rig around the controller is fixed by the harness: 4 write and 4 read
engines (`char_top:340-344`), UART at 115,200 baud (`harness:58`), and the
build clock frequency reported to the host, 75,000,000 at this point
(`char_top:385-393`).

## Board build knobs

### Make variables

The area Makefile selects the build directory: `BUILD` is `perf` (pumice) or
`litedram`, default `perf` (`<rig>/Makefile:19-20`); `BOARD` defaults to
`nexys_a7_100t` (`<rig>/Makefile:30`). `build-perf/Makefile` sets the flow
name `ddr2_char`, the top `ddr2_char_top` and the filelist
`rtl/filelists/ddr2_char_harness.f` (`<bp>/Makefile:14-16`), runs the bridge
regeneration check before a build, with `REGEN_BRIDGES=1` to regenerate
(`<bp>/Makefile:40-42`), and includes the shared flow
the repo-root `make/fpga_flow.mk` (`<bp>/Makefile:44`), whose targets
are `project`, `synth`, `bitstream`, `bitstream-ila`, `sim`, `run`, `smoke`,
`utilization`, `timing`, `keep`, `clean`, `clean-build` and `clean-all`.

The project is `ddr2_char` on part `xc7a100tcsg324-1` (`tcl:11-13`). The
script always defines `USE_ASYNC_RESET` and `DDR2_CHAR_SYNTH` (`tcl:143`,
`:146`). Table 17.7 lists every variable it reads for pumice.

| Make variable | Default | What it selects | Status at the documented tree | Lines |
|---|---|---|---|---|
| `PUMICE_SYS_75` | on | 75 MHz clock plan | Live | `tcl:165-168` |
| `PUMICE_SYS_100` | off | 100 MHz clock plan | Live, timing build only | `tcl:172-175` |
| `PUMICE_SYS_50` | off | 50 MHz clock plan | Live, bring-up only | `tcl:179-182` |
| `PUMICE_DUAL_ISSUE` | unset (1) | Row lane on or off | Live | `tcl:225-230` |
| `PUMICE_RD_RET_DEPTH` | unset (64) | Read return depth | Live | `tcl:273-276` |
| `PUMICE_DRAM_BL` | unset (4) | DRAM burst length | Live | `tcl:281-284` |
| `PUMICE_AGG_DEPTH` | unset (0) | Aggregator depth | Live | `tcl:285-288` |
| `PUMICE_RD_ISS_PIPE` | unset (0) | Read issue pipeline stage | Live | `tcl:291-294` |
| `PUMICE_CAM_LOOKUP` | unset (1) | Head-record lookup code | Live | `tcl:200-205` |
| `PUMICE_RD_DBG_FIFO` | unset (0) | Harness read debug FIFO depth | Live, harness only | `tcl:251-254` |
| `CHAR_NUM_GEN` | unset (4) | Engines per direction | Live, harness only | `tcl:298-301` |
| `PUMICE_SCHED_CORE` | unset (1) | Nothing: the board top binds `SCHED_CORE` 1 (`char_top:365`) | Refused: the value 0 stops the project script with a Tcl error that names the knob; any other value is ignored | `tcl:209-217` |
| `PUMICE_RD_PER_ID` | unset (1) | Nothing: the board top does not pass `RD_PER_ID` | Refused: the value 0 stops the project script with a Tcl error; any other value is ignored | `tcl:209-217` |
| `PUMICE_RESEARCH_CFG` | unset | Nothing: the board top has no research-configuration branch | Refused: the value 1 stops the project script with a Tcl error; any other value is ignored | `tcl:209-217` |
| `PUMICE_BANK_CAM_DEPTH` | unset (0) | Nothing: the board top does not pass `BANK_CAM_DEPTH` | Refused: any value but 0 stops the project script with a Tcl error | `tcl:218-220` |
| `PUMICE_FPGA_SKU` | off | Nothing | Accepted and ignored | `tcl:234-236` |
| `PUMICE_ENHANCED` | off | Define of that name | Read only by the retired `mc_cmd_arb_frfcfs.sv:1501`, which pumice does not elaborate | `tcl:259-262` |
| `PUMICE_BANK_SCHED` | off | Define of that name | Tested by no RTL file | `tcl:265-268` |

: Table 17.7: Make variables read by the pumice project script

The four refused knobs each ask for a structure `pumice_core` rejects at
elaboration (`core:529-548`, Table 5.10). The project script stops before
synthesis with `<knob>=<value> is not buildable` and the reason
(`tcl:206-220`), and the board top has no define for any of them
(`char_top:362-374`, `:301-303`). `PUMICE_HEAD_REC` is no longer read by the
script or by the board top; setting it changes nothing.

`HAS_LPDDR2` follows the define `CHAR_LPDDR2` (`char_top:348-352`); the
project script has no variable that sets it. The LPDDR2 paths are simulated
only; board work on them waits for an LPDDR board.

Implementation is steered by three more variables in `build_all.tcl`:
`SYNTH_FLATTEN`, default `rebuilt` (`build_tcl:34`); `PLACE_DIRECTIVE`,
default `AltSpreadLogic_high` (`build_tcl:58`); `ROUTE_DIRECTIVE`, default
`Explore` (`build_tcl:63`). Physical optimization runs `AggressiveExplore`
after placement and after routing (`build_tcl:61-62`, `:66-67`). The project
uses "Vivado Synthesis Defaults" and the `Performance_Explore` implementation
strategy (`tcl:344-348`).

### Clock points

| Define | System clock | DDR2 clock | DDR2 rate | Lines |
|---|---|---|---|---|
| `PUMICE_SYS_75` | 75 MHz | 150 MHz | DDR2-300 | `char_top:141-146` |
| none | 66.67 MHz | 133.3 MHz | DDR2-266 | `char_top:147-152` |
| `PUMICE_SYS_50` | 50 MHz | 100 MHz | DDR2-200 | `char_top:129-140` |
| `PUMICE_SYS_100` | 100 MHz | 200 MHz | DDR2-400 | `char_top:118-128` |

: Table 17.8: Clock points of the board top

One MMCM makes every clock from the 100 MHz board oscillator
(`char_top:154-176`); the reference for the input delay control is 200 MHz at
every point. The controller, the engines and the register port all run on the
system clock (`char_top:198-199`; `harness:784-787`).

## Host run-time settings

The host program writes the pumice CSRs by name over the UART before each
cell. Table 17.9 lists the environment variables that change what it writes;
unset, each takes the default shown.

| Variable | Default | What it programs | Lines |
|---|---|---|---|
| `PUMICE_MC_CLK_HZ` | the bitstream's build clock, read back from the harness | Clock used to convert JEDEC times to cycles | `char_py:554-560` |
| `TEST_JEDEC_TIMINGS` | on | JEDEC timing registers for the part | `char_py:542` |
| `TEST_T_PHY_WRLAT` | 1 | PHY write latency | `char_py:429` |
| `TEST_T_RDDATA_EN` | 1 | Read-data enable time | `char_py:440` |
| `TEST_RDDATA_DELAY` | read-data enable plus 1 at 75 MHz, plus 0 at 100 MHz | Harness read-data delay | `char_py:466-471` |
| `TEST_CMD_DELAY` | 1 | Harness DFI command delay | `char_py:476` |
| `TEST_WR_HIGH_WM`, `TEST_WR_LOW_WM` | 2, 1 | `SCHED_WR_WM` watermarks | `char_py:412-413` |
| `TEST_WR_BATCH_MAX` | unset (reset value 16) | `SCHED_WR_WM.wr_batch_max` | `char_py:533-534` |
| `TEST_DUAL_ISSUE`, `TEST_ROW_PHASE` | lane on, 1 | Row lane enable and phase | `char_py:488-498` |
| `TEST_FAST_RD` | on | Fast read release | `char_py:503` |
| `TEST_FAST_REARM` | unset (register reset value stands) | Fast re-arm rule: 0 idle-run, 1 span | `char_py:507-508` |
| `TEST_DIR_STARVE` | unset | `SCHED_DIR_STARVE.starve` | `char_py:524-525` |
| `TEST_WR_STARVE`, `TEST_WR_BURST` | unset (512, 128 are written) | `SCHED_DIR_RP.wr_starve`, `wr_burst` | `char_py:526-529`, `char_py:699-701` |
| `TEST_READ_PRIORITY` | unset (the register reset, read priority on pumice) | `SCHED_POLICY.dir_mode`: 1 forces read priority, 0 the symmetric register, on every config of a run. Taken at the next quiet point | `char_py:509-519`, `char_py:699` |
| `TEST_REF_ALIGN` | unset | Refresh alignment | `char_py:2613` |
| `CHAR_SEED` | unset | Engine seed | `char_py:227` |
| `CHAR_CONFIGS`, `CHAR_FAMILIES`, `CHAR_THREADS`, `CHAR_CELLS` | unset | Which presets and cells run | `char_py:3048-3069` |
| `TEST_CELL_TUNE` | on | 0 turns every per-cell table off | `tune_py:140-143` |
| `TEST_HASH_TUNE` | on | 0 turns only the per-cell hash off | `tune_py:140-143` |

: Table 17.9: Host run-time settings

The presets are the entries of the host's `CONFIGS` table, which starts at
`char_py:738`. This chapter refers to four of them: `defaults`,
`close_page`, `bank_interleave` and `open_page` (`char_py:750-764`).

### Per-cell tuning

Reset values stay generic; the host programs each cell's best setting
(`tune_py:30-38`, memory-controllers MC-054, 2026-12-21). pumice has one
per-cell table, the address hash: it is in `HASH_CONTROLLERS` (`tune_py:96`)
and not in `TUNED_CONTROLLERS` (`tune_py:55`), so it has no per-cell direction
mode: pumice has the `SCHED_POLICY.dir_mode` field since MC-063 and runs every
cell at its reset, read priority. `ADDR_MAP.hash_en` is written 1, with hash seed 0 (`tune_py:107`), on 12
cells: the sequential scenarios `col_major_bl4`, `col_major_bl8`,
`col_major_bl16` and `col_major_bl8_multiid`, each under the presets
`defaults`, `open_page` and `close_page` (`tune_py:100-102`). On every other
cell the host writes `hash_en` 0 (`char_py:416-421`).

## Constraints

The board constraint file sets the 10 ns clock on the oscillator pin
(`xdc:23`), false paths on the reset, UART, LED and display pins, and a 0.2 ns
setup uncertainty on the system clock (`xdc:337`). The uncertainty is the
Micro Architect's timing rule of 2026-11-08: placement moves the worst slack
by about 0.2 ns between runs, so a build must close with that margin
(`xdc:326-336`). No Pblock is active (`xdc:236-257`).

A second file, synthesis only, sets the `AREA_OPTIMIZED` block strategy on the
engines, the harness CSR and the two debug memories (`area_xdc:35-41`). The
controller `u_dut/u_ctrl` keeps the default strategy.

### False paths on configuration CSRs

Configuration fields are written once before traffic, so the path from each
field flop is cut rather than registered around (`xdc:312-313`). The
three registers MC-063 added to pumice are in the pattern: the knob latch
takes them only at a quiet point, so they are never live under traffic
(`xdc:307-310`). Table 17.10
checks every name in the pattern against the CSR map and against the
generated register block, which holds a field flop only for a register with a
writable field.

| Name in the pattern | In the CSR map | Holds field flops | Result |
|---|---|---|---|
| `TIMINGS_*` (6 registers) | `rdl:183-234`, 0x010 to 0x01C, 0x054, 0x078 | yes | cut |
| `DFI_PHASE` | `rdl:276`, 0x060 | yes | cut |
| `PHY_TIMING` | `rdl:306`, 0x064 | yes | cut |
| `REFRESH_TUNING` | `rdl:420`, 0x048 | yes | cut |
| `ADDR_MAP` | `rdl:477`, 0x04C | yes | cut |
| `INIT_TUNING` | `rdl:488`, 0x050 | yes | cut |
| `INIT_TIMING0`, `INIT_TIMING1` | `rdl:498`, `:510`, 0x058, 0x05C | yes | cut |
| `CAL_ZQ_INTERVAL`, `CAL_ZQ_TIMING`, `CAL_TRAIN_TIMING` | `rdl:566-584`, 0x0A4 to 0x0AC | yes | cut |
| `SCHED_POLICY` | `rdl:684`, 0x068 | yes | cut |
| `SCHED_WR_WM` | `rdl:691`, 0x06C | yes | cut |
| `SCHED_DIR_RP`, `SCHED_KNOBS`, `SCHED_FR_DIR` | `rdl:958`, `:978`, `:984`, 0x194, 0x1A0, 0x1A4 | yes | cut |
| `SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` | `rdl:992`, `:941`, `:945`, 0x1AC, 0x1D0, 0x1D4 | yes | cut |
| `AGG` | `rdl:1270`, 0x07C | yes | cut |
| `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG` | `rdl:695`, `:699`, 0x070, 0x074 | yes | cut |
| `REF_CTRL`, `REF_TIMING_PB` | `rdl:751`, `:761`, 0x140, 0x144 | yes | cut |
| `MR0` to `MR3` | `rdl:324-351`, 0x020 to 0x02C | yes | cut |
| `LP_MR1_OP` to `LP_MR3_OP` | `rdl:1094-1110`, from 0x180 | yes | cut |
| `MON_LATENCY_THRESH`, `MON_ROUTE`, `MON_CORE_EV` | `rdl:1021-1039` | yes | cut |
| `MON_BASE_ADDR`, `MON_LIMIT_ADDR`, `MON_ERR_BASE_ADDR`, `MON_ERR_LIMIT_ADDR` | `rdl:1041-1044`, from 0x210 | yes | cut |

: Table 17.10: Configuration CSR false paths checked against the CSR map

Every name exists and every name holds a field flop. `SCHED_TUNING` (0x040,
`rdl:398`) is not in the pattern: it is one read-only reserved field with no
flop. A separate line cuts `ADDR_MAP.bank_lsb` by field name (`xdc:262`); the register is already in
the pattern.

The file states which registers stay timed on purpose: `CTRL`, `CAL_CTRL`,
`MON_CTRL`, `MON_WATERMARK` and every status register (`xdc:302-305`). Three
more registers hold writable flops and are not in the pattern, so they are
timed as well: `PASR_BANK_MASK_RANK0` (0x030), `PASR_SEG_MASK_RANK0` (0x034)
and `PERF_CTRL` (0x300).

The harness has its own list: seven harness CSR registers are cut by flop
name (`xdc:322-323`).

## Runtime CSRs against build parameters

| Choice | Build parameter | Run-time register | Board build |
|---|---|---|---|
| Row lane | `DUAL_ISSUE` builds it | `SCHED_POLICY.dual_issue`; host enables it per run | Built, on |
| Fast read release | `FAST_RD_RELEASE` builds it | `SCHED_POLICY.fast_rd_release`; host enables it per run | Built, on |
| Read priority | `CFG_HAS_RD_PRIO` builds the register; `CFG_RD_PRIO_EN`, `CFG_WR_STARVE`, `CFG_WR_BURST` are the resets | `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP` (through the knob latch) | Built, on (reset) |
| Pick knobs | `CFG_RUNTIME_POLICY_KNOBS` builds the knob latch; the `CFG_*` of each knob is its reset | `SCHED_KNOBS`, `SCHED_FR_DIR` (through the knob latch) | Built; left at reset |
| Aggregator | `AGG_DEPTH` builds it | `AGG` (0x07C) | Not built; `AGG` inert |
| Address hash | none | `ADDR_MAP.hash_en` | Per cell |
| Page policy | none | `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG` | Per preset |
| JEDEC timings | none | `TIMINGS_*` | Per build clock |
| Performance counters | `PUMICE_PERF_CNT` builds them; `PERF_INFO.built` reports it (`ptop:246`) | `PERF_CTRL` | Not built |
| Bus monitors | `HAS_MON` builds the ocelus plane | `MON_*` | Not built |
| LPDDR2 calibration | `HAS_LPDDR2` | `CAL_*`, `LP_MR*_OP` | Not built |

: Table 17.11: Run-time registers and the build parameters behind them

## Filelists

| Filelist | Contents | Lines |
|---|---|---|
| `<pumice>/rtl/filelists/top/pumice_core.f` | Include paths, reset macros, `mc_common_pkg.f`, `pumice_pkg.sv`; shared primitives; the six plane filelists; `mc_perf_counters.f`; `pumice_core.sv` | `:2-6`, `:8-19`, `:22-27`, `:29`, `:31` |
| `<pumice>/rtl/filelists/top/pumice_top.f` | The same closure, the CSR filelist, `pumice_core.sv`, `pumice_top.sv` | `:31-35` |
| `<pumice>/rtl/filelists/top/pumice_top_geared.f` | `pumice_top.f`, the four width converter files, `pumice_top_geared.sv` | `:11`, `:14-17`, `:20` |
| `<pumice>/rtl/filelists/pumice_csr.f` | The generated `pumice_csr_pkg.sv` and `pumice_csr.sv` | `:8-12` |
| `<pumice>/rtl/filelists/pumice_all.f` | Lint closure: CSR, nine shared block filelists, six planes, the three tops | `:16-43` |
| `<bp>/rtl/filelists/ddr2_char_harness.f` | UART bridge, AXI-Lite bridge, `ddr2_char_macro.f` (which pulls the controller), DFI adapters, harness, board top | whole file |

: Table 17.12: Filelists

`mc_perf_counters.f` is listed unconditionally; the instance is
generate-gated by `PUMICE_PERF_CNT` (`pumice_core.f:29`; `core:1505-1514`).
For synthesis the project script drops the simulator stubs and adds the
generated `a7ddrphy` netlist (`tcl:96-113`).

## Verification suites

pumice has two suites, as every controller has since MC-063: a macro suite
(`research-ip/pumice-ddr2-lpddr2/dv/tests/macro/`) on the store and the
scheduler plane, and a top suite (`dv/tests/top/`) on `pumice_core`,
`pumice_top` and `pumice_top_geared`. Results are at the func level, from a
clean build, on 2026-12-28.

| Test file | What it checks |
|---|---|
| `test_pumice_store_sched_planes.py` | The controller's store (`mc_store_cam` or `mc_store_bank_fifo`) feeding `mc_scheduler_plane`, bound as the core binds it, on the shared bench `common-ip/dv/rtl/mc_store_sched_planes_tb_top.sv` with `common-ip/dv/tbclasses/mc_store_sched_planes_tb.py`. Checkers: once (every burst pushed is issued exactly once), order (the order the store promises), timing (the command stream against the JEDEC timing checker), starve (no burst waits past the starvation bound). pumice's store is `mc_store_cam`, at its DDR2 point |
| `test_pumice_sched_binding.py` | Pure Python. The instance binds every policy parameter of the plane from the settings file, the file includes the settings file, and the shared bench builds this controller's store and plane with the core's values. |
| `test_pumice_csr_map.py` | Pure Python. The scheduler register block in the generated map: offsets, fields, bits and resets against the block's table and the settings file; unbuilt registers absent and their offsets empty. |
| `test_pumice_cmd_stream_checker.py` | Pure Python, no RTL. The JEDEC command-stream checker itself: each rule fires on a stream that breaks it and stays silent on a stream that does not |

: Table 17.13: pumice macro suite. Result: 82 passed

Two common-ip tests cover every controller, pumice included:
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` (the same
setting names in every settings file, the declared drift, the binding form
and the register resets against the files) and
`test_mc_store_sched_planes_faults.py` (9 injected bench faults per
controller, each must be reported by the checker named for it). The
common-ip macro suite result is 252 passed, 1 skipped, 6 expected failures.

| Test file | What it checks |
|---|---|
| `test_pumice_core.py` | End-to-end smoke of `pumice_core` on two clocks: a write burst then a read burst to the same address through a DFI memory model |
| `test_pumice_core_dfi.py` | `pumice_core` against the strict DFI slave PHY and golden memory model: multi-burst, multi-bank and multi-row writes then reads, fixed-open page mode, refresh credit and collision, head records, scheduling order, close |
| `test_pumice_core_bankprep.py` | Bank preparation on bank-interleaved rows: the next bank's ACT is issued under the current bank's column run (TASK-045) |
| `test_pumice_core_b_order.py` | Write responses of one AXI id return in AW order across banks (BUG-034) |
| `test_pumice_core_elab_guards.py` | Verilator lint, no simulation: every parameter value that asks for a retired path stops elaboration with its own message |
| `test_pumice_core_fast_rearm.py` | How soon the fast read release re-arms behind a write phase (BUG-009) |
| `test_pumice_core_rec_cap.py` | The record length cap `REC_MAX_BURSTS`: every legal AXI burst still works when longer bursts are cut into more records |
| `test_pumice_core_rec_gate.py` | The read same-id issue gate against the streak batch and the row-hit lane; two directed reproductions |
| `test_pumice_core_sid_chain.py` | Same-id read chains of one-burst records on an interleaved address map |
| `test_pumice_core_streak_lane.py` | The streak cap's block reaches the lookup lanes |
| `test_pumice_close_drain.py` | Close on drain on the command stream; an auto-precharge rides only a record's last burst |
| `test_pumice_dir_drain.py` | The adaptive switch's write drain does not undo a starvation turn (ISSUE-020) |
| `test_pumice_init_demand_gate.py` | No demand command fires while init is not done (BUG-016) |
| `test_pumice_lpddr2_dq_cal.py` | LPDDR2 DQ calibration on the bank-pick core (BUG-015, BUG-017) |
| `test_pumice_restart_quiesce.py` | The quiescing run-time restart, built with `RESTART_QUIESCE` 1 |
| `test_pumice_config_sweep.py` | Pairwise covering array over the run-time mode selectors crossed with hazard axes |
| `test_pumice_top.py` | The top-level suite of `pumice_top`: configuration by register name, traffic through the AXI4 BFMs with timing profiles, reads checked against expected payloads |
| `test_pumice_top_csr.py` | `pumice_top` programmed through the register interface; the tRTW floor, the per-bank counts, and the scheduler register block: `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP`, `SCHED_KNOBS` and `SCHED_FR_DIR` reset to the value at the core's port, a write reads back and reaches the port, the knob latch takes it at a quiet point, and traffic runs on the re-programmed values |
| `test_pumice_top_agg.py` | The aggregation CAM through `pumice_top`, built with `AGG_DEPTH` above 0 |
| `test_pumice_top_unaligned.py` | Host bursts that start on a beat inside a DRAM burst |
| `test_pumice_top_perf.py` | The `PERF_*` counters, built with `PUMICE_PERF_CNT` 1, against what the bench measures from the DFI pins |
| `test_pumice_top_geared.py` | `pumice_top_geared`: a host-width write round-trips through host-width reads, with the host narrower than, wider than and equal to the core width. The file has no docstring; this line is from its header comment |
| `test_pumice_ocelus.py` | The Ocelus plane, built with `HAS_MON` 1, at `pumice_top_geared`: the `MON_*` registers and the packet writes into two memory windows |

: Table 17.14: pumice top suite. Result: 311 passed, 4 skipped, 0 failed

The result is from clean at the func level on 2026-12-28.

## Open questions and stale comments

- `PUMICE_BANK_SCHED`, `PUMICE_ENHANCED` and `PUMICE_FPGA_SKU` are
  accepted by the project script and change nothing in a pumice build
  (Table 17.7). `PUMICE_HEAD_REC` and `PUMICE_HEAD_REC_EXACT` are read by
  nothing: neither name is in the project script or the board top any more
  (`PUMICE_HEAD_REC_EXACT` was removed from both on 2026-12-28).
- The two `PASR` masks hold writable flops that drive nothing and are
  timed. Whether that is intended is not stated in the file.
- Both `pumice_pkg` types are unused. The comment at `pkg:36-40` says the
  address-map enum is kept because retired modules still reference it and
  points at `rtl/fub/addr_mapper.sv`; no file under `mem-ctrl-ip` or the
  board project references either type, and pumice's `rtl/fub/` holds no
  file.
- `geared:85-88` and `geared:91` say `PUMICE_RESEARCH_CFG=1` builds the
  research value of each parameter. The project script refuses that knob
  (`tcl:209-217`) and the board top has no branch for it.
- `harness:44-46` says the merge parameters default on and the board top
  turns them off under `PUMICE_FPGA_SKU`; the defaults at `harness:47-51`
  are 0 and the board top passes none of them. `harness:763-768`
  describes a 4-entry reorder depth beside `WR_CAM_DEPTH` 16.
- `char_top:103-117` calls 66.67 MHz the default; the project script turns
  `PUMICE_SYS_75` on by default (`tcl:165-168`).
- `ddr2_char_macro` declares `RD_CAM_DEPTH` (`macro:116`), `W_BUF_DEPTH`
  (`macro:128`) and `PAGE_POLICY` (`macro:151`) and does not pass them to the
  controller. Each name appears in the macro only on its declaration line,
  so all three are unused.
- `char_top:236-237` says `DFI_PHASE.gear_ratio` resets to 2 and the host
  writes 1. The field is read-only and driven from `DFI_RATE` since the
  ruling of 2026-12-17 (`rdl:249-255`), so the host write does nothing. The
  same register comment says the Nexys A7 PHY has 4 phases and the field
  reads 2; the board top builds `DFI_RATE` 2 (`char_top:245`), for which the
  field reads 1.
- `pumice_all.f:11-13` says `rtl/OLD/` is deliberately not referenced.
  pumice's `rtl/` has no `OLD` directory.
- `pumice_csr.f:5-6` gives a raw `peakrdl regblock` command. The repository
  rule is `bin/peakrdl_generate.py` with an explicit output directory.
- `pumice_core` declares `WR_B_AW_ORDER` (`core:109`) and does not read
  it.
