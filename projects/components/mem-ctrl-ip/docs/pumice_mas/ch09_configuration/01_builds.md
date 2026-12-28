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
(`core:605-624`). pumice is the only controller that builds the record
store; the other controllers are taken one at a time. Table 17.4 lists the guards; Table 17.5 lists
the knobs the core forces by localparam whatever is passed.

| Condition that stops elaboration | Line |
|---|---|
| `SCHED_CORE` is not `MC_SCHED_BANK_PICK` | `core:606-608` |
| `HEAD_REC_STORE` is 0, or `BANK_CAM_DEPTH` is not 0, or `BANK_CAM_WR_POOL` is not 0, or `HEAD_HIT_FIRST` is 1 | `core:609-611` |
| `WR_MERGE_EN` or `RD_MERGE_EN` is 1 | `core:612-614` |
| `HAS_SNARF` is 1 | `core:615-617` |
| `NARROW_EN` is 1 | `core:618-620` |
| `RD_PER_ID` is 0, or `RD_RET_BYPASS` is 1, or `RD_RET_FALLTHRU` is 1 | `core:621-623` |

: Table 17.4: `pumice_core` elaboration guards

| Localparam | Value | Line |
|---|---|---|
| `CAM_N` | `NUM_ENTRIES` | `core:603` |
| `CAM_SRAM_N` | `N_SRAM_SLOTS` | `core:604` |
| `SCHED_CORE_EFF` | `MC_SCHED_BANK_PICK` | `core:634` |
| `HR_EXACT` | 1 | `core:635` |
| `HR_LOOKUP` | `CAM_LOOKUP` | `core:636` |
| `BP_AP_DRAIN_ARMED` | `CFG_BANK_AP_DRAIN_ARMED`, 1 | `core:637` |
| `BP_DRAIN_CLOSE_ARMED` | `CFG_BANK_DRAIN_CLOSE_ARMED`, 1 | `core:640` |
| `BP_AP_SIBLING_HOLD` | `CFG_BANK_AP_SIBLING_HOLD`, 1 | `core:641` |
| `BP_ROW_FIRE_STALE` | `CFG_BANK_ROW_FIRE_STALE`, 1 | `core:642` |
| `BP_RD_PRIO` | `CFG_HAS_RD_PRIO`, 1 | `core:643` |
| `BP_DIR_ADAPT` | `CFG_DIR_ADAPT`, 1 | `core:647` |
| `CMD_DELAY_EFF` | `CMD_DELAY` when not 0, else 5 + 2 x `BURST_WORDS`; 7 on the board | `core:672` |

: Table 17.5: Knobs `pumice_core` fixes by localparam

The six `BP_*` values, and the scheduler defaults of the core and the tops
(`NUM_ENTRIES`, `DUAL_ISSUE`, `CLOSE_ON_DRAIN`, `FAST_RD_RELEASE`,
`FAST_REARM_SPAN`, `RESTART_QUIESCE`, `REC_FAIR_AGE`, `PP_OPEN_DRAIN_ARM`,
`BANK_DIR_OWNS_ROWS`, `BANK_DIR_HOLD_IDLE`, `BANK_WR_STARVE`,
`BANK_WR_BURST`), are read from the scheduler settings file
`<pumice>/rtl/includes/pumice_sched_cfg.svh`: 29 `CFG_*` localparams,
included at the head of the parameter list of `pumice_core`, `pumice_top`
and `pumice_top_geared` (`core:38`, `ptop:23`, `geared:65`). The core also
passes `CFG_DEMAND_PIPE`, `CFG_LANE_AGED`, `CFG_PRE_COURTESY_AGED`,
`CFG_BANK_TW` and `CFG_BANK_EVT_REG` to the scheduler plane
(`core:1153-1157`), drives `sched_rd_prio_en_i` with
`BP_RD_PRIO && CFG_RD_PRIO_EN` (`core:1338`), and takes the defaults of its
`dir_*` and `fair_cap_i` ports from the file (`core:445-449`, `core:487`).
To change a pumice scheduler setting for a build, edit that file; pumice is
the research class reference, so a value changed there is the value scoria
and andesite are compared against
(`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py`). The file
changed no value when it was introduced (2026-12-28). The other
controllers' files and the declared drift:
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what).

## Build hierarchy and parameter trace

The board build nests as Figure 17.1 shows: `ddr2_char_top` holds
`ddr2_char_harness` (`char_top:297-399`), which holds `ddr2_char_macro` as
`u_dut` (`harness:736-782`), which holds `pumice_top_geared` as `u_ctrl`
(`macro:545-584`), which holds `pumice_top` as `u_core` (`geared:398-447`),
which holds `pumice_csr` as `u_csr` (`ptop:349`) and `pumice_core` as `u_core`
(`ptop:437-486`). The core holds the axi4-plane `mc_axi4_plane` (`core:854-871`), the
storage-plane `mc_store_cam` (`core:941-962`), the init
plane (`core:1087-1092`), the scheduler plane (`core:1129-1183`), the training
plane (`core:1390-1398`) and the DFI plane (`core:1439-1470`). The performance
counters (`core:1535-1544`) and the ocelus plane (`core:1591-1601`) are
generate-gated.

Table 17.6 traces each parameter of the default 75 MHz board build from the
place that sets it. "geared default" means no level of the rig passes the
parameter, so the default in `pumice_top_geared` stands.

| Parameter | Board value | Set at | Notes |
|---|---|---|---|
| `HOST_AXI_DATA_WIDTH` | 64 | `char_top:239`, passed `macro:564` | Equals the core width, so the width converters are bypassed |
| `DRAM_BEAT_WIDTH` | 32 | `char_top:240` | |
| `DRAM_DEVICE_WIDTH` | 16 | `char_top:244` | The MT47H64M16 is an x16 part |
| `DFI_RATE` | 2 | `char_top:245` | Core data width 64 (`geared:132`) |
| `DRAM_BL` | 4 | `char_top:257-261` | `PUMICE_DRAM_BL` overrides |
| `ROW_WIDTH` | 13 | `char_top:37`, `:361` | |
| `COL_WIDTH` | 10 | `macro:107` | |
| `NUM_BANKS` | 8 | `macro:101` | |
| `NUM_RANKS` | 1 | `macro:100` | |
| `AXI_ID_WIDTH` | 8 | `harness:77` | |
| `AXI_ADDR_WIDTH` | 32 | `harness:72` | |
| `NUM_ENTRIES` | 16 | `harness:43` (`WR_CAM_DEPTH`), passed `macro:575` | Records per direction |
| `N_SRAM_SLOTS` | 16 | `harness:44` | |
| `RD_RET_DEPTH` | 64 | `char_top:320-324` | `PUMICE_RD_RET_DEPTH` overrides; geared default is 32 (`geared:123`) |
| `AGG_DEPTH` | 0 | `harness:139` | `PUMICE_AGG_DEPTH` overrides (`char_top:326-328`) |
| `RD_ISS_PIPE` | 0 | `harness:140` | `PUMICE_RD_ISS_PIPE` overrides (`char_top:331-333`) |
| `SCHED_CORE` | 1 (`MC_SCHED_BANK_PICK`) | `char_top:365` | A constant in the board top; any other value stops elaboration |
| `HEAD_REC_STORE` | 1 | `harness:37` | Derived from `SCHED_CORE` |
| `CAM_LOOKUP` | 1 (`MC_LU_N`) | `harness:39` | `PUMICE_CAM_LOOKUP` overrides (`char_top:375-377`) |
| `BANK_CAM_DEPTH` | 0 | `harness:40` | The board top does not pass it; any other value stops elaboration |
| `CLOSE_ON_DRAIN` | 1 | `harness:41` | |
| `DUAL_ISSUE` | 1 | `harness:42` | The row lane. `PUMICE_DUAL_ISSUE` overrides (`char_top:382-384`) |
| `WR_MERGE_EN`, `RD_MERGE_EN`, `HAS_SNARF`, `NARROW_EN`, `RUNTIME_PICK_MODES` | 0 | `harness:48-52` | |
| `RD_PER_ID` | 1 | `harness:141` | The board top does not pass it |
| `RD_RET_BYPASS`, `RD_RET_FALLTHRU` | 0 | `harness:142-143` | |
| `HAS_LPDDR2` | 0 | `char_top:348-352` | 1 only under the define `CHAR_LPDDR2` |
| `CMD_HISTORY_EN` | 0 | `harness:35` | Nonzero (simulation only) builds both command-history checkers (chapter 5) |
| `DFI_CDC_EN` | 0 | `macro:68` | The harness does not pass it; the DFI clock is the controller clock (`macro:587-588`). Geared default is 1 (`geared:84`) |
| `CSR_ADDR_W` | 12 | `harness:86`, passed `macro:583` | |
| `PUMICE_PERF_CNT` | 0 | geared default (`geared:91`) | No board bitstream carries the performance counters |
| `HAS_MON` | 0 | geared default (`geared:94`) | No ocelus plane |
| `RESTART_QUIESCE` | 0 | geared default (`geared:79`), `CFG_RESTART_QUIESCE` | |
| `FAST_RD_RELEASE` | 1 | geared default (`geared:81`), `CFG_FAST_RD_RELEASE` | |
| `FAST_REARM_SPAN` | 1 | geared default (`geared:82`), `CFG_FAST_REARM_SPAN` | |
| `REC_MAX_BURSTS` | 255 | geared default (`geared:121`) | |
| `CMD_DELAY` | 0 | geared default (`geared:129`) | Core uses 7 (`core:672`) |
| `REC_FAIR_AGE` | 2048 | core default (`core:71`), `CFG_REC_FAIR_AGE` | `mc_store_cam` `FAIR_OLD_AGE` (`core:954`) |
| `DFI_CMD_FIFO_DEPTH` | 32 | core default (`core:210`) | DFI plane command FIFO (`core:1463`) |
| DFI write-data FIFO depth | 32 | literal (`core:1462`) | |
| DFI read FIFO depth | 64 | `RD_RET_DEPTH` x `BURST_WORDS` (`core:1458`) | `BURST_WORDS` is 1 on the board (`core:353`) |

: Table 17.6: Parameter trace of the 75 MHz board build

The rig around the controller is fixed by the harness: 4 write and 4 read
engines (`char_top:340-344`), UART at 115,200 baud (`harness:59`), and the
build clock frequency reported to the host, 75,000,000 at this point
(`char_top:388-396`).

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
| `PUMICE_HEAD_REC_EXACT` | unset (0) | Exact head records | No effect: the core forces `HR_EXACT` 1 (`core:635`) | `tcl:200-205` |
| `PUMICE_SCHED_CORE` | unset (1) | Nothing: the board top binds `SCHED_CORE` 1 (`char_top:365`) | Refused: the value 0 stops the project script with a Tcl error that names the knob; any other value is ignored | `tcl:209-217` |
| `PUMICE_RD_PER_ID` | unset (1) | Nothing: the board top does not pass `RD_PER_ID` | Refused: the value 0 stops the project script with a Tcl error; any other value is ignored | `tcl:209-217` |
| `PUMICE_RESEARCH_CFG` | unset | Nothing: the board top has no research-configuration branch | Refused: the value 1 stops the project script with a Tcl error; any other value is ignored | `tcl:209-217` |
| `PUMICE_BANK_CAM_DEPTH` | unset (0) | Nothing: the board top does not pass `BANK_CAM_DEPTH` | Refused: any value but 0 stops the project script with a Tcl error | `tcl:218-220` |
| `PUMICE_FPGA_SKU` | off | Nothing | Accepted and ignored | `tcl:234-236` |
| `PUMICE_ENHANCED` | off | Define of that name | Read only by the retired `mc_cmd_arb_frfcfs.sv:1501`, which pumice does not elaborate | `tcl:259-262` |
| `PUMICE_BANK_SCHED` | off | Define of that name | Tested by no RTL file | `tcl:265-268` |

: Table 17.7: Make variables read by the pumice project script

The four refused knobs each ask for a structure `pumice_core` rejects at
elaboration (`core:605-624`, Table 5.10). The project script stops before
synthesis with `<knob>=<value> is not buildable` and the reason
(`tcl:206-220`), and the board top has no define for any of them
(`char_top:362-377`, `:385-387`). `PUMICE_HEAD_REC` is no longer read by the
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
system clock (`char_top:198-199`; `harness:786-789`).

## Host run-time settings

The host program writes the pumice CSRs by name over the UART before each
cell. Table 17.9 lists the environment variables that change what it writes;
unset, each takes the default shown.

| Variable | Default | What it programs | Lines |
|---|---|---|---|
| `PUMICE_MC_CLK_HZ` | the bitstream's build clock, read back from the harness | Clock used to convert JEDEC times to cycles | `char_py:551-557` |
| `TEST_JEDEC_TIMINGS` | on | JEDEC timing registers for the part | `char_py:539` |
| `TEST_T_PHY_WRLAT` | 1 | PHY write latency | `char_py:429` |
| `TEST_T_RDDATA_EN` | 1 | Read-data enable time | `char_py:440` |
| `TEST_RDDATA_DELAY` | read-data enable plus 1 at 75 MHz, plus 0 at 100 MHz | Harness read-data delay | `char_py:466-471` |
| `TEST_CMD_DELAY` | 1 | Harness DFI command delay | `char_py:476` |
| `TEST_WR_HIGH_WM`, `TEST_WR_LOW_WM` | 2, 1 | `SCHED_WR_WM` watermarks | `char_py:412-413` |
| `TEST_WR_BATCH_MAX` | unset (reset value 16) | `SCHED_WR_WM.wr_batch_max` | `char_py:530-531` |
| `TEST_DUAL_ISSUE`, `TEST_ROW_PHASE` | lane on, 1 | Row lane enable and phase | `char_py:488-498` |
| `TEST_FAST_RD` | on | Fast read release | `char_py:503` |
| `TEST_FAST_REARM` | unset (register reset value stands) | Fast re-arm rule: 0 idle-run, 1 span | `char_py:507-508` |
| `TEST_DIR_STARVE` | unset | `SCHED_DIR_STARVE.starve` | `char_py:521-522` |
| `TEST_WR_STARVE`, `TEST_WR_BURST` | unset | Write starvation and burst limits | `char_py:523-526` |
| `TEST_READ_PRIORITY` | unset | Nothing on pumice (granite only) | `char_py:516` |
| `TEST_REF_ALIGN` | unset | Refresh alignment | `char_py:2610` |
| `CHAR_SEED` | unset | Engine seed | `char_py:227` |
| `CHAR_CONFIGS`, `CHAR_FAMILIES`, `CHAR_THREADS`, `CHAR_CELLS` | unset | Which presets and cells run | `char_py:3045-3066` |
| `TEST_CELL_TUNE` | on | 0 turns every per-cell table off | `tune_py:139-142` |
| `TEST_HASH_TUNE` | on | 0 turns only the per-cell hash off | `tune_py:139-142` |

: Table 17.9: Host run-time settings

The presets are the entries of the host's `CONFIGS` table, which starts at
`char_py:735`. This chapter refers to four of them: `defaults`,
`close_page`, `bank_interleave` and `open_page` (`char_py:747-761`).

### Per-cell tuning

Reset values stay generic; the host programs each cell's best setting
(`tune_py:30-38`, memory-controllers MC-054, 2026-12-21). pumice has one
per-cell table, the address hash: it is in `HASH_CONTROLLERS` (`tune_py:95`)
and not in `TUNED_CONTROLLERS` (`tune_py:54`), so it has no per-cell direction
mode. `ADDR_MAP.hash_en` is written 1, with hash seed 0 (`tune_py:106`), on 12
cells: the sequential scenarios `col_major_bl4`, `col_major_bl8`,
`col_major_bl16` and `col_major_bl8_multiid`, each under the presets
`defaults`, `open_page` and `close_page` (`tune_py:99-101`). On every other
cell the host writes `hash_en` 0 (`char_py:416-421`).

## Constraints

The board constraint file sets the 10 ns clock on the oscillator pin
(`xdc:23`), false paths on the reset, UART, LED and display pins, and a 0.2 ns
setup uncertainty on the system clock (`xdc:332`). The uncertainty is the
Micro Architect's timing rule of 2026-11-08: placement moves the worst slack
by about 0.2 ns between runs, so a build must close with that margin
(`xdc:321-331`). No Pblock is active (`xdc:236-257`).

A second file, synthesis only, sets the `AREA_OPTIMIZED` block strategy on the
engines, the harness CSR and the two debug memories (`area_xdc:35-41`). The
controller `u_dut/u_ctrl` keeps the default strategy.

### False paths on configuration CSRs

Configuration fields are written once before traffic, so the path from each
field flop is cut rather than registered around (`xdc:307-308`). Table 17.10
checks every name in the pattern against the CSR map and against the
generated register block, which holds a field flop only for a register with a
writable field.

| Name in the pattern | In the CSR map | Holds field flops | Result |
|---|---|---|---|
| `TIMINGS_*` (6 registers) | `rdl:181-248`, 0x010 to 0x01C, 0x054, 0x078 | yes | cut |
| `DFI_PHASE` | `rdl:290`, 0x060 | yes | cut |
| `PHY_TIMING` | `rdl:320`, 0x064 | yes | cut |
| `REFRESH_TUNING` | `rdl:434`, 0x048 | yes | cut |
| `ADDR_MAP` | `rdl:491`, 0x04C | yes | cut |
| `INIT_TUNING` | `rdl:502`, 0x050 | yes | cut |
| `INIT_TIMING0`, `INIT_TIMING1` | `rdl:512`, `:524`, 0x058, 0x05C | yes | cut |
| `CAL_ZQ_INTERVAL`, `CAL_ZQ_TIMING`, `CAL_TRAIN_TIMING` | `rdl:580-598`, 0x0A4 to 0x0AC | yes | cut |
| `SCHED_POLICY` | `rdl:745`, 0x068 | yes | cut |
| `SCHED_WR_WM` | `rdl:797`, 0x06C | yes | cut |
| `SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` | `rdl:1112`, `:1083`, `:1091`, 0x1AC, 0x1D0, 0x1D4 | yes | cut |
| `AGG` | `rdl:1390`, 0x07C | yes | cut |
| `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG` | `rdl:818`, `:829`, 0x070, 0x074 | yes | cut |
| `REF_CTRL`, `REF_TIMING_PB` | `rdl:881`, `:891`, 0x140, 0x144 | yes | cut |
| `MR0` to `MR3` | `rdl:338-365`, 0x020 to 0x02C | yes | cut |
| `LP_MR1_OP` to `LP_MR3_OP` | `rdl:1214-1230`, from 0x180 | yes | cut |
| `MON_LATENCY_THRESH`, `MON_ROUTE`, `MON_CORE_EV` | `rdl:1141-1159` | yes | cut |
| `MON_BASE_ADDR`, `MON_LIMIT_ADDR`, `MON_ERR_BASE_ADDR`, `MON_ERR_LIMIT_ADDR` | `rdl:1161-1164`, from 0x210 | yes | cut |

: Table 17.10: Configuration CSR false paths checked against the CSR map

Every name exists and every name holds a field flop. `SCHED_TUNING` (0x040,
`rdl:412`) is not in the pattern: it is one read-only reserved field with no
flop. A separate line cuts `ADDR_MAP.bank_lsb` by field name (`xdc:262`); the register is already in
the pattern.

The file states which registers stay timed on purpose: `CTRL`, `CAL_CTRL`,
`MON_CTRL`, `MON_WATERMARK` and every status register (`xdc:302-305`). Three
more registers hold writable flops and are not in the pattern, so they are
timed as well: `PASR_BANK_MASK_RANK0` (0x030), `PASR_SEG_MASK_RANK0` (0x034)
and `PERF_CTRL` (0x300).

The harness has its own list: seven harness CSR registers are cut by flop
name (`xdc:317-318`).

## Runtime CSRs against build parameters

| Choice | Build parameter | Run-time register | Board build |
|---|---|---|---|
| Row lane | `DUAL_ISSUE` builds it | Host enables it per run | Built, on |
| Fast read release | `FAST_RD_RELEASE` builds it | Host enables it per run | Built, on |
| Aggregator | `AGG_DEPTH` builds it | `AGG` (0x07C) | Not built; `AGG` inert |
| Address hash | none | `ADDR_MAP.hash_en` | Per cell |
| Page policy | none | `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG` | Per preset |
| JEDEC timings | none | `TIMINGS_*` | Per build clock |
| Performance counters | `PUMICE_PERF_CNT` builds them; `PERF_INFO.built` reports it (`ptop:247`) | `PERF_CTRL` | Not built |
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
generate-gated by `PUMICE_PERF_CNT` (`pumice_core.f:29`; `core:1535-1544`).
For synthesis the project script drops the simulator stubs and adds the
generated `a7ddrphy` netlist (`tcl:96-113`).

## Open questions and stale comments

- `PUMICE_BANK_SCHED`, `PUMICE_ENHANCED`, `PUMICE_FPGA_SKU` and
  `PUMICE_HEAD_REC_EXACT` are accepted by the project script and change
  nothing in a pumice build (Table 17.7). `PUMICE_HEAD_REC` is read by
  nothing.
- The two `PASR` masks hold writable flops that drive nothing and are
  timed. Whether that is intended is not stated in the file.
- Both `pumice_pkg` types are unused. The comment at `pkg:36-40` says the
  address-map enum is kept because retired modules still reference it and
  points at `rtl/fub/addr_mapper.sv`; no file under `mem-ctrl-ip` or the
  board project references either type, and pumice's `rtl/fub/` holds no
  file.
- `geared:86-89` and `geared:92` say `PUMICE_RESEARCH_CFG=1` builds the
  research value of each parameter. The project script refuses that knob
  (`tcl:209-217`) and the board top has no branch for it.
- `harness:45-47` says the merge parameters default on and the board top
  turns them off under `PUMICE_FPGA_SKU`; the defaults at `harness:48-52`
  are 0 and the board top passes none of them. `harness:765-770`
  describes a 4-entry reorder depth beside `WR_CAM_DEPTH` 16.
- `char_top:103-117` calls 66.67 MHz the default; the project script turns
  `PUMICE_SYS_75` on by default (`tcl:165-168`).
- `ddr2_char_macro` declares `RD_CAM_DEPTH` (`macro:117`), `W_BUF_DEPTH`
  (`macro:129`) and `PAGE_POLICY` (`macro:152`) and does not pass them to the
  controller. Each name appears in the macro only on its declaration line,
  so all three are unused.
- `char_top:236-237` says `DFI_PHASE.gear_ratio` resets to 2 and the host
  writes 1. The field is read-only and driven from `DFI_RATE` since the
  ruling of 2026-12-17 (`rdl:263-269`), so the host write does nothing. The
  same register comment says the Nexys A7 PHY has 4 phases and the field
  reads 2; the board top builds `DFI_RATE` 2 (`char_top:245`), for which the
  field reads 1.
- `pumice_all.f:11-13` says `rtl/OLD/` is deliberately not referenced.
  pumice's `rtl/` has no `OLD` directory.
- `pumice_csr.f:5-6` gives a raw `peakrdl regblock` command. The repository
  rule is `bin/peakrdl_generate.py` with an explicit output directory.
- `pumice_core` declares `WR_B_AW_ORDER` (`core:109`) and `HAS_STREAK_CAP` (`core:177`) and
  reads neither; the streak cap is always built (`core:1178`).
