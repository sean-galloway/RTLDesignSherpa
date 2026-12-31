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

# DDR4 and LPDDR4: andesite

andesite is the DDR4 member. Since 2026-12-29 it is a controller in
simulation: a core (`andesite_core`), two tops (`andesite_top` with the
generated register block, `andesite_top_geared` with host-width AXI
converters) and a register description (`regs/andesite_csr.rdl`). It has no
board, no PHY, no synthesized build and no timing result, and it is the
review of 2026-12-29 that found what is open in it. Since 2026-12-27 the
core is built as pumice is built: the single axi4-plane `mc_axi4_plane` with the
read return FIFO, the record store `mc_store_cam`, and the BANK_PICK core
on exact head records with the record lock (memory-controllers MC-060).
One DDR4 question is open with that structure: the pick core has no view
of bank groups (memory-controllers ISSUE-030). This chapter records what
is in the tree and what DDR4 and LPDDR4 ask of the class. Paths are
relative to `projects/components/mem-ctrl-ip/`; AC stands for
`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv`, AS for
`research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_scheduler_plane.sv`,
AT for `.../rtl/top/andesite_top.sv`, AG for `.../rtl/top/andesite_top_geared.sv`
and XD for `common-ip/rtl/` (the shared `mc_xddr4_*` blocks). Line numbers are
those of the working tree of 2026-12-29, which is not committed.

The Micro Architect's ruling of 2026-12-27 was "DDR4 is not there in either
class: we will work on each ip one at a time." Later that day andesite's
turn was taken for the storage structure (MC-060), and on 2026-12-29 the
RTL of the top, the registers and the shared DDR4 blocks was written for
andesite and for diorite (memory-controllers MC-066, step 1). The
Micro Architect's ruling of 2026-12-30 is "once the review is over we will
work on andesite/diorite": the RTL is done as simulation, and its review is
pending. No DDR4 controller of either class has a board, a synthesized
build, a timing result or a measured throughput.

## Status

| Technology | Status | Evidence |
|---|---|---|
| DDR4 controller on the record store | **Simulated, func level, from clean, 2026-12-29.** Core, two tops, register block, DDR4 init, mode registers, refresh, ZQ and write leveling | `AC`, `AT`, `AG`, `regs/andesite_csr.rdl`. andesite macro suite 8 passed, top suite 16 passed (13 before BUG-031 / BUG-032); fub suite 15 failed and 142 passed (memory-controllers ISSUE-037, standing). The shared blocks it uses: common fub suite 350 passed; common macro suite 336 passed, 1 skipped, 6 xfailed. Lint 0 errors on `mc_xddr4_dfi_cmd_formatter`, `andesite_core`, `andesite_top` and `andesite_top_geared`. Not run: FULL level, formal, synthesis, timing |
| DDR4 bank-group timing | **Open ruling.** Every command pair is spaced at the same-group value | memory-controllers ISSUE-030; "Bank groups" below |
| DDR4 controller top and registers | **Built, simulation only.** `andesite_top`: the core and the generated `andesite_csr` register block (4 KB map, 115 registers and array elements in `regs/generated/docs/andesite_csr.md`); `andesite_top_geared`: host-width AXI converters in front of it. `andesite_top_geared` was linted and has never been simulated | `AT:8-14`, `AT:324` (`u_csr`), `AT:388` (`u_core`); `AG:242`, `:303`, `:359` |
| DDR4 on a board | **Not started; no FPGA project exists.** | No andesite directory under `projects/fpga-systems/`; `AT:11` "andesite has no board point" |
| LPDDR4 | **Does not initialise.** Init ends in an error state for any type but DDR4 (reads back as `STATUS.init_error`); no LPDDR4 command reaches the pins | `AT:29-31`; the shared init sequencer and command formatter in `common-ip/rtl/fub/mc_xddr4_init_sequencer.sv`, `mc_xddr4_dfi_cmd_formatter.sv` |
| LPDDR4 on a board | **Not started; waits for a board.** | Micro Architect, 2026-12-27: LPDDR work starts only once there is a board for it |

: Table 10.1: andesite status per technology

No Ramulator2 run was made for andesite on records, and none for the
bank-group question (MC-060; ISSUE-030).

## andesite as built

### Figure 10.1: andesite as built

![andesite as built](../assets/graphviz/11_ddr4_andesite.png)

**Source:** [11_ddr4_andesite.dot](../assets/graphviz/11_ddr4_andesite.dot)

Read the centre column top to bottom, and compare it with Figures 8.1 and
9.1. It is the same column: host AXI4, the axi4-plane, the record store,
the scheduler plane, a DFI plane, the PHY. Read data returns up the
right, in green, through the read return FIFO; the dashed arrow is the
FIFO entry the store asks for when a read burst issues. On the left the
generated register block `andesite_csr` of `andesite_top` feeds the core's
configuration ports by name; the note says what the two tops add. Init and training sit side by side above
the scheduler plane and drop onto its wide edge. The scheduler plane's
label carries the one DDR4 limit of this structure: one tCCD and one tRRD
for every pair.

The core instantiates:

| Instance | Module | Line |
|---|---|---|
| `u_axi_plane` | `mc_axi4_plane`, `RD_RETURN_RING` 0, `AGG_DEPTH` 0, `NARROW_EN` 0, `HAS_BG` 0 (the bank group is folded into the bank index) | `AC:565`, `:575`, `:580-582` |
| `u_store` | `mc_store_cam`, 16 records per direction (`CFG_NUM_ENTRIES`) | `AC:689`, `:84` |
| `u_sched_plane` | `andesite_scheduler_plane` | `AC:832` |
| `u_train_plane` | `mc_xddr4_training_plane` (was `andesite_training_plane`) | `AC:1047` |
| `u_dfi_plane` | `mc_dfi_4p0_plane` | `AC:1133` |

: Table 10.2: The instances of `andesite_core`

The two host-side planes are compiled from their current filelists
(`research-ip/andesite-ddr4-lpddr4/rtl/filelists/top/andesite_core.f:43-44`).

andesite's scheduler plane is a wrapper. It instantiates the shared init
sequencer `mc_xddr4_init_sequencer` (`AS:397`), mode register
`mc_xddr4_mode_register` (`AS:451`), refresh controller
`mc_xddr4_refresh_ctrl` (`AS:479`) and ZQ controller `mc_xddr4_zq_ctrl`
(`AS:519`), andesite's own page policy `andesite_page_policy` (`AS:541`), and
the common `mc_scheduler_plane` as `u_core` (`AS:574`). It binds every
policy parameter of the common plane from the settings file, as
`.X(CFG_X)` (`AS:619-659`): BANK_PICK, exact head records, the streak
cap, the record lock and the row-hit lookup (`AS:619-622`, `:646`), as
pumice does. That includes the adaptive read / write switch, the
read-priority register, the later demand veto, the drain-close predictor
armed in page mode 0, and the fast read release with the span re-arm
(Table 10.5). Since MC-063 the wrapper also builds the policy knob latch
(`CFG_RUNTIME_POLICY_KNOBS` 1, `AS:659`). Since 2026-12-29 `andesite_core`
takes the scheduler knobs as run-time input ports, each defaulting to its
`CFG_*` setting (`AC:149`, `:795`), and `andesite_scheduler_plane` takes them
as ports (`AS:88-135`); `andesite_top` drives them from the register block
by name (`AT:324`). The latch therefore reloads register values, not
constants, at every quiet point. The row lane is off (`CFG_DUAL_ISSUE` 0,
`AS:625`): the DFI 4.0 plane has no row lane (MC-066).

The wrapper's `REC_STORE` parameter, and the per-entry branch its value 0
selected, were removed by MC-063. The wrapper has no scheduling logic of
its own left: the bank-group stand-in moved into the common plane (see
"Bank groups" below).

Since 2026-12-29 the DDR4 technology blocks are shared and live in
`common-ip/rtl/`: `mc_xddr4_init_sequencer`, `mc_xddr4_mode_register`,
`mc_xddr4_refresh_ctrl`, `mc_xddr4_zq_ctrl`, `mc_xddr4_zq_mpc_lpddr4`,
`mc_xddr4_wrlvl_ifc`, `mc_xddr4_rdlvl_ifc`, `mc_xddr4_ca_train_ifc`,
`mc_xddr4_dfi_cmd_formatter` (inside `mc_dfi_4p0_cmd_path`, in the DFI 4.0
plane) and, in `rtl/macro/`, `mc_xddr4_training_plane`. They were
`andesite_init_sequencer`, `andesite_mode_register`, `andesite_refresh_ctrl`,
`andesite_zq_ctrl`, `andesite_wrlvl_ifc`, `andesite_rdlvl_ifc`,
`andesite_ca_train_ifc`, `andesite_dfi_cmd_formatter` and
`andesite_training_plane`; no shared file depends on andesite's tree any
more (diorite instantiates the same blocks). What stays in
`research-ip/andesite-ddr4-lpddr4/rtl/fub/` is andesite's own: the page
policy (built by the core), and the ODT controller, the power-down
controller, the DFI signal pack, the address mapper, the arbiter wrapper,
the command-history checker and a smoke module, which the core does not
build (ODT is a static window inside `mc_dfi_4p0_plane` instead, memory-controllers BUG-031, closed).

## The scheduler settings file

andesite's scheduler settings are one file,
`research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_sched_cfg.svh`,
included at the head of the parameter list of `andesite_core` (`AC:50`)
and of `andesite_scheduler_plane` (`AS:48`). It declares the same 57
`CFG_*` constants (29 until MC-063), in the same order, as pumice's file, and pumice is the
reference of the research class (Chapter 3, "One settings file per
member"). The values per controller are in the shared scheduler chapter,
`docs/shared_mas/ch_scheduler_plane/01_scheduler_plane.md`, section
"Which controller sets what" (Tables 8.2a, 8.2b, 8.2c and 8.2 of the common-ip MAS); this
chapter does not repeat them.

On 2026-12-28, before MC-063, andesite's values were set to pumice's:

| Setting | Before | Since 2026-12-28 | Source |
|---|---|---|---|
| `CFG_NUM_ENTRIES`, records per direction | 8 | 16 | `AC:64`, `AS:64` |
| `CFG_FAST_RD_RELEASE`, `CFG_FAST_REARM_SPAN` | 0, 0 | 1, 1; `fast_rd_en_i` and `fast_rearm_span_i` are tied to them | `AS:606-607`, `:674-675` |
| `CFG_DIR_ADAPT` with thresholds write-high 0, write-low 4, idle 32, starve 128 | 0 | 1 | `AS:624`, `:690-694` |
| `CFG_HAS_RD_PRIO`, `CFG_RD_PRIO_EN`, write starve 512, write burst 128 | 0 | 1, 1 | `AS:618-619`, `:687-689` |
| `CFG_DEMAND_PIPE` | 0 | 1 | `AS:633` |
| `CFG_PP_OPEN_DRAIN_ARM` | 0 | 1 | `AS:632` |
| Streak cap `fair_cap_i` | the common plane's port default, 32 | driven with `CFG_FAIR_CAP`, 32 | `AS:677` |
| `CFG_DUAL_ISSUE`, the row lane | 0 | 0, a stated drift from pumice's 1: `mc_dfi_4p0_plane` has no row lane | `andesite_sched_cfg.svh:23`; `AS:625` |

: Table 10.5: andesite's scheduler settings before and after 2026-12-28

MC-063 then bound the parameters andesite had left at the common plane's
defaults. Eleven of them changed value, all of them read only by the
per-entry core and so without effect on andesite's BANK_PICK build
except as reset values of knob latch fields that core does not read:

| Setting | Before MC-063 (plane default) | With MC-063 (pumice's value) |
|---|---|---|
| `CFG_PREPICK_AP_LAST` | 1 | 0 |
| `CFG_AP_NEXT_ROW_EARLY`, `CFG_AP_GUARD_SAME_ROW`, `CFG_PRE_EARLY`, `CFG_AP_ON_CONFLICT` | 0, 0, 0, 0 | 1, 1, 1, 1 |
| `CFG_FR_ANRE_LANE`, `CFG_FR_REF_EARLY`, `CFG_FR_PRE_HOLD_HIT`, `CFG_FR_RD_PRIO` | 0, 0, 0, 0 | 1, 1, 1, 1 |
| `CFG_ROW_HIT_HELD` | 0 | 1 |
| `CFG_RUNTIME_PICK_MODES` | 1 | 0 |
| `CFG_RUNTIME_POLICY_KNOBS`, the knob latch | 0, not built | 1, built, inputs tied to the settings |

: Table 10.6: andesite's plane parameters bound by MC-063

The row lane is the one value that differs from pumice, and the file
carries the reason. (The Micro Architect's ruling of 2026-12-29: a setting
starts at the class reference's value and drifts, with its reason stated,
where a technology needs it; memory-controllers MC-065.) No DDR4 model and no DDR4 board exist, so every value
in Tables 10.5 and 10.6 is taken from pumice unmeasured; what is established is
that the andesite suites pass with them. The test
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds the
same-names rule and the rule that a value differing from pumice's carries
its reason in the file.

## How the class ideas land on andesite

| Class idea | On andesite in the documented tree | Source |
|---|---|---|
| Records | Built. One record per page chunk of an AR or AW | `AC:689` |
| One CAM per direction | Built: `mc_store_cam`, 16 records per direction | `AC:84`, `:689` |
| Per-bank head records, exact | Built | `AS:620` |
| BANK_PICK | Built, with one tCCD and one tRRD for every pair | `AS:619`; `common-ip/rtl/macro/mc_scheduler_plane.sv:1029-1032` |
| Record lock | Built | `AS:622` |
| Streak cap | Built; the enable at the common plane's port default (on), the cap 32 from the settings file; cap 32 from the settings file; since 2026-12-29 `fair_cap_i` is a register-driven port | `AS:646`, `:681` |
| Row lane | Not enabled; the DFI 4.0 plane has none (a stated drift from pumice, MC-066) | `AS:625` |
| Fast read release, span re-arm | Built and on since 2026-12-28; register-driven ports since 2026-12-29 | `AS:626-627`, `:698` |
| Adaptive read / write switch, read priority | Built and on since 2026-12-28, on the settings file's values, run-time ports since 2026-12-29 | `AS:638-639`, `:644` |
| The single axi4-plane | Built | `AC:565` |
| Read return FIFO | Built (`RD_RET_DEPTH` 32) | `AC:90`, `:580` |
| Aggregation | Not built | `AC:581` |
| Settings as registers | Built: `andesite_csr` (by name, 4 KB map), driving the core's run-time ports; the scheduler part is the shared block `common-ip/regs/mc_sched_csr.rdl` | `AT:324`, `AC:149`, `:795` |
| Policy knob latch | Built since MC-063, fed by the registers since 2026-12-29 | `AS:659` |

: Table 10.3: The class ideas on andesite

## What the move removed

The former andesite core built the per-burst plane, the pooled per-burst
CAM store, snarf, the return ring's tickets and the per-entry FR-FCFS
pick (`AC:23-29`). None is built now. The per-entry core was the one with
the DDR4 bank-group admission
(`common-ip/rtl/macro/mc_scheduler_plane.sv:17-18`); that is what ISSUE-030 is
about.

Two breakages that predate the move were fixed on the way: a stale
testbench port (`t_rfc_wait_i`), and init never completing because the
common plane built its own sequencer beside andesite's (`AS:556-560`,
`:583-585`;
MC-060).

## What DDR4 asks of the controller

| Topic | DDR4 | In the andesite RTL |
|---|---|---|
| Init sequence | RESET#, CKE, then MR3, MR6, MR5, MR4, MR2, MR1, MR0, a long ZQ calibration, the DLL lock and ZQ waits | `mc_xddr4_init_sequencer` (`AS:397`). A gear-down state exists; its output is left open in the core (`AC:956`). The sequencer starts out of reset and does not wait for the PHY's init-complete (`AT:31-34`, MC-066). The tINIT3 wait is 2 x `INIT_TIMING0.t_init_wait` in 17-bit counters, 500 us at the reset (memory-controllers BUG-032, closed 2026-12-30) |
| Mode registers | MR0 to MR6 | `mc_xddr4_mode_register` (`AS:451`); reset images in the register block (`regs/andesite_csr.rdl:225-248`): MR0 0x0210 (the controller ORs the DLL-reset bit A8 on the wire, 0x0310 on the pins), MR1 0x0001, MR2 0, MR3 0, MR4 0, MR5 0x0400, MR6 0x0400; the set is identical to diorite's (BUG-027, BUG-029) and is a simulation design point at 200 MHz, DDR4-1600 |
| Addressing | Bank groups; ACT_n with the row on the command pins | 16 flat banks, {BG[1:0], BA[1:0]}, `NUM_BG` 4, `HAS_BG` 0 on the axi4-plane (`AC:75-76`, `:575`); the DFI 4.0 plane carries ACT_n and the bank group, which is the upper bits of the flat bank (`AC:30-44`; `common-ip/rtl/macro/mc_scheduler_plane.sv:2006-2011`). An elaboration guard refuses any other geometry in the core, `andesite_top` and `andesite_top_geared` (`g_bad_geo`, `AC:412`, `AT:177`, `AG:179`; BUG-026) |
| Timings | Long and short forms of the column and activate spacings, by bank group | Ports for both forms on the core; with records only the larger of the plain and the long value is used (`common-ip/rtl/macro/mc_scheduler_plane.sv:1029-1032`) |
| ZQ calibration | Long at init, short periodically | `mc_xddr4_zq_ctrl` (`AS:519`) |
| Write leveling | Required | `mc_xddr4_wrlvl_ifc`, inside `mc_xddr4_training_plane` (`AC:1047`); its status goes to the core's outputs (`AC:280-289`) |
| Read leveling | Through the multi-purpose register | `mc_xddr4_rdlvl_ifc`, inside the training plane |
| CA and write-DQ training | LPDDR4 only | `mc_xddr4_ca_train_ifc`; since BUG-033 it drops `cmd_req_o` on a timeout, and its status is the last result, cleared when a sweep starts (ruled 2026-12-30); the core has 22 training-status outputs (`AC:280-332`) |
| Command encoding | JESD79-4 truth table | `mc_xddr4_dfi_cmd_formatter`, in `mc_dfi_4p0_cmd_path`. Corrected on 2026-12-29: MRS is ACT_n 1, RAS_n 0, CAS_n 0, WE_n 0 and REF is 1, 0, 0, 1 (they had ACT_n low, BUG-024); an ACT carries row bits A16, A15, A14 on RAS_n, CAS_n, WE_n and parity counts each once (BUG-025); idle is DESELECT (CS_n high), not NOP |
| ODT | Needed | **A static window only** (memory-controllers BUG-031, closed 2026-12-30): `dfi_odt_o` is `PHY_TIMING.odt_static` gated by init done, through a three-flop synchronizer into `dfi_clk` (`mc_dfi_4p0_plane.sv:389-415`; the core wires it at `AC:1172`, `:1197`), high from init done whatever the command; no per-command RTT_WR / RTT_NOM switching. `lpddr4_odt_o` is left open (`AC:971`) and the ODT controller in `rtl/fub/` is not built by the core. The window moved into the shared plane on 2026-12-30 (ruling by the Micro Architect); its CDC form is still open |
| CA parity, data bus inversion | Options of the standard | The DFI 4.0 plane has parity and DBI signals; the CA parity latency output is left open (`AC:966`). **DBI is not supported**: init masks MR5 bits 12:11 and the plane's DBI enables are tied 0 (BUG-028) |
| Refresh | Fine-granularity refresh | `mc_xddr4_refresh_ctrl` (`AS:479`) |
| Burst length | 8 | `DRAM_BL` 8 (`AC:83`) |
| Gear ratio and PHY | DFI 4.0 | `DFI_RATE` default 2 (`AC:80`); `mc_dfi_4p0_plane` (`AC:1133`). No board PHY is chosen. Controller-clock to DFI-clock crossings include a clock-enable on one flop (ISSUE-035), and the training plane's pin multiplexer feeds a synchronizer through a case (ISSUE-036); both open |

: Table 10.4: What DDR4 asks and what the andesite RTL has

### Bank groups (memory-controllers ISSUE-030, open)

DDR4 has two column-to-column and two activate-to-activate spacings: a
short one between different bank groups (tCCD_S, tRRD_S) and a long one
inside a group (tCCD_L, tRRD_L). The record store needs the BANK_PICK
core, and under BANK_PICK the common scheduler plane has no bank-group
view: the core carries 0 as the command's bank group and enforces one
tCCD and one tRRD (`common-ip/rtl/macro/mc_scheduler_plane.sv:1725`).

The common plane holds a stand-in for it, built for BANK_PICK with more
than one bank group (`g_bg_standin`,
`common-ip/rtl/macro/mc_scheduler_plane.sv:1029-1032`, `:2006-2014`): it
gives the timers, the pick core and the release line the larger of tCCD
and tCCD_L and the larger of tRRD and tRRD_L, and drives the bank-group
pins from the upper bits of the bank number. Until MC-063 this logic was
in andesite's wrapper; the wrapper now passes the plain values through
and takes the bank group from the plane. Every command pair is therefore
spaced at the same-group value. That is legal on the DRAM and slower than
DDR4 allows: the short spacings are never used. The cost has not been
measured, in the model or in simulation. Since MC-063 andesite's macro
suite checks both halves of the stand-in on the shared bench: the timing
checker uses the larger value, and a bank-group checker compares the pin
with the upper bits of the command's bank.

A second fact belonged to the same ruling and was fixed on 2026-12-29
(BUG-026). The axi4-plane used to be built with a 2-bit bank-group address
field that both record intakes dropped, so host addresses differing only in
those two bits reached the same DRAM location, and the core ran 8 banks
with 4 groups, a geometry no DDR4 part has: the group came out as bank
bits [2:1] and the init mode-register images landed on the wrong
registers (MR3 on MR7, MR5 on MR1, MR4 on MR0, MR2 on MR6). The core now
has 16 flat banks {BG[1:0], BA[1:0]} with `HAS_BG` 0 (`AC:30-44`, `:75-76`,
`:575`), as diorite has, and the elaboration guard `g_bad_geo` refuses any
other geometry. The record intakes still drop a separate group field, which
no longer matters because the group is part of the bank index. The
per-bank row-hit observation registers `OBS_ROW_HIT[0..7]` at 0x080 cover
flat banks 0..7 and `OBS_ROW_HIT_HI[0..7]` at 0x100 flat banks 8..15
(`regs/generated/docs/andesite_csr.md`).

The choices recorded in ISSUE-030 are: leave it; give the pick core a
bank-group view, modelled first; and carry the bank group in the record,
which is needed whatever is chosen for the spacing. The Micro Architect
has not ruled.

Two further DDR4 facts have not been studied in the tree:

- **Pick width.** A DDR4 device has up to 16 banks in 4 groups of 4. At
  that size the pick would work over 32 pairs, twice DDR2's and DDR3's.
  The andesite core is built at that size since 2026-12-29: `NUM_BANKS`
  16, `NUM_BG` 4 (`AC:75-76`). The head-record contract is per bank and scales by
  construction; the pick's timing at that width is unmeasured.
- **Rank.** The record store maps every request to rank 0 today
  (memory-controllers MC-050, open).

## What LPDDR4 adds

LPDDR4 changes the command bus more than any earlier step: commands are
multi-cycle words on a CA bus, calibration and training use the
multi-purpose command, and there are no DDR4-style command pins.

The shared DDR4 blocks hold pieces of this and not a path:

- a ZQ submodule for the multi-purpose command, selected by memory type,
  with its opcodes marked to be confirmed (`mc_xddr4_zq_mpc_lpddr4`);
- a CA and write-DQ training interface (`mc_xddr4_ca_train_ifc`), inside
  `mc_xddr4_training_plane`;
- a mode register image for LPDDR4.

The command formatter drives the DDR4 pins idle for LPDDR4 and names the
CA-bus path a follow-on, and the init sequencer goes to its error state
for any memory type but DDR4. **LPDDR4 therefore does not initialise** on
andesite or on diorite, and `andesite_top` reports it as
`STATUS.init_error` (`AT:29-31`). Its work starts only once there is a
board for it (ruling of 2026-12-27).

## Measured results

None. andesite has no board build, no synthesis run, no timing result and
no throughput figure; the func-level simulation results of 2026-12-29 are
in Table 10.1 and are functional, not performance. Nothing is borrowed from
pumice, scoria or diorite. DDR4 has no board in this project.

## Open items for andesite

- **Bank-group timing and the dropped bank-group address field**
  (ISSUE-030, above): needs a ruling.
- **The bank-group pin is checked at macro level only** (the shared
  bench's bank-group checker, since MC-063), and the command-history
  checker is not given the long and short spacings (ISSUE-030).
- **Wrapper-level cases went to the archive with the former macro
  scheduler test** and are not yet ported (MC-064): init order through the
  arbiter, the wrong-memory-type init error, refresh closing banks, ZQCS
  in traffic, elastic refresh and the temperature-compensated refresh,
  each on andesite's own children.
- **andesite's fub suite has 15 standing failures** (142 passed;
  memory-controllers ISSUE-037): the suite cannot say that andesite's own
  blocks are sound.
- **`andesite_top_geared` was linted and never simulated** (the top
  suite covers `andesite_top`, the CSR map and the DFI gear only).
- **ODT is a static window, not a per-command policy** (memory-controllers
  BUG-031, closed 2026-12-30; the window is in the shared plane by the
  ruling of 2026-12-30, and its CDC form is open). BUG-032 (tINIT3 from an 8-bit field) is closed:
  andesite now forms tINIT3 as 2 x `t_init_wait` in 17 bits, as diorite.
  `INIT_TIMING1.t_rfc_wait` has no effect on andesite (open).
- **The DDR4 DFI plane (MC-066):** no row lane, one command per DFI cycle,
  the PHY's init-complete is discarded, no lost-beat event, no read-busy
  output, `rd_phase` / `wr_phase` unused; step 1 of the item is done. The
  register fields `DFI_PHASE.rd_phase`, `wr_phase`, `bl` and
  `SCHED_POLICY.dual_issue` are stored and read back and have no effect.
- **Clock crossings (ISSUE-035)** and **the training plane's case-mux into
  a synchronizer (ISSUE-036):** open; no CDC tool was run.
- **DBI is not supported** (BUG-028); **LPDDR4 does not initialise.**
- **The scheduler settings taken from pumice on 2026-12-28 are
  unmeasured** (Tables 10.5 and 10.6): no DDR4 model, no DDR4 board.
- The mode-register reset images are a simulation design point at 200 MHz,
  DDR4-1600, not a board point.
- The andesite MAS chapter "Open Questions and Known Gaps"
  (`docs/andesite_mas/ch11_open_questions/01_open_questions.md`) lists
  the remaining finds.

## What is still absent for a DDR4 controller

This is a list of what is absent, read from the tree. It is not a plan:
no tracker item schedules it.

1. A ruling on bank groups, and the bank group carried through the
   record (ISSUE-030).
2. Per-command ODT (the static window of BUG-031 is built) and the LPDDR4 command path.
3. A board, a PHY, synthesis and timing.
4. The review of the 2026-12-29 RTL ("once the review is over we will
   work on andesite/diorite", ruling of 2026-12-30), then formal and the
   FULL test level.
