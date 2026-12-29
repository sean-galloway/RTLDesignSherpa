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

andesite is the DDR4 member. It is a core, not yet a controller: it has
no top, no register block and no board. Since 2026-12-27 the core is
built as pumice is built: the single axi4-plane `mc_axi4_plane` with the
read return FIFO, the record store `mc_store_cam`, and the BANK_PICK core
on exact head records with the record lock (memory-controllers MC-060).
One DDR4 question is open with that structure: the pick core has no view
of bank groups (memory-controllers ISSUE-030). This chapter records what
is in the tree and what DDR4 and LPDDR4 ask of the class. Paths are
relative to `projects/components/mem-ctrl-ip/`; AC stands for
`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv` and AS for
`research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_scheduler_plane.sv`.

The Micro Architect's ruling of 2026-12-27 fixed the status: "DDR4 is not
there in either class: we will work on each ip one at a time." Later the
same day andesite's turn was taken for the storage structure (MC-060).
The rest of the ruling stands: neither the research class nor the
perf-efficient class has a working DDR4 controller.

## Status

| Technology | Status | Evidence |
|---|---|---|
| DDR4 core on the record store | **Simulated.** A core with DDR4 init, mode registers, refresh, ZQ and training interfaces | `AC`. From clean on 2026-12-28, on the tree with the scheduler settings file: top 6 passed, macro 18 passed, lint 0 errors; the same counts as on 2026-12-27 (memory-controllers MC-060). Those counts are from before the scheduler convergence and are superseded. The fub suite was not run. Current, with the scheduler convergence (memory-controllers MC-063) applied, from clean at func level on 2026-12-28: top 6 passed; macro 11 passed, 1 skipped (andesite MAS, `docs/andesite_mas/ch09_configuration/01_configuration_verification.md`, Table 13.2). The former macro scheduler test, which drove the per-entry contract (`REC_STORE` 0), went to the archive with that contract; the record configuration is now exercised at macro level by the shared store and scheduler bench (`test_andesite_store_sched_planes`) and at the top by the top cells. The wrapper-level cases of the archived test are not yet ported; they are tracked as memory-controllers MC-064 (andesite MAS, chapter "Configuration and Verification") |
| DDR4 bank-group timing | **Open ruling.** Every command pair is spaced at the same-group value | memory-controllers ISSUE-030; "Bank groups" below |
| DDR4 controller top and registers | **Not built.** | "a by-name CSR register block is a clean-rebuild follow-up" (`AC:37-38`); only `andesite_core.sv` exists under `rtl/top/` |
| DDR4 on a board | **Not started; no FPGA project exists.** | No andesite directory under `projects/fpga-systems/` |
| LPDDR4 | **RTL incomplete.** Init ends in an error state for any type but DDR4; no LPDDR4 command reaches the pins | `research-ip/andesite-ddr4-lpddr4/rtl/fub/andesite_init_sequencer.sv:150-153`; `andesite_dfi_cmd_formatter.sv:19-21` |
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
FIFO entry the store asks for when a read burst issues. On the left there
is no register block; the note and the interface box say that
configuration arrives on ports. Init and training sit side by side above
the scheduler plane and drop onto its wide edge. The scheduler plane's
label carries the one DDR4 limit of this structure: one tCCD and one tRRD
for every pair.

The core instantiates:

| Instance | Module | Line |
|---|---|---|
| `u_axi_plane` | `mc_axi4_plane`, `RD_RETURN_RING` 0, `AGG_DEPTH` 0, `NARROW_EN` 0, `HAS_BG` 1 with `BG_WIDTH` 2 | `AC:468`, `:479-480`, `:485-487` |
| `u_store` | `mc_store_cam`, 16 records per direction (8 before 2026-12-28) | `AC:594`, `:64` |
| `u_sched_plane` | `andesite_scheduler_plane` | `AC:710` |
| `u_train_plane` | `andesite_training_plane` | `AC:907` |
| `u_dfi_plane` | `mc_dfi_4p0_plane` | `AC:992` |

: Table 10.2: The instances of `andesite_core`

The two host-side planes are compiled from their current filelists
(`research-ip/andesite-ddr4-lpddr4/rtl/filelists/top/andesite_core.f:43-44`).

andesite's scheduler plane is a wrapper. It instantiates andesite's own
init sequencer (`AS:382`), mode register (`AS:434`), refresh controller
(`AS:461`), ZQ controller (`AS:499`) and page policy (`AS:525`), and the
common `mc_scheduler_plane` as `u_core` (`AS:554-657`). It binds every
policy parameter of the common plane from the settings file, as
`.X(CFG_X)` (`AS:598-656`): BANK_PICK, exact head records, the streak
cap, the record lock and the row-hit lookup (`AS:599-602`, `:626`), as
pumice does. That includes the adaptive read / write switch, the
read-priority register, the later demand veto, the drain-close predictor
armed in page mode 0, and the fast read release with the span re-arm
(Table 10.5). Since MC-063 the wrapper also builds the policy knob latch
(`CFG_RUNTIME_POLICY_KNOBS` 1, `AS:639`). andesite has no register block,
so the latch's inputs are the settings it reset to (`AS:344-368`,
`:676`, `:687-689`) and it reloads the same values at every quiet point.
The streak cap's enable has no andesite control and keeps the common
plane's port default, on under the record lock
(`common-ip/rtl/macro/mc_scheduler_plane.sv:261`); the cap is driven
with `CFG_FAIR_CAP`, 32 (`AS:677`). The row lane is off (`AS:605`,
`:673`): the DFI 4.0 plane has no row lane.

The wrapper's `REC_STORE` parameter, and the per-entry branch its value 0
selected, were removed by MC-063. The wrapper has no scheduling logic of
its own left: the bank-group stand-in moved into the common plane (see
"Bank groups" below).

Unlike pumice and scoria, andesite has blocks of its own: its init
sequencer, mode register, refresh controller, ZQ controller, page policy,
command formatter and training interfaces live in
`research-ip/andesite-ddr4-lpddr4/rtl/fub/`. Several further blocks there
are not instantiated by the core, among them an ODT controller, a
power-down controller, a DFI signal pack, an address mapper and an
arbiter wrapper (the andesite MAS counts six).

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
| `CFG_DUAL_ISSUE`, the row lane | 0 | 0, a stated drift from pumice's 1: `mc_dfi_4p0_plane` has no row lane | `andesite_sched_cfg.svh:23`; `AS:605`, `:673` |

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
carries the reason. No DDR4 model and no DDR4 board exist, so every value
in Tables 10.5 and 10.6 is taken from pumice unmeasured; what is established is
that the andesite suites pass with them. The test
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds the
same-names rule and the rule that a value differing from pumice's carries
its reason in the file.

## How the class ideas land on andesite

| Class idea | On andesite in the documented tree | Source |
|---|---|---|
| Records | Built. One record per page chunk of an AR or AW | `AC:588-594` |
| One CAM per direction | Built: `mc_store_cam`, 16 records per direction | `AC:64`, `:602` |
| Per-bank head records, exact | Built | `AS:600` |
| BANK_PICK | Built, with one tCCD and one tRRD for every pair | `AS:599`; `common-ip/rtl/macro/mc_scheduler_plane.sv:1029-1032` |
| Record lock | Built | `AS:602` |
| Streak cap | Built; the enable at the common plane's port default (on), the cap 32 from the settings file; no andesite control | `AS:626`, `:677` |
| Row lane | Not enabled; the DFI 4.0 plane has none (a stated drift from pumice) | `AS:605`, `:673` |
| Fast read release, span re-arm | Built and on since 2026-12-28; no andesite control | `AS:606-607`, `:674-675` |
| Adaptive read / write switch, read priority | Built and on since 2026-12-28, on the settings file's constants; no andesite control | `AS:618-619`, `:624`, `:687-694` |
| The single axi4-plane | Built | `AC:468` |
| Read return FIFO | Built | `AC:485` |
| Aggregation | Not built | `AC:486` |
| Settings as registers | No register block; the settings are ports, so the rule is kept in form and waits for the block. The scheduler part of the block is already defined for it: the shared scheduler register block (`common-ip/regs/mc_sched_csr.rdl`) | `AC:37-38` |
| Policy knob latch | Built since MC-063, fed by the settings | `AS:639`, `:344-368`, `:676` |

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
| Init sequence | RESET#, CKE, then MR3, MR6, MR5, MR4, MR2, MR1, MR0, a long ZQ calibration, the DLL lock and ZQ waits | `andesite_init_sequencer` (`andesite_init_sequencer.sv:101-117`). A gear-down state exists; its output is left open in the core (`AC:816`) |
| Mode registers | MR0 to MR6 | `andesite_mode_register`; four bit positions are marked as placeholders to be confirmed |
| Addressing | Bank groups; ACT_n with the row on the command pins | `NUM_BG` 4 (`AC:56`); the DFI 4.0 plane carries ACT_n and the bank group. The bank group on the pins is the upper bits of the bank number (`common-ip/rtl/macro/mc_scheduler_plane.sv:2006-2011`) |
| Timings | Long and short forms of the column and activate spacings, by bank group | Ports for both forms on the core (`AC:153-156`); with records only the larger of the plain and the long value is used (`common-ip/rtl/macro/mc_scheduler_plane.sv:1029-1032`) |
| ZQ calibration | Long at init, short periodically | `andesite_zq_ctrl` |
| Write leveling | Required | `andesite_wrlvl_ifc`, carried from scoria; its DDR4 changes are marked as a later task |
| Read leveling | Through the multi-purpose register | `andesite_rdlvl_ifc` |
| ODT | Needed | Not connected: the ODT controller is not instantiated and the core has no ODT pin |
| CA parity, data bus inversion | Options of the standard | The DFI 4.0 plane has parity and DBI signals; the parity latency output is left open (`AC:826`) |
| Refresh | Fine-granularity refresh | `andesite_refresh_ctrl` |
| Burst length | 8 | `DRAM_BL` 8 (`AC:63`) |
| Gear ratio and PHY | DFI 4.0 | `DFI_RATE` default 2 (`AC:60`); `mc_dfi_4p0_plane` (`AC:992`). No board PHY is chosen |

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

A second fact belongs to the same ruling. The axi4-plane is built with a
2-bit bank-group address field (`AC:479-480`), and both record intakes
leave the address mapper's bank-group output open. Host addresses that
differ only in those two bits reach the same DRAM location. The top
testbench decodes addresses the same way, so no test sees it (ISSUE-030;
andesite MAS, "Open Questions and Known Gaps", items 1 and 2).

The choices recorded in ISSUE-030 are: leave it; give the pick core a
bank-group view, modelled first; and carry the bank group in the record,
which is needed whatever is chosen for the spacing. The Micro Architect
has not ruled.

Two further DDR4 facts have not been studied in the tree:

- **Pick width.** A DDR4 device has up to 16 banks in 4 groups of 4. At
  that size the pick would work over 32 pairs, twice DDR2's and DDR3's.
  The andesite core defaults to 8 banks (`NUM_BANKS` 8, `NUM_BG` 4,
  `AC:55-56`). The head-record contract is per bank and scales by
  construction; the pick's timing at that width is unmeasured.
- **Rank.** The record store maps every request to rank 0 today
  (memory-controllers MC-050, open).

## What LPDDR4 adds

LPDDR4 changes the command bus more than any earlier step: commands are
multi-cycle words on a CA bus, calibration and training use the
multi-purpose command, and there are no DDR4-style command pins.

The andesite RTL holds pieces of this and not a path:

- a ZQ submodule for the multi-purpose command, selected by memory type,
  with its opcodes marked to be confirmed
  (`research-ip/andesite-ddr4-lpddr4/rtl/fub/andesite_zq_ctrl.sv:57`,
  `:103-119`);
- a CA and write-DQ training interface (`andesite_ca_train_ifc`);
- a mode register image for LPDDR4.

The command formatter drives the DDR4 pins idle for LPDDR4 and names the
CA-bus path a follow-on (`andesite_dfi_cmd_formatter.sv:19-21`), and the
init sequencer goes to its error state for any memory type but DDR4
(`andesite_init_sequencer.sv:150-153`). LPDDR4 therefore has some parts
in the tree and no path, and its work starts only once there is a board
for it (ruling of 2026-12-27).

## Measured results

None. andesite has no board build, no routed area figure and no
throughput figure in the tree (andesite MAS, chapter "Area and Timing").
DDR4 has no board in this project.

## Open items for andesite

- **Bank-group timing and the dropped bank-group address field**
  (ISSUE-030, above): needs a ruling.
- **The bank-group pin is checked at macro level only** (the shared
  bench's bank-group checker, since MC-063), and the command-history
  checker is not given the long and short spacings (ISSUE-030).
- **Wrapper-level cases went to the archive with the former macro
  scheduler test** and are not yet ported: init order through the
  arbiter, the wrong-memory-type init error, refresh closing banks, ZQCS
  in traffic, elastic refresh and the temperature-compensated refresh,
  each on andesite's own children. The fub suite was not run on this
  tree.
- **The scheduler settings have no andesite control.** The streak cap,
  the fast read release, the adaptive switch and read priority run on
  the settings file's constants (`AS:673-677`, `:687-694`);
  there is no register block to move them at run time.
- **The settings taken from pumice on 2026-12-28 are unmeasured**
  (Tables 10.5 and 10.6): no DDR4 model, no DDR4 board.
- The andesite MAS chapter "Open Questions and Known Gaps"
  (`docs/andesite_mas/ch11_open_questions/01_open_questions.md`) lists
  the remaining finds: the MRS and REF command encoding against the
  standard, clock-domain crossings, training, the mode register, and
  stale comments.

## What is still absent for a DDR4 controller

This is a list of what is absent, read from the tree. It is not a plan:
no tracker item schedules it.

1. A top and a register block (`andesite_top`, an `.rdl`).
2. A ruling on bank groups, and the bank group carried through the
   record (ISSUE-030).
3. ODT, and the LPDDR4 command path.
4. A board and a PHY.
