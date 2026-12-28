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
| DDR4 core on the record store | **Simulated.** A core with DDR4 init, mode registers, refresh, ZQ and training interfaces | `AC`. From clean on 2026-12-27: top 6 passed, macro 18 passed, lint clean (memory-controllers MC-060; andesite MAS, `docs/andesite_mas/ch09_configuration/01_configuration_verification.md`, Table 13.2). The fub suite was not run. The macro scheduler test still runs the former contract (`REC_STORE` 0); the record configuration is exercised only by the six top cells (andesite MAS, "Open Questions and Known Gaps", item 11) |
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
| `u_axi_plane` | `mc_axi4_plane`, `RD_RETURN_RING` 0, `AGG_DEPTH` 0, `NARROW_EN` 0, `HAS_BG` 1 with `BG_WIDTH` 2 | `AC:466`, `:477-478`, `:483-485` |
| `u_store` | `mc_store_cam`, 8 records per direction | `AC:592`, `:62` |
| `u_sched_plane` | `andesite_scheduler_plane`, `REC_STORE` 1 | `AC:708`, `:723` |
| `u_train_plane` | `andesite_training_plane` | `AC:906` |
| `u_dfi_plane` | `mc_dfi_4p0_plane` | `AC:991` |

: Table 10.2: The instances of `andesite_core`

The two host-side planes are compiled from their current filelists
(`research-ip/andesite-ddr4-lpddr4/rtl/filelists/top/andesite_core.f:43-44`).

andesite's scheduler plane is a wrapper. It instantiates andesite's own
init sequencer (`AS:368`), mode register (`AS:420`), refresh controller
(`AS:447`), ZQ controller (`AS:485`) and page policy (`AS:511`), and the
common `mc_scheduler_plane` as `u_core` (`AS:540-589`). With `REC_STORE`
1 it sets the common plane as pumice does: BANK_PICK, exact head records,
the streak cap, the record lock and the row-hit lookup (`AS:547-555`).
The streak cap's enable and cap have no andesite control and keep the
common plane's port defaults, on with a cap of 32 under the record lock
(`AS:591-592`; `common-ip/rtl/macro/mc_scheduler_plane.sv:246-247`). The row lane, the fast read
release and the read-priority register are off (`AS:605-606`, `:614`).
`REC_STORE` 0, the wrapper's default (`AS:60`), still selects the former
per-entry contract; the core does not build it.

Unlike pumice and scoria, andesite has blocks of its own: its init
sequencer, mode register, refresh controller, ZQ controller, page policy,
command formatter and training interfaces live in
`research-ip/andesite-ddr4-lpddr4/rtl/fub/`. Several further blocks there
are not instantiated by the core, among them an ODT controller, a
power-down controller, a DFI signal pack, an address mapper and an
arbiter wrapper (the andesite MAS counts six).

## How the class ideas land on andesite

| Class idea | On andesite in the documented tree | Source |
|---|---|---|
| Records | Built. One record per page chunk of an AR or AW | `AC:586-592` |
| One CAM per direction | Built: `mc_store_cam`, 8 records per direction | `AC:62`, `:600` |
| Per-bank head records, exact | Built | `AS:548` |
| BANK_PICK | Built, with one tCCD and one tRRD for every pair | `AS:547`, `:347-351` |
| Record lock | Built | `AS:550` |
| Streak cap | Built, at the common plane's port defaults; no andesite control | `AS:549`, `:591-592` |
| Row lane | Not enabled | `AS:605` |
| The single axi4-plane | Built | `AC:466` |
| Read return FIFO | Built | `AC:483` |
| Aggregation | Not built | `AC:484` |
| Settings as registers | No register block; the settings are ports, so the rule is kept in form and waits for the block | `AC:37-38` |

: Table 10.3: The class ideas on andesite

## What the move removed

The former andesite core built the per-burst plane, the pooled per-burst
CAM store, snarf, the return ring's tickets and the per-entry FR-FCFS
pick (`AC:23-29`). None is built now. The per-entry core was the one with
the DDR4 bank-group admission (`AS:15-16`); that is what ISSUE-030 is
about.

Two breakages that predate the move were fixed on the way: a stale
testbench port (`t_rfc_wait_i`), and init never completing because the
common plane built its own sequencer beside andesite's (`AS:576-586`;
MC-060).

## What DDR4 asks of the controller

| Topic | DDR4 | In the andesite RTL |
|---|---|---|
| Init sequence | RESET#, CKE, then MR3, MR6, MR5, MR4, MR2, MR1, MR0, a long ZQ calibration, the DLL lock and ZQ waits | `andesite_init_sequencer` (`andesite_init_sequencer.sv:101-117`). A gear-down state exists; its output is left open in the core (`AC:815`) |
| Mode registers | MR0 to MR6 | `andesite_mode_register`; four bit positions are marked as placeholders to be confirmed |
| Addressing | Bank groups; ACT_n with the row on the command pins | `NUM_BG` 4 (`AC:54`); the DFI 4.0 plane carries ACT_n and the bank group. The bank group on the pins is the upper bits of the bank number (`AS:352-356`) |
| Timings | Long and short forms of the column and activate spacings, by bank group | Ports for both forms on the core (`AC:151-154`); with records only the larger of the plain and the long value is used (`AS:347-351`) |
| ZQ calibration | Long at init, short periodically | `andesite_zq_ctrl` |
| Write leveling | Required | `andesite_wrlvl_ifc`, carried from scoria; its DDR4 changes are marked as a later task |
| Read leveling | Through the multi-purpose register | `andesite_rdlvl_ifc` |
| ODT | Needed | Not connected: the ODT controller is not instantiated and the core has no ODT pin |
| CA parity, data bus inversion | Options of the standard | The DFI 4.0 plane has parity and DBI signals; the parity latency output is left open (`AC:825`) |
| Refresh | Fine-granularity refresh | `andesite_refresh_ctrl` |
| Burst length | 8 | `DRAM_BL` 8 (`AC:61`) |
| Gear ratio and PHY | DFI 4.0 | `DFI_RATE` default 2 (`AC:58`); `mc_dfi_4p0_plane` (`AC:991`). No board PHY is chosen |

: Table 10.4: What DDR4 asks and what the andesite RTL has

### Bank groups (memory-controllers ISSUE-030, open)

DDR4 has two column-to-column and two activate-to-activate spacings: a
short one between different bank groups (tCCD_S, tRRD_S) and a long one
inside a group (tCCD_L, tRRD_L). The record store needs the BANK_PICK
core, and under BANK_PICK the common scheduler plane has no bank-group
view: it ties the command's bank group to 0 and leaves the per-group
windows unread (`common-ip/rtl/macro/mc_scheduler_plane.sv:1667-1672`).

andesite's wrapper works round it (`AS:344-359`). With `REC_STORE` 1 and
more than one bank group it gives the pick core the larger of tCCD and
tCCD_L and the larger of tRRD and tRRD_L, and drives the bank-group pins
from the upper bits of the bank number. Every command pair is therefore
spaced at the same-group value. That is legal on the DRAM and slower than
DDR4 allows: the short spacings are never used. The cost has not been
measured, in the model or in simulation.

A second fact belongs to the same ruling. The axi4-plane is built with a
2-bit bank-group address field (`AC:477-478`), and both record intakes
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
  `AC:53-54`). The head-record contract is per bank and scales by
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
- **No test covers the bank-group pin**, and the command-history checker
  is not given the long and short spacings (ISSUE-030).
- **The macro scheduler test runs `REC_STORE` 0**; the fub suite was not
  run on this tree.
- **The streak cap has no andesite control** (`AS:591-592`).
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
