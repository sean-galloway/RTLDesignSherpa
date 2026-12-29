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

# DDR4 and LPDDR4: diorite

## Status first

**diorite is planned. No diorite core, test, register description or board
rig exists at commit ae51a748f with the fixes of 2026-12-27
applied.** The member's directory
(`perf-efficient-ip/diorite-ddr4-lpddr4/`) holds a `README.md` and
`config/product_config.md`, and the configuration document holds no decided
values. Since 2026-12-28 it also holds one RTL file, the scheduler
settings file `rtl/includes/diorite_sched_cfg.svh`. No module includes
it yet. It carries granite's values, every one, so that the core starts
from the class reference when it is written (Chapter 3, "One settings
file per member"). The member's tracker index calls it scaffold-only
(`TRK/perf-efficient-ip/diorite-ddr4-lpddr4/INDEX.md`).

Ruling of the Micro Architect, 2026-12-27: DDR4 is not built in this class
or in the research class, and each controller is worked one at a time.
diorite has not been started. LPDDR4 additionally waits for an LPDDR board,
as every LPDDR technology does.

Everything in this chapter is therefore one of two things: a statement about
shared RTL that exists today and that a DDR4 member would use, or a plan.
Each is marked.

### Figure 11.1: diorite (DDR4 / LPDDR4), planned: what exists in the shared tree today and what is not written

![diorite, planned: what exists and what is not written](../assets/graphviz/09_ddr4_member.png)

**Source:** [09_ddr4_member.dot](../assets/graphviz/09_ddr4_member.dot)

Solid blocks exist in `common-ip/rtl/` now. Dashed blocks are not written.
The centre column is the class as granite and gabbro build it; it would
carry over. The DFI 4.0 plane at the bottom exists but no perf-efficient
member instantiates it. The dashed blocks on the left and right are the work:
the DDR4 init, mode-register and training blocks as this class would use
them, and diorite's own composition core, package and register block.

## How the class is expected to land (plan)

The class ideas do not depend on the technology, so the intent is the same
as for gabbro: the class core unchanged, the DDR4 parts added beside it, and
no edit to the working DDR2 or DDR3 controller (Chapter 13).

- **axi4-plane.** The one `mc_axi4_plane`, with the read return ring.
- **Store.** `mc_store_bank_fifo` takes the bank count as a parameter
  (SB:52). DDR4
  has 16 banks in four bank groups, so the queue count doubles relative to
  the 8-bank members. That has not been built or measured.
- **Pool age.** Unchanged in principle; the age width follows the pool size.
- **Scheduler.** BANK_PICK. See the gap below.
- **Read return ring.** Unchanged.

## What exists today (RTL)

| Item | Where | State |
|---|---|---|
| DFI 4.0 plane | `common-ip/rtl/macro/mc_dfi_4p0_plane.sv` | Exists. Carries parity, a gear select and data-bus inversion (`:17-18`, `:43`, `:118-119`). Built only by the research DDR4 controller, andesite |
| Bank-group timers | `mc_scheduler_plane` `NUM_BG` (SP:47), timers at SP:1023-1068 | Exist. Separate long and short spacings for commands within and across bank groups |
| Bank group out of the pick | SP:1691, SP:1029-1032, SP:1972-1980 | **A stand-in since memory-controllers MC-063 (2026-12-28).** The BANK_PICK branch still ties the bank group in the command word to 0; only the research pick core supplies it (SP:1793). For a BANK_PICK build with `NUM_BG` above 1 the plane drives `cmd_bg_o` from the upper bits of the command's bank and spaces every column pair and every activate pair at the larger of the plain and the same-group value. Still missing: the pick itself has no bank-group view, so the shorter different-group spacings are not used |
| Memory-type codes | PK:41-47 | Exist |

: Table 11.1: Shared RTL a DDR4 member of this class would use, at commit ae51a748f with the fixes of 2026-12-27 applied

The third row is the known gap between the class and DDR4: BANK_PICK does
not tell the timers which bank group a command is for, so the long and
short column and activate spacings cannot be applied separately. The
stand-in keeps every pair legal by using the long value for all of them and
gives the DFI plane a bank group; it is not built by granite or gabbro,
which have one bank group. Closing the gap is part of
the diorite work and is not open for a decision now.

## What DDR4 and LPDDR4 change (from the research member's README)

The research member's README lists the differences from DDR3 that any DDR4
controller in the family must handle
(`research-ip/andesite-ddr4-lpddr4/README.md`). They are quoted here as the
plan's scope, not as built features of this class:

| Area | DDR4 | LPDDR4 |
|---|---|---|
| Banks | bank groups (4 groups of 4 banks); long and short column spacing | - |
| Command encoding | ACT as its own command bit | a different 6-bit command / address bus |
| Integrity | command / address parity with alert recovery; write CRC; data-bus inversion | - |
| Training | - | command bus training is mandatory |
| Channels | - | two channels per die |
| Init, ZQ, ODT, leveling | a DDR4 init sequence and mode-register set | an LPDDR4 init sequence |

: Table 11.2: What the technology changes, as scoped in the research member's README

Which of these diorite will build, at what gear ratio, on which PHY and
board, is not recorded in the tree. Those choices are made when diorite is
taken up.

## The member's README predates the class rule

diorite's `README.md` (a scaffold of 2026-10-11) describes its configuration
intent as a full storage plane with a RAS plane. That is the research
class's store, not this class's, and it predates the class rule that
requests are held in per-bank FIFO queues and never in a CAM store or a
search of any kind (Chapter 4). The class rule is binding; the README is stale and is
listed in Table 14.3.

## Status

| Technology | Status | Evidence |
|---|---|---|
| DDR4 | Planned | no RTL under `perf-efficient-ip/diorite-ddr4-lpddr4/` but the scheduler settings file, which holds granite's values; no rig under `projects/fpga-systems/` |
| LPDDR4 | Planned | same |

: Table 11.3: diorite status at commit ae51a748f with the fixes of 2026-12-27 applied

There are no measured results for this member.
