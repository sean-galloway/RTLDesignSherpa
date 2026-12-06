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

# Retired scoria FUBs and the Dormant Pair

**Status:** retired; deleted from the working tree by scoria TASK-010

The 0.3 edition gave each of these blocks a page. They were scoria's own copies
from before the promotion to common-ip, or blocks the family stack does not
use. TASK-010 deleted them with their filelists, their fub and macro tests and
TB classes, and the two tracked formal directories (`formal/scoria/cmd_arbiter`,
`formal/scoria/addr_mapper`). This page keeps the reason each one went, so the
deletion is not mistaken for lost work; their history stays in git.

| Block | Instantiated before TASK-010 | Replaced by | Why it went |
|------------------------------|----------------|--------------------------|------------------------------|
| `scoria_scheduler_plane` | yes, by `scoria_core` | `mc_scheduler_plane` direct (`scoria_core.sv:927`), DDR3 blocks at core level | pumice and gabbro instantiate the common plane directly; the wrapper was the only thing that kept scoria on its own path |
| `scoria_page_policy` | yes, inside the wrapper | `mc_page_policy` (`HAS_PAGE_POLICY = 1`) | a copy of the common block that would drift; MC-039 lands in the common block |
| `scoria_cmd_arbiter` | no | `mc_cmd_arb_frfcfs` / `mc_cmd_arb_bank` | superseded when the common pick core went in; its BUG-001 and BUG-002 fixes live in the common cores |
| `scoria_addr_mapper` | no | `mc_addr_mapper` in the intakes | never wired after the AXI plane moved to common-ip |
| `scoria_powerdown_ctrl` | no | nothing | the dormant power-down engine (below) |
| `scoria_dfi_signal_pack` | no | nothing | the dormant DFI pack stage (below) |

: Table 2.13.1: scoria-only RTL TASK-010 retired, and its replacement

The old `test_scoria_bank_timer.py` went in the same sweep: it drove
`mc_bank_timer` through ports that changed in memory-controllers MC-007 and had
been stale since; the timer's coverage is `formal/mc_common/mc_bank_timer`.

## The dormant pair

`scoria_powerdown_ctrl` (idle-detect, power-down entry, self-refresh) and
`scoria_dfi_signal_pack` (a registered pack stage owning
`dfi_dram_clk_disable`) were kept uninstantiated on purpose: on the DDR3
board target the reference controller (LiteDRAM's generated DDR3 core) has no
power-down engine either and holds CKE high after init, so scoria holding CKE
high is parity, not a shortfall. They were kept as the starting point for
LPDDR3 power-down, where self-refresh is the normal idle state and deep
power-down needs the clock-disable signal.

Pumice removed its equivalents on 2026-10-11 ("low-power entry is a
scheduler maintenance concern, not a standalone FUB"), and the family stack
has no power-down block. TASK-010 removed scoria's pair on the same reasoning.
LPDDR3 power-down, when it is in scope, starts from a family design (a
maintenance client of the scheduler plane driving CKE through the init
sequencer's `cke_o` path, now presented as `dfi_cke_o`), not from these files.

**What the DFI surface keeps.** `OP_SREFE`, `OP_SREFX` and `OP_DPDE` still
fall to the formatter's default arm as NOP (Chapter 2.12). `scoria_top` has no
`dfi_dram_clk_disable` port.
The regenerated `scoria_csr` still carries the power-request bits
`CTRL.pwr_req_low_power`, `pwr_req_dpd`, `pwr_req_active`,
`pwr_req_self_refresh` and the PASR masks; no hardware reads them (Chapter 5).
