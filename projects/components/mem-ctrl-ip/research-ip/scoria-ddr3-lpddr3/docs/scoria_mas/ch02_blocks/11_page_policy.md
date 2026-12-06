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

# Page Policy (`mc_page_policy`)

**Module:** `common-ip/rtl/fub/mc_page_policy.sv` / **Parent:** `mc_scheduler_plane` (`HAS_PAGE_POLICY = 1`, `mc_scheduler_plane.sv:673-712`) / **Status:** built; scoria takes the plane default `HAS_PAGE_POLICY = 1` (`scoria_core.sv:927-967` does not override it)

> **Owned by common-ip.** Signal-level description:
> `common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md`
> (page-policy section).

## Purpose

The runtime paging engine. It produces two things:

1. The per-bank auto-precharge decision, `ap_close_o` (`:128`) with
   `ap_mode_en_o`, which both pick cores consume: FR-FCFS as `w_ap_bank`
   (`mc_cmd_arb_frfcfs.sv:456`), BANK_PICK in `w_win_ap_policy` and
   `w_sel_ap` (`mc_cmd_arb_bank.sv:1113`, `:1563`).
2. A background precharge request for a row whose idle timer expired,
   `timeout_pre_req_o` / `timeout_pre_bank_o` (`:133-134`), which the pick core
   issues as its lowest-priority pick under every JEDEC gate.

Plus the page telemetry behind `PAGE_STATS_HIT/MISS/EMPTY` and the
command-class counters.

## Modes (`PAGE_POLICY_CFG.policy_mode`, `:190-230`)

| Code | Name | Close mechanism |
|---------|---------------------|--------------------------------------------------|
| 0 | default | the pick's own rule: `page_policy_i` CLOSE, or the close-on-drain auto-precharge (`CLOSE_ON_DRAIN`) |
| 1 | static_open | none |
| 2 | static_close | auto-precharge on every column |
| 3 | fixed_open | idle timeout after `PAGE_TIMEOUT_CFG.tr_init` idle cycles; `tr_init = 0` disables the timer |
| 4 | hybrid (drain_timeout) | auto-precharge on a known conflict; on a drained queue only where the bank's history allows; else the idle timeout |
| 5-7 | retired | fall through to the build default |

: Table 2.11.1: mc_page_policy modes

## What it watches

The policy is trained on the **issued command stream at the fire side**:
`cmd_valid_i` (the core's `a_cmd_valid && a_cmd_ready`), `cmd_op_i`,
`cmd_bank_i`, `cmd_row_i` (`mc_page_policy.sv:106-109`, wired at
`mc_scheduler_plane.sv:697-703`), plus the row-lane `cmd2_*` inputs and the
registered per-bank row image. It does not read the bank-timer event stream
(`evt_bank`, `evt_row`, `mc_scheduler_plane.sv:395`); the FIFO-side tap was
abandoned because a command reached the policy an arbitrary number of cycles
after the bank image had moved (BUG-030).

## scoria differences

- Reset values. The regenerated RDL still resets `policy_mode` to 3 and
  `tr_init` to 2; pumice moved `tr_init` to 0 on 2026-10-23 (pumice TASK-048:
  with the armed close-on-drain, the 2-cycle timer closed banks whose generator
  merely had nothing in the window). TASK-010 kept scoria's reset. Which value
  is right on DDR3 needs the perf-proxy comparison against gabbro, which has
  not been run.
- scoria builds `PP_OPEN_DRAIN_ARM = 1` (`scoria_core.sv:117`, passed at
  `:958`) and `CLOSE_ON_DRAIN = 1` (`:105`, `:942`), pumice's research values.
- The page-policy override `REFRESH_TUNING.page_policy_or` selects OPEN or
  CLOSE for `page_policy_i` in software encoding (`scoria_top.sv:363-372`).
- The per-bank row-close predictor of MC-039 is a new mode of this block
  (Chapter 3.4).
- The `scoria_page_policy` copy was deleted in TASK-010.
