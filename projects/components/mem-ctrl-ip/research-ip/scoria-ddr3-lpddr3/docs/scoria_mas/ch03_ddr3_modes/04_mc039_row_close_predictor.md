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

# MC-039: Per-Bank Row-Close Predictor

**Status:** **Planned (MC-039)**

## Why

Paging today is open, close, the idle-timeout close and the hybrid
(`mc_page_policy` modes 0-4, Chapter 2.11); the old HAPPY hybrid was retired.
A small per-bank history (did the last rows opened in this bank get a second
hit?) predicts whether to auto-precharge the last column or keep the row.

## Hook: the per-bank `ap_close` vector

`mc_page_policy.ap_close_o` (`:128`) with `ap_mode_en_o` already reaches both
pick cores through `w_pp_ap_close` (`mc_scheduler_plane.sv:710`): FR-FCFS as
`w_ap_bank` (`mc_cmd_arb_frfcfs.sv:456`), BANK_PICK in `w_win_ap_policy` and
`w_sel_ap` (`mc_cmd_arb_bank.sv:1113`, `:1563`). The predictor is a new mode of
`mc_page_policy`; **no arbiter and no plane change**.

## What it trains on

The issued command stream at the fire side, which the plane already gives the
policy: `cmd_valid_i` (= `a_cmd_valid && a_cmd_ready`), `cmd_op_i`,
`cmd_bank_i`, `cmd_row_i` (`mc_page_policy.sv:106-109`, wired at
`mc_scheduler_plane.sv:697-703`), plus `cmd2_*` for the row lane and the
per-bank row image. **Not** `evt_bank` / `evt_row`: those are the bank-timer
event stream (`mc_scheduler_plane.sv:395`), and the MC-039 filing names them
loosely. The fire-side stream is the right one, for the reason the policy was
moved onto it (BUG-030: a FIFO-side tap saw commands an arbitrary number of
cycles after the bank image moved).

## Mechanism (proposed)

Per bank: a column count since the last ACT, and a 2-bit saturating counter.

- On ACT to bank b: clear the column count.
- On a column to bank b: increment the column count (saturating at 2).
- On the close of bank b's row (PRE, auto-precharge, or a refresh's
  precharge): if the row saw two or more columns, increment the counter, else
  decrement it.
- `ap_close_o[b] = (counter[b] < close_thresh)`: predict "no second hit, close
  after this column".
- Mispredict: a predicted close followed by an ACT to the same row in the same
  bank (the row image the block already keeps tells it).

## The history this must beat

Two earlier predictor attempts drove auto-precharge and lost. Retired mode 5
(`adapt_access`) fed a predictor into `ap_close_o` and measured **4.9x the
activations and twice the read latency** of a background precharge on
identical traffic (160,006 vs 32,400 ACT), because auto-precharge commits at
the column, before it is known whether more requests to the row are coming, and
fights the FR-FCFS reordering that batches same-row columns
(`mc_page_policy.sv`, retired-mode note after `:230`). The hybrid mode 4
already gates the drained-queue close on bank history.

So MC-039 should be measured in two forms: the predictor driving `ap_close_o`
(the filing), and the predictor driving the background close
(`timeout_pre_req_o`, `:133`) instead, which is cancellable by a late hit.
The second also needs no arbiter change.

## CSRs and telemetry (proposed)

- `PAGE_POLICY_CFG.policy_mode = 5` (`predict`), assigned here. Code 4 is
  taken (drain_timeout / hybrid); 5-7 are retired and fall through to the
  build default today. Reusing 5 follows the precedent of mode 4, which reused
  `adapt_time`'s number; software that still writes 5 expecting the retired
  `adapt_access` gets the predictor instead of the build default, so the
  assignment is open to the Micro Architect's veto.
- `close_thresh` (2 bits) and `pred_out` (0 = `ap_close`, 1 = background
  close) in `PAGE_TIMEOUT_CFG` or a new register.
- Telemetry: predicted closes, predicted opens, mispredicts.
- Build parameter `HAS_ROW_PRED` (default 0): with 0 the block is
  bit-identical, so pumice and granite are unchanged.

## Done when

Measured on the Genesys2 against open page (mode 1), fixed_open (mode 3) and
the hybrid (mode 4) on the same bitstream; taken or not taken.
