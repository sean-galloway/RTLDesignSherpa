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

# MC-038: Elastic Refresh with Write Drain

**Status:** **Planned (MC-038)**

## What exists

`mc_xddr3_refresh_ctrl` already postpones up to 8 refreshes under demand and
pulls up to 8 in when idle (`postpone_limit_i`, `pullin_limit_i`, `:86-87`;
`POSTPONE_MAX = 6`, pull-in clamp 8, `:192-196`), with the TASK-001 elastic
streak thresholds (`:91-93`) and TCR derate (`:96-97`). What nobody does is
**use the window**: when a refresh is about to be forced, the bus is still
full of reads, and the tRFC blackout lands on them.

## The hook: `ref_soon`

A new output of the refresh controller, `ref_soon_o`, high when either

- the pending backlog has reached a CSR threshold (`r_pending >=
  ref_soon_thresh`, with the threshold at most `POSTPONE_MAX` so the warning
  always precedes the forced request), or
- a pull-in is about to start (idle streak reached and the credit below
  `w_pull_eff`).

`ref_soon_thresh = 0` disables the output. On pumice and granite the refresh
controller is the xDDR2 one inside the scheduler plane; the plane input is tied
0 there and both cores' new term reduces to nothing.

The plane gains one input, `ref_soon_i`, routed to both pick cores.

## Both cores

| Core | Existing term | Behaviour while `ref_soon_i` |
|--------------|------------------------------------------|------------------------|
| FR-FCFS | the `RD_PRIO` direction register `r_dir_w` (`mc_cmd_arb_frfcfs.sv:1190`, next-state `:1907-1959`), built by the plane knob `FR_RD_PRIO` | force `w_dir_nxt = 1` (writes own the column bus) while writes are queued; no new read-row ACTs |
| BANK_PICK | the direction register `r_dir` (`mc_cmd_arb_bank.sv:601`), read-priority mode under `HAS_RD_PRIO` (`:227`, `:1694`) | force `r_dir = 1` while write heads exist; no new read-row ACTs |

: Table 3.3.1: How each core consumes ref_soon

"Stop opening new rows in banks with nothing queued" (the MC-038 wording) is
read here as: while `ref_soon` holds, do not ACT a row for a read; queued writes
to open or closed rows proceed. Rows only ever open for a queued request, so
the literal reading constrains nothing; the useful one leaves the banks
precharged when the refresh's precharge-all sequence starts. This
interpretation should be confirmed before implementation.

Both changes sit behind one parameter (`HAS_REF_SOON`, default 0) in both
cores. The forced direction must not cross the fire-stage authority: the term
goes in the direction next-state and the ACT class mask, never in
`w_out_safe` (pumice BUG-003, `w_fire_out == cmd_valid_o && cmd_ready_i`).

FR-FCFS without `FR_RD_PRIO` has no direction register; there `ref_soon`
raises the write class by lowering the effective `wr_high_wm` to 1. scoria
builds `FR_RD_PRIO = 1`, so this is a pumice-only fallback.

## CSRs and telemetry (proposed)

- `REF_CTRL` or a new register: `ref_soon_thresh` (reset 0 = off),
  `ref_soon_drain_en` (reset 0).
- Telemetry: refreshes issued postponed / on time / pulled in (the first and
  last exist as `REF_STATS_POSTPONE` / `REF_STATS_PULLIN`; on time is
  `REF_STATS_REF` minus both), reads delayed by a refresh (new: a read pending
  while tRFC runs), cycles with `ref_soon` high.

## Done when

Measured on the Genesys2 mixed and refresh-heavy cells against the same
bitstream with `ref_soon_thresh = 0`; taken or not taken on the numbers.
pumice and granite bit-identical.
