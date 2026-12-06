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

# Open Issues

What separates this edition from a 1.0, with the tracker item that owns each.
Tracker items are written with their area (scoria, memory-controllers).

## Design and RTL

| Item | Owner | State |
|---------------------------------------------------------|--------------------------|---------------------------|
| Scoria on the common planes: landed in the working tree (Chapter 2.3); commit after review | scoria TASK-010 | awaiting the Micro Architect's review, uncommitted |
| Perf proxy cells against gabbro at the same clock and `--txn-scale` | scoria TASK-010 | not done |
| A quiescing init restart on the FR-FCFS core: `mc_scheduler_plane` accepts `RESTART_QUIESCE` only with BANK_PICK (`mc_scheduler_plane.sv:374-377`), so scoria restarts unquiesced in every build (`scoria_core.sv:61-65`, `:813`, `:832`) | scoria TASK-010 (recorded open) | not available; restart only while idle |
| ZQ placement 1 inert: `mc_xddr3_training_plane` ties the ZQ controller's `demand_i` to 0 (`mc_xddr3_training_plane.sv:104`); affects gabbro too | memory-controllers BUG-008 | open |
| `formal/scoria/` holds no proofs: the `cmd_arbiter` and `addr_mapper` proofs went with their RTL, and every block scoria now uses is proved (where proved at all) under `formal/mc_common/` | scoria TASK-010 | standing; nothing scoria-local left to prove |
| The stale `test_scoria_bank_timer.py` (written against `mc_bank_timer`'s pre-MC-007 ports) | scoria TASK-010 | retired (deleted) |
| The remaining scoria fub and macro tests (named for blocks now in common-ip) not re-run in TASK-010's report | scoria TASK-010 | to confirm |
| Scoria board clock: does FR-FCFS on eight DDR3 banks close 100 MHz on the Kintex-7? | scoria TASK-010 / board work | not measured; no synthesis run |
| `PAGE_TIMEOUT_CFG.tr_init` reset 2 vs pumice's 0, re-measured on DDR3 | scoria | open; TASK-010 kept 2 |
| `policy_mode` 4 (drain timeout) undescribed in the scoria and pumice RDL | scoria | description fix; not made in the TASK-010 regeneration |
| CSR fields carried but not wired (`CTRL.init_start`, `soft_reset`, `pwr_req_*`, `PASR_*`, `TEMP_DERATE_RANK0`, `INIT_TUNING`, `STATUS_HISTORY`, most of `STATUS`; Chapter 6.3) | scoria | open: wire, or mark reserved |
| `BANK_RD_PRIO` defaults to 0, so a default scoria BANK_PICK build has no read-priority direction register (gabbro builds it); MC-038's write drain needs it | scoria | a parameter choice for the first BANK_PICK experiment |
| `mc_xddr3_init_sequencer` header still says scoria leaves `cke_o` open (`mc_xddr3_init_sequencer.sv:8`) | common-ip (comment fix) | open |
| BC4 on the fly: keep as a power mode or replace with a bandwidth mode | memory-controllers MC-037 | open; the Micro Architect's call |
| Guard against MR0 on-the-fly programming while A12 is undriven | MC-037 (should land regardless of the decision) | open |
| Elastic refresh with write drain (`ref_soon`) | memory-controllers MC-038 | open |
| Per-bank row-close predictor in `mc_page_policy` | memory-controllers MC-039 | open |
| Rowhammer guard; the maintenance slot's safe-point rule for an ACT + PRE pair; slot sharing on pumice | memory-controllers MC-040 | open |
| `tWLMRD` maximum: pick the policy value (`WRLVL_TIMING1.t_wlmrd_max`, reset 4096 cycles) | this book | a one-line decision |
| `mc_xddr3_refresh_ctrl` header says the postpone clamp is 7; the RTL clamps to 6 (`mc_xddr3_refresh_ctrl.sv:192`) | to file (comment fix) | open |
| LPDDR3: power-down and self-refresh decided on LPDDR3's own terms; no LPDDR3 board | scoria TASK-003 (rescoped by TASK-010) | deferred until an LPDDR3 device is in scope |
| MPR read leveling and a runtime MRS path | not filed | not planned; host leveling through the PHY is sufficient on the Genesys 2 |

: Open design and RTL items

## Documentation

| Item | State |
|--------------------------------------------------------------------------------------|------------------------|
| Re-check the scoria-RTL citations once TASK-010 is committed (they are to the working tree of 2026-12-05) | after the commit |
| The MC-037 turnaround caveat is from memory of JESD79-3F; confirm against the spec | when the spec is to hand |
| Field-level CSR reference stays the generated `regs/generated/docs/scoria_csr.md` | standing |

: Open documentation items

## Closed by this edition

- Decision D3 (a private `scoria_pkg`) is superseded by the family package
  `mc_common_pkg` (Chapter 5.1).
- The requirement to expose the DFI low-power request ports is withdrawn with
  the power-down pair (Chapter 3.5).
- scoria TASK-008 (reconcile the old HAS to a 1.0) is superseded by TASK-011,
  of which this edition is the HAS half.
- The scoria-only FUBs, `scoria_scheduler_plane` and `scoria_page_policy` are
  retired; CKE, static ODT, the `tphy_wrdata` offset and the Ocelus plane are
  built (TASK-010, working tree).
