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

# Pick Cores (`mc_cmd_arb_frfcfs`, `mc_cmd_arb_bank`)

**Location:** `common-ip/rtl/fub/` / **Parent:** `mc_scheduler_plane` / **Status:** built; `mc_cmd_arb_frfcfs` by default, `mc_cmd_arb_bank` selectable through `SCHED_CORE` (`scoria_core.sv:102`, `:966`)

> **Owned by common-ip.** Both cores, their pipelines and their fire-stage
> invariants are in
> `common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md`
> and the knob inventory `common-ip/docs/mc_scheduler_knobs.md`. Proofs:
> `formal/mc_common/mc_cmd_arb_frfcfs`, `formal/mc_common/mc_cmd_arb_bank`.

These two cores replaced `scoria_cmd_arbiter`, which `scoria_core` had
stopped instantiating before TASK-010 and which TASK-010 deleted with
`formal/scoria/cmd_arbiter`.

## The two cores side by side

| Aspect | `mc_cmd_arb_frfcfs` (FR-FCFS) | `mc_cmd_arb_bank` (BANK_PICK) |
|-----------------|---------------------------------|------------------------------|
| Input view | per-entry vectors of the CAM store (`*_sch_*_i`) | per-bank head records |
| Pair store | `mc_storage_plane` per-entry vectors (pumice, scoria) | per-bank head records: from `mc_storage_plane` in pumice and scoria, from the per-bank FIFO store or entry store in granite and gabbro |
| Pick | ready row hits first, then oldest; read / write classes with watermarks | per-bank head, winner by class and age |
| Direction register | `r_dir_w` under `RD_PRIO` (`:236`, `:1190`, update `:1907-1959`), plane knob `FR_RD_PRIO` | `r_dir` (`:601`); read-priority mode under `HAS_RD_PRIO` (`:227`, `:1694`) |
| Page decision input | `ap_close_i` (`:286`) via `w_ap_bank` (`:456`) | `ap_close_i` (`:245`) via `w_win_ap_policy` / `w_sel_ap` (`:1113`, `:1563`) |
| Maintenance slot | `maint_*` (`:315-322`); `maint_busy_i` in `w_out_safe` (`:598-608`) | `maint_*` (`:330-337`); `w_maint_safe` (`:1268`), pick (`:1321`) |
| ZQ quiet window | final-gate hold after a ZQCS grant (scoria BUG-002) | `w_zq_busy` in `w_rank_busy` (`:510-518`) |
| Row lane | `DUAL_ISSUE` (`:255`) with `mc_row_lane` | `DUAL_ISSUE` (`:229`) |
| Runtime restart | not supported (`RESTART_QUIESCE` needs BANK_PICK) | `RESTART_QUIESCE` closes every bank while `init_done` is low; not enabled in any scoria build |

: Table 2.10.1: The two pick cores

## Priority order

Both cores give init the bus outright while `init_done` is low, then refresh,
then ZQ and the maintenance slot, then demand. Maintenance is request and
wait: a granted refresh first precharges the open banks through the normal
PRE path and issues REF only once nothing row-affecting is in flight and the
previous tRFC has elapsed.

## The fire-stage authority

Each core re-checks its pick at the fire stage (`w_out_safe`) against the
per-bank readiness, the rank-global windows, the tRFC and tZQCS counters and
`maint_busy_i`, and drops (does not hold) a pick that fails. The command FIFO
push equals the fire by construction (`w_fire_out == cmd_valid_o &&
cmd_ready_i`, pumice BUG-003). Every mode in Chapter 3 that touches a core must
keep that equality.

## DDR3 notes

- A REF on DDR3 is always all-bank (`refpb_mode_i = 0`); per-bank refresh is an
  LPDDR3 path through the REFpb rotor.
- The cores carry no burst-chop notion. A BC4 column would reach them as a
  per-entry bit passed through to the payload (MC-037).
