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

# DDR3 Modes: the Common-Core Rule

**Status:** all four modes **Planned**, filed 2026-12-05 as memory-controllers
MC-037 to MC-040 (Micro Architect: "yes scoria, go with your four picks;
implement with an eye to the future where the scheduler/arbiter are common for
FR-FCFS, and a scheduler/arbiter common for age fifo's storage"). Each was
blocked on scoria TASK-010, which has since rebuilt scoria on the common planes
(working tree, not yet committed). None of the four modes exists in any RTL.

This chapter is the MAS-depth companion of the HAS chapter on the same four
modes (`../scoria_has/ch03_architecture/08_ddr3_modes.md`, HAS Chapter 3.8). For each it names the hook (the existing signal with its file and line),
the proposed new ports and CSR fields (names only; no offsets are assigned
until the RDL is regenerated), how each pick core consumes it, and the
verification that closes it.

## The rule

Every DDR3 mode attaches at a scheduler-plane interface that **both** pick
cores already consume, not inside one arbiter:

- `mc_cmd_arb_frfcfs`, FR-FCFS on the CAM store (pumice, scoria);
- `mc_cmd_arb_bank`, BANK_PICK on the per-bank FIFO store (granite, gabbro).

Where a core needs its own term, the term goes in both cores behind the same
parameter. Each mode **defaults off**, and pumice and granite build
**bit-identical** with it off: their proxy cells and regressions do not move.
This is the DDR2 rule that DDR3 work never changes working DDR2 behaviour.
scoria is the first consumer, gabbro the second.

## The four hooks

| Mode | Hook | Where it is today | Plane change |
|----------|-----------|--------------------------------|---------------------------|
| MC-037 (BC4 on the fly) | A12 in the column payload | not driven: the formatter puts `cmd_col_i` on the address with A10 only (`mc_xddr3_dfi_cmd_formatter.sv:155-189`) | one bit through the store, the command word (`CMD_W1`, `mc_scheduler_plane.sv:1202`) and the DFI plane |
| MC-038 (elastic refresh, write drain) | `ref_soon` from the refresh controller | absent: `mc_xddr3_refresh_ctrl` exports only `pending_refreshes_o` (`:108`) and `obs_pullin_credit_o` (`:120`) | one new plane input to both cores' direction registers |
| MC-039 (row-close predictor) | the per-bank `ap_close` vector | `ap_close_o` of `mc_page_policy` (`:128`), reaching the cores as `w_pp_ap_close` (`mc_scheduler_plane.sv:710`) | none at the plane; a new mode in `mc_page_policy` |
| MC-040 (rowhammer guard) | the maintenance slot | `mc_scheduler_plane.sv:274-281`; tied off on gabbro (`gabbro_core.sv:1286-1293`) and scoria (`scoria_core.sv:1122-1129`) | a new common FUB on the slot; a slot-rule change for the victim PRE (Chapter 3.5) |

: Table 3.1.1: The four modes and their hooks

## Bit-identity check, common to all four

Each mode lands with the same gate before it is accepted:

1. pumice and granite rebuilt from clean with the mode's parameter at its
   default, and their full suites run (`make clean-all && make
   run-all-full-parallel` in each area);
2. their perf proxy cells re-run and compared cell by cell against the
   baseline: equal, not "within noise";
3. where the mode adds RTL inside a pick core, the core's formal suite in
   `formal/mc_common/` re-run, and any new assertion mutation-checked.
