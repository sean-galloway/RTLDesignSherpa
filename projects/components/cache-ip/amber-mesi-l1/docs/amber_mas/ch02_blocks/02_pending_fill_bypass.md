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

# Pending-Fill Bypass Register

**Module:** `l1_pending_fill_bypass.sv` (leaf, instantiated by `l1_control`)
**Location:** `projects/components/cache-ip/common-ip/rtl/fub/`
**Status:** RTL landed (Task 4); built as a leaf (DECISION D-2) so Task 13
proves it standalone. Integration scenarios:
`dv/testplans/amber_pending_fill_bypass_testplan.yaml` (via the
`l1_control` suite).

---

## Purpose

While a fill is outstanding, a snoop may arrive for the same line. The pending-fill bypass register lets `l1_control` answer that snoop with the post-fill state and any fill beats already received, before the tag and data arrays have been updated. This is the only place in amber where a line can be observed in a state that has not yet been committed to the arrays, so its correctness is a SymbiYosys target (Task 13).

---

## Register Fields

| Field | Width | Meaning |
|-------|-------|---------|
| `pf_addr` | `ADDR_WIDTH - OFFSET_WIDTH` | Line address (tag + set index) of the fill. |
| `pf_state` | 3 | State that will be installed when the fill completes. |
| `pf_data_valid` | `FILL_BEATS` | Per-beat mask: bit[i] is 1 when fill beat i has been received. |
| `pf_active` | 1 | Register is valid and the fill is still outstanding. |

The register is loaded in `CTRL_MISS_FILL` when the fill is launched. `pf_state` is determined by the request type:

- Read miss to shared → `STATE_S`
- Read miss to exclusive → `STATE_E`, only with `READ_FILL_E = 1` (amber TASK-006: the cache is the only coherent master, as in peregrine). Every other build installs S, because the fabrics do not return IsShared (ch03/03).
- Write miss (whole-line allocate) → `STATE_M`

**An upgrade (`CLEAN_UNIQUE`) does NOT load the register** (MINOR-1
decision, pinned by the `UpgradeNoBypassArm` directed test): an upgrade
carries no fill data in flight — the line stays installed in S and snoops
are answered from the tag array on port B — and a bypass armed with no
beats would deadlock the CD channel against `pf_data_valid` bits that can
never set. The load is qualified `!upgr_q` in `l1_control`.

`pf_data_valid` is updated as each R beat is accepted by `l1_fill` (the
`ctrl_fill_beat_valid`/`ctrl_fill_beat_idx` strobe, MAS ch02/06). The
snoop responder can forward fill beats whose `pf_data_valid` bit is set; beats not yet received stall the CD channel until they arrive. With `PF_GUARD=1` that wait only happens once at least one beat has landed (below), which the book allows; with no beat in, the snoop is answered not present.

---

## Match Logic

A snoop matches the pending-fill bypass when:

```systemverilog
pf_active &&
(snoop_line_addr == pf_addr)
```

The line address is `{tag, set_index}`; the line offset is ignored. The kmap workbook contains a small optional bypass-match sheet, but the match is a single equality compare; the sheet is included only if it earns its place as a teaching aid.

### PF_GUARD: grant against the fill only when the fill is real

`l1_control` grants a matching snoop against the pending fill only once a
fill beat has landed (`PF_GUARD=1`, default `1'b0`; parameter on both
`l1_control` and `l1_core`; `amber_top` and `amber_ace_top` set `1'b1`).
Until then the match is answered from the installed tag state (not present,
no transfer), and the fabric serializes the two fills. This is Chinnakonda
§7.8's rule: with no fill data received, answer not present; once data has
arrived, the snoop may wait for the rest; never make the answer depend on
another event. It began as amber BUG-002 (`ab308d108`), where a fill whose
AR was still seeking acceptance could never produce beats while the pair
fabric waited for this very snoop, and the guard was then "AR accepted".
amber BUG-009 (2026-12-10) widened it to "a beat landed", because an
interconnect such as onyx's POS can accept the fill's AR and still hold its
data behind the snooping transaction. Standalone benches without such a
fabric leave `PF_GUARD=0` and keep the classic behavior.

---

## Timing

| Cycle | Event |
|-------|-------|
| `CTRL_MISS_FILL` entry | `pf_active` set, `pf_addr` and `pf_state` loaded, `pf_data_valid` cleared. |
| Each accepted R beat | Corresponding `pf_data_valid` bit set by `l1_fill` done-strobe. |
| Snoop arrives during fill | If match, `CRRESP` and CD beats sourced from bypass register; otherwise normal tag lookup. |
| `CTRL_FILL_WRITE` | Bypass register contents written to arrays; `pf_active` cleared. |
| `CTRL_REPLAY` | Original request now hits the installed line. |

The critical correctness property is **state-accuracy**: the bypass register must answer with the post-fill state, never the pre-fill (Invalid) state. A snoop that would invalidate the line after the fill must see the post-fill state and then be allowed to perform its invalidation in the normal snoop path. The invalidation/downgrade itself is NOT a register field (MAS ch02/02 names exactly the four fields above): it is control-side context (`pend_vld`/`pend_state`), armed by a snoop whose Table-3.0 next-state differs from the resolved reference state and consumed at `CTRL_FILL_WRITE` — **invalidation-sticks**: once armed, a later downgrade snoop does not overwrite an armed I (gem5 `IS_I` `.sm:1390`; mapping-notes divergences 3/8; the `_im_step` fixed-point corner is pinned by the `ImStepPendingClearCorner` directed test and five new oracle table rows).

---

## Snoop vs Fill Ordering

If a snoop arrives for the pending line and requires data transfer, the CD beats are sourced from whichever copy is available:

- If the beat has already been received (`pf_data_valid[i] == 1`), it is forwarded directly from the fill-path register.
- If the beat has not yet arrived, the snoop responder stalls on `cd_ready` until the beat arrives, then forwards it. With `PF_GUARD=1` this applies only once a beat has landed; with none in, the match is answered not present (PF_GUARD, above).

The fill still completes normally into the arrays after `RLAST`. The snoop does not cancel the fill; any state change caused by the snoop is applied after the fill commits.

---

**Last Updated:** 2026-10-07 (Task 4: RTL landed)
