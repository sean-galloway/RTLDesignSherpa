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

# MC-040: Rowhammer Guard

**Status:** **Planned (MC-040)**

## Why

DDR3 is the generation where rowhammer was found (Kim et al., ISCA 2014):
repeated activation of an aggressor row disturbs its physical neighbours
before their next refresh. A research controller that shows a mitigation and
its bandwidth cost is a useful feature, and nothing in the family does it.

## New FUB: `mc_rowhammer_guard` (common-ip)

Watches ACTs on the fire-side command stream (the stream `mc_page_policy`
already takes, `mc_scheduler_plane.sv:697-703`; the bank-timer event stream
`evt_bank` / `evt_row`, `:395`, carries the same main-lane ACTs). With
`DUAL_ISSUE` the row lane's ACTs are **not** on `evt_*`: they are `a2_act` /
`a2_bank` / `a2_row` (`:406-408`, merged into the global timers' ACT count at
`:840`). The guard must watch both lanes or it undercounts exactly the
bank-parallel traffic the row lane exists for. Two modes behind one
parameter:

| Mode | Mechanism | State |
|------------|---------------------------------------------|-----------------------|
| PARA | on each ACT, with probability p from an LFSR, schedule a refresh of row - 1 or row + 1 | an LFSR and a one-entry pending victim |
| counter table | Graphene-style top-K table of activated rows per refresh window; on reaching a threshold refresh row - 1 and row + 1 and clear the entry | K entries of `{bank, row, count}`, reset every tREFW |

: Table 3.5.1: Rowhammer guard modes

"Row - 1 / row + 1" is the logical neighbour; the physical neighbour depends
on the device's internal row remapping, which the controller cannot see. This
is a known limit of controller-side mitigation and the book records it rather
than hiding it.

## Hook: the maintenance slot

The victim refresh is an ACT of the victim row followed by its PRE, issued
through the generic maintenance slot `maint_req_i`, `maint_grant_o`,
`maint_op_i`, `maint_bank_i`, `maint_row_i`, `maint_col_i`, `maint_extra_i`,
`maint_busy_i` (`mc_scheduler_plane.sv:274-281`), which both cores arbitrate:
FR-FCFS at `mc_cmd_arb_frfcfs.sv:315-322`, grant at `:2261`; BANK_PICK at
`mc_cmd_arb_bank.sv:330-337`, grant at `:1321`.

**State of the slot per controller.** On gabbro and scoria it is tied off
(`gabbro_core.sv:1286-1293`, `scoria_core.sv:1122-1129`): ZQCS uses its own port, so the guard would be the
only DDR3 client. On pumice the slot carries `mc_training_plane` (LPDDR2 ZQ
and MRR DQ calibration); a guard on pumice is a second client and needs an
arbiter in front of the slot. That is out of scope for the first consumer.

## A slot rule the guard cannot pass today

Both cores grant the slot only when **every bank is idle**:
`w_maint_safe = !w_any_active && ...` (`mc_cmd_arb_frfcfs.sv:2151-2154`) and
`w_maint_safe = w_all_act_ready && ...` (`mc_cmd_arb_bank.sv:1268`). The rule
fits the training commands it was written for (MRR, ZQ). A victim ACT can be
granted under it, but the victim's PRE cannot: after the ACT the victim bank
is active, so the second request waits for the slot to become safe, which it
never does while the victim row is open. Unless something else closes the row
(the page policy's idle timeout, a demand conflict, a refresh), the guard
deadlocks the slot.

Four ways out, to be chosen at implementation:

0. an **atomic ACT-then-PRE maintenance sequence**: one slot request that the
   core expands into the victim ACT and, after tRAS, the victim PRE, holding
   the slot (and `maint_busy_i`) between them, so the all-idle rule is checked
   once at the ACT;
1. a slot op class "PRE of the row this slot opened", granted with the normal
   per-bank PRE readiness instead of the all-idle rule;
2. victim refresh as **ACT with auto-precharge semantics**: issue the ACT and
   let the bank timer close it after tRAS (needs a bank-timer `set_ap` on a
   maintenance ACT, which no command has today);
3. the guard requests only the ACT and relies on the page policy's timeout
   close, with a hold on the guard until the bank is idle again.

Whether both cores stamp the bank timers (`evt_act`) for a maintenance-slot ACT
the same way they do for a demand ACT, and whether `OP_ACT` / `OP_PRE` through
the slot are accepted by both cores' output-safety gates, **must be verified**
before the guard is built: today the slot has only ever carried MRS-class and
ZQ commands. Whatever is chosen goes in both cores behind one parameter.

`maint_busy_i` is the slot's demand block: the guard holds it from the victim
ACT until the victim PRE fires, so no demand command lands on the victim bank
in between.

## CSRs and telemetry (proposed)

- `RH_CTRL`: `mode` (0 off, 1 PARA, 2 table), `para_p` (probability as an LFSR
  compare), `threshold`, table reset period (tREFW in tREFI units).
- Telemetry: neighbour refreshes issued, cycles the slot was held, bandwidth
  spent (maintenance ACT/PRE count against demand column count).
- Build parameter `HAS_RH_GUARD` (default 0): not instantiated, slot tied off
  as today; pumice and granite unchanged.

## Verification

- A hammer pattern in the characterization harness: two aggressor rows in one
  bank, alternating, at the highest ACT rate tRC allows.
- Sim: neighbour refreshes observed on the DFI wire for the pattern (PARA by
  rate over a long run, the table deterministically at the threshold), with the
  JEDEC command-stream checker armed.
- Board: the same pattern on the Genesys2, with the neighbour-refresh counter
  read back by name.
- Cost: the normal Genesys2 cells with the guard on, against the same bitstream
  with it off.
