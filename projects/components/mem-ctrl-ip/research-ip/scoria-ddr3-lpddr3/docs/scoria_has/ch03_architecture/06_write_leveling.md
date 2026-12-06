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

# Write Leveling and Read Leveling

`mc_xddr3_wrlvl_ifc` (`common-ip/rtl/fub/mc_xddr3_wrlvl_ifc.sv`), inside
`mc_xddr3_training_plane` (`mc_xddr3_training_plane.sv:115`), is the DDR3
write-leveling interface. Built and wired in scoria (`scoria_core.sv:1150-1189`);
gabbro wires the same block (`gabbro_core.sv:1315-1334`). It owns the DFI v3.1 leveling pins
directly and does not use the scheduler's command channel.

## What write leveling is for

On a fly-by command/address topology, DQS arrives at each DRAM at a different
time relative to CK. Write leveling lets the controller discover that skew per
device: the DRAM is put into a leveling mode via MR1, the controller drives a
DQS edge, and the DRAM reports on its prime DQ bit whether that edge arrived
before or after the CK rising edge. The controller walks its DQS delay until the
reported value flips. That flip is the answer.

## The decision: scoria provides the interface, firmware runs the search

This was settled as decision D2. `mc_xddr3_wrlvl_ifc` contains **no search loop**.

The reasoning is the family's standing architectural boundary. A delay-line walk
is PHY calibration: the step size, the number of taps, their monotonicity and
their temperature behaviour are all properties of the PHY, not of DDR3. pumice
made the same call and levels its board from firmware over a CSR passthrough,
with no hardware state machine — thirteen PHY knobs reached indirectly, the
search in a host program, the settled result cached.

The alternative — a hardware FSM — buys independence from a host at the cost of
importing PHY-specific search logic into a portable controller, and of a
calibration bug being a silicon respin instead of a script edit.

**Important:** this is a boundary decision, not an efficiency one. A future
system that needs autonomous leveling should add an external calibration engine
driving this interface, not a search loop inside the controller.

**Corroborated by LiteDRAM.** A DDR3 LiteDRAM core was generated to check this
(`bin/litedram_ddr3_ref.yml`). Its write-leveling support is two CSR fields --
`wlevel_en` to enter the mode and `wlevel_strobe` to emit a DQS pulse -- and
**no state machine whatsoever**: a search for leveling FSM state in the
generated core returns nothing. Software enables the mode, pulses the strobe,
reads the result and walks the delay.

An independent and widely-deployed controller reaching the same conclusion is
worth more than the argument above on its own. It also tells us the *shape* of
the interface that works in practice: enable plus strobe, rather than a
higher-level "do a leveling pass" command.

## What the block owes the system

| Responsibility | Detail |
|---------------------|-----------------------------------------------------------------------------------------|
| DFI leveling handshake | drive `dfi_phylvl_req_cs_n` and observe `dfi_phylvl_ack_cs_n`, with `dfi_phy_wrlvl_cs_n` selecting write leveling; per chip select, per DFI v3.1 |
| MR1 mode | follow the DRAM's write-leveling mode, MR1[7], from the mode-register shadow (`wrlvl_en_i`; `scoria_core.sv:870`, `:1169`, as `gabbro_core.sv:1051`, `:1334`). The block issues no MRS: the MR1 write that sets or clears bit 7 comes from the MR1 CSR through an init (re)run, since there is no runtime MRS path (Chapter 3.5) |
| Timing windows | enforce `tWLMRD`, `tWLDQSEN`, `tWLO` and `tWLOE` as **runtime CSRs** |
| Result capture | present the prime DQ bit's reported value to the host, per chip select |
| Telemetry | `WRLVL_STATUS0` / `WRLVL_STATUS1`: attempts, flips observed, result and its valid, timeout, current state, and whether a leveling pass has ever completed (`scoria_top.sv:289-297`) |

: `mc_xddr3_wrlvl_ifc` responsibilities

## The timing windows

From JESD79-3F:

| Parameter | Value | What the controller must do |
|----------------|-------------|---------------------------------------------------------------------------------|
| `tWLDQSEN` | 25 nCK minimum | wait this long after entering leveling mode before driving DQS low / DQS# high; by its expiry the DRAM has applied ODT to those signals |
| `tWLMRD` | 40 nCK minimum | wait this long before the first DQS pulse. **The maximum is controller-dependent** — the spec explicitly declines to bound it |
| `tWLO` | per speed bin | the DRAM returns the result on the prime DQ bit(s) asynchronously, this long after the DQS edge |
| `tWLOE` | per speed bin | DQ output uncertainty, defined to permit mismatch across DQ bits |

: Write-leveling timing windows

**What the PHY does during leveling, and what it does not.** `s7ddrphy`
exposes exactly `_wlevel_en` and `_wlevel_strobe`, and while leveling is
enabled it forces `rddata_valid` on every phase (so the DRAM's answer returns
through the ordinary read path) and forces `dqs_oe` (so DQS is driven
continuously rather than gated per burst). It contains **no timeout of any
kind** — which is why the maximum below is scoria's to define and not a number
to be read off a PHY.

**Note on `tWLMRD`'s open maximum.** Because JESD79-3F leaves the maximum to the
controller, scoria must *define* one rather than inherit it, and the definition
belongs in the CSR: a host that waits forever for a result it will never get is
indistinguishable from a broken link. The requirement is a CSR-settable timeout
with a distinct status bit, so a leveling attempt that never reports is
reported as a timeout and not as a flip that failed to arrive.

**Note on `tWLOE`.** It exists to allow mismatch *across DQ bits*, which only
matters if the controller samples more than the prime bit. If the
implementation samples one bit, `tWLOE` is inert — and that should be an
explicit, documented choice rather than an accident.

## Read leveling

DDR3 offers a read-leveling aid, the **multi-purpose register** (MPR): with
MR3[2] set, reads return a predefined pattern instead of array data, so read
capture can be trained before any data is written. A controller-run MPR pass
needs three things scoria does not have: a runtime MRS to set and clear MR3[2]
around the reads, a read sequence that does not involve the CAM store, and a
compare against the pattern.

On the Genesys 2 the problem is solved at the PHY: the host walks the
`K7DDRPHY` bitslip and delay CSRs while issuing ordinary writes and reads and
checks the data, the method pumice uses on its board and gabbro's board flow
inherits. The DFI v3.1 read-leveling signals (`dfi_phy_rdlvl_cs_n`,
`dfi_phy_rdlvl_gate_cs_n`) are not driven. An MPR-based read-leveling path is
not planned in TASK-010; if a PHY without host-visible delay controls is ever
targeted, it would be a training-plane client using the generic maintenance
slot.

## The telemetry requirement, and why it is not optional

The `WRLVL_STATUS*` surface is a requirement rather than a nicety, and the reason is a
lesson paid for on pumice's board: a detector that has never fired is not
evidence of anything. pumice's data-integrity CRC checker had never once fired,
and proving it worked required deliberately corrupting the analog eye until it
reported every beat mismatched.

A leveling interface that reports "converged" without exposing the attempts and
the observed flips is the same trap. The requirement is therefore that a host can
distinguish four states: never attempted, attempted and converged, attempted and
timed out, and attempted with no flip found across the whole window.
