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

# The Four DDR3 Modes (MC-037 .. MC-040)

On 2026-12-05 the Micro Architect accepted four DDR3 research modes for
scoria, with a constraint on how they are built: "implement with an eye to the
future where the scheduler/arbiter are common for FR-FCFS, and a
scheduler/arbiter common for age fifo's storage." This chapter specifies each
mode at the architecture level. **All four are Planned. None has RTL.** The
scoria MAS takes each one level down.

| Mode | Tracker | Hook | Default | Status |
|-----------------------|--------------|-------------------------------------|--------------|----------------------|
| BC4 on the fly | MC-037 | the column payload's A12 bit | off | Planned (MC-037), under review |
| Elastic refresh with write drain | MC-038 | `ref_soon` from the refresh controller | off | Planned (MC-038) |
| Per-bank row-close predictor | MC-039 | the per-bank `ap_close` vector | off | Planned (MC-039) |
| Rowhammer guard | MC-040 | the maintenance slot `maint_req_i` .. `maint_busy_i` | off | Planned (MC-040) |

: The four DDR3 modes

## The common-core rule

Every mode attaches at a **scheduler-plane interface that both pick cores
already consume**, not inside one arbiter:

- `mc_cmd_arb_frfcfs`, FR-FCFS on the pooled CAM store (pumice, scoria);
- `mc_cmd_arb_bank`, BANK_PICK on the per-bank FIFO store (granite, gabbro)
  or on head records over the CAM store (scoria with `SCHED_CORE =
  BANK_PICK`).

Where a core needs its own term, the term goes into **both** cores behind the
same parameter. Each mode **defaults off**, and with it off **pumice and
granite build bit-identical**: their proxy cells and regressions do not move.
That is the family rule that DDR3 work never changes working DDR2 behaviour.
Scoria is the first consumer of each mode; gabbro is the second.

"Off" means two things, and both hold for every mode below: the build
parameter that adds the logic defaults to 0 (so the netlist of a core that
does not ask for the mode is unchanged), and when built, the runtime CSR that
enables it resets to 0 (so a scoria bitstream with the mode built behaves as
the baseline until software turns it on).

## MC-037: BC4 on the fly (under review)

**What.** With MR0 `BL = 01`, each RD / WR picks BL8 or BC4 with A12. A narrow
or half-line AXI access (at most half of a BL8, 16 bytes on the Genesys 2)
could drive a 4-beat chop instead of a full burst.

**Hook: the column payload's A12 bit.** A per-entry `bc4` bit is set by the
AXI split when the burst covers at most half a BL8, carried in the storage
plane's schedulable vectors, and passed by **both** pick cores, without any
pick change, into the command word next to `ap`. The formatter drives
A12 = 1 for BL8 and A12 = 0 for BC4 when the mode is on.

| Element | Change |
|---------------|------------------------------------------------------------|
| AXI split / intakes | compute `bc4` per descriptor |
| storage plane | one more bit per entry in the schedulable vectors |
| both pick cores | carry `bc4` through to the command word; no pick, timer or turnaround change |
| formatter | A12 = `!bc4` when the mode is on; today A12 is never driven |
| write data path | mask the unused half of the BL8 data |
| read data path | return 4 beats; the aligner window for a BC4 read |
| CSR | an enable; MR0 `BL = 01` programmed only with it |

: MC-037 changes

**Why it is under review.** Under on-the-fly mode the write-to-read and
read-to-write turnarounds keep their BL8 values and tCCD stays 4 nCK (Chapter
2.6; a caveat taken from memory of JESD79-3F, which is not in the repository).
So OTF BC4 saves I/O and array power on narrow beats and **buys no
bandwidth**. The tracker item stays open for the Micro Architect's call: keep
it as a power mode with its saving estimated and the MB/s shown unchanged, or
replace it with a scheduler mode that moves MB/s.

**Off.** A12 stays 0 as today and MR0 stays fixed BL8. Pumice and granite are
DDR2 and never see the bit; the CAM and head-record widths grow only when the
parameter is set.

**A hazard that exists today, independent of the mode.** Because the formatter
never drives A12, programming MR0 OTF on the current RTL would chop every
command (Chapter 3.7). MC-037 should land a guard (MR0 OTF accepted only with
the enable) whether or not the mode is kept.

## MC-038: elastic refresh with write drain

**What.** `mc_xddr3_refresh_ctrl` already postpones up to eight refreshes
under demand and pulls up to eight in when idle (Chapter 3.4). What is
missing is **using the window**: when a refresh is about to be forced, or a
pull-in is about to start, close rows and drain queued writes so the tRFC
blackout lands on a bus that had nothing better to do, and resume reads right
after.

**Hook: `ref_soon` from the refresh controller.** A new plane-level output of
`mc_xddr3_refresh_ctrl`: high when the remaining postpone credit falls below a
CSR threshold, or a pull-in is about to start. It enters `mc_scheduler_plane`
as an input both cores read.

| Core | On `ref_soon` |
|---------------------|-----------------------------------------------------------------------------------------|
| `mc_cmd_arb_frfcfs` | force the read-priority direction register to writes (`r_dir_w`, `mc_cmd_arb_frfcfs.sv:1190`); do not open rows in banks with nothing queued |
| `mc_cmd_arb_bank` | force its direction register to writes (`r_dir`, `mc_cmd_arb_bank.sv:601`); do not open rows in banks with nothing queued |

: MC-038 consumption by the two pick cores

The FR-FCFS direction register exists only when `FR_RD_PRIO = 1` (pumice and
scoria set it, `scoria_core.sv:113`); the BANK_PICK one only with
`HAS_RD_PRIO = 1` (gabbro sets it; scoria's `BANK_RD_PRIO` defaults to 0,
`scoria_core.sv:131`, so a scoria BANK_PICK build must set it to get the
mode). A build without the register does not get the write-drain half of the
mode, and the MAS states that as a build constraint.

**Telemetry.** Refreshes issued postponed, on time and pulled in, and reads
delayed by a refresh.

**Off.** `ref_soon` tied 0 at the plane input; pumice's
`mc_xddr2_refresh_ctrl` has no such output and ties it off, so pumice and
granite are bit-identical.

**Done when.** Measured on the Genesys 2 mixed and refresh-heavy cells, and
taken or not taken.

## MC-039: per-bank row-close predictor in `mc_page_policy`

**What.** Paging today is open, close, the idle-timeout close (mode 3,
`fixed_open`) or drain-timeout (mode 4) in `mc_page_policy`
(`mc_page_policy.sv:190-230`); the older HAPPY hybrid predictor was retired.
A small per-bank history (did the last rows opened in this bank get a second
hit?) predicts whether to auto-precharge on the last column or keep the row,
and replaces HAPPY with something measurable.

**Hook: the per-bank `ap_close` vector.** `mc_page_policy` already drives
`ap_close_o` (`mc_page_policy.sv:128`), which the plane routes to both cores'
`ap_close_i` (`mc_scheduler_plane.sv:710`; `mc_cmd_arb_frfcfs.sv:286`, used at
`:456`; `mc_cmd_arb_bank.sv:245`). The predictor is a new policy mode inside
`mc_page_policy` that writes that same vector. **No arbiter change.**

- Per bank, a 2-bit saturating counter (or a short hit history).
- Trained on the issued command stream the plane already gives the policy:
  `cmd_valid_i`, `cmd_op_i`, `cmd_bank_i`, `cmd_row_i`
  (`mc_page_policy.sv:106-109`), fed from the fire side
  (`mc_scheduler_plane.sv:697-703`), plus the row-lane `cmd2_*` inputs. The
  tracker item names `evt_bank` / `evt_row`; those feed the bank timers, and
  the policy's own input is the fire-side command stream, which carries the
  same information.
- CSR: a new `PAGE_POLICY_CFG.policy_mode` encoding (4 is drain-timeout; the
  retired encodings 5 to 7 fall through to the build default, so the value is
  the MAS's to assign) and the counter thresholds.
- Telemetry: predicted close, predicted open, and mispredicts (a close
  followed by an ACT to the same row).

**Off.** The new encoding is not selected; with the parameter that builds the
predictor at 0, `mc_page_policy` is unchanged for pumice and granite.

**Done when.** Measured on the Genesys 2 against open and close page, and
taken or not taken.

## MC-040: rowhammer guard

**What.** DDR3 is the generation where rowhammer was found (Kim et al., ISCA
2014). Repeated activation of an aggressor row disturbs its neighbours; a
mitigation refreshes the victims before they flip. Nothing in the family does
this today.

**Block.** A new common FUB, `mc_rowhammer_guard`, watching ACTs. Two modes
behind one parameter:

| Mode | Mechanism | Cost |
|-----------|--------------------------------------------------------------------------------|-------------------|
| PARA | on each ACT, refresh a neighbour with probability p from an LFSR | an LFSR and a compare |
| Counter table | Graphene-style: track the top-K activated rows per refresh window; at a threshold, refresh row - 1 and row + 1 | K counters with row tags |

: MC-040 modes

**Input.** The ACT stream. The bank timers' event stream carries the main
pick's ACTs (`evt_act`, `evt_bank`, `evt_row`, `mc_scheduler_plane.sv:394-395`);
with `DUAL_ISSUE` the row lane's ACTs travel separately (`a2_act`, `a2_row`,
`:840`), and the guard must see both or it under-counts.

**Hook: the generic maintenance slot.** Neighbour refresh goes out as ACT +
PRE of the victim row through `maint_req_i`, `maint_grant_o`, `maint_op_i`,
`maint_bank_i`, `maint_row_i`, `maint_col_i`, `maint_extra_i`,
`maint_busy_i` (`mc_scheduler_plane.sv:274-281`), which both cores already
arbitrate (`mc_cmd_arb_frfcfs.sv:315-322`, `mc_cmd_arb_bank.sv:330-337`).

Two design points the MAS must close, recorded here so they are not found
late:

1. **The slot is a safe-point slot.** Both cores grant a maintenance request
   only when every bank can accept an ACT and nothing is in flight
   (`mc_cmd_arb_bank.sv:1268`: `w_maint_safe` needs all banks ACT-ready). It
   was built for MRW / MRR and ZQ-like commands with all banks idle. A
   neighbour refresh opens a row and must then precharge it, and with a bank
   open the second request is not "safe" by that rule. Either the guard
   requests one atomic ACT-then-PRE sequence the cores sequence internally,
   or the slot's safety rule is widened for a same-bank PRE. Whether both
   cores accept `OP_ACT` / `OP_PRE` through the slot at all must be verified
   before the FUB is written.
2. **Slot sharing.** On gabbro and scoria the slot is tied off
   (`gabbro_core.sv:1286-1293`, `scoria_core.sv:1122-1129`): ZQ uses its own
   port, so the guard is the first client. On pumice the slot already carries `mc_training_plane`
   (LPDDR2 ZQ and MRR); a guard on pumice would need the training shell's
   arbitration or a second slot.

**Physical adjacency.** Row - 1 and row + 1 are logical neighbours. DRAM
vendors may remap rows internally, so a logical-neighbour refresh is the
textbook mitigation, not a guarantee; the MAS records this as a limitation.

**CSR.** Mode, probability, threshold, table reset per tREFW; telemetry of
neighbour refreshes issued and the bandwidth they cost. A hammer pattern (two
aggressor rows, one bank) is added to the characterization harness.

**Off.** The guard is not built (parameter 0) and the slot is tied off as
today; when built, its enable resets to 0.

**Done when.** Neighbour refreshes are shown issued for a hammer pattern in
simulation and on the board, and the bandwidth cost on the normal cells is
measured.
