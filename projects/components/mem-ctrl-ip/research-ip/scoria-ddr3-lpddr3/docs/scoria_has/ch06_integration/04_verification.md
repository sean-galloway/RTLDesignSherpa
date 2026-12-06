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

# Verification Strategy

## The target is the DFI boundary

Verification is against the DV repository's DFI bus functional model, in cocotb.
No board is required to verify scoria, and that has not changed.

**A target board is now named, though** (the Micro Architect, 2026-09-30, Chapter 2.4): the
Genesys 2 with `K7DDRPHY` and two MT41J256M16 devices at DDR3-800. That fixes
the parameters the DUT is verified *with*, so the BFM should be configured to
that geometry -- 8 banks, 32768 rows, 1024 columns, a 32-bit bus, four DFI
phases -- rather than to an arbitrary one. Verifying at the geometry the design
point uses is free, and verifying at a different one silently weakens every
result.

That boundary is chosen for the same reason pumice chose it: it is the one
interface where the controller's obligations are fully specified by a standard,
so a model can be authoritative rather than approximate. pumice's experience is
that code passing against the BFM passes on hardware modulo PHY training — which
is exactly the residue this specification pushes into firmware anyway.

## What must be verified, beyond the common suites

The inherited blocks bring their tests with them. The new and modified ones need
new coverage, and four items are specific enough to name now:

1. **The init sequence, in JEDEC's order.** Not "the DRAM came up" but
   step-by-step: `RESET#` held, the 500 us wait, clocks stable before CKE, CKE
   continuously high, `tXPR` before the first MRS, then MR2, MR3, MR1, MR0,
   then `ZQCL`, then `tDLLK` and `tZQinit`. A checker that asserts the *order*,
   because order is what pumice got wrong on its equivalent.
2. **ODT during init.** High-impedance while `RESET#` is asserted, and held
   statically — LOW if `RTT_NOM` is enabled in MR1 — until init completes.
3. **Write leveling as a protocol, not an outcome.** The handshake sequence and
   every timing window, with the `tWLMRD` timeout exercised deliberately. A
   leveling interface whose timeout path has never run is an untested path on the
   only path that reports failure.
4. **Per-bank refresh retention.** The inherited formal property proves retention
   headroom across all sixteen postpone values for all-bank refresh. `REFpb`
   changes that arithmetic — the per-bank interval is the all-bank interval times
   the bank count — so the property must be re-established, not carried forward.
   Carried forward unchanged it would prove the wrong thing and appear green.

**Important — the formal area is the right home for the spacing properties.**
No assertions go in the RTL. pumice's `formal/mc_common` area proved nine modules
and found two real bugs, including the `global_timers` next-state defect this
specification tells scoria to inherit the fix for. Every block scoria now
instantiates is common-ip, so its proofs live in `formal/mc_common/` (the
DDR3 refresh controller's among them); `formal/scoria/` holds no proofs after
TASK-010, only its Makefile. The `cmd_history_checker`, which independently
re-derives JEDEC spacing from the issued command stream, should grow DDR3's
parameters before the RTL is trusted.

## Status after TASK-010

**Before TASK-010** (scoria's own scheduler plane): 221 tests and 9 formal
blocks measured 2026-10-01 (scoria BUG-003's evidence), then TASK-001's modes
added 211 FUB, 21 macro and 4 top tests with the refresh proofs re-run
(2026-10-03). Those numbers describe the retired design and do not transfer.

**What TASK-010 delivered** (working tree, 2026-12-05, from its progress
record):

| Gate | Where | Result |
|--------------------------|--------------------------------------------|-----------------------------|
| Top suite | `dv/tests/top/test_scoria_core.py` | 9 / 9 at FUNC: init then write / read round trip, address placement, preloaded read, several banks, traffic on FR-FCFS and on BANK_PICK, traffic with the row lane, refresh under traffic on both cores |
| Genesys 2 simulation gate | `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/dv/tests/test_scoria_char_uart.py` | 6 / 6 at FUNC: `smoke`, `rows`, and four mutants (`mut_wrdata0`, `mut_rden1`, `mut_wrlat1`, `mut_odt0`) all killed; gabbro's host flow and k7ddrphy model, `scoria_top_geared` at the `SCORIA_G2_*` point with `DFI_CDC_EN = 0` |
| Retired collateral | `formal/scoria/{cmd_arbiter,addr_mapper}`, the fub / macro tests and TB classes of the retired RTL, the stale `test_scoria_bank_timer.py` | deleted |

: What TASK-010 delivered

**What TASK-010 did not deliver:**

- **Perf proxy cells against gabbro** at the same clock and the same
  `--txn-scale`: not run, so no measurement yet isolates the pick core and
  store on DDR3.
- **A quiescing init restart on the FR-FCFS core**: not available
  (`RESTART_QUIESCE` is BANK_PICK only, Chapter 3.5).
- **The remaining scoria FUB and macro suites from `make clean-all`.** The
  progress record covers the top suite and the board gate only. The fub
  directory still holds tests named for blocks that are now common-ip
  (`test_scoria_axi_burst_chopper.py`, `test_scoria_dfi_*`, and others) and
  the macro directory one; whether they run against the common blocks was not
  part of TASK-010's report.
- **A bitstream** and any synthesis or timing result.

**For each DDR3 mode** (Planned, MC-037 .. MC-040): the off case is a
regression of pumice and granite proving bit-identical behaviour (proxy cells
unchanged, suites green), and the on case a measurement on the Genesys 2
cells named in its tracker item. A mode that cannot show its off case
unchanged does not land.

## Question resolutions (v0.2)

Five questions were listed in v0.1. Two are answered, one is struck as
malformed, and two are deferred with a named condition.

| # | Question | Resolution |
|----------|--------------------------------------|--------------------------------------------------------------|
| Q1 | DFI low-power handshake ordering on exit | **ANSWERED: the question does not arise on a Series-7 PHY.** See below |
| Q2 | May periodic `ZQCS` preempt queued demand traffic? | **ANSWERED: no. Request/grant, sharing the maintenance sequencer** |
| Q3 | Sample one prime DQ bit or several? | **ANSWERED: the prime bit only**, which makes `tWLOE` inert |
| Q4 | The value of `tWLMRD`'s controller-defined maximum | **ANSWERED in kind: no PHY supplies one.** It is a policy value, not a measurement. See below |
| Q5 | `REFpb` ordering: sequential or occupancy-aware? | **STRUCK — malformed.** The device owns the sequence (Ch 3.4) |

: Question resolutions

### Q1 and Q4: not PHY-blocked after all

Both were deferred in v0.2 and v0.3 "pending a PHY choice". Examining the PHY
shows that framing was wrong in both cases, and the correction matters because
it unblocks the last two questions in this document.

**The PHY choice is narrower than it looked.** LiteDRAM's Series-7 PHY is one
module, `s7ddrphy`, whose `A7DDRPHY` and `K7DDRPHY` classes differ by target
family, not by DFI behaviour, and it supports DDR2 and DDR3 with write leveling.
For any Xilinx 7-series target -- which is every board this repository owns --
the PHY is that module. There was no branch to wait on.

**Q4: no PHY supplies a `tWLMRD` maximum, because none can.** `s7ddrphy`
exposes exactly two leveling controls, `_wlevel_en` (a CSR storage field) and
`_wlevel_strobe` (a CSR pulse), and contains **no timeout of any kind**.
JESD79-3F declares the maximum controller-dependent and the PHY declines it too,
so the value is a *policy* decision — how long to wait before declaring a
leveling attempt failed — not a number to be measured off a PHY. scoria defines
it, as this document already specified: a CSR timeout with its own status bit.
Choosing the number is a one-line decision, not an experiment.

**Q1: the question does not arise on this PHY.** `s7ddrphy` implements **no DFI
low-power interface at all** — no `lp_req`, no `lp_ack`, nothing. Nor does
LiteDRAM's generated DDR3 controller: a search of the generated core for
`dfi_lp` returns zero hits, while `CKE` appears 92 times. Power-down on this
PHY family is achieved by **DRAM command** — CKE plus `SRE`/`SRX` — and not
through the DFI low-power channel.

So there is no exit-ordering handshake to get wrong, because there is no
counterparty to handshake with. The requirement changes accordingly:

- Power-down on this PHY family would be CKE and `SRE`/`SRX`. Scoria issues
  none of them, and TASK-010 retires the dormant `scoria_powerdown_ctrl`
  (Chapter 3.5).
- The DFI low-power ports are not presented; if a future PHY needs them, an
  unacknowledged request must time out and report, never block.
- The ordering question returns only with a PHY that implements the interface,
  and at that point it is answerable by reading that PHY rather than by
  speculation.

**Note on the correction.** This is the second framing error in this document's
short life: v0.1 asked Q5, which the DRAM standard had already settled, and
v0.2/v0.3 deferred Q1 and Q4 to a decision that turned out not to exist. Both
came from the same habit — treating something as an open choice without first
checking whether the thing it depends on had already answered it. The cheap
check is to read the artifact.

### Q2: ZQCS is a request, never a preemption

**Answered from a DDR3 LiteDRAM core, generated for this purpose.** v0.2
answered this by analogy, because the LiteDRAM core in the pumice flow is a
DDR2 configuration and contains no ZQ logic at all. The Micro Architect's suggestion was to
generate a DDR3 one; that core now exists and the analogy is no longer needed.

What the DDR3 core does (`bin/litedram_ddr3_ref.yml` regenerates it):

- **ZQCS shares the refresher's FSM.** There is one `refresher` state machine,
  and it starts the ZQCS executer from inside itself and waits for its done.
  Maintenance is not a separate agent competing for the bus; it is one
  sequencer issuing both kinds of maintenance command.
- **It requests, and waits.** `refresh_req` to every bank machine is driven
  from the maintenance command's valid. The bank machines must grant -- drain
  and precharge -- before the command issues. Nothing is preempted.
- **The executer is a timed sequence**, a trigger counter stepping to 19 and
  then asserting done, with the periodic timer held off (`zqcs_timer_wait`)
  until it completes. So `tZQCS` is enforced by holding the *next* interval,
  not by blocking traffic.

That is three independent controllers agreeing -- LiteDRAM DDR2 refresh,
LiteDRAM DDR3 ZQCS, and pumice refresh -- so the baseline is settled rather
than merely plausible: `mc_xddr3_zq_ctrl` raises a demand and waits for a grant.

**Design consequence worth taking from LiteDRAM:** it shares one sequencer
between refresh and ZQ rather than giving ZQ its own. this book
specifies `mc_xddr3_zq_ctrl` as a separate FUB, and that remains the plan --
pumice's `refresh_ctrl` is already substantial and adding a second maintenance
mode to it would couple two independently-verifiable things. But the *interface*
both present to the scheduler should be identical, so that the arbiter sees one
kind of maintenance demand with a source tag rather than two special cases.

**Condition to revisit unchanged:** if characterization shows `ZQCS` starved
under sustained demand -- the interval slipping materially past its CSR value --
placement becomes TASK-001's scheduling question. The issued-calibration counter
required in Chapter 3.2 is what makes that measurable rather than suspected.

### Q3: sample the prime DQ bit only

The write-leveling interface samples the prime DQ bit and not the full byte.
The consequence is explicit: **`tWLOE` is inert in this implementation.** It
exists in JESD79-3F to allow mismatch *across* DQ bits, which only matters to a
controller sampling several.

`tWLOE` remains a CSR field so that a later implementation can sample wider
without a register-map change, and it is documented as unused rather than
omitted — an absent register is a silent limitation, while a present one
documented as inert is a decision a reader can find.

### Q5: struck rather than deferred

v0.1 asked whether `REFpb` round-robin should be sequential or occupancy-aware.
There is nothing to choose: the `REFpb` command carries no bank address, the
sequence is fixed in the device, and the controller's rotor only mirrors the
device's counter. JESD209-3C states the sequence is fixed sequential
round-robin; pumice's implementation already cites JESD209-2 §6.6 for the same
property in LPDDR2.

It is struck rather than deferred because deferring implies a decision still
exists. This one never did, and the correction also moved `refresh_ctrl` from
MODIFIED to INHERITED — see Chapter 3.4.

## What would make this a 1.0

Chapter 6.5 lists what is open. In short: TASK-010 committed after the Micro
Architect's review, with the perf proxy comparison against gabbro run; the
`tWLMRD` maximum chosen; and each DDR3 mode either built and measured or
dropped.
