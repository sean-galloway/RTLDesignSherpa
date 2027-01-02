---
title: Formal
summary: sv2v/SBY flow; in-RTL properties; mutation rule; vacuity traps; solver choice.
---

# Formal (SymbiYosys via sv2v)

Flow: every formal Makefile sets FLAT / FLAT_FILELIST (the DUT's own rtl
.f) and includes make/formal_flat.mk, which flattens the list with
bin/flatten_filelist.py and runs sv2v. A flat's source list is NEVER
hand-listed (Micro Architect rule, 2026-10-19): on that date 140 of 141 Makefiles
hand-listed SRCS/DEPS, and one new reset_sync inside three blocks broke
twelve proofs, each list a snapshot of a closure that had moved on. A
"module not found" is fixed in the RTL's .f, where sim, lint and formal
all get it. Unit-specific needs are knobs, not lists: FLAT_SV2V_FLAGS
(--define=FORMAL --exclude=Assert), FLAT_PREP (a sed over every source),
FLAT_SPLICE (props before one module's endmodule), FLAT_EXCLUDE (a
sub-filelist the harness replaces, e.g. icg.f), FLAT_POST (a filter on
sv2v's output). `make check-flat` regenerates and compares content.
A unit that commits a second flat of the same closure (another parameter
build) names it in FLAT_VARIANTS with its own `FLAT_POST_<file name>`;
check-flat then covers it too, and fails on any committed `*_flat*.v` it was
not told about. *(2026-12-21: amber's PF_GUARD flat had its own rule, was
stale for two days, and the check stayed green; common-ip ISSUE-003.)*
CI enforces the rule: `bin/check_formal_flat_sources.py` fails on any
formal Makefile that builds a `*_flat.v` without the include.

**Regenerate a committed flat with `REPO_ROOT=/tmp/rds-canonical-repo-root`**
(the symlink `bin/formal_status.py` maintains). sv2v writes every
elaboration `$error` as a `$display` that carries the source's absolute
path. So a flat built with plain `make -B <flat>` has your checkout's path
in it, and it is stale on every other machine, CI included.
`make check-flat` run locally doesn't catch this: it builds against the same
path, so it says "current". Check with
`bin/formal_status.py --check-flats --areas <area>`, which uses the
canonical root. *Case (2026-10-22): the BUG-018/019 converter flats passed
`check-flat` and failed CI's flat-staleness on the push.*

Build the flat AFTER anything that recreates its directory. riscv-formal's
`genchecks.py` does `rmtree(checks)` then `mkdir`, and the kestrel flat lives
in `checks/rtl_v/`. Moving the sv2v call onto formal_flat.mk made the flat a
make prerequisite of `checks`, so it was converted first and deleted by
genchecks a moment later; all 42 checks then failed "kestrel_flat.v not found"
(2026-10-20 to 2026-10-21). The include rule above passed throughout -- it
checks that the include exists, not that the file survives to the sby run.
Reordering the recipe fixed that one Makefile; the class is closed by
location instead: **a flat lives in its unit directory**, never in a
subdirectory, because proof tooling owns subdirectories (genchecks.py
rmtree's checks/, sby recreates its workdir). kestrel's flat is now
`formal/kestrel/riscv-formal/kestrel_flat.v` (gitignored, rebuilt every
`make checks`), and `bin/check_formal_flat_sources.py` fails any `FLAT` with
a directory part other than `$(CURDIR)` (FLAT_SUBDIR); its test plants the
old kestrel Makefile and requires the failure. 141 of 142 units already
complied.

Rules - each guards against a proof that PASSES while checking nothing:
- sv2v silently DELETES immediate assertions without --exclude=Assert.
  Verify the flat .v contains your asserts (grep count).
- Properties live IN the RTL under `ifdef FORMAL - full internal
  visibility, and every proof including the module checks them.
  **TRUE ONLY FOR IMMEDIATE ASSERTIONS. A CONCURRENT `assert property` IN RTL
  IS NEVER COMPILED BY THIS FLOW** -- measured 2026-10-01, repo-wide:

  | form | files | reaches the flat? |
  | --- | --- | --- |
  | immediate `assert(...)` | 17 | YES -- 6 in axi4_slave_wr_mon_cg, 12 in wb4_master_cg |
  | concurrent `assert property` | 27 | **NO -- 103 assertions, zero ever compiled** |

  No file uses both. The only `*_flat.v` in the repo that has ever contained
  `assert property` was one generated while establishing this, and it does not
  parse. Neither sv2v setting helps, which is why this is not a flag anyone
  forgot:

  - **WITH `--exclude=Assert`**: sv2v passes the SVA through verbatim and yosys
    rejects it -- `syntax error, unexpected '@'` at the first one. Adding `-sv`
    to `read_verilog` does not help; `disable iff` and `|->` are beyond the
    frontend.
  - **WITHOUT it**: sv2v deletes them silently, 4 assertions to 0. That is the
    trap the bullet above this one describes.

  So 103 properties are maintained text that has never run. rapids carries 64 of
  them across both its trees, including in `ctrlrd_engine`, which HAS a passing
  proof -- its 8 assertions are not in it, because its Makefile passes no
  `--define=FORMAL` and its flat contains zero. Some have been maintained through
  RTL changes (the rapids AXI engines' comments track an 8-channel timing
  pipeline) without once being executed.

  **Write concurrent properties in the `formal_<block>.sv` harness, not the
  RTL.** That is also what Sean's standing decision requires (2026-09-03, "I
  don't like rtl assertions they break some tools") -- and the measurement says
  the two agree: in this tree RTL assertions do not break tools, because nothing
  compiles them. The cost is paid in maintenance with no coverage returned.
  The harness route's limitation is real and is the thing to design around: it
  sees PORTS only, so an internal invariant needs the signal exposed or the
  property restated at the boundary.
- MUTATION-CHECK every property: break the RTL -> prove FAIL; restore ->
  prove PASS. A property that never failed has never been tested. (The old
  block_ready property restated the assign - tautological - and the wedge
  shipped under passing formal.)
  - **A mutation that PASSES can be the CORRECT answer, not a weak property.**
    If the term you broke is redundant, the mutant is semantically identical
    and passing is right. *Case (2026-09-11): dropping `m_apb_PENABLE` from
    apb4_master_cg's wake term left the proof passing. PSEL and PENABLE are
    both master OUTPUTS and APB never asserts PENABLE without PSEL, so that
    term can never be the only thing awake.* Before concluding a property is
    weak, ask whether anything else already covers the term you removed; then
    mutate the term nothing else covers (here PSEL), which fails. That
    failure doubles as the NON-VACUITY check -- the antecedent has to be
    reachable for the property to fail at all, so one good mutation retires
    two doubts.
- Vacuity traps: hierarchical refs to nonexistent nets elaborate as FREE
  WIRES (watch yosys warnings); unconnected inputs model constant-x; a
  harness sized below the engagement threshold makes gated logic constant.
- SCRIPT ORDER decides whether an undriven input is pinned. sby's own plain
  `prep` runs `setundef -undriven -anyseq`, so an input the harness never
  drives, or never even connects, is FREE -- measured 2026-09-11: the
  axi_master_wr_splitter harness reaches fub_awaddr 0x40 AND 0x80 with those
  nets undriven. But a custom `[script]` that runs an `opt` pass BEFORE any
  `setundef` folds the undriven net to a constant first, and that input is
  pinned for the whole proof. Loud form: a cover needing it is unreachable
  whatever the RTL does -- the four axi4 *_mon monbus covers were unreachable
  for as long as they existed, with sixteen inputs pinned, and became
  reachable at step 11 the moment `setundef -undriven -anyseq` ran first.
  Silent form: everything passes with the input held at one value.
  **The fix is the order, not the harness**: every custom script frees
  undriven nets before its first `opt` (all 25 that did not were changed
  2026-09-11). `bin/formal_audit_stimulus.py` reports only tasks whose script
  still folds. *Corrected the same day: this bullet first said any undriven
  input is pinned. That was true of the scripts I had been reading and false
  of plain prep, and it put a wrong premise into TASK-092 and the audit tool
  until a probe was run.*
- MUTATING RTL IN A SHARED TREE: restore by ABSOLUTE path, and verify by
  byte-compare. The worktree is shared, so a mutated `rtl/` file is live for
  every other agent until it is put back. *Case (2026-09-11): a mutation run
  restored through `trap 'cp -p BAK $RTL' EXIT` with `$RTL` relative. The
  subshell had `cd`'d into the formal task directory to run the proof, so the
  trap's relative path pointed nowhere, `cp` failed, and the shared
  axi_master_rd_splitter.sv stayed mutated -- while a full-depth proof I had
  just launched rebuilt its flat file from the mutant. Caught only because
  the next line byte-compared the file against the backup.* A trap that
  restores is not a restore until `cmp` says so; check `grep -c MUTANT` and
  `git diff --stat` on the file after every mutation run, and never launch a
  proof of the real RTL in the same breath as a mutation.
- FIND YOUR OWN BACKGROUND JOB BY EXACT ARGV, NEVER `pgrep -f <script>`. The
  shell running your command has the script's name in ITS command line too,
  so `pgrep -f` matches it and `kill -- -$pgid` kills the command doing the
  killing, mid-way. *Case (2026-09-11): stopping a timing run that way killed
  the stop command itself; its output ended at the first echo.* Match on
  argv instead: `ps -eo pid,cmd | awk '$2=="bash" && $3=="/path/to/job.sh"'`
  -- your own shell is `/bin/bash -c ...` and cannot match.
- PROVING A FORK IS WORSE THAN NO PROOF. Three arbiter monbus tasks each held
  a hand-copied `<module>_formal.sv` beside the harness -- 251 to 287 lines
  divergent from the shipped RTL -- plus a cut-down package stub, because
  yosys could not resolve package-typed ports. They were green-by-construction
  about code nobody ships. sv2v resolves those types, so the fork is never
  needed: flatten the real module. Any `*_formal.sv` copy of an RTL file in a
  formal directory is this smell ([[silent-fallbacks]] rule 15).
- A PASSING PROOF ONLY COVERS THE PROPERTY YOU WROTE. Ask what the property
  does NOT say before trusting it as coverage of a contract.
  *Case: formal_axi_monitor_addr_check proved "addr_pkt_valid is sticky" and
  passed through all FIVE instances of an AMBA-MONBUS-STABILITY violation,
  because sticky VALID is not sticky PAYLOAD -- the half of the valid/ready
  contract actually being broken. A directed test found each instance one at a
  time; adding `ap_payload_stable` (data == $past(data) while valid &&
  !ready) FAILS at step 5 against the unfixed RTL and covers the whole class
  by proof.* For any valid/ready interface, BOTH halves are properties:
  valid is sticky AND payload is stable until accept. Writing only the first
  is the easy mistake, and it looks like coverage.
- "prove" here is BMC depth 25, not induction - claim accordingly.
- Formal at small N is blind to synthesis pathology
  ([[priority-logic-depth]]) - synthesis is its own gate.
Trackers: formal/FORMAL_TODO.md, formal/FORMAL_PRIORITY.md.

## Two sv2v/yosys traps met on wb4 (2026-09-09)

- **`'0` inside `$past()` does not flatten.** `$past(x) != '0` becomes
  `{$bits(type($past)) {1'sb0}}` and yosys fails with "Can't resolve function
  name `\type'". Write `$past(x) != 0`.
- **`// synthesis translate_off` is not a guard for yosys.** A `$display` in a
  translate_off block becomes a `$check` cell and async2sync refuses it
  ("TRG_WIDTH > 1"). Wrap simulation-only report blocks in `` `ifndef FORMAL ``
  as well; the flatten runs with `--define=FORMAL`.
- **A sim loop cannot reach what the peer never does.** The wb4 master/slave
  loop test caught two of three RTL mutations; "slave terminates outside
  CYC" survived because wb4_master never drops CYC with transfers in flight.
  The slave harness's FREE master reaches that abort (cover `cp_abort`,
  step 5) and the mutation FAILs the proof. When the DV peer is a
  well-behaved sibling block, the environment-rule properties belong in
  formal with a free peer, not in the loop.

## Mutate the PROPERTIES, not just the RTL (2026-09-10)

A passing proof says the properties you wrote hold. It says nothing about
whether they describe the contract. Mutation testing is the only cheap way to
find out, and it is worth running against formal exactly as against a test:
break the RTL, and a proof that still passes has a hole in its property set,
not a bug in the design.

*Case: `wb4_to_axil4_core` merges AXI4-Lite's two independent response
channels back into Wishbone's in-order termination. The first property set
proved every ordering rule -- write pairs AW with W, one direction per
command, only the head's channel is consumed, the open count is bounded, the
status mapping -- and it still PASSED a mutation that asserted `rsp_valid`
whenever EITHER channel had a response, which returns a status and data read
off a channel that has nothing. Simulation caught it as a hang; formal did
not. The missing property was that a presented termination must be BACKED by
a real response on the head's own channel (`ap_rsp_backed`). Adding it made
the mutation fail, which is the only evidence that the property earns its
place.*

The general shape: ordering properties constrain WHICH response is taken and
say nothing about whether one EXISTS. Any time a property set talks about
selection, check that something also asserts presence.

Mutating the flattened `*_flat.v` rather than the RTL keeps the source clean
while iterating, and the harness rebuild is skipped -- but restore it and
re-prove before believing the green.

*Second case (memory-controllers MC-009, 2026-11-07): the pumice arbiter's
STAGE-1b same-cycle guard terms were moved out of the classify cone and
re-applied one cycle later from the pre-pick register. All five
`mc_cmd_arb_frfcfs` tasks passed before and after -- and they also passed with
the new exclusion DELETED outright. The harness asserted tRRD / tFAW / tRFC
spacing and single-issue, and modelled no CAM: the scheduling vectors were
free inputs, so the solver could re-offer an issued slot forever and the
arbiter re-issuing it broke nothing the harness knew about. The property the
change protects -- a slot is not issued twice while the CAM has not yet
dropped it -- was simply absent. Added as a contract pair: the CAM's side as
an ASSUMPTION (an issued slot leaves the schedulable set the cycle after and
stays out for a 3-cycle hold), the arbiter's side as the ASSERTION
(`a_no_double_issue` / `a_no_double_commit`), plus a cover that the hold
expires and the slot re-issues. The deleted-exclusion arbiter now fails
`a_no_double_commit` at step 7. Only then was formal a gate for the change.*

Before calling a proof the gate for a change, delete the mechanism the change
replaces and watch the proof fail. If it does not, the harness does not assert
the property that mechanism exists for; write that property first (usually as
the neighbour's contract assumed plus the DUT's side asserted), and keep the
mutated flat around so the new property can be checked against it.

## The direct-SV flow is the fragile one; sv2v is the front end (2026-09-11)

A formal task here reads its RTL one of two ways: **direct**, where the `.sby`
`read -formal -sv`s the SystemVerilog itself, or **flatten**, where a per-task
Makefile runs sv2v first and the `.sby` reads plain Verilog. The newest work
(wb4, the monitors) uses flatten. Most older tasks use direct.

Measured across every task for repo-root `rtl/`: **every single unrunnable
proof in the direct flow failed for the same reason -- yosys's own
SystemVerilog frontend could not read the RTL.** Not one was a property
defect. The constructs it choked on:

| Construct | Seen in |
|---|---|
| nested size cast `8'(32'(x))` | apb4/apb5 monitor |
| `N'(signed'(...))` casts | bf16 exp2, reciprocal, log2, goldschmidt, newton-raphson |
| package-typed ports (`pkg::type_t`) | arbiter monbus wrappers -- the port is silently DROPPED, and the error is "no port named ..." |
| unpacked array ports (`logic [W:0] d [8]`) | all five softmax_8 |
| non-constant parameter width range | gaxi_fifo_async, so every APB CDC task |
| elaboration `$error` | the APB stubs |
| part-select of a function call `f(a)[7:0]` | bf16 log2 -- legal SV, not Verilog-2005, and sv2v passes it THROUGH |

All of them ran once moved to the flatten flow. **So a direct-flow task that
errors is not a broken proof, it is a task on the wrong flow** -- convert it
rather than deleting it or marking it deferred.

Three corollaries worth keeping:

- **A documented deferral outlives its reason.** Five softmax proofs carried
  "Yosys does not support unpacked array ports" and listed, as option 2,
  "a wrapper that flattens the array ports into packed vectors". sv2v IS that
  wrapper and was already in the repo. The note was right when written and
  had simply never been retested. Re-test the stated blocker before believing
  a deferral; the yosys half was still true, the conclusion was not.
- **Flatten does not fix everything.** A clocked `$display` becomes a `$check`
  cell that `async2sync` refuses. Drop it in the sby script with
  `delete t:$print` rather than switching the model to `clk2fflogic` -- the
  message is a simulation aid, not part of the design.
- **Part-selecting a function call is a portability bug, not a tool bug.**
  Hoist it into an intermediate in the RTL; several synthesis tools refuse the
  form too.

## A proof nobody runs is a proof nobody notices breaking (2026-09-11)

`make formal` ran common, cdc, stream and rapids. There was no `formal-amba`
target and no `formal/amba/Makefile`, so **sixty AMBA task directories had no
entry point at all**, and `formal/common/Makefile` hardcoded 34 modules while
222 task directories existed. Two consequences, both invisible:

- Twelve of twenty AMBA flat files had drifted from their RTL. One was proving
  against a **synchronous** reset where the module is asynchronous.
- Two monitor proofs could not elaborate at all, and had never been able to.

The fix is not a longer list. **Discover the task set from the tree**
(`$(wildcard */*.sby)`); a list that must be hand-edited goes stale the first
time someone forgets, and a missing entry looks exactly like a passing run.
Check a tracker's claims against a measured sweep before believing them -- see
[[escape-analysis]] on integration status being measured, never inferred.

## A proof's cost flips the day it starts passing (2026-09-13)

`axi_master_rd_splitter` prove FAILED in under a second, at step 4, for as
long as the AXI A3.3.1 bug was in it. With the bug fixed the same task takes
103 minutes (6175 s) to exhaust its 25 steps. Nothing got slower: the solver
went from exhibiting ONE counterexample to proving absence over the whole
depth. Budget for the PASSING cost, not the failing one -- a CI budget tuned
while a proof is red will start "timing out" the day it goes green.

## Constrain to the documented range; file the hazard (2026-09-13)

When a counterexample lands OUTSIDE the design's stated operating range,
constrain the environment and FILE it -- never weaken the property to get
past it. Proving that splitter first produced a one-beat read at 0xFFFC,
where `axi_split_combi`'s `(addr | mask) + 1` overflows the address space, so
`transaction_end_addr >= next_boundary_addr` compares against 0 and splits a
transaction that crosses nothing. The module documents "Assumption 4: No
Address Wraparound", so the harness assumes the next boundary exists and the
overflow became TASK-095.

The first attempt at that constraint was wrong in an instructive way: it
assumed the TRANSACTION does not wrap. The solver walked straight back in,
because the BOUNDARY arithmetic overflows first -- 0xFFFC + 4 ends exactly at
the top of the space without wrapping. Constrain the expression that actually
overflows, not the one you had in mind.

## Internal visibility is not always available (2026-09-14)

The rule above says properties live in the RTL under `` `ifdef FORMAL ``. That
is `rtl/**` practice. It does **not** apply to `projects/components/**`, where
[[no-assertions-in-rtl]] is a Micro Architect standing decision and `c67e9c31a` removed
in-module SVA from seven RLB blocks. There, properties go in the external
`formal_<block>.sv` binding -- and for a **PeakRDL-backed block** that binding
can only see PORTS. Four routes to internal signals were measured on
`rtc_config_regs` and all fail:

1. `dut.<sig>`, DUT read as sv2v-flattened Verilog + harness as SV:
   `ERROR: Failed to resolve identifier \dut.w_status_wr_event`.
2. the same with `hierarchy` / `proc` / `flatten` before `prep`: identical.
3. the same with harness and DUT sv2v'd into ONE file: identical.
4. `bind`: yosys drops the checker (`Removing unused module
   $abstract\<checker>`) and the proof passes with NO property cells. sv2v
   cannot parse `bind` at all (`unexpected token 'bind'`).

**The `bind` failure is not PeakRDL-specific** (2026-11-29). A checker bound
into `mc_cmd_arb_frfcfs` (a plain module, sv2v-flattened, harness read as SV)
to reach its lane register was dropped the same way: `design.log` showed
`Removing unused module $abstract\frfcfs_bug006_checker`, the `dual` task
passed, and `design_prep.il` held no `a_bug006` cell. The same drop is in the
committed amba harnesses that bind a checker into the DUT (`axi4_slave_wr_cg`'s
`wake_checker`, and the other `*_cg` harnesses built the same way), so that part
of each proof checks nothing. **After adding any property, grep the model for
its name** (`grep -c <name> <task>/model/design_prep.il`); a pass without the
cell is not a pass. An internal-state property needs another route: a port, a
sim regression on the scenario, or the RTL read as SystemVerilog where the
packages allow it.

Reading the RTL as SystemVerilog instead -- how `formal/apbx_xbar` legitimately
reaches `dut.s0_arb_grant` -- is closed off by the generated package:
`rtc_regs_pkg.sv:10: ERROR: Only PACKED supported at this time`. That is why
every sv2v-flow area (rapids, stream, converters) asserts on ports only.

**So scope the contract to what ports can see, and leave the rest as CHECK BY
INSPECTION** -- which the rule explicitly calls the accepted state, not a gap
to paper over.

## A sequential DUT needs a reset sequence, or anyinit invents counterexamples (2026-09-14)

The setundef bullet above covers undriven INPUTS. Uninitialised FLOPS are a
separate trap and they bite the moment a harness moves from combinational to
sequential RTL.

A harness whose `clk`/`rst_n` are plain inputs of the formal top never applies
reset. yosys then starts every flop in the DUT at an `anyinit` value, the
solver picks the worst one, and properties fail against RTL that is correct.

*Case: `formal_ioapic_deliv_merge`. `ap_ready_onehot0` -- at most one source
ready at a time -- FAILED at step 1. The RTL was right: `arbiter_round_robin`
computes `w_next_grant = '0` then sets one bit, and clears grant on reset, so
grant is one-hot-or-zero in operation. The trace named the real cause in
plain sight: `u_arb/_witness_/anyinit_procdff_428…463`, i.e. the arbiter's
grant/grant_valid/grant_id flops free at step 0 with no reset ever applied.
The sibling `formal_ioapic_lowest_pri_arb` needed none of this because that
module is combinational and holds no state -- which is exactly why the trap
is easy to walk into on the second proof in an area.*

The fix is the standard idiom already used by `formal_drain_ctrl_beats.sv` and
`formal_axi_write_engine.sv` -- hold reset for the first two cycles:

    reg [7:0] f_past_valid = 0;
    always @(posedge clk)
        f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);
    initial assume (!rst_n);
    always @(posedge clk)
        if (f_past_valid >= 2) assume (rst_n);

**Read `_witness_/anyinit_*` in a cex as "no reset", not as a design bug.** Note
the shape of the mistake: the property was correct, and the counterexample was
genuine in the MODEL but unreachable in the hardware -- the model permitted a
start state the design cannot occupy. That is the same judgement as "Constrain
to the documented range; file the hazard" below -- constrain the environment,
never weaken the property. The second
failure in that same proof was the other half of it: in arbiter ACK mode a
grant is HELD, so a source withdrawing `valid` mid-grant leaves the merged
channel valid for a source no longer asking. No conforming producer does that
(`ioapic_core` drives `irq_out_valid` from a registered stage that empties only
on `irq_out_valid && irq_out_ready`), so it too is an assumption, and
`ap_src_requesting` stayed exactly as written.

## `design.log` cell counts are NOT a vacuity test

Route 4 above passed, and three separate readings of `design.log` gave three
wrong answers about whether it proved anything:
- `Removing unused module $abstract\<checker>` looked like the checker being
  dropped. The `$abstract` form is also printed for modules yosys later
  resolves normally.
- `PASS 0 0` in `status` looked like "zero properties". The second field is
  ELAPSED SECONDS -- `PASS 0 11854` pairs with "Elapsed process time (11854)".
- `Checking assertions in step N` looked like proof of life. sby prints it per
  BMC step **whether or not any assertions exist**.

What actually discriminates:
- **grep the property NAMES in `model/design_smt2.smt2`** -- the SMT MODEL,
  not `design_smt2.log`, which contains none of them. Measured 2026-09-14:
  the .smt2 holds all six `ap_*` / `cp_*` names while the .log holds zero,
  so grepping the log is itself a false discriminator of exactly the kind
  this section warns about;
- **`Reached cover statement ... at <file>:<line>`** in the cover log;
- and above all **MUTATE**. Route 4's proof passed both mutations; the
  port-only rewrite failed the one that matters and passed the documented
  control. Nothing short of the mutation settled it.

## How formal_status.py finds and starts a task (2026-09-16, rewritten 2026-12-30)

The runner inventories EVERY `.sby` in a unit and every task in it. For each
`(.sby, task)` in a flatten unit:

1. a make target named like the task (`_` may be `-`) whose recipe runs that
   `.sby` with that task is used -- so setup, post-checks and `test $? -eq 2`
   mutant assertions keep working;
2. otherwise it builds what the `.sby`'s `[files]` section names and runs
   `sby -f` directly.

So a missing target no longer hides a proof. `INFRA` means the proof was
never started (no rule for an input, or the flatten failed); `NORESULT` means
it ran and printed no verdict. Do not read either one as a property result.

**Why:** task-name-only dispatch hid proofs three ways. A `.sby` task with no
target reported NORESULT (cdc BUG-001, 2026-09-16: a 2-to-6 task extension
turned a measured PASS into NORESULT and would have hidden a data-loss
failure); inline tags (`p_proto: warm ind`) made every basalt task
`make p_proto:`; and a `*_live.sby` beside the main file was never
discovered at all (tooling BUG-019).

Still add the make target with the task, and put a deliberately-red task LAST
in `all` -- make stops at the first failure.

## Unpacked arrays and the flat build: name nothing whole

yosys rejects an unpacked array that appears without an index -- and sv2v
puts one there for you the moment an `always_comb` reads `arr[variable]`,
because it names the whole array in the sensitivity list it synthesizes
(`Insufficient number of array indices for r_phase`, axi_monitor_lite, 2026-09-25;
the trans_mgr's `w_age_flat` exists for the same reason). Verilator and the
simulators never complain, so the formal build is where it surfaces. Rule:
per-slot storage that is read with a variable index is a PACKED array
(`logic [N-1:0][W-1:0]`), and a function that needs a whole table takes it
packed. The RTL is identical hardware; only the flat file changes.

## A bound on one input can make a property about another vacuous (2026-09-28)

`formal/mc_common/mc_global_timers` proves five JEDEC windows. One of them, tFAW,
passed a mutation that broke the tFAW logic outright -- every ACT installed into
slot 0, so the other three slots never fill and the sliding window never closes.
Nothing caught it.

The cause was not the property and not the RTL. It was the range assumed for a
DIFFERENT input. tRRD already spaces the ACTs: one ACT reloads tRRD, the
readiness flop needs another cycle to catch up, so the minimum achievable
ACT-to-ACT spacing is 3. Four ACTs therefore span at least 9 cycles and the
fifth arrives 12 cycles after the first -- so **any `t_faw` at or below 12 is
satisfied by tRRD alone, whatever the tFAW logic does.** The assumed range was
2..10. The property was checking tRRD twice and tFAW not at all.

This is a vacuity the usual checks do not see:

- **Cover points do not catch it.** `c_fifth_act` was reachable and reached, so
  the antecedent fired -- the property was exercised. It was simply implied.
- **`design.log` cell counts do not catch it** (see the section above).
- **Only the mutation caught it**, and only because the mutation targeted the
  logic the property names rather than something adjacent.

THE HINT WAS THERE EARLIER AND WAS EXPLAINED AWAY. At the first ceiling (6),
`c_faw_blocks` -- "the block actually refuses an ACT" -- was UNREACHABLE. That
was recorded as "the bound is too small for the constraint to bind" and the
bound was raised just far enough to make the cover reachable. The right reading
is stronger: **an unreachable cover on the blocking condition means the
constraint is not binding, which means the property that depends on it is being
carried by something else.** Raise the bound past the point where the OTHER
constraints stop implying it, not to the point where the cover first goes green.

Practical rule: for every spacing or capacity property, work out what the other
assumed ranges already guarantee, and set this input's range strictly beyond it.
If you cannot make the mutation of the named logic fail, the property is not
about that logic yet.

Related: the "Mutate the PROPERTIES, not just the RTL" section above is about a
mutation passing because the term was redundant IN THE RTL. This is the other
direction: the term is load-bearing in the RTL, and the PROOF's own assumptions
made it unobservable.

## Pick the solver for the state, not by habit (2026-09-28)

`formal/mc_common/mc_rd_return_ring` carries a real BRAM array (`DEPTH*BEATS` words)
plus a `gaxi_fifo_sync` and an anyconst pair indexing that array. With
`smtbmc z3` it reached step 17 and then took 3m48s for step 18, on a run whose
depth was 28 -- it was never going to finish. With `smtbmc bitwuzla`, same
design, same depth, same properties: **14 seconds total.**

Nothing was wrong with the proof; z3 is simply poor at bit-vector BMC over
arrays compared with the bitwuzla/boolector line. All of z3, boolector,
bitwuzla, yices, cvc5 and btormc are installed in the oss-cad-suite here.

When a proof's per-step time starts climbing steeply, change the engine before
weakening the property or cutting the depth -- those are real losses of
coverage, and the engine swap is free. Splitting one task into two (the
expensive family separate from the cheap one, via `chparam` in the `.sby`) is
the next lever, and also costs no coverage: an area Makefile must then run BOTH
safety tasks from its `prove` target, or the split silently drops the expensive
family from every area-level run.

*Case (2026-10-20): `formal/stream/stream_core` on `smtbmc z3` -- prove
(depth 15) 5h44m, cover (depth 25) 11h44m, two single steps of 4-6 hours
each. On `smtbmc bitwuzla`: prove **7 s**, cover **23 s**, the same five
covers reached at the same steps, and two property mutants each FAIL on
the property broken. A run measured in hours is a solver choice until
shown otherwise; try bitwuzla before reading a long run as a stuck one.*

*Same day, the other long z3 units, each engine capped at 2 h: stream
`datapath_rd_test` prove 207 min -> 10 s, `datapath_wr_test` 351 min ->
15 s, `descriptor_engine` 96 min -> 9 s, cdc `gaxi_skid_buffer_async`
77 min -> 3 s, all on `smtbmc bitwuzla` with covers at seconds. Where
bitwuzla itself was slow, bit-level BMC won: rapids `snk_data_path_axis`
101 -> 7 min and `src_data_path_axis` 124 -> 20 min on `abc bmc3`
(yices and boolector timed out). The cost of `abc bmc3`: a failure
reports ERROR with no trace, because yosys cannot replay the witness
onto the sv2v flat's ports -- rerun on `smtbmc bitwuzla` for the
counterexample. Every switched unit was mutation-checked first (one
inverted property, which must FAIL). Not every proof yields: amber
`amber_control` (depth 126) stalls near step 45 on yices and abc bmc3
too, and `abc pdr` (run with the task in `mode prove`) found no proof in 2 h.*

*Re-measured 2026-11-08 on the post-FPGA-review `amber_control` model (same
flat the depth-126 BMC runs): `abc pdr` in `mode prove` reached frame 28
and was still there at a 50-min timeout (frame 28 alone took 25 min);
`aiger suprove` printed nothing in 50 min. The jet `jet_control` model
behaves the same way: pdr at frame 27 when its 50-min timeout hit,
suprove silent for 50 min. On this
model family the unbounded engines in the suite do not beat boolector BMC;
the untried candidate is rIC3 (HWMCC'24/'25 bit-level gold), which this
sby already drives as `aiger rIC3` once the binary is on PATH or `RIC3`
points at it.*

*The boolector BMC itself was then measured to the end, 2026-11-08/09, on
that same post-review `amber_control` flat: depth 126 does not complete.
Per-step cost roughly doubles every 2-3 steps past ~45 (step 48 done at
4h29m, 50 at 8h37m, 53 at 26h06m, step 54 still open at 30h40m when it was
stopped); steps 0-53 passed. The committed depth is now 48, labelled in the
.sby as a budget bound, with the ~113-step derived poison arc recorded as
NOT covered by BMC on this model. The pre-review model did depth 126 in
~68 min; the review's RAM-shaped victim line and data array are the only
model change in between, so a RAM store under `memory_map` is the first
suspect when a proof that used to finish stops finishing. Lesson: a depth
chosen for an old model is a measurement, not a property of the design --
re-time the proof whenever the flat changes shape, and say in the .sby
which kind of bound the depth is.*

*Later that day, riscv-formal on kestrel: removing the register file's reset
(an unconstrained initial array) left z3 on `liveness` (depth 30) for over
30 min where the whole 42-check suite had taken 8; `solver bitwuzla` in
`checks.cfg` runs all 42 in about 3 s. Mutation-check the *observable*
kind: a write the core makes on its own halting cycle is invisible to every
RVFI check (nothing retires after a halt), so that mutant passes and proves
nothing -- dropping `~mem_wait` from the write gate fails `reg`.*

*Unbounded proofs too (2026-10-22): two timing edits to bridge
`bridge_id_remap` (a table written at its lowest free entry every cycle; a
flattened gate) took `abc pdr` from ~1 min to a 50-min timeout -- and each
edit alone stalled it, while BMC 20 and cover still passed. `aiger
suprove` proved the edited RTL in 139 s. PDR is sensitive to how the logic
is structured, not just to what it means: when an RTL edit makes it stall,
run the HEAD RTL through the same pipeline as a control (it proved in 66 s,
flat byte-identical to the committed one) and try suprove before
restructuring the RTL for the prover. As with `abc bmc3`, a suprove FAIL on
an sv2v flat ends in ERROR at witness replay ("signal not found"): read
`Status returned by engine: FAIL` in the log, and use `smtbmc` bmc for the
trace. Mutation-check the new engine too -- it must return FAIL on a broken
copy, not just PASS on the real one.*

## A timing restructure is gated by a golden-copy equivalence, not by the suites (2026-11-08)

A change whose whole claim is "the same behaviour, shorter paths" -- a mux
moved across a register, a compare registered from the next state, a search
rewritten as a tournament -- is exactly what the existing property set does
NOT test: every property still passes on a design that is off by one cycle
in a corner, and the suites sample a few thousand of the corners. The gate
is lockstep equivalence against the version being replaced:

- copy the committed module into the formal directory as `<module>_gold.sv`
  with the module renamed (and a header saying never to edit it to follow
  the RTL: a change that needs the golden copy changed is a change of
  behaviour, which is the thing the proof exists to say);
- flatten it from its own `filelists/gold.f` the same way as the DUT (the
  `$(GOLD_FLAT)` rule in `formal/mc_common/mc_bank_timer/Makefile`), read
  both flats, instantiate both from one harness on the SAME free inputs,
  assert every output equal every cycle after reset, cover the behaviours
  that matter (a hold, a speculated hop, the pop shadow, the timeout close);
- inputs are free -- including the records, the readiness bits and the sink
  readiness, with no neighbour contract assumed -- except the CSR-programmed
  timings, which are `anyconst`: they are static during traffic (false paths
  on the board), and free per cycle they made the `mc_global_timers` 32-step
  BMC intractable (the solver sat on step 23 for half an hour) for a case
  the hardware cannot present.
- keep `gold.f` and an `equiv.f` (DUT .f + gold .f + harness) under the proof
  directory's `filelists/`, registered in `bin/filelists.toml`: the pre-commit
  parse gate (`bin/check_sv_parses.py`) resolves a staged file's compilation
  unit only through a `filelists/**/*.f`, and a golden copy parsed as a bare
  library file next to its harness fails on the reset macros (2026-11-09).

*Case (memory-controllers MC-011): `mc_cmd_arb_bank`'s class-per-source
rewrite passed the store contract suite and both granite suites, and the
equivalence proof failed at once on the candidate coordinates: on an EMPTY
pick a column fall-through now said `CL_COL` where the index encode had
read pair 0's class. Nothing fires on an empty pick, so no suite could see
it; the proof did, the fix is one line, and "cycle-exact" means exact.*

Solver: `bitwuzla` finished the `mc_bank_timer` equivalence (depth 40, two
8-bit-counter copies) in 2 minutes where `z3` was at step 30 after 11; the
`mc_cmd_arb_bank` pair (two 1,400-line cores, depth 20) took 3 minutes. Pick
the solver for the state ([[formal]] above), and keep the depth honest: a
retiming difference shows within a cycle or two of the register it moves,
so 20 free cycles over a 16-pair core is many independent chances, not one.

Four equivalence harnesses from that day: `formal/mc_common/mc_bank_timer`
(`equiv`, `equiv_live`), `mc_cmd_arb_bank` (`equiv`, `equiv_n4`),
`mc_global_timers` (`equiv`), and `mc_bank_queue` (its lockstep against
`gaxi_age_fifo_sync` already was one). See
[[resolve-the-select-at-the-load]] and [[registered-status-outputs]] in
design/ for the restructures they gate.

## A combinational "lowest-index" pick behind a stallable ready is a stability bug waiting for the stall (2026-11-17)

`jet_prime_pair_fabric`'s memory AR was the lowest-index slot ready to
issue, computed combinationally and presented straight on
ARVALID/ARID/ARADDR. The pair rig (gate 21/21, FULL 155/155), the
reference-rig gate and two bitstreams' 55-point sweeps all passed it. The
fabric formal's `ap_mar_stable` -- valid and not ready this cycle implies
the same id and address next cycle -- failed at step 6 in its first second:
during an `arready` stall a lower slot's AC was accepted, it became the
lowest candidate, and the presented AR re-pointed at it with ARVALID high
(AXI A3.2.1). Why nothing else saw it: the memory's two-deep burst queue
rarely stalls the AR, the slave samples at the handshake so the functional
result was right whichever slot won, and no monitor on the memory side
checked AR stability (the rig's does now).

Fixing it with a hold register (presented => held until taken) exposed a
second rule the old order had made unnecessary: a DataTransfer verdict can
now land on a HELD AR, so a slot can be deliverable (line replayed, retire
seen) while its read is still to issue -- and the release fired in the
handshake's own cycle, freeing a slot with a read outstanding
(`ap_free_complete` and `ap_mo`, step 15, seven minutes into the re-prove).
The pre-fix fabric could not reach it: an AR never issued after a DT
verdict.

Two rules:

- Every combinational first/lowest/oldest pick that drives a VALID needs a
  hold (or a registered pick), and a stability property on that channel.
  The property is what fails on the SHAPE; a test fails only when the stall
  and the re-pick coincide, which on this rig they never did
  ([[valid-ready-contracts]] states the payload half of the contract).
- When a fix adds held state, re-derive every rule that assumed the old
  ordering. Here "the AR issues only without a DT verdict" had been
  carrying "a deliverable slot with no read issued may free". Re-run the
  whole proof after a fix, not the property that failed.

Cost notes from the same harness (24 + 3 properties, four slots, boolector):

- With every assumption and NO assertion the BMC reaches depth 16 in two
  minutes; so does every assumption group alone, and every pair. The cost
  is in the assertions, and it is not uniform: eleven "local" properties
  (one slot per line, no grant to a held line, stability, the release
  gate) each prove depth 22 in ten seconds; ten more (routing, the AR's
  legality, the write-port rules) in 4-12 minutes; three end-to-end
  bookkeeping properties (which IDs are in flight, how many beats each
  got, which slot a CD beat lands in) grow ~2.5x per step and were at step
  16 after 15 minutes. Those three need the solver to carry the WHOLE
  trace (every AR take and retire, every queue push and pop) to refute a
  step; the others need a few cycles of state. Time the properties one at
  a time before setting a depth, and give the dear ones their own task at
  their own depth (`prove` depth 24 and `prove_book` depth 16 here) rather
  than dragging the whole set down to the slowest.
- Shrinking the free index spaces did NOT help: 16-bit to 8-bit addresses,
  32-bit to 8-bit data and 3-bit to 2-bit IDs each left the per-step cost
  where it was. The symmetric address space is a plausible culprit that
  the measurement ruled out; measure before shrinking.
- k-induction (`mode prove`, depth 12) was tried for an unbounded result:
  not inductive as written -- the induction start state puts the harness's
  shadow counters and the fabric's queues out of step. Two helper
  invariants (`ap_pend_count`: the cache's untaken launches equal the
  fabric's pending pulses plus the one awaiting its AR; `ap_table_flags` /
  `ap_engines_live`: every slot flag implies the ones before it, every
  engine's held slot is live in the matching phase) were worth keeping as
  properties in their own right, but the queue-content invariants the next
  failures asked for cannot be stated without exposing the queues
  themselves. Thirty minutes bought three good properties and a clear
  stopping point; BMC at measured depths is the recorded result.

## A chronic BMC timeout: price the assertions before blaming the host, the engine or the environment (2026-12-04)

basalt_top's suite had eight of fifteen tasks time out at 3 h on every run
since it was written; on 12-04 two more (p_t5, cover) lost results they had
had on 12-03. Three causes were candidates; each was measured, not assumed:

- **Host load.** `sar -q` over the run window: load 65-115 on 48 cores
  against 7-16 the night before. Rerun alone on a quiet host, p_t5 passed
  depth 40 and cover reached 25/25 again. That explained the two new losses
  and nothing else -- check `sar -q` for the run's window before comparing
  two runs' depths.
- **Engine.** p_t1 and p_proto on bitwuzla, yices and abc bmc3 (40 min
  each): every engine hit the same wall within one step of boolector
  (cost 2-5x per step from step ~17). bitwuzla bought one step on two tasks
  and was slower on p_t5. Not the cause.
- **Environment.** The same model with every assumption and NO assertion
  reached depth 40 in 1:49, linear per step. The environment and design are
  cheap; the whole cost is refuting the assertions over every k-step trace.

So the depths 40/52 were never reachable by bounded BMC on that model: the
end-to-end properties (data at a tracked byte, R order, ID bookkeeping)
make the solver carry the whole trace. The fix is the proof kind, not the
budget -- an unbounded proof (abc pdr, which proved 8 of p_proto's 14
properties in ~9 min, or k-induction with asserted, mutation-checked helper
invariants), with the bounded task kept as `<task>_bmc`.

Order of probes for a run that "will not finish": `sar -q` for the run
window; the no-assertion run (minutes); one other engine on the two
cheapest timed-out tasks; then the proof kind.

Outcome (2026-12-05): every control group proved unbounded in 46-126 s
each, warm and from reset, with mutation-checked `ap_inv_*` helpers; the
whole `make all` takes 48 min, against 3 h per task before. The one
property that did not convert was end-to-end data integrity at a tracked
byte (T1): its invariants must follow the byte through every RAM it can
sit in (~17 Kbit here), and six k-induction attempts did not converge. The
Micro Architect took it off formal for FPGA tests. Expect that split on a cache-sized
DUT: control converts, data through RAM needs an abstraction of each RAM
(a tracked-address model) or a test.

## A round bound costs the solver more than a derived one (2026-11-20)

jet-prime's control liveness harness asserted two end-to-end bounds at
128 ("an allocated MSHR entry retires within 128", "a waiting snoop is
granted within 128") because 128 was comfortably above anything the
design did. The BMC that carried them (depth 192, boolector) took 19 h on
one flat and on the next did not finish: stopped after 15:41 at step 123,
over an hour per step past step 110. The harness had everything else
right -- covers witnessing the waits, a mutation history, the fairness
assumptions written out -- and the round number was still the cost.

Deriving the bounds from the environment's own constants (the fill's
done-within-24, the snoop service's grant + 8 beats at <= 2 + effect, the
commit FSM's fixed lengths, the done-queue depth, the beat stalls one
fill can inject) gave 68 and 62; asserted at 80 with the derivation in
the header, the same harness on the same flat with the same solver and
flags PASSED at depth 112 in 1:07, at step 100 after 17 minutes.
Mutations confirmed the teeth: a 24-cycle hold in the CU commit fails
the age bound at step 99 (it would have passed at 128); the historical
snoop-starvation mutation fails the snoop bound at step 100.

Why: at step N < 145 the 128 bound cannot fail arithmetically, and the
solver's only refutation IS that arithmetic -- "this 8-bit counter cannot
reach 128 in N conditional increments" is a counting (pigeonhole)
argument that resolution-based SAT does exponentially badly, repeated at
every step. At 80 the counting shortcut is gone from step 97 on and the
solver must use the design: the commit retires, the queue drains -- the
reasoning the property is about, and far cheaper.

Rules:

- A liveness bound is a derived number with its derivation beside it,
  never a round one with slack. The slack is not free: the solver pays
  for it at every step.
- Set the BMC depth from the derived bound (init + bound + margin), not
  the other way round.
- When a bounded-liveness BMC crawls on steps far below the depth where
  the bound could fail, suspect the bound before the environment or the
  depth: the step-5 stop note blamed the environment's extra state and
  named a "tighter environment" as the fix; the environment did not
  change at all.
- Keep one mutation that fails at the new bound and would have passed at
  the old: that is the evidence the tightening measured something.

Case: jet-prime TASK-003 (2026-11-20), `formal/jet-prime/jet_prime_control/
formal_jet_prime_control_live.sv`, L1 and L3.

## One `.sby`, several tasks, one directory: run them one at a time (2026-11-21)

Three tasks of one `.sby` (`prove`, `prove_book`, `cover`) launched in the
same directory in the same second all died within one second, two with no
verdict at all: `sqlite3.OperationalError: no such table:
task_property_status`. sby keeps a status database per `.sby` file in the
working directory, and concurrent tasks race on creating it. The three
mutants running in their own scratch copies were untouched. A `rc=1` with
an empty `status` file and a one-second elapsed time is this, not a
property. Run the tasks of one `.sby` sequentially (a shell script that
chains them), or give each its own directory copy as the mutants have; the
`-f` flag only clears the task's workdir, not the shared database.

Surviving the start is not surviving the run. On 2026-11-26 `prove` and
`prove_book` started together and both got past startup. `prove_book`
passed at 21:28. Twenty minutes later `prove`, 2 h 18 m in and waiting on
the step-19 solver, died with the same `no such table` traceback and
`rc=1`. Its next status write found the table gone. Stagger or not, two
tasks of one `.sby` in one directory share the database for as long as
both run.

Case: onyx TASK-001 step 4 (`formal/onyx/onyx_ccu`); the mid-run crash in
onyx TASK-001 (BUG-001..003 proofs, 2026-11-26).

## Three traps from peregrine's formal (riscv-ip peregrine-rv32im TASK-001 stage 5, 2026-11-25)

- **sv2v folds an `else` around labelled immediate asserts.** An
  `if (c) begin p1: assert(...); end else begin p2: assert(...); end`
  came out of sv2v with the `else` body merged into the first branch, so
  `p2` was checked under `c`. Write two separate `if`s (`if (c)` and
  `if (!c)`), and mutate each property to see it fail on its own.
- **An iterative divider's early-out makes deep riscv-formal insn checks
  intractable.** A 33-cycle multiply checked at depth 45 passed in about
  50 s, but `insn_div` / `divu` / `rem` / `remu` at 45 were still on the
  last step after 30+ minutes: the early-out lets about 40 cycles of
  arbitrary history come before the checked divide, and the solver
  explores all of it. peregrine runs them at depth 15 (the early-out path
  only, Micro Architect decision) and covers the 32-step path through the multiply
  checks that share its control, a bounded-operand reference proof
  (`formal/peregrine/mdu_ref`) and simulation. A full-width shift-add
  reference proof is out of reach too: it sat 59 minutes on the first
  step a result exists. Bound the operands (fixed upper bits, free low
  byte) and keep every step, sign case and early-out.
- **A free response beat in a stub exposes "data read after valid" bugs
  by construction.** peregrine's stage-7 bug that read amber's response a
  cycle late passed every simulation, because amber holds its last word.
  The formal stub for amber drives an unconstrained response beat on
  every cycle, valid or not, so a late read sees arbitrary data and
  fails at once (`formal/peregrine/top_props`, mutants S2, S3). In
  simulation the same idea is a TB-only scrambler (`RSP_SCRAMBLE` in
  `peregrine_sys_tb_top`). A model that is kinder than the spec hides
  exactly the bugs the spec allows.

## A fair environment must keep the protocol, or the solver times its offers to miss (2026-11-26)

A bounded-liveness harness models each wait outside the DUT as "the
environment acts within K cycles". gatling's Xcell proof
(`formal/gatling/xcell_live`) failed at step 73 of 100: context 0 never
retired, stuck on `PUSH x0` with its result outstanding. The abstract ALU's
`result_valid` was a free bit with "high at least once every K = 4 cycles",
and the barrel samples a context's interlock in only one cycle of four, so
the solver raised `result_valid` exactly on the three cycles the context
was not in X, forever. Real alu-infer cannot do that: its `result_valid` is
`occupancy != 0 && mb_arrived[head]`, held until taken. The model was the
bug -- it dropped valid without a ready, which no valid/ready source may
do.

Rule: a fair environment keeps the handshake rules of the interface it
stands in for. A valid it drives is held until its ready; only readies may
come and go. Check every free signal against the one-slot-in-N sampling of
a barrel or a polled interlock: if the bound K is not shorter than the
sampling period and the signal can fall back, the solver will place every
offer in the gaps. Counters that move only toward release (occupancy
filled, a full memory drained) are safe as they are.

Case: gatling-rv32i TASK-005 (2026-11-26).

## Widening a harness from 2 ports to N: shadow the per-peer state, and time properties WITH their lemmas (2026-11-27)

At N=2 a slot of onyx_ccu had one peer, so two counters ("peers yet to
accept", "peers yet to answer") said everything. At N=3 and N=4
(`formal/onyx/onyx_ccu_n3`, `onyx_ccu_n4`, one harness shared through
`-DNP=`) the same properties, widened, still passed against a fanout that
DROPPED a peer: the slot never gathers, and every counter stays consistent
with itself. That is a hang, and liveness is not in a safety BMC -- but it
becomes a safety property once the harness keeps its own per-slot, per-peer
shadow (owed at the grant, accepted at the AC handshake, answered at the
CR) and asserts that each peer's snoop-queue depth equals the number of
live slots that owe it an AC it has not accepted (`ap_snq_count`; the
dropped-peer mutant fails at step 4). When a harness grows a dimension, ask
what "nothing happens" looks like along that dimension and whether some
count already in the RTL betrays it.

The same widening is where a 2-port harness's hidden "the other one" lives:
`1 - p`, `dir & 1`, `{c1, c0}`. Mutate each generalization back to ports 0 /
1 (a no-op at N=2, a bug at N=3); every such mutant should fail, and here
seven did, at steps 5-10.

Cost: timing each property ALONE (BMC depth 15, N=4) split the set cleanly
-- 17 of 29 at 15-42 s, the rest minutes -- but several of the dear ones
were SLOWER alone than inside the full set. smtbmc assumes every assertion
at the earlier steps, so the other properties are lemmas, and isolating a
property removes them. Keep the cheap properties IN the expensive task and
re-prove them deeper in a task of their own (`prove_fast`), rather than
splitting them out of it.

## yosys folds a function call with constant arguments, ports and all (2026-11-30)

`mc_cmd_arb_frfcfs` had `for (int b = 0; b < NUM_BANKS; b++) r_ap_snap[b] <= f_ap(BKW'(b));`
with `f_ap` returning `ap_mode_en_i ? ap_close_i[b] : w_ap`. After loop
unrolling every argument is a constant, so yosys evaluates the call as a
constant function -- and a body that reads ports or nets folds to undef (it
warns "Range select out of bounds" on the port). Vivado and Verilator inline
it correctly, so synthesis and the suites never saw it; every SBY model of
`r_ap_snap` since that line went in was wrong, and properties over it proved
things about a different design. Five-line repro: a module with
`function f(input [1:0] b); return sel ? a[b] : w;` and
`y[b] = f(2'(b))` in a loop; `sat -prove y a -set sel 1` fails.

**Rule:** in RTL that a formal flow reads, never call a function that reads
module signals with only loop-constant arguments. Build the per-index value
as a vector (`w_ap_bank = ap_mode_en_i ? ap_close_i : {NUM_BANKS{w_ap}}`)
and index it. A function of its arguments alone is safe.

How it surfaced is the second lesson. A restructure of the same core
(memory-controllers MC-032, per-bank classify fold) added one more such call.
The structural proof (`equiv_make` / `equiv_simple` / `equiv_induct`) left
32 `pool_col_m` bits unproven, and a miter BMC (`miter -equiv` plus
`sat -set-init-zero`) found outputs differing at step 9. Both were "right":
the two designs really differed IN YOSYS. Unproven `$equiv` cells say only
that the proof did not close, so get a trace: an `sby` BMC on a two-instance
harness (`anyseq` inputs, `setundef -zero -init` so both copies start
alike), then diff every internal wire of the two instances at the first
failing step -- the first differing net (`bk_col_com`, all ones) named the
term. Gold carried the same trap at `r_ap_snap`, so both copies needed the
vector form before they could be compared at all. With both fixed, the
structural proof closed unbounded in 5 min (8 entries) and 63 min (pumice's
16-entry board build), and the BMC held to depth 14. That proof is
`make equiv` / `make equiv_pumice` in `formal/mc_common/mc_cmd_arb_frfcfs`:
a lighter gate than the lockstep harness above when the restructure keeps
register names, because equiv_make pairs state by name and needs no harness.

## Shadow-model proofs of an out-of-order core: what made them tractable (2026-12-01)

gyrfalcon's targeted formal (riscv-ip/gyrfalcon-rv32ima TASK-003,
`formal/gyrfalcon/`) checks the rename unit and the ROB against a shadow
ROB in the harness, and the core with ghost tables. Five things decided
whether a run finished:

- **State a property pointwise and it is inductive; state it as a
  partition and it is a pigeonhole.** The ROB's set (each live entry's
  stored fields equal the shadow's, pointer for pointer) closes by
  k-induction in 13 s at 4 entries and 117 s at 8, unbounded. The rename
  set includes "every physical register is in exactly one of {map, free
  list, in-flight old mapping}". With every helper invariant that induction
  asked for, the induction step still sat 25+ minutes at k = 1 and k = 2, and
  `abc pdr` timed out at frame 6: proving a permutation is preserved is
  pigeonhole-shaped, which SAT and SMT both prove badly. The rename proof is
  BMC from reset. A pointwise form (a ghost "where is register p" per
  register, checked against the slot it names) would avoid it, at the cost
  of a second rename model.
- **Count with a bitmap, not a counter.** The first partition check counted
  occurrences (`n++` over 32 map entries and the free list, per register):
  yosys's Verilog frontend alone ran over 90 s and was still going. Each
  side holds exactly NUM_PREGS names, so "every register appears" is the
  same claim, and a union bitmap (`cov[map[i]] = 1`, then `&cov`) parses in
  seconds.
- **The environment's freedom, not the design, sets the step cost.** With
  every register field free, the rename BMC took 3 minutes for step 6 and
  the core 20 minutes for step 13. Rename and the stations treat every
  architectural register alike, so the harnesses restrict rd / rs1 / rs2
  to x0..x3 (`REG4`): every aliasing case survives (x0, WAW, WAR, same-rd
  pairs) and the core reached step 11 in 15 s instead of about 3 minutes.
  Restrict a field only in the formats where it is a register. The first
  core REG4 zeroed bits 24:22 of every word, and in a CSR instruction those
  are the CSR address: `mie` (0x304) became unwritable and interrupts
  unreachable. The proofs still passed; `cp_irq` going unreached is what
  showed it. Keep a cover for every event class a property is about, and
  re-run covers whenever an assumption changes.
- **A smaller property set has a smaller cone and goes deeper.** Bounded
  liveness and the A reservation need about 18 steps (reset and the first
  fetch take 6, an SC success first appears at 17). Split from the safety
  set by a define (`GF_DEEP`, one props file, two flats), they reached step
  17 in under 4 minutes, while the full set took 20 minutes for step 13.
- **Mutate in a scratch root, not the shared tree.** formal_flat.mk forces
  every `*_ROOT` from `REPO_ROOT`. A scratch copy of the RTL closure, the
  formal units, `bin/flatten_filelist.py` and `make/formal_flat.mk`
  (7 MB), built with `REPO_ROOT=<copy>`, gives mutant flats that never
  touch a shared file. That retires the "restore by absolute path" risk
  above, and the real-RTL proofs can run beside the mutants.

Two yosys name rules met on the way. A hierarchical name into a *child
instance* (`u_rob.r_tail`) is not resolved: it becomes an implicitly
declared free wire, so read only the spliced module's own nets and its
children's ports. A *generate-scope* name in the same module (`g_alu[0].r_x_rob`)
does resolve, even under a parameter-gated `if` generate once hierarchy
derives the module; the "implicitly declared" warning at parse comes from
the abstract module and is harmless there. Inside a labelled assert's
block, though, yosys resolves it relative to the label and fails ("Failed
to detect width for identifier \label.g_x.y"), so read generate-scope
names into a local wire first.

## A cache-sized DUT: what made basalt's BMC reach depth (2026-12-02)

basalt (cache-ip, memory-side L2) is the first unit with a real data array
in formal: 16 sets x 2 ways x 64 B, a read table with two line buffers per
entry, a victim RAM, and the house AXI skids on both sides. One BMC of every
property from reset reached step 19 in about 8 minutes and then took over
10 minutes for that one step, roughly doubling per step. What moved it:

- **Keep the big arrays as SMT arrays.** After `flatten`, `memory -nomap`
  leaves the data array, line buffers, victim RAM and W FIFO as `$mem`
  cells, which smtbmc encodes as arrays. `-mem2reg` would have made 16 Kbit
  of the data array into flops. The small register arrays still need
  `memory_map`: the smt2 backend reported a false logic loop through a
  `$mem` whose read feeds its own write enable (`u_rtab.r_addr`).
- **Warm start, justified by a short proof.** The tag array's reset sweep
  costs 16 BMC steps before anything happens. The proof tasks rewrite the
  sweep's done flop to reset to 1 (`setparam -set ARST_VALUE 1'1` on the
  `$adff` found from its Q wire) and zero-init the mapped tag flops
  (`setundef -zero -init`); an `init` task proves on the unmodified reset
  that the sweep leaves exactly that state, and a `_cold` task still runs
  the real reset.
- **One property group per task.** `chformal -assert -remove ... %d` keeps
  one group per task, with `select -assert-count N ... r:FLAVOR=assert` so
  that a bad selection cannot leave zero asserts and pass. The T5 group
  alone reached depth 40 in under an hour, where the full set was at step
  19.
- **Depth is not the same for every property.** The cover run said where
  each event first happens. The first victim drain to get memory's B is at
  step 44, so `ap_vict_err` checked to depth 40 had never fired, and its
  mutant survived. Read the cover steps before you trust a depth, and give
  a late property its own deeper task.
- **Do not narrow the environment on a guess.** The first basalt run
  held every burst to two sets and `AxLEN` to 7 to save solver time. The
  full space reached the same depths within two steps, and it found the
  one case the window hid (a 16-beat pass read holding memory R, a
  recorded limit the harness had stated too narrowly). Measure one task
  both ways before narrowing; an under-approximation buys depth only if
  the run shows it does.
- **Mutants that need a long setup can be killed in a narrower
  environment.** A kill only has to show that the property catches the
  fault, so a sound sub-environment is enough (one ID, full-width beats,
  OKAY only). The full-environment BMC is still the proof of the property.

Traps met on the way:

- `expose` after `opt_clean` loses a register that a mutant leaves dead (a
  missing `u_ctrl.r_m_vh` port error). Expose plain wires right after
  `flatten`, and memory-mapped flops right after `memory_map`.
- sv2v writes an explicit sensitivity list for a combinational block that
  calls a function reading module-scope arrays; yosys rejects a whole
  unpacked array there ("Insufficient number of array indices"). A
  `FLAT_POST` sed turns every non-edge list back into `@(*)`.
- Duplicate assertion labels inside a `for` loop are an elaboration error.
  Reduce to one flag in an `always_comb`, then assert it once.
- Eight separate invocations of one `.sby` lost the status-database race
  at start (six of eight with `rc=1`). One invocation naming all tasks runs
  them in parallel, with per-task budgets set by the `timeout` option.
- Editing a shell script while copies of it are running corrupts them:
  bash reads the script as it goes. Four mutant wrappers re-ran garbage
  lines and launched stray proofs. Copy a runner before changing it.
- `pkill -f <pattern>` matched the shell running it (the rule above);
  stop jobs by PID.

Case: basalt TASK-001 step 4 (`formal/basalt/basalt_top`).

## `prove` is unbounded where pdr converges; `<task>_bmc` keeps the bound (2026-12-04)

A sweep reran every `mode bmc` task in the tree (514) as `mode prove` with
`abc pdr`, 120 s each. 331 proved unbounded, most in under a second (median
0.7 s, all 331 together 23 min). Those that also passed a mutation check
are now converted. Run the shape below for any new proof first:

```
[tasks]
prove
prove_bmc
cover

[options]
prove: mode prove
prove_bmc: mode bmc
prove_bmc: depth 20

[engines]
prove: abc pdr
prove_bmc: smtbmc z3
```

`prove_bmc` is the old bounded task, unchanged. It is the fallback when an
RTL edit makes pdr stop converging, and it gives a readable trace: an
`abc pdr` FAIL on an sv2v flat ends in ERROR at witness replay ("signal not
found"). Read `Status returned by engine: FAIL` and the failing output, then
run `prove_bmc` at that depth. A dir with a Makefile needs the `prove_bmc`
target too ([[#An sby task with no Makefile target is invisible (2026-09-16)]]).
Where pdr did not converge in 120 s (166 tasks: onyx, basalt, peregrine and
most of mc_common among them), the task stays BMC.

**What the unbounded run found that the bound hid.** Two harnesses passed
BMC and were wrong:

- `formal/cdc/sync_pulse`: two 8-bit ghost counters (pulses in, pulses out)
  wrapped after 256 pulses, about step 514. pdr found it at frame ~611; BMC
  depth 20 never could. Fix: count the outstanding difference, a few bits
  wide, which cannot wrap. **Any free-running ghost counter is a bounded
  argument in disguise.**
- `formal/converters/uart_axil_bridge`: the prove task was BMC depth 30, but
  no AXI handshake is reachable before step 71 (a UART command has to arrive
  first). Every AXI property was vacuous for its whole life. The cover depth
  had been raised to 80 for exactly that reason; the prove depth was not.
  Run unbounded, three "mutex" properties failed: they were stricter than
  AXI (BREADY/RREADY may be high early). **Compare the prove depth to the
  cover steps; a prove shallower than the first interesting cover checks
  nothing.**

**Mutation check for an engine switch.** A pass under a new engine needs a
kill under that same engine. The sweep used yosys `mutate -list` on the
design after `prep` and appended one `mutate ...` line to the `[script]` of a
copy. "Killed" means pdr FAILs. 305 of 331 were killed within 26 mutants.
On the other 25, smtbmc BMC also passed every mutant tried: the harness is
weak, not the engine. Those stay on BMC until their properties are
strengthened.

**A different flow can be vacuous where sby is not.** `asiclib` (Yosys ->
pono IC3 -> Lean re-check) reads without `-formal` and applies an
`initial assume (!rst_n)` on every cycle, so the 204 harnesses using that
idiom prove vacuously there (shown by mutation: a planted bug still
"proved"). Use a clocked first-cycle assume for that flow; sby's `abc pdr`
handles the existing idiom and was faster on the same harness.

**asiclib does not replace sby + pdr; it is not faster (benchmark,
2026-12-04).** Eleven harnesses, 120 s per engine, the initial assume
rewritten as above, a negated assertion as the mutant:

- fifo_sync, counter_bin, gaxi_skid_buffer, fifo_control: pdr PASS in
  0.3-0.6 s; asiclib UNKNOWN after 31-224 s (pono `mbic3` and `ic3bits`
  found no invariant). Every mutant was REFUTED in 0.2-4 s, so the setup
  was live. The Lean step only re-checks an invariant; the search is pono
  IC3 on a word-level model, and that is what stalls.
- arbiter_round_robin (`$shift`), monbus_wr_mux2, datapath_wr_test,
  uart_axil_bridge (`$anyseq`), math_bf16_mantissa_mult,
  math_multiplier_wallace_tree_008, math_bf16_fma (`$anyconst`): asiclib
  rejects the cell at elaboration. 319 of 409 harness files use
  `$anyconst`/`$anyseq`.

Keep sby + `abc pdr` as the flow. asiclib's value is a kernel-checked
certificate, and that only exists once pono converges; revisit for a named
block that needs a certificate, not for speed.

Case: the 2026-12-04 pdr sweep (riscv-ip session); the sync_pulse and
uart_axil_bridge fixes are in the same commit.

## A deep cover: pin a reached cover's witness as the prefix (2026-12-12)

A cover that sits past the step where boolector's step time explodes is
not out of reach. Extend from a cover the run already reached, instead of
re-searching from reset. `yosys-smtbmc --yw <traceN.yw>` constrains the
first steps to that witness, and the solver searches only the steps after
it. Each step costs seconds where it had cost tens of minutes. The result
is still a reachability witness: the prefix is a real trace, and the
extension is a solver-found continuation of it.

- **Use the model the trace came from.** Run against
  `<task>_cover/model/design_smt2.smt2` of the SAME run. A witness names
  the `$anyseq`/`setundef` cells by generated id. A model rebuilt with a
  different cover set renumbers them, and the run stops with
  `Yosys witness signal mismatch ... signal not found in design`.
- **Pick the prefix nearest the target.** For a chain A -> B -> C, pin
  the trace of B, the deepest cover on the way to C. Find its
  `traceN.yw` in `engine_0/logfile.txt`: the `Writing trace` lines follow
  each `Reached cover` line.
- **`--dump-vcd`/`--dump-yw` hold only the LAST cover reached.** Take
  the target's step from the log line. To keep its trace, re-run with
  only the target cover enabled.

Command shape:
`yosys-smtbmc -s boolector --presat -c -t 80 --yw <cover>/engine_0/traceN.yw --dump-yw out.yw <cover>/model/design_smt2.smt2`

Case: jet BUG-010 / jet-prime BUG-007, cover `cp_ku_ack` (the store of a
killed upgrade, acknowledged after its ReadUnique replay). A from-reset
cover ran an hour and stalled at step 49. Single-target runs got to step
57 (boolector) and bound 54 (btormc) without reaching it. Pinned to the
`cp_replay_alloc` witness (step 43 / 39), it was reached at step 69 on jet
and step 50 on jet-prime, within 70 s.

## A scheduler stream property needs a still row image (2026-12-10)

A pick-core property about a STREAM (one record's bursts back to back, the
lock ending at its last burst) does not hold against a free row image. With
`bank_row_active` / `bank_open_row` as `anyseq`, a record's hit flag flips
with no ACT or PRE between, so a pair's candidate moves between the bank's
head and its row-hit lane mid-stream: a world in which no open row can be
streamed. The first counterexamples of the MC-043 lock proof were all that.
Hold the image still (`assume (x == $past(x))`) for stream properties, and
state separately what the core does when the candidate does change record
(there: one stale pick, by design). The same harness then found a real bug
the sim had not: an ACT -> COL speculation took the lock from left > 2, a
rule meant for COL -> COL after a step.

A property spliced into the core (FLAT_SPLICE) runs in EVERY task of the
unit. In a task that drives the core's inputs in a way its contract does
not allow (there: the CAM issued from free inputs, not from the core),
mute the core (`cmd_ready` 0) or the spliced property fails for nothing --
and put its covers in a task where the core runs, or they read unreachable.
Case: formal/mc_common/mc_rec_pick.

## A fix to logic a harness mirrors: run the module's whole suite, not the task you wrote (2026-12-17)

Two `mc_cmd_arb_bank` tasks went red and stayed red unnoticed because each fix
ran only the task written for it.

- `rdprio` keeps a **port-side reference copy** of the RTL's write-starvation
  flag. memory-controllers ISSUE-018 (a9345fa62) changed that flag to compare
  on the counter's next value; its formal ran `mc_dir_adapt` SERVE only, and
  `rdprio` failed (`a_starve`, step 5) from that commit on.
- `equiv` / `equiv_n4` compare against a **gold model**. BUG-015 / BUG-016
  (c0d1128fd) changed the maintenance-grant and demand gates and ran `make
  dual` only; the gold kept the old behaviour and `equiv_n4` failed at step 2.

Both were harness lag, not RTL defects, and both looked like a regression in
the first full run afterwards. The rule: when a change touches anything a
harness mirrors (a gold model, a reference counter or flag, a shadow), update
the mirror in the same commit and run every task of the module's Makefile,
sequentially (see the sqlite note above: `make -j` on one `.sby` trips it).
A bisect over the module's commits (`git log -- <rtl> formal/<dir>`) finds
the commit in minutes when the failure is shallow. Then mutate: restore the
old RTL term and confirm the updated mirror catches it.

A Makefile `mutant` target whose recipe lines run sby one after another stops
at the first line's expected FAIL (make treats rc 2 as an error), so the
later mutants never run. End each mutant line with `; test $$? -eq 2`.

Case: memory-controllers ISSUE-018 post-close note, BUG-016 formal section
(2026-12-17).

## yosys binds a unary operator to the size of a cast: write `~(7'(x))` (2026-12-21)

yosys (0.62) reads `~7'(x)` as `(~7)'(x)`: the inversion goes to the size, not
the value. Depending on the expression it errors ("Static cast with zero or
negative size") or says nothing: `addr & ~7'(BPB-1)` in a harness became
`addr & (BPB-1)`, and the first address assertion failed on a correct design.
Parenthesize the cast, `~(7'(x))`, or put the mask in a sized localparam and
invert that. The same holds for unary `-`. Only files yosys reads directly
(harnesses) are exposed; the RTL goes through sv2v first. Failing loudly was
luck: inside an `assume` the wrong mask would have narrowed the inputs in
silence. No other harness in `formal/` had the form (checked that day).

Case: formal/mc_common/mc_burst_split.

## An induction start state sits at the saturation value: give every sum headroom (2026-12-18)

k-induction starts from any state the assertions allow, and a saturating
counter at its top value is such a state. Five of the sixteen b_own runs on
basalt's read-slot bound (ISSUE-001 step 3, L_RS) failed this way, and none
of the five was a design behaviour:

- `8-bit r + 1` wraps to 0 when `r` is at `8'hff`. A ranking lemma
  `count + cost <= K` evaluated at the counter's width wraps the same way. The
  first k steps then pass vacuously, and the step where the sum stops wrapping
  fails. The trace shows a counter at 62, 1020 or 16383 and an assertion that
  "held" until it didn't.
- The fix is width, not a lemma. Every `w = r + inc` and every compare of a
  sum needs at least one bit more than the widest operand. A real count that
  can pass the saturation value (here 206 x 25 victim-wait cycles against a
  10-bit counter) needs the counter itself widened.
- How to read the trace: a counter in the CTI far above anything the design
  reaches, beside an assertion that is a sum, is this trap. Check the widths
  before adding an invariant.

Also seen in the same run: `assert((v & ~W'(7)) == '0)` failed on a trace
where `v` was 4 in every step and the guard held. Rewritten as
`assert(v[W-1:3] == '0)`, it passed. Prefer a part-select to a cast-and-invert
mask in a property.

Case: formal/basalt/basalt_top_bounds, L_RS (ab_ow_svl, ab_ow_swcp,
ab_ow_swc, ab_ow_swsum, ab_ow_swv, ab_ow_swk1), 2026-12-18.

## Fairness on a shared channel counts handshakes, never cycles; per ID, or the solver starves one (2026-12-19)

onyx ISSUE-006 asked whether onyx could deadlock against an interleaving
memory. The first `F_MEM_ILV` model only kept F-mem's "some beat within E
cycles while a read is outstanding". It failed on `DEFER_AR=1`, where no
deadlock exists: memory kept serving three other IDs and parked one fill's
burst mid-line for 40 cycles. That is starvation by the environment, not
a defect. The fix is per-ID fairness, "an outstanding read is overtaken by
at most K beats of other reads", and the counter must count **handshakes**.
A cycle count ("each ID gets a beat within N cycles") would have pruned
the real counterexample. In the `DEFER_AR=0` deadlock, memory presents a
beat it must hold (AXI) and onyx never takes it, so no cycle-based rule
can be met and the solver discards the trace as inadmissible. Counting
handshakes leaves a stalled channel admissible, so the deadlock stays
reachable and showed up at step 47.

Rule: a fairness assumption over a channel the DUT can stall must count
the environment's own completed transfers, not elapsed time. Run the
property once on a configuration known to be deadlock-free (here
`DEFER_AR=1`) before trusting its failure on the suspect one.

The cache side's counterpart is to drop the fill fairness altogether
(`-DF_RSTALL`, amber / jet / jet-prime `prove_rstall`), so a snoop bound
holds however the fabric moves R. A watchdog that counts fill beats as
"progress" (jet's `ap_corner`) is not a snoop claim and is dropped there.

## A probe declared only for induction floats in the BMC (2027-01-02)

basalt_top declared `x_m_inv`, `x_m_vd` and `x_m_beat` inside `ifdef
PROVE_IND` but asserted on them in every core build. Without the define each
name became an implicit 1-bit net that the solver drives freely: false FAILs at
steps 21 and 37, hours into a run. Declare and connect a probe under the same
guard as every assertion that reads it, and before a long run grep the log for
`implicitly declared`. The `.sby` `expose` list must follow the same guard.

## A task tagged for a small parameter needs its own flat (2026-12-31)

onyx `ovt_*` tasks check bounds that scale with SLOT_PICK_T and are meant to
read a flat built at T = 1 or 2. Run against the default T = 64 flat they fail
at step 23. The flat choice now lives in the `.sby` (`smallt` / `t1` / `t2`
tags) and the Makefile builds those flats; a recipe kept only in a comment is
not seen by a runner.
