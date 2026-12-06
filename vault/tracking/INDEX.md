# Tracking

_Renamed from `Tasks` and mirrored onto the repo tree on 2026-10-18: RTL areas live under `rtl/`, formal areas under `formal/`, component areas under `projects/components/...`; global concerns (tooling, coverage, docs-review, site-audit) stay at the top. IDs and lanes did not change._

One place to see what is going on across every project in the repo. Each area
has its own directory with an `INDEX.md` and its lifecycle pages:

```
vault/tracking/<area>/
  INDEX.md    rollup: counts + the lane pointers
  task/       planned work          INDEX.md + open/ active/ closed/ dropped/
  bug/        defects               INDEX.md + open/ active/ closed/ dropped/
  issue/      undiagnosed problems  INDEX.md + open/ active/ closed/ dropped/
              ^ each state is a DIRECTORY holding one file per item, <ID>.md
              deferred/ is a fifth state, created in a lane on first need
```

The flat `open.md` / `active.md` / `closed.md` / `deferred.md` / `dropped.md`
pages this tree started with are gone: every area was migrated into lanes
(tooling TASK-001, formerly TOOL-001, closed 2026-09-27) and no flat page remains. `MIGRATION_MAP.md`
maps each old ID to its new lane ID. The checker still recognises a flat page
if one reappears, so it cannot hide items, but do not create one.

## Three lanes: task, bug, issue (Sean, 2026-09-24)

Everything used to be a "task", which made the page useless for the question
people actually ask -- *is this broken, or is this work we chose?* The lanes
split that:

| Lane | What it is | Test for "does it belong here?" |
|---|---|---|
| **task** | planned work we decided to do: a feature, a refactor, a migration, a cleanup | It starts from INTENT. Nothing is wrong; we want something different. |
| **bug** | a defect with a reproduction | You can state the expected behaviour AND the observed one. If you cannot say what correct looks like, it is not a bug. |
| **issue** | an anomaly, risk, or open question not yet diagnosed | It RESOLVES INTO a bug, a task, or a recorded no-action. It is not a place to park things forever -- that is `deferred`. |

An issue that turns out to be a defect is closed as an issue and re-filed as a
bug, with each naming the other. Keeping the trail is the point: "we looked at
this and it was X" is worth more than a silently retyped entry.

**`known_issues/` beside the code is NOT this.** Those directories
(`rtl/amba/KNOWN_ISSUES/`, `projects/components/<name>/known_issues/`) are a
WON'T-FIX ledger -- defects we have accepted and are living with, recorded so
the next person does not re-diagnose them. A vault `issue` is something we
intend to resolve. If a vault issue ends in "we accept this", it closes here
and gets written up there.

### One file per item (Sean, 2026-09-24)

A lane does not keep a page listing its items; it keeps a **directory per
state, and one file per item**:

```
vault/tracking/projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/bug/
  INDEX.md
  open/     BUG-001.md  BUG-004.md
  active/   BUG-002.md
  closed/   BUG-003.md
  dropped/
```

**The filename is the ID, and the H1 must agree with it.** Two names for one
item is how a half-finished rename starts lying, so the checker fails on a
mismatch rather than picking one.

**State is the directory, so a transition is a move:**

    git mv open/BUG-001.md active/BUG-001.md

That is what makes "an item is in exactly one state" true by construction
instead of by discipline -- the old cut-and-paste-the-block rule depended on
nobody ever copying instead of cutting. The same ID appearing under two states
is a duplicate and fails.

Keep the `**Status:**` line in step with the directory; a file in `closed/`
that still says it is open is warned about, not auto-corrected, for the reason
given above -- flipping it silently would launder open work into the closed
pile.

**The lane INDEX must list exactly the items on disk.** The checker compares
them both ways and fails on either a missing entry or a ghost. An index nobody
reconciles is the copy the next session trusts.

### IDs

Each lane has its own sequence, and **the area is still the namespace** -- so
`BUG-001` in pumice and `BUG-001` in amba are different bugs, exactly as
`TASK-080` already names two different tasks in two areas. Do not invent
compound prefixes: `PUMICE-BUG-001` does not parse (the checker reads the
second hyphen as a separator and every bug collapses to one ID).

**`-000` is a reserved dummy in every lane of every area.** It is the template
entry and is never a real item. It exists so a lane page carries a recognised
ID from the day it is created: an empty page and a page the checker cannot
parse look identical in a passing run, and this repo has shipped that failure
more than once. Real items start at `-001`.

    bin/check_task_ids.py --next projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/bug     # -> BUG-001
    bin/check_task_ids.py --area tooling/issue  # check one lane
    bin/check_task_ids.py --area rtl/amba/monitors  # a sub-area: every lane beneath it

The checker reports an area by its path under `vault/tracking/` (`pumice/bug`,
not `bug`), because 18 directories now share each lane name.

**`--area` takes a bare name, a full path, or a PREFIX; `--next` is per-LANE.**
Given `RLB` the check covers that area's flat pages AND all five lanes beneath
it -- it used to match only the flat pages and report "1 area", silently
skipping every lane. `--next` refuses a grouping or sub-area path instead of
inventing an ID from the string: `--next RLB/hpet` printed `RLB/HPET-001` until
2026-09-25, a prefix with a slash in it that no item filename can ever match,
and any argument naming no area at all reported "passed (0 area(s))" with rc=0.
Both now exit 2 and name the lanes you meant. A checker you can address
incorrectly without being told is a checker that certifies nothing.

`closed` and `dropped` are both terminal but they are not the same thing:
`closed` means the work got done, `dropped` means we decided not to do it (or
something else made it moot). Keeping them apart is what makes the history
honest — a dropped task should never read as an accomplishment.

`open` and `deferred` are both pending but they are not the same thing
either: `open` means someone could start it today; `deferred` means starting
it today would be wrong — its block must NAME the condition that un-defers
it, so the parking is a recorded decision rather than quiet neglect (added
2026-08-11, Sean; COMMON-007's hierarchical-arbitration slice was the
motivating case — shaped, elaborated, and twice deliberately parked pending
a consumer, which `open` kept misrepresenting as ready-to-start work).
A lane creates its `deferred/` directory when it first needs one; an absent
directory means nothing is parked.

## Sub-areas: an area may hold items AND contain sub-areas (Sean, 2026-09-25)

**RLB is the worked case.** `vault/tracking/projects/components/legacy-ip/retro_legacy_blocks/` holds cross-block work in its own
lanes, and `vault/tracking/projects/components/legacy-ip/retro_legacy_blocks/hpet/` holds HPET's. Both are discovered as areas;
IDs are scoped to the area AND the lane, so `RLB/hpet BUG-001` and a future
`RLB/ioapic BUG-001` are different bugs. Cite one as "RLB/hpet BUG-001".

Contrast a **grouping** directory, which carries no INDEX and no items of its
own: `projects/`, `projects/components/`, `projects/components/dma-ip/`, and
`projects/components/mem-ctrl-ip/` (home of the three controller areas since
the 2026-10-09 reorg). A grouping is a path; a sub-area is an area.

**SCAFFOLD a sub-area set when the blocks are known (Sean, 2026-09-25).** All
nine RLB blocks have `RLB/<block>/` with task/bug/issue lanes, whether or not
they hold an item yet. This reverses an earlier create-on-demand rule recorded
here: the argument against scaffolding was that ~100 files holding nothing is
noise, and that an empty lane is indistinguishable from one the checker cannot
parse. The second half is answered by the reserved `-000` template, which every
lane carries from creation -- so an empty lane still holds a recognised ID and a
parse failure still shows up. The first half was the wrong trade: an agent
opening a block should find its lane already correct, rather than create one and
have to get the convention right from scratch.

On demand still applies where the block set is NOT known up front. Scaffolding
presumes you can enumerate the members, as `retro_legacy_blocks` can.

**Every state directory needs a tracked `.gitkeep`.** Git does not track an
empty directory, so a lane INDEX that tabulates all four states links two to
four targets that do not exist at HEAD. `rtl/amba/monitors` was scaffolded
without them and the broken-link ratchet failed on every push for 31 runs
before anyone connected the two. A working tree cannot show you this: the
directories are present on disk, the links resolve, and the gate reports PASS
-- only a scan of committed blobs reproduces what CI sees. Sub-areas use an
empty keep; top-level areas carry a one-line explainer.

## The AREA is the namespace — a task lives in its own component's files (Sean, 2026-09-14)

**A pumice task goes in `vault/tracking/projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/`. A converter task goes in the
converters area. Same for every component.** Not wherever it happened to be
found, and not in whichever area the person filing it had open.

**The same number in two areas is EXPECTED, not a collision.** `TASK-080` names
one task in amba and a different one in STREAM, and that is fine — the area
tells them apart. Do not renumber across areas, and do not invent per-area
prefixes to dodge it.

**When citing a task outside its own file, name the area:**

```
Pumice TASK-037          amba TASK-073          STREAM TASK-080
```

Duplicates only matter WITHIN an area, and `bin/check_task_ids.py` blocks on
exactly that case.

**The practical consequence, learned the hard way.** A task filed in the wrong
area is invisible to anyone reading the component it belongs to. `CONV-001`
("dwidth converter split-fold assumes in-order B across IDs") sat in
`amba/open.md` — an open RTL defect that nobody working on the converters would
ever have seen. `CDC-FORMAL-STALE` sat there too, filed under amba because CDC
used to live there before `AMBA-CDC-REORG` moved it to `rtl/cdc`; the task never
followed the code. Both moved 2026-09-14.

Moving one can expose a REAL duplicate, and that is the system working: the
converter task was `CONV-001` in amba where the number was free, and landed on
the converters' own `CONV-001`. It was renumbered to `CONV-010`, because inside
one area a number means one thing. amba still holds several misfiled CLOSED
entries (BRIDGE-, TOOL-, NEXYSA7-, FORMAL-) — lower value to move, but they are
the same mistake.

## Task IDs are permanent — never recycle one

Each LANE's `INDEX.md` (`<area>/task/INDEX.md`, `.../bug/INDEX.md`,
`.../issue/INDEX.md`) carries a **`Next ID:`** line near the top. Take that
number, use it, bump the line. **Never reuse a number because its task
closed.** A task ID is a permanent handle: `[[PUMICE-011]]` in a handbook
note, a commit message, or a session memory has to keep meaning one thing
five months later.

This is enforced, because it already went wrong. `PUMICE-010` and
`PUMICE-011` each ONCE named TWO unrelated tasks (per-worker sim_builds vs a
single-knob address map; HISTCH1 accounting vs LPDDR2 MR init) — the reused
pair was renumbered to `PUMICE-019` / `PUMICE-020` on 2026-09-06. Also,
`PUMICE-008` DID exist as both a dropped task and a live open one; the live
one was renumbered to PUMICE-016 on 2026-08-28. The remaining collisions are
historical (both sides terminal), so a bare link to them must be
disambiguated by date. Five such collisions remain across four areas.

`bin/check_task_ids.py` runs from the pre-commit hook whenever a
`vault/tracking/**.md` file is staged, and BLOCKS on:

* a duplicate ID within an area (the six historical ones are grandfathered
  in `KNOWN_COLLISIONS` — do NOT add to that list to silence a new clash,
  renumber the new task instead);
* a missing or stale `Next ID:` line (<= the highest ID already in use).

It also WARNS, without blocking, when an item in `closed/` or `dropped/`
still says `**Status:** open`. That one is a warning by design: deciding
whether such a task is "closed with a stale line" or "still open and
misfiled" needs someone who knows the work, and auto-flipping the text would
launder open work into the closed pile. Eleven of those exist today — see [[AUDIT-002]].

    bin/check_task_ids.py                 # check everything
    bin/check_task_ids.py --next rtl/amba/bug   # -> next BUG-NNN in that lane


## Heading shape — every task is `## <ID>`, uniformly (Sean, 2026-09-14)

_Applies to the retired flat pages, kept for the history it records. In a
lane, the item file's H1 is the ID (`# BUG-012: ...`) and must match the
filename; sections inside the body are `##` or deeper._

**A task entry is an `##` heading, and the ID is the heading.** Not `###`, not
a bare number, not a mixture:

```
## TASK-078: scrub the tests for completeness (amba)
## PUMICE-037 — concurrent read+write with reader gap >= 8 corrupts cells
```

**A subtask extends the parent's ID with a two-digit suffix, still at `##`:**

```
## TASK-078: scrub the tests for completeness (amba)
## TASK-078.01: the val/amba half
## TASK-078.02: the components half
```

Hierarchy lives in the ID, never in the heading level. That is what makes the
pages uniform and countable.

**Anything inside a task body is `###` or deeper** — "Root cause", "Residual",
"Definition of done" are prose sections, not subtasks, and must never be
promoted to `##`.

Numbers are assigned **per area and are stable once assigned**: a task keeps
its ID when it moves between `open.md`, `active.md` and `closed.md`, so each
page's sequence has gaps. That is correct and expected — the ID is a handle,
not a position.

**Why this is a rule and not a preference.** Before 2026-09-14 entries sat at
BOTH `##` and `###` across every area — 136 at one level, 103 at the other.
Any count that assumed a single level was wrong, so the rollup numbers in the
area INDEX pages drifted in both directions and nobody noticed. Worse, a scan
that read only `##` silently missed nine open items in amba alone, several of
them real defects, which is exactly how a "what is open?" answer came back
with about half the truth. 102 headings were promoted to `##` that day; the
count is now 235 at `##` and zero at `###`.

Note the slug-style IDs that predate this (`AMBA-CDC-REORG`,
`BRIDGE-NEXYSA7-REGEN`, ...). One of them, `PUMICE-CLEANUP`, was renamed to
`TASK-009` on 2026-09-24 because the per-item layout's `ITEM_ID` requires a
numeric tail -- a slug cannot be a filename. That is the cost the rest of them
will pay when their areas migrate. They are uniform in SHAPE now
— `## <ID>` like everything else — but they are not numeric, so they cannot
take a `.01` subtask suffix meaningfully. Renaming them would break 134
`[[ID]]` wikilinks plus commit history, so they stay until someone decides
otherwise. New IDs should be numeric.

## The one rule

**All task tracking lives here.** Do not create a `TASKS.md`, `TODO.md`, or
`*_TODO.md` next to code — that scatter is exactly what this directory
replaces. A note-to-self about a file belongs in a new item under
`vault/tracking/<area>/<lane>/open/`, not in a new file beside the file.

## Lifecycle

An item moves `open → active → closed` (done) — or to `dropped` if it ends
without being completed, or `open ↔ deferred` when the blocker is an external
condition rather than effort — by **`git mv`** of its file between state
directories, and the lane INDEX is updated in the same commit. Never copy: an
item exists in exactly one state, and the checker fails on the same ID under
two. Keep the item's `**Status:**` line current with a date and, when dropping
or deferring, the one-line reason (for deferred: the condition that un-defers
it). New items take the lane's `Next ID:` (or `bin/check_task_ids.py --next
<lane path>`) and start in `open/`.

## Reporting status

`vault/tracking/<area>/INDEX.md` is the human-readable rollup for that area; this file
is the cross-area map. When you finish or start work, update the area INDEX
counts so the one-place view stays true.

## Authority

[/GLOBAL_REQUIREMENTS.md](../../GLOBAL_REQUIREMENTS.md) is the enforcement
authority and wins on any conflict. This directory tracks *work*; it does not
override requirements. Design/DV/FPGA *practice* lives in the
[handbook](../handbook/INDEX.md).

## Sequencing (Sean, 2026-07-24)

**RTL area first, projects second.** The current structural cleanup -- doc
placement, the CDC reorg, filelist consistency -- is finished across `rtl/`
before any of it touches `projects/`. Tasks scoped to `projects/` wait behind
the RTL-area work. And within a running Kimi review, nothing that changes the
reviewed tree starts until the review is back and integrated.

## Areas

| Area | Status | Covers | Source (pre-migration) |
|---|---|---|---|
| [amba](rtl/amba/INDEX.md) | **migrated** | AXI/APB/AXIS, monitors, monbus. Sub-area [rtl/amba/monitors](rtl/amba/monitors/INDEX.md) for `rtl/amba/ocelus/axi_monitor_lite.sv` (2026-09-25) | — |
| [common](rtl/common/INDEX.md) | **migrated** | rtl/common building blocks | — |
| [math](rtl/math/INDEX.md) | **native** | rtl/math arithmetic library (MATH-001: bf16 rounding decision) | — (new 2026-07-29) |
| [cdc](rtl/cdc/INDEX.md) | **native** | rtl/cdc clock-domain crossing (gray/binary converters, async FIFOs, pointer synchronisers) | — (new 2026-09-04) |
| [cdc_counter_display](projects/fpga-systems/NexysA7/misc-ip/cdc_counter_display/INDEX.md) | **native** | Nexys A7 CDC counter display demo (five runtime CDC modes, UART harness); first fpga-systems area | docs/CDC_DEMO_TODO.md folded in + deleted 2026-11-07: plan closed as TASK-001, four unbuilt parts open as TASK-002..005, background kept as docs/CDC_FAILURE_MODES.md |
| [utility-ip/converters](projects/components/utility-ip/converters/INDEX.md) | **native** | AXI3 protocol converters (axi4_to_axi3 / axi3_to_axi4) | — (new 2026-10-10) |
| [misc](projects/components/utility-ip/misc/INDEX.md) | **native** | shared odds and ends: AXI4 interface observers, tally/slvmon register blocks, dma_address_gen | — (new 2026-09-04) |
| [stream](projects/components/dma-ip/stream/INDEX.md) | **migrated** | dma-ip/stream DMA (nested to mirror repo path) | TASK-056 migrated from TODO_RFC_StageE; TASKS.md folded in + deleted 2026-11-07 (TASK-101 -> TASK-022 closed, v1.0 ledger -> TASK-023 closed) |
| [rapids](projects/components/dma-ip/rapids/INDEX.md) | **migrated** | dma-ip/rapids DMA (beats, nested to mirror repo) | TASK-057 regmap hygiene (ported from STREAM); TASKS.md folded in + deleted 2026-11-07 (4 landed -> BUG-018, TASK-040..042; 7 pre-beats items -> TASK-044 dropped; residual TASK-043 open); rapids_beats_mas/TODO.md deleted 2026-09-28 (every figure DONE, history in TASK-010) |
| [amber-mesi-l1](projects/components/cache-ip/amber-mesi-l1/INDEX.md) | **native** | amber MESI L1 cache (shared core lives at cache-ip/common-ip, l1_*) | new 2026-10-12; BUG-001 + BUG-002 from the FULL grid v2 post-mortem (pre-existing soak corners) |
| [jet-prime-mesi-l1](projects/components/cache-ip/jet-prime-mesi-l1/INDEX.md) | **native** | jet-prime: jet forked whole at 2be919254 to be made faster than HPDcache; jet stays the frozen baseline | new 2026-11-12; TASK-001 (beat HPDcache) CLOSED 2026-11-18: step 1 (no fabric) measured 11-12, step 2 (jet_prime_fill, one read ID per MSHR entry) built and measured 11-15, step 3 (pipelined pair fabric, per-line serialization) built and measured 11-16; step 4 (the fabric's formal safety argument) done 11-17 -- it found two memory-AR defects, fixed as BUG-001 (closed); step 5 (the single-miss path) measured 11-17: under HPDcache at every depth as a pair, the done criterion met; control formal on the step-5 RTL PASS 11-18 (safety 26:52, covers, the step-3 flat's liveness 19:08; the step-5 liveness BMC still running at close); TASK-002 (the 2-cycle resident hit) CLOSED 11-19: hit floor 2 on bin 7, the resident rows at HPDcache's numbers at depth 1 and within 0.05 cycles at depth 2, depth-1 thrash margins 7-11 %; nothing in the comparison over HPDcache by more than 0.05 cycles per transaction; TASK-003 (control liveness bounds derived, 128 -> 80, depth 112 PASS in 1:07, mutants FAIL) CLOSED 11-20 |
| [onyx-ace-ccu](projects/components/cache-ip/onyx-ace-ccu/INDEX.md) | **native** | onyx: the ACE snoop coherency unit, the family's manager between the coherent L1s and memory (culsans shape) | TASK-001 (onyx v1) CLOSED 2026-11-30: N-port CCU, IO port, D9 taps, formal at N=2/3/4 (safety PASS; liveness bounds; BUG-001..008 found and fixed), Genesys2 SEL 4/5, HAS/MAS; ISSUE-003 closed 2026-12-01 (G3 proven); BUG-009 (absorption AWCACHE 0000) fixed and closed 2026-12-03 with basalt TASK-001 step 6, ISSUE-004 closed as its duplicate; nothing open |
| [basalt-wb-l2](projects/components/cache-ip/basalt-wb-l2/INDEX.md) | **native** | basalt: the memory-side write-back L2 below onyx's coherency point | TASK-001 (basalt v1) ACTIVE 2026-12-02: steps 1-5 done (RTL core, standalone transparency test, D9 MonBus observer, cache_sim parity, formal BMC of 31 properties each with a killed mutant, onyx's pair-rig grid with basalt on onyx's port: found and fixed jet-prime BUG-006); step 6 done 2026-12-03 (Genesys2 rig (a): memory latency stage, SEL 6, criterion 4 holds, criterion 5 measured at five latencies; fixed onyx BUG-009); Nexys A7 rig and cost to come; ISSUE-001 open (the MSHR, victim and BRESP time bounds), ISSUE-002 open (dual write-heavy rows cost up to 1.67x with memory close); step 7 rig (b) built 2026-12-03 (granite's engines through basalt and a bypass, Nexys A7), ISSUE-003 closed 2026-12-03 (the compare and R stages close 75 MHz; rig (b) A/B 30/30 on the board; rig (a) re-swept; formal suite in); step 8 (cost) done 2026-12-03: 6.8k LUT / 5.1k FF / 68 BRAM tiles out of context, the observer about 900 LUT more; ISSUE-002 and ISSUE-004 closed 2026-12-03 (the early write lookup: rig (a) dual worst at latency 0 1.75x -> 1.19x; four timing cuts: every Artix-7 run meets 75 MHz, both rigs re-run, formal suite in); ISSUE-005 open (allocating writes 2.6-3.6x on rig (b)) |
| [bridge](projects/components/fabric-gen-ip/bridge/INDEX.md) | **migrated** | bridge crossbar generator | TASKS.md folded in 2026-09-10 (ledger in closed.md); nothing open since 2026-09-13 (BRIDGE-017 and 018 closed, WB4 gaps dropped by decision) |
| [delta](projects/components/fabric-gen-ip/delta/INDEX.md) | **re-homed 2026-10-12** | AXI-Stream crossbar generator. 5 .sv under rtl/ and rtl_test/ but no tests. Retired 2026-09-27; its 13 open items were DELETED by decision (Sean): an unstarted component cannot hold work items (git history: `vault/tracking/projects/components/noc-ip/delta/`). Un-retired and moved from `noc-ip/` to `projects/components/fabric-gen-ip/delta` (Sean, 2026-10-12) — it is a live interconnect generator; the aspirational NoC draft spec stayed at `noc-ip/delta_spec/` (tooling TASK-031). | DELTA-001 axis flavors (TSTRB + AMBA5 sidebands) |
| [reed-solomon](projects/components/ecc-ip/reed-solomon/INDEX.md) | **migrated** | future R/S ECC component (intent only, no RTL yet; holds RS-001) | successor to dropped COMMON-009 |
| hive | **retired 2026-09-27; riscv-ip stay 2026-10-10 → 2026-10-13; now `compute-eng-ip/hive`** | 1 VexRiscv + 16 SERV cores. Zero .sv, zero tests, zero filelists -- nothing had begun; its 24 open items described work not started. DELETED by decision (Sean): an unstarted component cannot hold work items. Items are in git history at `vault/tracking/projects/components/compute-eng-ip/hive/`. Home history: created compute-eng-ip/hive → retired 2026-09-27 → re-homed to riscv-ip/hive 2026-10-10 → returned to compute-eng-ip/hive 2026-10-13 (Micro Architect: HIVE is a system, not a core — it is the control half of the compute family, whose data half is the new cell CGRA). HAS/MAS v0.2; Phase 1 RTL in progress (TASK-000). 2026-11-25 (Micro Architect): one gatling replaced the 16 SERV monitors (four compute engines on a 2x2 delta mesh), and the component and this area were renamed from `hive-serv` to `hive`. | TASK-000 (Phase-1 remainder) |
| [gatling-rv32i](projects/components/riscv-ip/gatling-rv32i/INDEX.md) | **native 2026-10-17** | barrel RV32I + Xcell (CFG/POP/PUSH/ECTX) tetrad compute engine — one engine per tetrad, 4 contexts = 4 cells; replaces the cell ALU+FSM block per its PRD §5. Answers the "would kestrel work for the per-tetrad compute FSM" question (kestrel-lineage, barrel). PRD v0.1 Micro Architect-authored; barrel_model study chapter is deliverable 1 (unwritten). | TASK-001 (PRD §7 decisions + alu-infer interface conflicts) |
| [RLB](projects/components/legacy-ip/retro_legacy_blocks/INDEX.md) | **migrated** | retro legacy blocks (gpio, hpet, ioapic, pic_8259, pit_8254, pm_acpi, rtc, smbus, uart_16550). Cross-block work at this level; per-block work in sub-areas, e.g. [RLB/hpet](projects/components/legacy-ip/retro_legacy_blocks/hpet/INDEX.md) | TASKS.md folded in + deleted 2026-09-25 (six HPET items -> RLB/hpet/); the rtl/*/TODO files it named no longer exist |
| [pumice-ddr2-lpddr2](projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/INDEX.md) | **migrated** | pumice DDR2/LPDDR2 controller | renamed from `pumice` 2026-09-28, then moved under `research-ip/` 2026-10-09 (mem-ctrl-ip reorg) |
| [scoria-ddr3-lpddr3](projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/INDEX.md) | **migrated** | scoria DDR3/LPDDR3 controller (RTL verified in simulation; board bring-up in progress — see its area) | promoted out of `memory-controllers/ddr3-lpddr3` 2026-09-28, then moved under `research-ip/` 2026-10-09 |
| [andesite-ddr4-lpddr4](projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/INDEX.md) | **migrated** | andesite DDR4/LPDDR4 controller | promoted out of `memory-controllers/ddr4-lpddr4` 2026-09-28, then moved under `research-ip/` 2026-10-09 |
| [docs-review](docs-review/INDEX.md) | **migrated** | Kimi doc review + humanization | rtl-doc-review/REVIEW_TODOS.md (off-repo) |
| memory-controllers | **not an area 2026-09-28** | holds only [ADVANCED_MODES_ROADMAP.md](projects/components/mem-ctrl-ip/memory-controllers/ADVANCED_MODES_ROADMAP.md), which spans the whole family and so belongs to none of them. Its two sub-areas were promoted to top level and renamed to the COMPOUND IP name (the `<rock>-<protocols>` form that names the component directory): `ddr3-lpddr3` -> [scoria-ddr3-lpddr3](projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/INDEX.md), `ddr4-lpddr4` -> [andesite-ddr4-lpddr4](projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/INDEX.md), and `pumice` -> [pumice-ddr2-lpddr2](projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/INDEX.md). Before that the three sibling IPs were named two different ways -- one top-level by codename, two nested by protocol -- so a new component area had no way to tell which was intended (tooling ISSUE-002) | both TASKS.md stubs folded in + deleted 2026-09-25 |
| nexysa7 | **retired 2026-09-27** | board-campaign bucket, DELETED by decision (Sean). Not one of its nine items was about the board: four were pumice work (ddr2-char harness, the BYTES_PER_*/DRAM_BL naming, a RISC-V SoC on pumice, moving ddr2_char_framework), one belonged to asic-trials/timing_characterization, one named the deleted `projects/NexysA7/stream_characterization`, and one described a rehome already done. Legacy NEXYS-* ids remain in [MIGRATION_MAP.md](MIGRATION_MAP.md); the items themselves are in git history at `vault/tracking/nexysa7/`. | — |
| formal | **no area, by decision** | formal proof backlog | All five open items in [FORMAL_TODO.md](../../formal/FORMAL_TODO.md) were STALE (verified 2026-09-25): TASK-090/091/092/093 closed in [amba](rtl/amba/INDEX.md) 2026-09-11 (renumbered on migration to amba TASK-027, BUG-021, BUG-022, BUG-023), `formal/stream/Makefile` exists since 2026-09-18. Zero open items, so no area was created. That file stays put -- eleven pages cite it and it holds measured status, not tasks. Its "Remaining Work" list (3 fixes, 19 cover tasks) re-verified 2026-11-07: all done; the stale `cmdrsp_router` entry left `formal/stream/Makefile` |
| [coverage](coverage/INDEX.md) | **migrated** | coverage rollout (COV-001: last 3 areas off base tests.mk) | val/COVERAGE_TODO.md (folded in + deleted 2026-08-09) |
| [tooling](tooling/INDEX.md) | **migrated** | repo tooling/scripts/process | TOOLING_TODO.md (folded in + deleted 2026-08-09: TOOL-013 closed, TOOL-014 open, kmap item into TOOLING-KMAP) |
| [site-audit](site-audit/INDEX.md) | **native** | site-wide audit umbrella: RTL correct, docs match, humanized, verification covers it | — (new 2026-07-28; subsumes DOCREV-009, folds in coverage/formal backlogs) |

`pending` rows still track work at the linked source file; they will migrate
into `vault/tracking/<area>/` area by area (the migration itself is TOOL-001).
`amba` is the migrated reference shape.
