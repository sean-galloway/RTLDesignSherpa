---
title: Generated RTL discipline
summary: A fix applied to generated RTL without back-porting its generator resurrects the bug on the next regeneration; regen-and-diff is the audit.
---

# Generated RTL discipline

CLAUDE.md's Critical Rule #0 covers one direction: change a generator, delete
and regenerate everything it produces. This note records the INVERSE failure,
which Rule #0 does not catch and which accumulated silently for months.

**Fixing the generated .sv without back-porting the generator plants a
time bomb: the next regeneration silently resurrects the bug.** The header
says `AUTO-GENERATED - DO NOT EDIT MANUALLY`, but under deadline the .sv gets
the fix and the .py does not — and nothing runs the generator again for
months, so nothing notices.

*Case (2026-08-10, found during math BUG-003 (was MATH-007)):* regenerating the bf16 + ieee754
families into a temp dir and diffing against the tree found **13 generated
files carrying tree-only hand-fixes**, three of them whole bug classes:

- the math ISSUE-001 (was MATH-001) RNE fix (guard export, true sticky, `G & (R|S|LSB)`) in
  bf16/fp32 mantissa_mult + multiplier — the generators still emitted the
  folded sticky that math ISSUE-001 (was MATH-001) removed;
- the count_leading_zeros bit-reverse wrappers in five adder/FMA generators —
  dead wrong since d62b794d fixed CLZ to count from the MSB; a regen would
  have reintroduced reversed operands into working RTL;
- the e4m3 exp=15 round-carry overflow wrap guard in `fp8_e4m3_multiplier`
  and `fp16_to_fp8_e4m3` — and back-porting it into the shared conversion
  template propagated the fix to `bf16_to_fp8_e4m3` and `fp32_to_fp8_e4m3`,
  where the same bug was still LIVE (input ~510 silently returned +0.0 with
  no flags; before/after sim proved it).

The same sweep found the formal harnesses for both mantissa_mults still
asserting the pre-MATH-001 folded-sticky contract — a fix has to land in the
generator, the RTL, the docs, the TB model, AND the formal properties, or the
next audit relitigates it.

## The rules

- **Fix the generator first, then regenerate.** If the fire drill demanded a
  direct .sv edit, back-port to the .py in the same change — the generator diff
  is part of the fix, not a follow-up.
- **Regen-and-diff is the audit, and it is cheap.** Regenerate everything into
  a temp dir and diff against the tree (ignore the `// Created:` date line).
  Any hunk is either an un-backported hand-fix (back-port it) or an intended
  generator improvement (adopt it). Zero-diff is the healthy state.
- **A shared template fixed once fixes every instantiation** — that is the
  point of generating. The e4m3 wrap guard was hand-fixed in one conversion
  and latent in two siblings until the template got the fix.

## Generated code has a SIZE contract with the tools, not just a content one

Adding registers to an RDL is not a neutral act. Measured 2026-08-31: nine new
registers grew a PeakRDL regblock from `'h88` to `'hb4`, and that was enough to
push the generated module across **Verilator's inlining threshold** — at `'h88`
`obs_regs_top` is inlined with no separate C++ class, at `'hb4` it gets its own
class and its struct output port is emitted as `VL_OUT8(hwif_out,0,0)`, one
bit. So a regeneration can change how a downstream tool STRUCTURES the design,
not just what the design contains.

State the evidence precisely, because the first version of this note did not:

- **Verified here:** the inline flip at `'h88` -> `'hb4`, by building the same
  consumer closure at both sizes.
- **Verified here:** at `'h88`, with a correctly resolved source list, that
  closure verilates AND compiles with zero errors.
- **Reported by the consuming session, not verified here:** that `'hb4` broke
  their real build. Plausible and consistent, but their diagnostic repro was
  later found faulty, and re-testing `'hb4` would mean re-breaking a shared
  tree, so it stays unverified.
- **RETRACTED:** an earlier version of this note claimed a *pre-existing
  structural* Verilator typedef bug underneath all this. There is none. See
  the next section for what actually produced that illusion.

The durable part regardless: **`verilator --lint-only` cannot see any of this.**
Lint passes clean at both sizes with every waiver removed; only the C++ codegen
and compile differ. If your gate for generated RTL is lint, it is blind to the
class — run an actual `--cc` plus `make -f V<top>.mk` on at least one consumer.

## Never pass a raw `-f` filelist straight to verilator

This is the trap that manufactured the "structural Verilator bug" above, and it
cost two sessions most of a day.

These filelists compose with `-f`, and the same sub-filelist is reached down
several paths, so **a filelist expands with duplicates**. It is not a
combining-two-tops artifact — a SINGLE filelist self-duplicates. Measured
2026-08-31 over `rtl/amba/filelists/` + the misc observers: **66 filelists
affected**, `amba_all.f` at 322 redundant entries of 700,
`axi4_intf_master_observer.f` at 69 of 119.

Verilator does not deduplicate. Compile a package twice and it mints two
distinct C++ types for one typedef, and struct assignments across module
boundaries then fail with `__struct__0` vs `__struct__1`. Add `-Wno-fatal` and
verilate marches past that and emits a degraded one-bit struct port. Both look
exactly like RTL defects. Neither is.

The real build is immune only because `get_sources_from_filelist()` dedupes.
So: resolve through the Python helper, the way the build does —

    python3 -c "
    import os
    from TBClasses.shared.filelist_utils import get_sources_from_filelist as G
    s, inc = G(repo_root=os.environ['REPO_ROOT'], filelist_path='<path>.f')
    print('\n'.join(s))"

— and never hand a bare `-f` to verilator, `--lint-only` included. The earlier
wording here said "for anything past `--lint-only`"; that was too generous.
`make lint` was handed a raw `-f` and reported 81 MODDUP warnings on the stream
harness, i.e. the lint gate and the simulator were compiling different designs.

**The flow now does this for you (2026-08-31).** `make/fpga_flow.mk` grew a
`flat-filelist` target: it runs `bin/flatten_filelist.py --resolve-env
--absolute-paths`, which expands the `-f` tree and dedupes keeping first
occurrence, so compile order survives. `lint` depends on it and passes the
flattened list. The target FAILS rather than falls back if the flatten does not
happen, and asserts the result actually is duplicate-free -- a silent fallback
to the raw list would restore the bug invisibly. Verified byte-identical to the
Python helper's closure: stream build-mon 158 sources / 158 unique, MODDUP
81 -> 0; pumice build-perf 134.

`bin/flatten_filelist.py` already existed and already deduped. Nobody had wired
it into the flow, which is the more useful lesson: check for the tool before
writing the workaround.

Still open: fixing it at the SOURCE, so the graph does not self-duplicate in the
first place (dedupe in the filelist graph, or a `--check-dup` in
`bin/filelist_registry.py`). The flatten step makes every make-driven consumer
safe; it does nothing for someone typing verilator by hand.

## Regenerate into the directory the FILELIST consumes

Check where the build actually reads from before running the generator. A
second, orphaned copy of generated output is a live trap: it satisfies nothing,
drifts silently, and captures the next regen that uses a default `-o`.
*Case: `projects/components/utility-ip/misc/rtl/generated/` was referenced by no filelist,
Makefile or script, had already diverged from the real
`rtl/regs/generated/`, and swallowed the first regen attempt — the build kept
compiling the stale copy while the "regenerated" one sat unused. It bit a second
time on 2026-09-01: extending `obs_regs.rdl` left the orphan holding a regblock
with none of the new registers, indistinguishable at a glance from the live one.
REMOVED that day (95 files), along with an orphaned `rtl/regs/obs_regs_top.md`
that no longer matched the generated docs. The single source is now
`rdl/obs/obs_regs.rdl` -> `rtl/regs/generated/` (RTL + docs + regmap), plus the
hand-maintained `rtl/regs/obs_regs.vlt` waiver the filelists name directly.
Regenerate with an EXPLICIT `-o`, never the default:*

```
python3 bin/peakrdl_generate.py projects/components/utility-ip/misc/rdl/obs/obs_regs.rdl \
    -o projects/components/utility-ip/misc/rtl/regs/generated --no-html
```

*The rule the case argues for: a shared regblock lives ONCE, in the component
that owns it, and consumers reference it from a filelist (or at most take a
copy) — they never generate their own. `obs_regs` is consumed by both Genesys 2
stream and NexysA7 pumice this way.*

### A second DESTINATION is not an orphan — name it in the regen command

Distinguish the case above from a legitimate second output. A regmap the DV
testbenches load under a different filename is still generated; it just needs
`--regmap-output`, which takes a non-default path. pumice has exactly this
shape — RTL/docs/regmap under `regs/generated/`, plus the TB-facing
`dv/tbclasses/pumice_regmap.py` — so its regen names both:

```
# TWO invocations. --regmap-output REPLACES the default regmap, it does not
# add a second one, so one run can only ever produce one of these files.
P=projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2

# 1. regblock + docs + the regs/generated regmap
python3 bin/peakrdl_generate.py $P/rtl/macro/pumice_csr.rdl \
    -o $P/regs/generated --no-html

# 2. the DV-facing regmap the component TBs load
python3 bin/peakrdl_generate.py $P/rtl/macro/pumice_csr.rdl \
    -o $P/regs/generated --no-html \
    --regmap-output $P/dv/tbclasses/pumice_regmap.py
```

**The failure mode is a regen that names only the first.** `16eda8ed7` added
`SCHED_WR_WM.wr_batch_max` and regenerated `regs/generated/` only; the TB copy
kept a month-old layout in which the field did not exist and `RSVD` spanned
`31:16`, straight across its bits. Every component test then read-modify-wrote
zeros over `[23:16]` — which presented as "`csr_write_field` clobbers the whole
register" (ISSUE-003) and cost a session chasing a TB-framework bug that was
never there. Nothing was stale-looking: the file is stamped "Auto-generated …
DO NOT EDIT MANUALLY", so it reads as current.

So: before assuming a generated file is unreachable, check the generator's
flags. Deleting a second destination is right when nothing regenerates it, and
wrong when something does — the fix there is the missing argument.

## A generator edit must be checked against every TOPOLOGY it emits, not every file

Fixing bridge BUG-009 (was BRIDGE-011) (gate `awready` on the tracking FIFO being not-full) took
THREE regressions to land, and all three were the same mistake: I validated the
change on `bridge_2x2_rw` -- one config, all-AXI4, read and write -- and
generalised to 36 configs whose adapters are not shaped like it.

| break | what I assumed | what was true |
|---|---|---|
| 44 failed | every adapter has a write channel | read-only bridges have no write block, and I had put BOTH channels' declarations in it |
| 44 failed | the crossbar-facing block is the AXI4 timing wrapper | APB/AXIL slaves use a SHIM instead, so the gated ready had no driver |
| 5 failed | a shim's `pfx` means "the crossbar" | in `*_mon` variants it is the INTERNAL wrapper-to-shim net; gating both collapsed two nets onto one signal (MULTIDRIVEN) |

The generator emits a small number of TOPOLOGIES -- wrapper only, shim only,
wrapper->shim chained, read-only, write-only -- and a change to a handshake
has to be reasoned about in each. "It regenerated cleanly and 2x2 passes" is
evidence about one topology.

Cheap check that finds all three in seconds, no simulation:

```bash
for f in */*.sv; do
  grep -q "logic w_sub_awready;" "$f" || continue
  n=$(grep -cE "\.(fub_axi_|s_axi_)awready\(w_sub_awready\)" "$f")
  [ "$n" -eq 1 ] || echo "DRIVERS=$n $f"      # 0 = undriven, 2 = multidriven
done
```

Requiring EXACTLY ONE driver catches the undriven case and the multidriven case
in the same sweep. A regression run costs five minutes and reports these as
`SystemExit`, which looks like a test failure rather than what it is.

*The rule: after changing a generator, enumerate the topologies it emits and
assert a structural invariant over ALL generated output before simulating.
The blast radius of a generator edit is every shape it can produce, not the
one you were looking at.* See [[feedback_confirm_scope_shared_rtl]] for the
same failure in hand-written shared RTL.

Related: [[filelists]] (the same one-source rule for compile closures);
the kimi-review-rounds rule 6 case in `vault/handbook/authoring/` — "fix the
source comment or the doc error regrows" is this note's rule applied to prose.

## `swmod` behind `peakrdl_to_cmdrsp` is a LEVEL, not a pulse

PeakRDL-regblock's `swmod` output is documented as "asserted when software
modifies the field". It is combinational on the cpuif request:
`decoded_reg_strb & req_is_wr`. Behind an interface that presents one request
per cycle that is a one-cycle pulse. Behind `peakrdl_to_cmdrsp` it is not:
the bridge HOLDS `regblk_req` from the accept cycle through `CMD_WAIT_ACK`
(its header says why -- shortening it once broke every register read through
the bridge), so every write presents to the regblock for TWO cycles and
`swmod` is a two-cycle level. The field storage itself loads at the end of
the first cycle, so it also lags the first `swmod` cycle by one.

Consumers that treat `swmod` as a pulse therefore execute their side effect
twice. That is invisible when the side effect is idempotent -- a W1C clear, a
counter load, a set or clear mask -- and fatal when it is not: a TOGGLE mask
applied twice cancels itself. *Case (2026-09-08, gpio #44): the strobe-driven
rewrite of GPIO_OUTPUT_TGL passed SET, SET-again and CLEAR and failed only
TOGGLE, `expected 0x0000FF0F, got 0x000000F0`. hpet consumes the same signal
as a level today and is correct only because both its uses are idempotent;
the pit_8254 round_3 review traced the same two-cycle request from the
counter-load side ("each COUNTERx_DATA write strobes TWICE"). And rapids
TASK-038 (2026-10-23) hit it from both strobes at once: an auto-incrementing
address advanced on FW_DATA `swmod` and FW_RDATA `swacc`, counted every
cycle, so each access stored the word twice and advanced by two. The load
read back clean below word 512 -- writes and reads skipped in step -- and
failed only where 2i passed the 1024-word memory. A readback that walks the
same counter as the write cannot catch a doubled stride; a direct probe
(set the address, read once, read the address back) does.*

The shape that works, in the config_regs wrapper (never in the generated
file): rising-edge-detect the `swmod` level (one transaction, one pulse),
then delay the pulse ONE flop so it lines up with the field storage the
write landed in. Read the strobe's data from the field value in that aligned
cycle, or from `regblk_wr_data & regblk_wr_biten` in the level cycle if the
consumer needs the pre-storage value. The gpio wrapper
(`projects/components/legacy-ip/retro_legacy_blocks/rtl/gpio/gpio_config_regs.sv`) is
the reference; its header explains the alignment.

Two things this rule is NOT: it is not a reason to shorten the bridge's
request (see the bridge header), and `singlepulse` is not the escape hatch
for a mask register -- SystemRDL restricts `singlepulse` to one-bit fields.

*The rule: a generated strobe's width is a property of the cpuif it sits
behind, not of the generator. Before consuming `swmod`, `swacc` or any
`decoded_reg_strb`-derived signal, read the bridge that drives `s_cpuif_req`
and count the cycles; if the side effect is not idempotent, edge-detect and
align.* Related: [[minimal-fsm]] (the converter's WAIT_ACK is the
state that makes the level), [[registers-by-name]].

## A protocol branch with no fixture in the batch is dead code

A generator can carry a code path for years without emitting it once. The
bridge generator had an AXI4-Lite *master* branch -- port emission, tie-off
defaults, the wide-slave aligner -- and a TB-template branch that drove APB
master ports through `master_apb[i].read/write`. No fixture in
`bridge_batch.csv` had a non-AXI4 master, so neither branch had ever been
generated, linted or simulated. When bridge TASK-004 (was BRIDGE-014) added the first APB master
fixture the template's call went straight to `AttributeError`: the APB4
master BFM had no `read`/`write` at all (only the APB5 subclass did), and
nothing had ever asked.

The rule: every `protocol` value the validator accepts on a master port, and
every one it accepts on a slave port, must appear in at least one fixture in
the batch. The batch is the generator's regression; a branch outside it is
not tested by the 30 fixtures that pass, it is merely not exercised by them.
When adding a protocol value, add the fixture in the same commit and let the
`--bulk` regeneration, the lint sweep and the gate run be the proof.

## A config outside the batch is an ungated config

The inverse of the dead-branch rule. A generator's own fixtures are its
regression, but the configs that MATTER live with their consumers:
`projects/fpga-systems/Genesys2/dma-ip/stream/rtl/bridges/configs/`,
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/.../rtl/bridges/configs/`. Nothing in
the generator's `make test` reads them, and a board flow regenerates only
the bridge it builds. So a validator rule can land and silently break a
consumer config that no build touches.

That is what happened to `bridge_stream_char_axil.toml`. Bridge TASK-004 (was BRIDGE-014) added
"an AXI-Lite MASTER has `id_width = 0`" on 2026-09-11 (`9baaa9d65`); the mon
config was fixed on the 19th (`d83c33971`) because a bitstream build tripped
over it; the char config, which no build regenerates, kept `id_width = 8`
on two AXI-Lite masters. For two weeks every agent that ran the generator
on it got a `ValidationError` and concluded the generator was broken --
including one who attributed it to a bridge-wide change from the day before.
Running the generator on the same config at two commits before that change
showed the identical error, which is the whole diagnosis: a failing config
has a HISTORY, and `git log` on the config against `git log` on the
validator says which one moved. Do that before believing "you broke it".

The rule: every hand-written bridge config in the repo must load and
validate against the generator in the repo, and the check must live in the
generator's own suite so a validator change runs it.
`projects/components/fabric-gen-ip/bridge/bin/tests/test_generator_pkg.py::test_every_consumer_config_loads_and_validates`
globs `projects/fpga-systems/**/rtl/bridges/configs/*.toml` plus the
`test_configs/` fixtures the batch does not reference, and a companion test
asserts the glob actually reached both board areas (an empty glob passes
forever). Mutation-checked against the HEAD config on the day it was added:
it rejects it with the same message the agents saw.

A generator config is a source file with a compiler. When the compiler
changes, every source it accepts must still compile, not just the ones in
the compiler's own test directory.

## A generated bridge is an address decode, not an N:1 merge

*Naming warning up front, because it misled the first write-up of this note:*
the bridge generator names its routing module `<bridge>_xbar` whatever the
dimensions are. At two masters and one slave there is no crossing to do, and
that module is a combinational grant-lock round-robin plus a single address
comparator -- 88 LUTs on the read side. It is not the expensive part and it is
not what wants replacing. The cost is in the four generated ADAPTERS wrapped
around it. Read the utilization report before repeating the word "crossbar".

Reaching for the bridge generator whenever two masters have to share one slave
port is the wrong reflex. A generated bridge solves *routing*: several masters,
several slaves, an address map, per-master protocol and width adaptation,
optional error injection, timeout and monbus observation. When there is exactly
one slave at one address range and the masters are instances of the same
engine, none of that applies -- and the generality is not free.

*Case (2026-09-11, ddr2-char):* the characterization harness put two write and
two read generators behind `bridge_ddr2_char_wr` / `_rd` to reach the memory
controller's single `s_axi`. Three costs, all of them landing on a harness
whose only job is to measure the controller:

- **An outstanding-transaction cap nobody had chosen.** Each generated slave-
  side adapter gates the address channel on a `bridge_cam` with `DEPTH(16)`
  (`assign ..._awready = w_sub_awready && !wr_trk_full`). The engine could
  never have more than 16 reads or 16 writes in flight whatever the
  generators' `MAX_OUTSTANDING` said. Read bandwidth against outstanding
  count has its knee below 16 for every AxLEN under 8, so the sweep was
  measuring the harness.
- **Four skid stages of round-trip latency.** The master-side and slave-side
  adapters carry two each; the routing module between them is combinational
  and contributes none. ~8% of a 49-cycle read, added equally to both
  controllers in an A/B, which flatters the slower one. In LUTs the split was
  1069 adapter to 88 routing on the read bridge.
- **A CAM recovering what was already in the response.** The adapter's CAM
  maps a returning ID back to its master, but the bridge itself wrote the
  master index into that ID's top bits and AXI4 requires BID/RID to echo
  AWID/ARID. The route was in the response; the CAM was re-deriving it.

What an N:1 merge actually needs is small and worth writing by hand: a
round-robin pick on each address channel with the grant held across a stalled
handshake, an index prefix on the outgoing ID, a queue recording AW order so
the shared W channel stays in it (W carries no ID, which is the whole reason
write data needs ordering and read data does not), and stateless B/R demuxes
on the ID prefix. About 250 lines for all of it -- and the arbitration half of
that is, by construction, the same design the generator already emitted.

What the bridge had and the merge does not: a subtractive slave absorbing
out-of-range accesses and latching the first bad address. Check whether
anything was connected to it before claiming that as a loss. Here nothing was
-- the consumer left `unmapped_irq`/`unmapped_addr` dangling -- so the trap had
been swallowing the error rather than reporting it.

Two traps found writing that merge:

- **Do not reuse `arbiter_round_robin` on a saturated address channel.** It
  registers its grant, and in `WAIT_GNT_ACK` mode a single continuously
  requesting client gets a mandatory dead cycle after every ack -- one address
  per two clocks. At AxLEN=1 that alone caps the path at 50% of peak. A
  combinational pick with a lock only for the duration of a stalled handshake
  is what a rate-critical channel wants; the shared arbiter is for clients
  that are not back-to-back.
- **`SELW'(NUM_GEN)` wraps to zero when `NUM_GEN` is a power of two.** An
  in-range test written as `sel < SELW'(NUM_GEN)` is therefore constant-false
  at the common case and correct only at 3, 5, 6, 7 -- silently dropping every
  response. Settle it at elaboration (`NUM_GEN == (1 << SELW)`) rather than
  write a comparison whose correctness inverts with the parameter.

The rule: use the bridge generator when there is an address map to decode or a
protocol/width boundary to cross. When the masters are identical and the slave
is singular, write the merge -- and keep the bridge config in the tree so the
two paths can still be built and measured against each other.

Related: [[valid-ready-contracts]], [[priority-logic-depth]].

The same shape, one level up, the day after: the bridge's shared
`bridge_arbitration` helper discovers a TB's masters by container name
(`master_wr`, `master_rd`, `master_apb`). The first Wishbone fixture put its
requester in `master_wb`, the helper saw one master, skipped both phases --
and its "refuse to pass on zero work" return value is what turned a silent
skip into a failing test (bridge TASK-008, was BRIDGE-019). Two rules from one incident: a helper
that enumerates protocol families needs the new family added in the same
commit as the family, and every such helper must return the work it did so a
degenerate run cannot report success.

## Data-scaled fields: decide the width in Python, emit the extension

Some sideband scales with the data bus: AXI5 MTE carries one 4-bit tag per
16 bytes, chunking one strobe bit per 128-bit chunk. The bridge's channel
structs are per data width for W and R but width-independent for AW, AR
and B (one struct type feeds every master's arbiter), so a tag field on AW
cannot be "the port's width" -- it has one width for the whole bridge.

What worked (bridge TASK-007 (was BRIDGE-018), 2026-09-13): the one sideband table carries a
symbolic width (`WIDTH_TAGS`, `WIDTH_NTAGS`, `WIDTH_CHUNKSTRB`);
`field_width(width, dw)` resolves it; width-independent structs size the
field for the WIDEST port in the bridge; and every pack, mux and extract
goes through `fit_expr(src, src_w, dst_w)`, which returns the expression
as-is, zero-extended (`{{n{1'b0}}, x}`) or sliced (`x[w-1:0]`). Both
widths are known in Python at emission time, so the RTL carries explicit
widths and no casts, lints without WIDTH waivers, and a wrong size is a
visible mismatch rather than a silent truncation.

- **Never rely on implicit extension or a `$bits()` cast in generated
  RTL.** The generator knows every width; make it write them down.
- **Every consumer of a width table takes the data width it is sizing
  for** (struct, port, wire). A consumer that "only needs names" can skip
  it, but a consumer that prints `[w-1:0]` without a `dw` is a bug the
  moment a symbolic width lands.
- The byte-identical invariant held: 35 existing fixtures regenerated
  without a changed line, because a feature no port enables emits no
  field.

## A generated top must DECLARE a net before the instance that connects it

Two lints green, a harness sim green through the real UART path, and the board dead: the
Genesys 2 answered nothing on the stream-g bitstream (stream TASK-020, 2026-10-24) while the
STREAM bitstream from the same tree answered on the same port. The Vivado log had it in one line:

```
WARNING: Net host_cmd_valid in module/entity stream_g_top_ch8 does not have driver.
WARNING: width (1) of port connection 'rsp_prdata' does not match port width (32) of module 'apb4_slave'
```

`bin/gen_stream_g.py` renamed the APB slave's cmd/rsp connections to `host_*` and included the
arbiter fragment that DECLARES those nets a hundred lines later. Verilator resolved the names
(it binds after reading the whole module); Vivado created implicit 1-bit nets at the instances
and declared the fragment's `logic`s as separate, unconnected objects. The host register path
did not exist in silicon, the APB slave's response FSM saw nonsense, and the whole AXI-lite
fabric behind the UART wedged -- even the harness's own CSRs stopped answering.

The rules this adds:

- **A generator that splices a fragment places it by what the fragment DECLARES, not by
  what reads well.** Anchor the include before the first instance that connects its nets.
- **Scan every synthesis log for `does not have driver` and `width (1) of port connection`.**
  `make bitstream` (make/fpga_flow.mk) prints them after every build now, loud and not fatal.
  A net with no driver in synthesis is a net the simulator drove: the bitstream is not the
  design that passed. Verilator does not warn, so no lint gate stands in for this grep.
- **A net with TWO continuous drivers is the same class, and it is FATAL.** Two
  `assign`s on one net are legal Verilog (wired resolution), so Verilator lints them
  clean and keeps one; Vivado reports `Synth 8-6859 multi-driven net` and ties the net
  to whichever driver it keeps. In `mc_rd_intake` (pumice TASK-054) a common
  `assign map_req_o = map_req_o_int` sat beside a generate branch's
  `assign map_req_o = 1'b0`; synthesis had merged the net with the AR skid's valid, kept
  GND, and no read ever issued on the Nexys A7 while every sim was green, including the
  PHY model in strict read timing (pumice BUG-031, 2026-10-24; a day of board bisect to
  find). A generate that drives an output drives it in EVERY branch and nowhere else.
  `make bitstream` / `make synth` fail on that message now.
- **The A/B that settles "is it my change or the tree" is a control build from the same
  tree**, not the last known-good bitstream: the stream-g build had also regenerated the
  harness bridge with a changed generator, and only a STREAM_G=0 build from today's tree
  cleared the bridge.

## Where generated output lives: one bin is fine (Micro Architect, 2026-10-13)

Root CLAUDE.md Rule #0.1 asks for generated files in named subdirectories.
For the fabric generators whose output is entirely generated (delta, lattice),
the Micro Architect ruled that **one directory holding all the generated output is
acceptable** ("since it is generated, it is ok for one big bin"). Do not move
it into per-config folders to satisfy 0.1. What still applies: a hand-written
file never shares that directory, and Rule #0 (delete all, regenerate all on
any generator change) is unchanged. Case: the 2026-10-13 fabric-gen-ip doc
pass flagged `delta/rtl/delta_axis_flat_4x16.sv` and the lattice crossbars at
the top of `rtl/`.
