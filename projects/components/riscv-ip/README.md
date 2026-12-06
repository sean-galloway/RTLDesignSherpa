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

# RISC-V Falcon Suite

Five independent, clean-slate RISC-V cores whose primary product is
**education**, in the same spirit as the
[pumice/scoria/andesite memory-controller line](../mem-ctrl-ip/README.md).
Each rung is a complete, verified, documented design small enough to hold
in your head; the rungs ascend in microarchitectural complexity so the
*diff between neighbors is the lesson*. Rungs do not share RTL — each
core is the cleanest possible example of its level, not the cheapest to
produce. Educational benefit over IP; no rung chases performance or
benchmarks.

Design spec (source of truth for scope, ISA, verification, packaging):
[`docs/superpowers/specs/2026-10-06-riscv-falcon-suite-design.md`](../../../docs/superpowers/specs/2026-10-06-riscv-falcon-suite-design.md).

## The ladder

Each rung carries a raptor-codename, real falcons first (species in strict
size order, tracking complexity). The falcon run ends at gyrfalcon — the
largest living species — so the top rung steps deliberately to mythology:
garuda, the giant divine raptor, king of birds, one past the largest falcon.
The codename is the RTL identifier prefix and the module/package prefix;
the DIRECTORY is the compound `<codename>-<isa>` form — `kestrel-rv32i`,
not `kestrel`. The bare codename is how the core is referred to in prose
("kestrel sees the whole machine in one cycle").

| Directory | Codename | ISA | Microarchitecture | Status |
|---|---|---|---|---|
| [`kestrel-rv32i/`](kestrel-rv32i/) | **kestrel** | RV32I | single-cycle | RTL complete; rv32ui battery 42/42 with spike lockstep; riscv-formal 42/42; riscv-arch-test rv32i_m/I 39/39; doc book v0.1 published; board loader sim-verified |
| [`merlin-rv32i/`](merlin-rv32i/) | **merlin** | RV32I | 5-stage in-order pipeline | RTL complete; rv32ui battery 42/42 with spike lockstep; directed hazard suite; riscv-formal 42/42; riscv-arch-test rv32i_m/I 39/39 |
| [`peregrine-rv32im/`](peregrine-rv32im/) | **peregrine** | RV32IM | advanced in-order: predictor, traps, L1 caches, AXI master | [PRD](peregrine-rv32im/PRD.md) 0.2; TASK-001 stage 1 (traps and CSRs, cacheless): rv32ui 42/42 and rv32mi 12/16 with spike lockstep (4 excluded: counters, triggers, PMP regions), directed interrupt test; stage 2 (M unit, hold-in-EX): rv32um 8/8 and arch-test rv32i_m/M 8/8 on both MUL_DSP builds; stage 3 (BTB + 2-bit BHT): every retired prediction held to a model, 1.18-1.81x on the loop and aliasing streams against predict-not-taken; stage 4 (I$, amber as the D$, AXI4 arbiter, CLINT, fence.i); stage 7: 54.1 MHz on xc7a100t-1; stage 5: riscv-formal 52/52 on `CACHE_EN=0` on both MUL_DSP builds (M under ALTOPS), plus targeted formal (predictor training, commit precision, D-side and fetch integrity, M unit against a reference); HAS and MAS v0.1 ([peregrine_has](peregrine-rv32im/docs/peregrine_has/peregrine_has_index.md), [peregrine_mas](peregrine-rv32im/docs/peregrine_mas/peregrine_mas_index.md), TASK-002); book *Simplified RV32IM: peregrine* v0.1 ([simplified_rv32im](peregrine-rv32im/docs/simplified_rv32im/simplified_rv32im_index.md), TASK-003) |
| [`gyrfalcon-rv32ima/`](gyrfalcon-rv32ima/) | **gyrfalcon** | RV32IM baseline; gyrfalcon-A flavor RV32IMA | out-of-order capstone: rename, ROB, reservation stations; two flavors — baseline and gyrfalcon-A (`A_EXT=1`: LR/SC + AMO atomics study) | [PRD](gyrfalcon-rv32ima/PRD.md) 0.1 (2026-11-29): all 22 decision rows settled; the shared blocks are in common-rv32i (`rv32_*`, common-rv32i TASK-004). TASK-001 stages 1-6 built (2026-11-29 to 2026-12-01): the scalar out-of-order core, the M unit, dual issue and commit, the predictor and `CKPT_RESTORE`, the cached `gyrfalcon_top` (I$, amber D$, CLINT, AXI fabric), and gyrfalcon-A (`A_EXT=1`: LR/SC and the nine word AMOs at the ROB head, younger work running around them) |
| [`garuda-rv32imaf/`](garuda-rv32imaf/) | **garuda** | RV32IMAF | gyrfalcon's OoO plus an FPU: FP register file + rename, fcsr precise flags, non-pipelined long-latency units | Planned; structure only (penciled in; beyond the 2026-10-06 design spec, which pins four rungs) |

### Shared blocks: common-rv32i

[common-rv32i/](common-rv32i/) holds the RV32I pieces that are the same in
every core built on the kestrel contract: `rv32i_pkg` (XLEN, the ALU-op and
immediate-select enums, the halt-cause encoding) and the three
combinational blocks `rv32i_decode`, `rv32i_imm_gen`, `rv32i_alu`, with
their unit tests and testplans. kestrel and gatling instantiate them
unchanged through `$RV32I_COMMON_ROOT` (pulled out of kestrel 2026-10-22).
The ladder rule above still holds for the rungs -- merlin and up are
clean-slate -- but a core whose ISA contract *is* kestrel's shares the
source rather than copying it; the block chapters stay in the kestrel MAS,
its reference consumer.

### Moved: hive

hive — the control/monitoring system (1 VexRiscv control plane, then
16 SERV monitor cores; since 2026-11-25 one gatling monitoring four compute
engines) — left this area 2026-10-13 for
[`compute-eng-ip/hive`](../compute-eng-ip/hive/): it *uses* RISC-V
cores rather than teaching one, and it is the control half of the compute
family (its other half is the cell CGRA), not a falcon-ladder rung. This
directory is the ladder again, nothing more.

### Tetrad engine: gatling-rv32i

[gatling-rv32i/](gatling-rv32i/) is not a ladder rung either — it is the
compute family's tetrad engine (PRD v0.3): a barrel RV32I core with four
contexts -- the four cells of a tetrad -- sharing one F/D/X/W datapath, and
the Xcell extension (custom-0) through which each context sequences its
cell's bf16 ALU (Micro Architect ruling 2026-10-19: gatling drives the cell's execution
FSM; the ALU stays). It answers the kestrel-for-the-compute-FSM question in
kestrel's own lineage: same RV32I contract, decode and ALU, inverted
pipeline lesson -- N contexts hide one shared datapath's latency instead of
stages hiding latency for one stream. The RV32I barrel is built and runs
four harts on the Nexys A7 (2026-10-21) and passes riscv-arch-test
rv32i_m/I on every context (156/156, 2026-11-22). Xcell (custom-0) and the
tetrad top were built 2026-11-26: a hand-assembled tetrad program runs in DV
on the real cell blocks against alu-infer's golden
([vault TASK-002](../../../vault/tracking/projects/components/riscv-ip/gatling-rv32i/task/closed/TASK-002.md)).

## Goals per rung

**kestrel — see everything.** Single-cycle RV32I: PC, register file, ALU,
immediate generator, control as an explicit decode truth table, a plainly
documented combinational-read memory contract. The hovering falcon: the
whole machine is visible in one cycle — including its cost, since the
critical path *is* the machine, which is exactly the motivation for
merlin. **Delivers:** the ISA (R/I/S/B/U/J formats, the full base integer
set), the datapath, honest control logic.

**merlin — flow it.** The classic IF/ID/EX/MEM/WB pipeline on the
deliberately identical RV32I ISA, so students diff *behavior*, not ISA.
Forwarding from EX/MEM and MEM/WB with explicit priority, load-use
interlock stall, branches resolved in EX predict-not-taken with flush.
**Delivers:** pipeline registers, RAW hazards, forwarding priority, the
load-use bubble, control-hazard flushes, why branch resolution stage
matters.

**peregrine — speed it up.** Advanced in-order RV32IM: iterative
multicycle multiply/divide (the structural-hazard lesson), BTB + 2-bit
bimodal prediction with mispredict recovery, machine-mode CSRs with
precise exceptions and CLINT-shaped interrupts, split blocking
write-back L1 caches behind an AXI4 master on the repo fabric with
MonBus visibility. **Delivers:** speculation and recovery, precise
exceptions, the memory hierarchy, bus protocol — and ties the whole repo
together (memory controllers, cache IP line, AMBA fabric).

**gyrfalcon — hide everything.** Out-of-order capstone in two flavors
(added 2026-10-11): the baseline — peregrine's RV32IM exactly — and
gyrfalcon-A (`A_EXT=1`): LR/SC reservations, store-conditional failure,
and AMOs, the atomicity study — so every peregrine battery still carries
in both. Dual-issue dispatch, explicit rename map + free list, 32-entry
ROB with in-order commit, three reservation stations, wakeup/select over
common data buses, speculative dispatch with checkpoint-restore rename
rollback. **Delivers:** register renaming and WAR/WAW elimination, the ROB
as an undo log, out-of-order completion with in-order retirement — the
honest, complete OOO story — and the atomicity study: reservations, SC
failure, AMOs, acquire/release as memory-model operations.

**garuda — float it.** The RV32IMAF delta on gyrfalcon's OoO: a 32-entry
FP register file with its own rename, an `fcsr` whose five accrued
exception flags (NV/DZ/OF/UF/NX) stay precise-exception-clean through the
ROB, and the repo's ieee754 fp32 arithmetic behind the reservation
stations — multi-cycle FMUL/FADD and the non-pipelined Goldschmidt FDIV /
Newton-rsqrt FSQRT (9–11 cycle class) as the long-latency-unit lesson.
Rounding hard-wired RNE; any other requested mode raises NV, keeping the
CSR story honest without a dynamic rounding-mode datapath. **Delivers:**
long-latency execution scheduling, FP architectural state, and the F-extension
ISA delta (F regs, `fcsr`, FMV/FCVT/FSGNJ/FCLASS) — consuming the math
library's `math_ieee754_2008_fp32_*` blocks end-to-end.

## Packaging (per rung, the MC-line treatment)

- **Doc book** — *Simplified RV32I: kestrel* and successors, Memory Notes
  branding, built through `bin/md_to_docx.py` to DOCX/PDF, following the
  Simplified DFI books' precedent. Each book lives in its rung's `docs/`;
  the kestrel edition is published at
  [`kestrel-rv32i/docs/simplified_rv32i/`](kestrel-rv32i/docs/simplified_rv32i/).
- **Formal** — riscv-formal-style ISA compliance where it pays: full on
  kestrel, retire-interface on merlin, targeted properties (exception
  precision, recovery, in-order commit, deadlock freedom) on
  peregrine/gyrfalcon.
- **Golden model** — spike ISS lockstep in the rds-dv cocotb framework;
  the classic `rv32ui`/`rv32um` riscv-tests batteries as the compliance
  gate.
- **Drill app** — `bin/apps/core_drills` (ddr_drills architecture):
  pipeline stage-viewer with forwarding arrows, hazard quiz,
  branch-predictor drill, and a rename/ROB viewer, each held to the RTL
  by a fixture the core's regression keeps. Mechanics:
  `vault/handbook/tools/apps/core-drills.md`.

## References and layout

Common primary sources (the RISC-V ISA manuals) live in
[`references/`](references/README.md) and are cited by chapter, not page.

Per-rung skeleton follows the dma-ip/stream component layout convention:
`rtl/`, `docs/`, `dv/` (cocotb + lockstep testbenches). Shared suite
doctrine lands in [`docs/`](docs/INDEX.md) as it is written. Per-rung
`PRD.md`/`CLAUDE.md` arrive with each rung's implementation plan.
