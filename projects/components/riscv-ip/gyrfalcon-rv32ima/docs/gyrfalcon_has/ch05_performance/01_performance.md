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

# Performance Characteristics

gyrfalcon has no performance target (PRD §2): CPI and clock are reported, not chased, and the book is expected to say, with numbers, that it is slower per clock than a well-tuned in-order core on many kernels.

**Against peregrine, measured (TASK-005).** The expectation held per second and not per clock. The test ran the same images on both cores (`test_gyrfalcon_vs_peregrine.py`, every cell checked against spike, all builds retiring the same trace; `docs/csv/vs_peregrine.csv`). On the eight C kernels gyrfalcon took 180,392 cycles against peregrine's 294,544 with `MUL_DSP = 1` (0.61; 0.52 to 0.73 per kernel), IPC 1.43 against 0.87, with the same 2,108 mispredicts. It takes more cycles only on stress streams: `trap_shadow` 1.24, `btb_alias` 1.06, `interlock` 1.05, `jalr_targets` 1.03. At the measured clocks (below, and peregrine's 75 MHz) it takes 1.41 to 1.47 times as long on the kernels without `matmul`. The book's Chapter 10 has the tables.

## Latencies (built, stages 1-4)

| Path | Cycles | Note |
|------|--------|------|
| Fetch to dispatch | 1 | The fetch buffer; dispatch the next cycle, up to two a cycle (stage 3) |
| Dispatch to issue | 1 at the earliest | Station entries are written at the dispatch edge |
| ALU op | 1 execute cycle | A dependent ALU op issues the cycle after its producer (wakeup on the producer's CDB broadcast, value bypassed) |
| Load | 2 after issue | Address stage, then the writeback stage (forwarded or from memory) |
| Store | 1 after issue | Address and data into the buffer; drains after commit |
| Commit | up to 2 a cycle | The head must be complete the cycle before; the second only behind a normal first (stage 3) |
| Mispredict (`CKPT_RESTORE`, default) | 2 from the branch's execute cycle | The restore redirects fetch in the resolution cycle (1), dispatch (1); the registered variant (`RESTORE_REG = 1`) is one more |
| Mispredict (`FLUSH_RESTART`) | the branch's wait to reach the head, plus 2 | Flush at commit, refetch, dispatch |
| JAL the predictor followed | 0 | Fetch went to the target; its word dispatches beside the JAL (stage 4) |
| JAL not predicted, stale guess on a non-control word | 1 bubble | Redirected at decode: what was fetched behind it is dropped |
| Serializing instruction | ROB drain plus 1 | Dispatch waits for an empty ROB |

: Latencies

Measured on the stage-1 directed programs (no memory stalls): `rename_basic` retires 134 instructions in 182 cycles, `mem_basic` 204 in 293. These are directed tests, not benchmarks.

### Dual issue (stage 3)

The G18 random streams, the same 40 seeds (2026000-2026039, 600 shapes each) on both builds, retire 109,658 instructions up to each tohost store:

| Build | Cycles | IPC |
|-------|--------|-----|
| `DISPATCH_W = COMMIT_W = 1` | 256,437 | 0.428 |
| `DISPATCH_W = COMMIT_W = 2` | 217,618 | 0.504 |

: Width A/B on the random streams

Dual issue takes 15.1% of the cycles off. The streams are written to stress the machine, not to model a workload. Every taken branch and JALR mispredicts and pays `FLUSH_RESTART` at commit until the stage-4 predictor. Traps, fences, `fence.i` and divides are frequent. So the absolute IPC is low, and the gain is the floor of what width buys. On the two-wide build, 77,197 cycles dispatched a pair and 39,956 committed one; 8,202 pairs split because both slots were memory operations.

### The predictor and recovery (stage 4)

The same G18 generator, extended with two stage-4 shapes (a loop with control flow in its body, and a burst of branches behind a divide), so these streams are not the stage-3 ones. Seeds 2026000-2026039 at full, 141,175 instructions retired in every cell, with identical architectural traces in all five:

| Build | Cycles | IPC |
|-------|--------|-----|
| Stage-3 machine: two-wide, no predictor, `FLUSH_RESTART` | 315,621 | 0.447 |
| Scalar, predictor, `CKPT_RESTORE` | 305,216 | 0.463 |
| Two-wide, predictor, `FLUSH_RESTART` | 309,335 | 0.456 |
| Two-wide, predictor, `CKPT_RESTORE`, registered restore | 280,167 | 0.504 |
| Two-wide, predictor, `CKPT_RESTORE`, same-cycle restore (default) | 268,843 | 0.525 |

: Predictor and recovery A/B on the random streams

The default takes 14.8% of the stage-3 machine's cycles off. Almost all of it is the recovery: the streams' branches are random, so the predictor removes few mispredicts (14,054 against 14,301), and with `FLUSH_RESTART` it saves only 2.0%. Restoring at resolution instead of at commit saves 9.4% more with the registered restore, and the same-cycle restore 4.0% more again. Every checkpointed branch paid for that in dispatch stalls: the four checkpoints were full on 43,607 cycles.

In the default, slot 1 no longer waits behind a mispredicted slot 0 (the wait is kept for `FLUSH_RESTART` and the registered restore, where slot 1 can still be on the wrong path). It saved 29 cycles here and one on the predictor streams. After a same-cycle restore, everything behind the branch was fetched after the redirect, and it is almost never done by the time the branch reaches the head.

Peregrine's predictor streams measure the predictor itself (`test_gyrfalcon_predictor.py`, full; cycles, with mispredicts in parentheses):

| Program | `CKPT_RESTORE` (default) | registered restore | `FLUSH_RESTART` | no predictor |
|---------|---------------:|-----------:|----------------:|-------------:|
| loop_trip1 | 823 (3) | 826 (3) | 827 (3) | 1,609 (199) |
| loop_trip4 | 2,829 (205) | 3,034 (205) | 3,034 (205) | 5,209 (799) |
| btb_alias | 3,830 (803) | 4,633 (803) | 5,230 (803) | 6,411 (999) |
| bht_alias | 2,036 (205) | 2,241 (205) | 2,439 (205) | 5,411 (799) |
| jalr_targets | 5,380 (675) | 6,055 (675) | 6,055 (675) | 8,349 (1,133) |
| interlock | 9,230 (803) | 9,833 (803) | 10,233 (803) | 12,211 (1,199) |
| jalr_odd | 832 (5) | 837 (5) | 838 (5) | 3,412 (599) |
| All 17 programs | 113,040 | 117,724 | 120,056 | 142,687 |

: Predictor streams (selected; the run writes all 17)

On loops the predictor halves the cycles or better. Where the mispredicted branch is the oldest instruction, the registered restore ties the flush: both repair one cycle after the branch could have. The same-cycle restore takes 4.0% fewer cycles than the registered one on both workloads, and routes within placement noise of it (below): it is the default.

## Clock (stage 4, measured)

G22: out of context on the Nexys A7 part (xc7a100tcsg324-1, speed grade -1), Vivado 2025.1, synthesis, placement and routing against the 75 MHz floor (13.333 ns) set for peregrine (P14), with the 0.2 ns clock uncertainty budgeted. The four builds the A/B compares:

| Build | WNS (ns) | Period (ns) | MHz | LUTs | FFs | IPC | M instr / s |
|--------------------------|----------:|---------:|-------:|---------:|---------:|---------:|---------:|
| Stage-3 machine: no predictor, `FLUSH_RESTART` | -14.138 | 27.47 | 36.4 | 53,726 | 16,771 | 0.447 | 16.3 |
| Predictor, `FLUSH_RESTART` | -12.287 | 25.62 | 39.0 | 53,808 | 16,826 | 0.456 | 17.8 |
| Predictor, `CKPT_RESTORE`, registered restore | -12.089 | 25.42 | 39.3 | 55,542 | 17,711 | 0.504 | 19.8 |
| Predictor, `CKPT_RESTORE`, same-cycle restore (default) | -12.738 | 26.07 | 38.4 | 55,274 | 17,646 | 0.525 | 20.1 |

: G22 out-of-context timing and area (routed), two-wide builds

The period is the target less the WNS; the IPC is the random-stream A/B above, and its product with the clock is millions of instructions a second. No block RAM: the register file, map tables and ROB are flops, with 128 LUTs as memory. The multiplier takes 4 DSPs. The core fills 87% of the part's LUTs on its own.

The default was routed twice: with the slot-1 wait, then without it (above). Dropping the wait removes logic (23 fewer LUTs) and no logic level; the worst path is the same 31 levels with the same 4.89 ns of logic both times. Only its routing changed: 25.05 ns, then 26.07 ns. At this WNS the placement spread is about 1 ns, more than the gap between any two builds in the table, so the table orders the builds by clock only roughly. The row is the second run.

gyrfalcon runs at 38 to 40 MHz, about half the 75 MHz floor. G22 is "report, don't chase": this is the number. Every build fails on the same path family: 31 logic levels, 80% of the delay routing, from the ROB head through the head instruction's commit decode, the CDB tag, wakeup in the LS station, the LS and ALU select chains, into the issue-sequence stamp in the ROB (`r_iss`, the G19 observation field). The restore is not on it in either variant. Wakeup and select, the expected critical path, is the bulk; the commit decode ahead of it and the observation stamp behind it lengthen it.

**The restore point, decided here.** The same-cycle restore saves a cycle per mispredict (4.0% fewer cycles on both the random streams and the predictor streams) and routes within placement noise of the registered one: 25.05 and 26.07 ns in two runs, against 25.42 ns. The decision rests on cycles: 4.2% more IPC, and between 1.6% and 5.8% more IPC times clock at the measured periods. It ships as the default (`RESTORE_REG = 0`); the registered restore stays a build option and a regression cell.

## The cached build (stage 5, measured)

The same 40 `SEED = 2026` streams and the same predictor programs on `gyrfalcon_top` over the behavioral AXI4 memory (`gyrfalcon_sys_tb_top`); the architectural traces equal the cacheless cells':

| Build | Stream cycles | IPC | Predictor-stream cycles |
|--------------------------------------|----------:|------:|----------:|
| Cacheless, `CKPT_RESTORE` (stage 4) | 268,843 | 0.525 | 113,040 |
| Cached, `CKPT_RESTORE` | 382,707 | 0.369 | 113,896 |
| Cached, `FLUSH_RESTART` | 416,049 | 0.339 | - |

: Cacheless and cached cycles

Every stream starts from reset with cold caches, and a stream is a few thousand instructions, so the 42% more cycles are mostly cold I\$ refills (a 64-byte line per 16 instructions) and amber misses at the memory model's latency. The predictor programs, loops that warm both caches in their first pass, show the steady state: 0.8% more in total.

Stalls are per port: a refill stops only fetch, a miss only the LSU. A build that held the whole core instead (peregrine's) was not built, so the cycles that choice saves are not measured here.

Clock (G22, out of context, xc7a100t-1, 0.2 ns uncertainty):

| Build | WNS (ns) | Period (ns) | MHz | LUTs | FFs | RAMB36 | DSP |
|--------------------------|----------:|---------:|-------:|---------:|---------:|-------:|-----:|
| `gyrfalcon_core` (cacheless, stage 4) | -12.738 | 26.07 | 38.4 | 55,274 | 17,646 | 0 | 4 |
| `gyrfalcon_top` (cached, stage 5) | -18.900 | 32.23 | 31.0 | 57,674 | 19,437 | 9 | 4 |

: G22 out-of-context timing and area, the core and the cached top

The cached top is 6 ns slower than the core. Its worst path is new, and it is the per-port stall's: stage A's address add, the store-buffer search and the load's outcome, the move / hold decision (can B take it, can the port), the LS station's eligibility and oldest-first select, and the issue-sequence stamp in the ROB (`r_iss`, G19): 45 levels, 76% of the delay routing. Holding a load in stage A means the station must know this cycle whether A will be free next cycle, so A's whole classification sits in front of the LS select. A register between the station and stage A (the select into a holding slot, A taking from it) would cut it; that is a follow-up, not built. G22 reports: gyrfalcon_top runs at 31 MHz.

## gyrfalcon-A (stage 6, measured)

An A op costs what the head A unit takes, not a pipeline drain: it dispatches like any instruction and younger work dispatches and executes behind it (only a load behind it waits until it commits). At the head it waits for older stores to drain, then a read and (AMO, successful SC) a write on the data port, and a cycle to claim CDB1 for rd. Cacheless that is about six cycles of the A op at the head; cached it adds the D\$ latency of its line. Executing the A ops as serializing instructions instead (the CSR pattern, the first build) was measured on the same programs:

| Cell (`SEED = 2026`, 40 A-op streams, full) | Serializing | Dispatching | Change |
|--------------------------------------|----------:|----------:|------:|
| Cacheless, `CKPT_RESTORE` | 311,927 | 279,030 (IPC 0.490) | -10.5% |
| Cached | 436,138 | 398,482 (IPC 0.343) | -8.6% |
| Cacheless, `FLUSH_RESTART` | 341,178 | 320,911 (IPC 0.426) | -5.9% |

: A-op streams, serializing against dispatching

These streams are A-heavy by design (about one instruction in twenty-five is an A op); a program that only takes the odd lock pays far less either way. The `A_EXT = 0` build's cycle counts are stage 5's exactly.

Clock and area (G22, out of context, xc7a100t-1, 0.2 ns uncertainty; both builds from one snapshot):

| `gyrfalcon_top` | WNS (ns) | MHz | LUTs | FFs | RAMB36 | DSP |
|------------------|---------:|-----:|------:|------:|------:|----:|
| `A_EXT = 0` | -19.890 | 30.1 | 57,677 | 19,424 | 9 | 4 |
| `A_EXT = 1` | -17.782 | 32.1 | 58,211 | 19,671 | 9 | 4 |

: G22, the baseline and gyrfalcon-A

gyrfalcon-A costs 534 LUTs (0.9%) and 247 flip-flops. The worst path in both builds is stage 5's (stage A's address and buffer search into the LS select and `r_iss`); the A unit was kept off it deliberately (it is beside the CSR unit, not in the LSU), and the 2 ns between the two builds is routing on a 91%-full part, not logic.


## The finished design (G22, measured)

Each stage above measured the build it changed. This is the finished design measured once: one snapshot of the pushed tree (no RTL change since stage 6), gyrfalcon-A on, the core and the cached top in both recovery modes, out of context on the Nexys A7 part (xc7a100tcsg324-1) against the 75 MHz floor with the 0.2 ns uncertainty budget (TASK-004; every run in `docs/csv/g22_ooc_2026-12-02.csv`). Directives are place / phys_opt / route: Default is Default for all three; Spread is AltSpreadLogic_high placement with Default for the other two; Timing is ExtraTimingOpt placement with AggressiveExplore phys_opt and route. LUTs and FFs come from the routed netlist, or from synthesis where the build did not route. Every core build uses four DSPs and no block RAM; every top build, four DSPs and nine RAMB36 (amber and the I\$).

| Build (`A_EXT = 1`) | Directives | Period (ns) | MHz | Levels | LUTs | FFs |
|--------------------|----------|---------:|------:|-------:|--------:|--------:|
| `gyrfalcon_core`, `CKPT_RESTORE` | Default | no route | - | - | 55,296 | 17,693 |
| `gyrfalcon_core`, `CKPT_RESTORE` | Spread | 31.73 | 31.5 | 47 | 56,089 | 17,860 |
| `gyrfalcon_core`, `CKPT_RESTORE` | Timing | 36.34 | 27.5 | 36 | 56,088 | 17,855 |
| `gyrfalcon_core`, `FLUSH_RESTART` | Default | 31.05 | 32.2 | 40 | 54,491 | 17,041 |
| `gyrfalcon_core`, `FLUSH_RESTART` | Timing | 36.79 | 27.2 | 40 | 54,526 | 17,020 |
| `gyrfalcon_top`, `CKPT_RESTORE` | Default | 31.12 | 32.1 | 41 | 58,211 | 19,671 |
| `gyrfalcon_top`, `CKPT_RESTORE` | Timing | no route | - | - | 57,554 | 19,452 |
| `gyrfalcon_top`, `FLUSH_RESTART` | Default | 31.29 | 32.0 | 41 | 57,228 | 18,859 |
| `gyrfalcon_top`, `FLUSH_RESTART` | Timing | 39.92 | 25.0 | 41 | 57,209 | 18,814 |

: G22, the finished design

**gyrfalcon runs at 31 to 32 MHz**, core or cached top, either recovery mode: about 42% of the 75 MHz floor. G22 is "report, don't chase"; this is the number.

- **One path family limits every build**, the stage-5 one: stage A's address add and store-buffer search, the move / hold decision, the LS station's eligibility and oldest-first select, into the issue-sequence stamp in the ROB (`r_iss`, G19). 40 to 47 logic levels, 74 to 78% of the delay routing. Stage 5 put the per-port stall in the LSU, which is in the core, so the cacheless core carries it too. The core was not re-measured at stage 5 and its 38 MHz stage-4 figure stood until this sweep; with gyrfalcon-A off at the same snapshot it routes at 30.0 MHz (33.35 ns, 45 levels), so the loss is stage 5's, not the A unit's.
- **The default core does not route with the Default directives.** 7,093 signals failed on congestion at 87% of the part's LUTs, while the cached top, at 92%, routed. At this fill, whether a build routes is the placer's draw. With the Spread set it routes at 31.5 MHz, which is the core's G22 figure.
- **The timing-driven directives are worse, not better.** The Timing set cost 5 to 9 ns where it routed, and failed to route the cached top. On a part this full they trade congestion for nothing. The spread between directive sets (up to 9 ns) is larger than any difference between builds, so a G22 comparison holds the directives fixed.
- **Vivado is deterministic on unchanged input:** the cached top at the default build reproduced stage 6's run exactly (-17.782 ns WNS, the same path).
- **Build log:** every build raises `[Netlist 29-72] Incorrect value '1'b0' specified for property 'KEEP'` at `gyrfalcon_core.sv` (the ALU stations' `gyrfalcon_rs` instance). The station's parameter is named `KEEP`, which Vivado also reads as its `keep` attribute when it links the hierarchical cell, and drops as a malformed attribute value; synthesis has already elaborated the parameter. It is a naming collision, reported, not changed here.
