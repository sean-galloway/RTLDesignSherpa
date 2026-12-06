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

# Verification Summary

This chapter summarizes how the RTL described here was verified. The stage-by-stage record, with every mutant and the failures that changed a test, is riscv-ip/peregrine-rv32im TASK-001 [REF-7]; the hooks the tests use are in the MAS.

## Regression

The suite lives in `peregrine-rv32im/dv/tests` (Pattern B cocotb tests, Verilator, gate / func / full levels). The final run of TASK-001, after the last RTL edit, was 88/88 cells at full from `make clean-all` with no reruns (seed base 489778646). The suite has grown with the bus errors (TASK-005), the interrupt latency cells (TASK-007) and the `FETCH_W=2` cells of the shared predictor and I\$ (common-rv32i TASK-004): after the move of the shared blocks, **107/107 cells at full from clean** (101 + 6 `FETCH_W=2`).

| Test | Device under test | What it checks |
|------|-------------------|----------------|
| `test_peregrine_battery` | cacheless core | rv32ui, rv32mi, rv32um from `vendor/riscv-tests`, in spike lockstep (pc, insn, every trap's kind and epc); both `MUL_DSP` builds |
| `test_peregrine_arch` | both builds | riscv-arch-test 3.10.0 `rv32i_m/I`, `M`, `Zifencei` and `privilege`, signatures equal to spike's and Sail's |
| `test_peregrine_irq` | cacheless core | Self-checking interrupt program with a seeded random re-raise delay |
| `test_peregrine_mext` | cacheless core | Generated programs of 15 hazard shapes around M instructions; register compare, RVFI shadow regfile, spike lockstep; interrupt and `mem_wait` variants, with interrupts taken on running M instructions and every `mepc` read held to the shadow trap-CSR model; a latency test of back-to-back divides under the timer, bounded at 40 cycles (measured 38) |
| `test_peregrine_predictor` | cacheless core | The PRD §5 predictor streams on both `BP_EN` builds, every retired prediction held to a model; the A/B comparison |
| `test_rv32_mdu` | `rv32_mdu` | All eight operations against a spec model: edge cross product plus seeded random; exact stall counts, cancel at every step |
| `test_rv32_bpred` | `rv32_bpred` (common-rv32i) | Against an exact model, cycle by cycle, with randomized initial memory contents; `FETCH_W` 1 and 2 |
| `test_rv32_icache` | `rv32_icache` (common-rv32i) | Exact refill counts (cold, warm, conflict, invalidate, last-beat miss), random streams, every word against the memory model; `FETCH_W` 1 and 2 |
| `test_rv32_axi4_arb` | `rv32_axi4_arb` | Three masters, a slow out-of-order fabric; R/B routing by id, each W burst paired with its AW; every level also against a slave that holds AWREADY until WVALID (common-rv32i BUG-001) |
| `test_rv32_clint` | `rv32_clint` | Against a cycle model, `MTIME_DIV` 1 and 3 |
| `test_peregrine_sys` | `peregrine_top` | rv32ui (with `fence_i`), rv32um, rv32mi in spike lockstep on the cached build; a memory-stall soak; interrupts through the CLINT and the pins; self-modifying code through dirty D\$ lines; the uncached window; the interrupt lock |
| `test_peregrine_buserr` | `peregrine_top` | Bus errors (TASK-005): every synchronous source (uncached load and store, amber load and store fills, I\$ fills) as a precise access fault, and the failed write-back as interrupt 16 with `mbuserr`; program checks, trace rules, the shadow trap-CSR model and (synchronous program) spike lockstep; with and without random memory stalls |
| `test_peregrine_bpred_fixture` | (no simulator) | The `core_drills` predictor fixture matches `bpred_model.py` and `predictor_streams.py` and regenerates byte-identical |
| `test_peregrine_amber_latency` | amber's pair rig | amber's CPU-port hit latency, asserted at the numbers PRD P13 records |

: The peregrine regression

## ISA Batteries

| Battery | Result | Notes |
|---------|--------|-------|
| rv32ui | 42/42 | `ma_data` is an expected failure (misaligned loads trap), as on spike |
| rv32mi | 12/16 | Four excluded for hardware PRD P6 leaves out: counters (`zicntr`, `instret_overflow`), debug triggers (`breakpoint`), PMP regions (`pmpaddr`) |
| rv32um | 8/8 | Both `MUL_DSP` builds |
| riscv-arch-test `rv32i_m/M` | 8/8 | Cacheless on both `MUL_DSP` settings, and cached |
| riscv-arch-test `Zifencei` | 1/1 | Cached and cacheless |
| riscv-arch-test `rv32i_m/I` | 39/39 | Cached and cacheless (2026-12-02) |
| riscv-arch-test `privilege` | 15/15 | Cached and cacheless (2026-12-02); references configured machine-mode-only |

: ISA battery results

## Formal (PRD P12, TASK-001 Stage 5)

Under `formal/peregrine/`, SymbiYosys BMC on sv2v flats:

| Unit | Build | Result |
|------|-------|--------|
| riscv-formal, `checks` and `checks_dsp` | `peregrine_core`, `CACHE_EN=0`, predictor live with free initial tables, traps in, interrupts tied low | 52/52 on each `MUL_DSP` setting |
| `core_props` | `peregrine_core`, every input free | 24 asserts at depth 20: the predictor training rule, commit precision, and the TASK-007 rules (no interrupt on the instruction after an `mret`; an interrupted M instruction leaves the unit idle); 13/13 covers |
| `top_props` | `peregrine_top` with an amber stub whose response data is free on every cycle | Depth 28: every D-side access accepted once and retired with its own data, and (with free error bits since TASK-005) an error response retires as an access fault of the right kind and an OKAY one never does; every fetch carries the memory word; 14/14 covers |
| `mdu_ref` | `rv32_mdu` against the M reference | Bounded operands, depth 40: six of eight operations pass; `mulh` and `mulhsu` reached steps 38 and 37 in the time cap |

: Formal results

Two scope limits were decided by the Micro Architect (2026-11-25):

- **Divide instruction checks at depth 15.** At depth 45 the divide and remainder checks did not finish; at 15 they check the early-out path only. The full 32-step divide is covered by the multiply checks (which pass at 45 and share the unit's control), by `mdu_ref`, and by simulation.
- **A bounded M reference proof.** A full-width proof of the shift-add and shift-subtract against `*`, `/` and `%` is not tractable. The proof limits each operand's upper 24 bits to 0x000000, 0xFFFFFF, 0x800000 or 0x7FFFFF with the low byte free, which still reaches every step, sign case and early-out; full-width arithmetic is simulation's.

The M extension runs under riscv-formal's ALTOPS stand-in results, defined only in the formal build (`RISCV_FORMAL_ALTOPS`), with the real hold-in-EX timing.

## Mutation

Every stage ended with a mutation pass: each mutant rebuilt from clean, the failure read for its cause, the tree restored. The final stage-7 pass caught 26 of 27; the survivor (a D\$ clean issued while an access is in flight) is equivalent, because amber is blocking. The formal units caught 10 of 10 (`core_props`; TASK-007 added two more, each caught by its own property), 8 of 8 (`top_props`), 10 of 11 riscv-formal mutants (one equivalent) and 5 of 6 `mdu_ref` mutants (one equivalent).

## Known Limits

- Interrupts are not in riscv-formal (P12); the directed suites and `core_props` cover them.
- On some beats the predictor check accepts either of two predictions the pipeline timing allows; pinning those needs the lookup cycle modelled exactly.
- No board run: peregrine has been verified in simulation and formal only. The hive HIVE-C integration is its planned system bring-up (compute-eng-ip/hive TASK-001; peregrine TASK-004 was moved there).

---

**Last Updated:** 2026-11-29
