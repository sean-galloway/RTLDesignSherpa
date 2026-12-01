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

# gyrfalcon-A (Stage 6)

**Built (stage 6).** PRD §3, §4.9, G20, G21. `A_EXT = 1` on `gyrfalcon_core` (and `gyrfalcon_top`): common-rv32i's `rv32i_decode` gains `A_EXT` (`a_op`), `rv32_csr` reads `misa.A = 1`, and the core gains the head A unit (Chapter 2.1, `g_amo`). Nothing else changes: the LSU, the stations, the ROB and rename are the baseline's. `A_EXT = 0` builds none of it (`g_no_amo` ties every output to zero), and the baseline's cycle counts are unchanged (below).

## Decisions at review, and one change while building

The plan (reviewed 2026-11-29) had an A op dispatch into the LS station, issue only as the drained ROB head, and perform its read-modify-write through the LSU, with younger instructions dispatching behind it. It was built in two steps:

1. **First as a serializing instruction** (dispatch only into an empty ROB, nothing behind it until it leaves; the CSR unit's pattern), executed by a head unit beside the CSR unit rather than inside the LSU. That kept the A op off the LSU's stage-A path, which is `gyrfalcon_top`'s critical path (stage 5: LS select to stage A, 31 MHz), and left the LSU untouched.
2. **Then without serializing, as the plan intended.** Measured on the serializing build, an A op held dispatch for a third of an A-heavy stream's cycles (23% waiting for the ROB to empty, 10% at the head). The A op now dispatches into the ROB like any instruction (no station), one in flight at a time; younger work dispatches and executes behind it; only a load dispatched behind it waits until it leaves. Same programs, same seeds: 10.5% fewer cycles (cacheless, default recovery), 8.6% (cached), 5.9% (`FLUSH_RESTART`). The head unit stayed: it still keeps the A op off the LSU's critical path.

Two bugs were found in step 2. The first run hung, and found the one resource the serializing build had used without arbitration: the head unit wrote rd on CDB0 at commit, where a younger ALU0 or M result could land in the same cycle and be dropped. The A unit now claims CDB1 a cycle ahead, as a load does. The second came from the mutation run's unmutated baseline: a random stream deadlocked on the load generation bit (below). (Handbook: [[unserializing-breaks-alone-at-the-head]].)

## The head A unit

- **Dispatch.** `rv32i_decode`'s `a_op` (`d_a`): an ROB entry, not done, with an rd if any; no station, no store-buffer entry. Slot 0 holds while another A op is in flight (`am_inflight`); slot 1 also holds beside an A op in slot 0. The rs2 tag and the ROB index are latched (`r_ps2`, `r_arob`).
- **Loads behind it.** Each LS payload carries `a_blk` and `a_gen`: dispatched while an A op is in flight (or in slot 1 beside one in slot 0), and that A op's generation (`r_gen`). `ls_a_blk` keeps such a load out of the LS select while the A op of its generation is in flight. The generation bit is required: a load held behind one A op may still be in the station when the next A op dispatches, and holding it behind that younger one would deadlock (mutant M59). It counts the A ops that survive dispatch, toggled at a dispatch and back when a restore kills the A op in flight: a load held behind A op k can then be held again only by A op k + 2, and A op k + 1, younger than the load, commits only after it. The first build toggled at dispatch only, and a stream (seed 38697001, with memory stalls) deadlocked on a load waiting behind A1 when A2 was killed on a wrong path and A3 toggled the bit back (mutant M65; `a_basic.s` test 13 now builds that case on purpose).
- **At the head** (`h_amo`: the head's opcode is AMO and it is not done), once every committed store has drained and the port is idle (`w_start`; never in a cycle an interrupt is taken): rs1 from PRF port 7, rs2 from port 8 by `r_ps2`. Misaligned goes straight to done with `EXC_LALIGN` (LR) or `EXC_SALIGN` (SC, AMO). An SC without the reservation is done with rd = 1, no access.
- **The accesses.** A read (LR, AMO), then for an AMO the new value (`w_new`, funct5's op on the word read and rs2) and a write; a successful SC writes rs2. Each request is presented until the port takes it and held until its response (`r_acc`). A read's error is `EXC_LFAULT` (LR) or `EXC_SFAULT` (AMO, mcause 7); a write's error is the wrapper's store bus error (interrupt 16), as for every store.
- **Done.** The unit claims CDB1 for the next cycle (`am_cdb1_claim`, ORed into ALU1's eligibility beside the LSU's claim; the LSU has no load then, older ones committed and younger ones held), then commits with rd on CDB1 (`c_amo_wb`). A fault traps at once.
- **The reservation** (`r_resv_v`, `r_resv`, one word, G20). A successful LR sets it; every SC clears it at its start; any trap (interrupts included) and `mret` clear it. Nothing else does on one hart: a plain store or an AMO to the word leaves it.
- **Interrupts.** None once the unit has started (`am_busy` in `c_irq`): an AMO interrupted after its access and re-executed would apply twice. Before it starts, an interrupt is taken on the A op as on any instruction.
- **`aq` / `rl`** (G21). Accepted on every A op and ignored: the A op executes at the head with every older store drained and no younger load issued, so every ordering they ask for already holds; on one hart they are unobservable anyway.
- **Data port.** The unit's request is muxed ahead of the LSU's (`am_req_v`); the two never overlap (the start condition, and the load hold).

## Results

- **Batteries:** rv32ua 10/10 (`amocas_w` / `amocas_d` excluded: Zacas), rv32ui 42/42 and rv32mi 12/12 again on the A flavor, arch-test `rv32i_m/A` 9/9 (spike and Sail agree); both builds, both recovery modes, spike lockstep.
- **FULL** (`make clean-all && make run-all-full-parallel`): 369/369, no reruns (123 tests x gate / func / full).
- **The baseline is unchanged** (`A_EXT = 0`): every `SEED = 2026` stream cell and the predictor total reproduce stage 5 to the cycle (268,843 / 280,167 / 309,335 / 305,216 / 315,621; cached 382,707 and 416,049; predictor 113,040 and 113,896), and the seven cells retire identical traces. The decoder at `A_EXT = 0` is proven equal to the previous one for every 32-bit word (a yosys SAT miter in all four `M_EXT` / `ZICSR` builds; the `A_EXT = 1` control fails on an `lr.w`).
- **Serializing against not** (the same `SEED = 2026` A streams, full):

| Cell | Serializing | Dispatching | Change |
|--------------------------------------|----------:|----------:|------:|
| `w2_a` (cacheless, `CKPT_RESTORE`) | 311,927 | 279,030 | -10.5% |
| `w2_a_sys` (cached) | 436,138 | 398,482 | -8.6% |
| `w2_flush_a` (`FLUSH_RESTART`) | 341,178 | 320,911 | -5.9% |

: A-stream cycles, serializing A ops against dispatching ones

- **Soak:** the A stream cells at full on four further seed bases, 480 streams, all locked to spike and held to the A model.
- **Mutation:** 25 planted bugs (M41-M65), all caught; two needed a new test (Chapter 5).
- **G22** (out of context, xc7a100t-1, 0.2 ns uncertainty, both from one snapshot): `gyrfalcon_top` at `A_EXT = 0` 57,677 LUTs, 19,424 FFs, WNS -19.890 ns (30.1 MHz); at `A_EXT = 1` 58,211 LUTs (+534, +0.9%), 19,671 FFs (+247), WNS -17.782 ns (32.1 MHz). The worst path in both is stage 5's (LSU stage A to the LS select to `r_iss`); the A unit is not on it, and the spread between the two is routing on a 91%-full part.

