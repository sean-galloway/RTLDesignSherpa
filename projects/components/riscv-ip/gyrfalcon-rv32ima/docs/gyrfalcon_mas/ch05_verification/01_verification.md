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

# Verification Hooks and Coverage

The plan is the HAS, Chapter 7; this chapter is how the DV reaches into the machine.

## Built (stage 1)

| Item | Path |
|------|------|
| DV top | `dv/tb/gyrfalcon_tb_top.sv`: peregrine_tb_top's memory (combinational fetch, registered data read, byte strobes, backdoor loader) |
| TB class | `dv/tbclasses/gyrfalcon/gyrfalcon_tb.py`: `GyrfalconTB`, peregrine's `PeregrineTB` loaded by path, with the out-of-order memory check and `rob_idx` in each beat |
| Batteries | `dv/tests/test_gyrfalcon_battery.py`: peregrine's `battery.py` loaded by path; rv32ui and rv32mi |
| Directed | `dv/tests/test_gyrfalcon_directed.py` with `programs/rename_basic.s`, `programs/mem_basic.s` |
| Waves | `dv/tests/GTKW/gyrfalcon_tb_top/gyrfalcon_tb_top.gtkw`: fetch / dispatch, rename and the map table, the ROB, both CDBs, the stations, the LSU, commit |

: Stage-1 DV

### Internal signals the directed suite counts

| Event | Signal(s) |
|-------|-----------|
| ROB full with the free list empty | `u_rob.free_cnt == 0 && u_rename.free_cnt == 0` |
| Store-to-load forward | `u_lsu.w_ld_fwd` |
| Partial-overlap replay | `u_lsu.w_ld_replay` |
| Load held by an unknown store address | `u_lsu.w_addr_wait != 0` |
| Store buffer full | `u_lsu.sq_full` |
| Mispredict | `rvfi_valid[0] && rvfi_bp_mispredict[0]` |
| Out-of-order completion | a completion port names an entry other than the head while the head is not done |

: Coverage events

`w_addr_wait` exists for this count (it is not used by the logic). Each directed program must reach its events at every `mem_wait` rate, or the run fails.

### Mutation (stage 1)

| Mutant | Caught by |
|--------|-----------|
| Forward from the oldest overlapping store | `mem_basic` test 2; rv32ui `ld_st` |
| No speculative-map restore on flush | rv32mi `lw-misaligned` |
| Loads ignore the older-store-address rule | `mem_basic` test 4 (after it was strengthened to a two-load pointer chase) |

: Stage-1 mutants

### Mutation (stage 2)

| Mutant | Caught by |
|--------|-----------|
| No ALU0 hold (an M result overwrites ALU0's completion) | `m_basic.s`; rv32um |
| Divider eligibility ignores the op about to start (two starts) | `m_basic.s`, mext |
| mulh drops rs2's sign | rv32um |
| The divider consumes while the product has CDB0 | `m_basic.s` test 3, after the collision sweep was rebuilt on a dependent-multiply chain (the first sweep never produced the collision) |

: Stage-2 mutants

### Mutation (stage 3)

Each mutant ran the func regression from a clean build: 34 cells (17 tests at gate and func). Every one failed the two-wide random-stream cell at both levels. The scalar stream cell builds no second slot, so it sees only the fetch-buffer mutant.

| Mutant | Cells failed | Also caught by |
|--------|--------------|----------------|
| No intra-pair source bypass | 32 | every two-wide cell |
| Slot 1 pops `r_head + 1` whatever slot 0 allocates | 28 | every suite but the mext latency test |
| No intra-pair old-mapping bypass (wrong register freed) | 30 | every two-wide cell but arch-test Zifencei |
| Slot 1 commits a mispredicted branch (no flush) | 16 | rv32ui, rv32mi, rv32um, `mem_basic`, mext |
| One store commit a cycle (slot 1's store never drains) | 7 | rv32ui, rv32mi, `mem_basic`, mext at func |
| The station's second insert port takes port 0's entry | 32 | every two-wide cell |
| The fetch buffer keeps the wrong slot after a single dispatch | 34 | every cell, both widths |
| Slot 1 dispatches behind a JAL | 11 | rv32ui, rv32mi, arch-test, mext |
| Slot 0 wins the committed map on the same rd | 8 | rv32ui, rv32mi, rv32um, mext |
| Two memory operations in one dispatch pair (one LS insert lost) | 14 | rv32ui, rv32mi, arch-test, `mem_basic`, `rename_basic`, mext |

: Stage-3 mutants

### Random streams (stage 3, G18)

`dv/tbclasses/gyrfalcon/stream_gen.py` and `dv/tests/test_gyrfalcon_stream.py` (Section 4.8). Seeded constrained-random RV32IM streams that always terminate (forward control flow, bounded loops), locked against spike at retire on the two-wide build and the scalar A/B, with the RVFI operand shadow. Seeds are logged per stream; at func and full every other seed runs under `mem_wait`. The two-wide cell counts the stage-3 cases off internal signals and must reach each:

| Event | Signal(s) |
|-------|-----------|
| Dual dispatch | `w_fire == 2'b11` |
| Intra-pair bypass | a dual dispatch with `u_rename.w_byp1[1]` or `u_rename.w_byp2[1]` |
| Same-rd pair | a dual dispatch with `u_rename.w_bypd[1]` |
| Both ALU ops to one station | a dual dispatch with `w_to_alu0 == 2'b11` or `w_to_alu1 == 2'b11` |
| Buffer slot kept | `w_fire == 2'b01` with `r_fb_v == 2'b11` |
| Memory pair split | the same, with both slots memory operations |
| Dual commit | `c1_commit` |
| Dual store commit | `u_lsu.sq_commit == 2` |

: Stage-3 coverage events

The spike comparison is the (pc, insn, rd, value, memory) stream peregrine's lockstep checks. A full-field golden diff from an interpreter is not built: spike plus the operand shadow covered every mutant below.

### Predictor and recovery (stage 4)

| Item | Path |
|------|------|
| Recovery axis | the batteries, arch-test, directed and mext suites run every cell on both builds, `ckpt` (`RECOVERY_MODE = 1`) and `flush` (0); each build has its own work directory |
| Predictor check | `dv/tbclasses/gyrfalcon/bpred_check.py`: every retired prediction must equal the commit-trained `rv32_bpred` model after some prefix of the committed updates, within 40 beats; every mispredict flag must match its own prediction and outcome |
| Predictor suite | `dv/tests/test_gyrfalcon_predictor.py`: peregrine's predictor streams and a generated program on four builds (`ckpt`, the default; `ckpt_reg`, the registered variant; `flush`, `bp0`); identical architectural digests across builds, no more mispredicts than `bp0`, the loop streams faster than `bp0`, `ckpt` no slower than `flush` in total |
| Stream cells | `w2` (the default), `w2_reg` (the registered-restore variant), `w2_flush`, `w1` (scalar) and `w2_s3` (the stage-3 machine), each locked against spike, with per-seed architectural digests |

: Stage-4 DV

The stream cells with the predictor must reach each predictor event; the `CKPT_RESTORE` cells must also reach each recovery event:

| Event | Signal(s) |
|-------|-----------|
| Predicted-taken word ends the take | `w_fb_take != 0 && w_last_t` |
| JAL followed to its target | a dispatching slot with `d_jal_ok` and no `d_redir` |
| Decode redirect | `w_dec_redirect` |
| Mispredict | `rvfi_valid && rvfi_bp_mispredict` |
| Restore | `w_rs_v` |
| Checkpoints full | `r_fb_v[0] && d_ckpt[0] && ck_full` |
| Two mispredicts resolve together | `g_alu[0].o_resolve && g_alu[1].o_resolve` (two-wide cells) |
| A younger mispredict dropped | a restore while `w_res_rob` is younger than `w_rs_rob` (the registered variant only) |
| Nested restore | a restore older than the previous one, while that one is still in the ROB |
| Restore kills a store-buffer entry | `u_lsu.r_sq_tail != u_lsu.kill_sq_tail` at a restore |

: Stage-4 coverage events

### Mutation (stage 4)

Each mutant ran the func regression from a clean build on the shipped default (the same-cycle restore), with no reruns: 72 cells (36 tests at gate and func). Every mutant failed the predictor suite. The `ckpt` cells are the default; `ckpt_reg` and `w2_reg` are the registered-restore variant.

| Mutant | Cells failed | Caught by |
|--------|--------------|-----------|
| M11 The restore leaves the free-list head where it is | 18 | ckpt rv32ui / rv32mi / rv32um, mext, predictor, the `w2`, `w2_reg` and `w1` stream cells |
| M12 The checkpoint misses slot 0's allocation in the same cycle | 19 | as M11 |
| M13 The stations ignore the kill | 23 | ckpt rv32ui / rv32um, `m_basic`, `mem_basic`, mext, predictor, streams |
| M14 The store-buffer tail is not cut back | 15 | ckpt rv32ui, `mem_basic`, mext, predictor, streams |
| M15 The ROB tail is cut one entry past the branch | 30 | every ckpt battery and directed program, mext and its latency test, predictor, streams |
| M16 A younger op enters execute in the restore cycle | 18 | ckpt batteries, mext, predictor, streams |
| M17 A restore does not cancel the M unit | 9 | `m_basic` (test 4's cancel event), mext, predictor, the `w2` and `w2_reg` stream cells (operand shadow) |
| M18 Training drops the predicted-taken bit (a stale entry is not cleared) | 2 | the predictor suite only (stale-entry check) |
| M19 The registered restore keeps a younger mispredict | 4 | the registered variant only: predictor (`ckpt_reg`), `w2_reg` |
| M20 The restore select picks the younger of two | 9 | ckpt rv32ui, predictor, streams |
| M21 The checkpoint ring is not cut back | 4 | predictor (performance: no faster than no predictor); the gate stream cells, by a coverage miss |
| M22 A pair's second word follows slot 0's target | 27 | rv32ui / rv32mi in both builds, mext and its latency test in both, predictor, every predictor stream cell |
| M23 No decode redirect on a stale taken guess | 2 | the predictor suite only (its aliasing streams) |
| M24 Slot 1 commits behind a mispredicted slot 0 | 18 | the flush builds (batteries, `mem_basic`, mext), predictor, `w2_flush`, `w2_s3`, `w2_reg` |

: Stage-4 mutants

Four are caught narrowly:
- **M23** gives a wrong architectural result, but only when a non-control word hits a BTB entry. The random streams almost never produce that; the predictor suite's stale-entry stream does.
- **M18** leaves the stale entry in place, and the stale-entry check sees it predicted again.
- **M21** is architecturally correct. Killed checkpoints stay allocated until the next flush, so dispatch stalls on a full ring. Only the suite's performance assertion catches it; the gate stream cells fail on a coverage miss (no two mispredicts resolved together on those seeds), not a catch.
- **M19** can act only in the registered variant, so only its two cells see it.

M24 removes the slot-1 wait in every build, and fails no same-cycle cell. In the default, a mispredicted branch reaches the head at least a cycle after its restore, so nothing behind it in slot 1 is on the wrong path. The RTL now keeps the wait only under `FLUSH_RESTART` and the registered variant; M24, rerun on that RTL, fails the same 18 cells.

An earlier run on the registered default had three flush cells fail spuriously: the ckpt and flush builds of a level shared a work directory. The work directories are now per build (the handbook's test-runner note records the failure).

### The cached build (stage 5)

| Item | Path |
|------|------|
| DV top | `dv/tb/gyrfalcon_sys_tb_top.sv`: `gyrfalcon_top` on peregrine's behavioral AXI4 memory (its bus-error windows by address bits 27:24, and `RSP_SCRAMBLE`), with `gyrfalcon_tb_top`'s ports; `mem_wait` stalls the memory, not the core |
| Build axis | `dv/tbclasses/gyrfalcon/builds.py`: `core` (`gyrfalcon_tb_top`) and `sys`; the batteries, the directed programs, the M stress and latency test and arch-test run every cell on both; the stream cells `w2_sys` and `w2_flush_sys`; the predictor build `ckpt_sys` |
| TB class | `GyrfalconSysTB` (`gyrfalcon_tb.py`): the D\$ clean hook; the D-side request contract (a request presented and not taken stays presented, unchanged); the uncached-read count (every read of the window belongs to a retired load or a load fault there); `core_of(dut)` finds the core under either top |
| Cached-only programs | `dv/tests/test_gyrfalcon_sys.py`, both recovery modes, with and without random memory stalls: peregrine's `clint_basic`, `irq_basic` (unaimed interrupts), `irq_lock` (interrupts aimed at a waiting request), `smc_basic`, `io_basic`, `buserr_wb`; gyrfalcon's `buserr_sync_g` (spike lockstep), `buserr_store` and `irq_uc` (interrupts aimed at in-flight uncached loads); an rv32ui stall soak |

: Stage-5 DV

Three things the cached build changed in existing tests:
- **`rename_basic.s` test 5 runs twice.** It fills the ROB behind a load pinned at the head by keeping the port busy with filler loads. Through a cold I\$ the fillers arrive one 16-instruction line at a time, the port goes idle between them, and the store the head waits on drains before the ROB fills: the cached cells never reached the full-ROB-empty-free-list state the program must reach. The second pass runs from warm caches.
- **The event counters count every cycle on the cached build.** The directed, stream and M counters skipped cycles with `mem_wait` high, which on the cacheless top hold the core. On the cached top `mem_wait` stalls only the memory and the core keeps going, so an event in a stalled cycle went uncounted: the first FULL run missed `m_basic`'s one cancel of a busy divide at 25% stalls (two cells). `core_held` now skips only where `mem_wait` holds the core.
- **`irq_basic` uses peregrine's unaimed source.** peregrine's cached test aims each timer interrupt at a request waiting on the memory, holding the raise back up to 400 cycles. Test 4's loop is all D\$ hits, and on gyrfalcon a request almost never waits on a hit, so too few interrupts landed in the loop (3 of the 4 it requires, seed 455122595 under stalls). Unaimed, 66 to 81 land per run; aiming is `irq_lock`'s case.

### Mutation (stage 5)

Each mutant ran the func regression of the cached cells (every cell whose build is `sys`: 100 cells, 104 once `irq_uc` was added) from a clean build, with no reruns; the baseline passed all of them.

| Mutant | Cells failed | Caught by |
|----------------------------------------------|------:|------------------------------------|
| M25 Fetch takes a word with one slot free while the I\$ stalls | 80 | nearly everything (the stage-4 rule, the first cached run's failure) |
| M26 `PC_FREE`: the replay reads at the PC, not where it goes | 4 | the `w2_sys` / `w2_flush_sys` stream cells, cached rv32mi |
| M27 An uncached load issues before it is the drained head | 4 | `io_basic` (the uncached-read count) |
| M28 An interrupt is taken on an uncached load in flight | 4 | `irq_uc` |
| M29 The skid never holds a request the port did not take | 82 | nearly everything (a lost request hangs) |
| M30 B never re-claims CDB1 after a late response | 72 | every program with a D\$ miss |
| M31 The LS station selects while stage A holds | 38 | rv32ui, `mem_basic`, `rename_basic`, streams, the cached programs |
| M32 fence.i commits before the clean and invalidate | 26 | arch-test Zifencei, rv32ui `fence_i`, `smc_basic`, `clint_basic`, `io_basic`, `buserr_wb`, the stall soak |
| M33 fence.i's sequence starts with a drained store in flight | 14 | rv32ui `fence_i`, `smc_basic`, `buserr_wb`, the stall soak |
| M34 A store's bus error is not recorded | 4 | `buserr_store` |
| M35 A load's bus error completes it normally | 4 | `buserr_sync_g` |
| M36 A faulted fetch dispatches as an illegal instruction | 4 | `buserr_sync_g` |
| M37 A drain issues while the port is busy | 43 | arch-test, `mem_basic`, streams, the cached programs |
| M38 The wrapper takes a core request while a clean is wanted | 0 | **survives** (below) |
| M39 B loses a late response's word | 67 | every program with a D\$ miss |
| M40 An interrupt is taken on an uncached load done at the head | 4 | `irq_uc` |

: Stage-5 mutants

**M28 found a bug.** In the first run it survived: nothing raised an interrupt while an uncached load was in flight. `irq_uc.s` was written for it (timer interrupts raised exactly while an uncached load is in the LSU, the window's reads counted against the loads that retire), and on the unmutated RTL it read the window twice per load. `uc_busy` covered the load in stages A and B but not the cycle after its writeback, when it is done at the head: an interrupt pending then wins over the commit, is taken on the done load, and re-executes it. `uc_busy` now holds one cycle more (`r_uc_wb`); `irq_uc` lands 128 interrupts a run on in-flight uncached loads, none of them taken on one, and M28 and M40 (which removes only the extra cycle) are both caught by it.

**M38 survives, and is near-equivalent.** amber's ready is low while it cleans, so the only cycle the term matters is one in which a clean is wanted but not yet issued while the core presents a request. fence.i never presents one then (its sequence starts only with the port idle and nothing behind it, since it is serializing); only the TB clean hook racing a store could, and no test drives that race.

M26 is caught narrowly, by the random streams and one battery image: the replay-cycle redirect it breaks needs a restore or flush in exactly the cycle a refill replays.

### gyrfalcon-A (stage 6)

| Item | Path |
|------|------|
| Build axis | `A_EXT` on both DV tops; the A cells: rv32ua and rv32ui / rv32mi again (`test_gyrfalcon_battery.py`), arch-test `rv32i_m/A` (`test_gyrfalcon_arch.py`), the A directed programs (`test_gyrfalcon_directed.py`), `a_buserr` / `a_irq` (`test_gyrfalcon_sys.py`), the stream cells `w2_a`, `w2_flush_a`, `w2_a_sys`; both recovery modes, both builds where they apply |
| Reference model | `check_atomics` (`gyrfalcon_tb.py`), run on every trace by `check_mem_side_effects`: the reservation (LR sets; SC, a trap beat and mret clear) and every SC's outcome, LR's rd, and every AMO's write = op(old, rs2), from the RVFI memory fields. spike's reservation is not the core's (it survives traps and drops every 5000 steps), so lockstep cannot check SC outcomes |
| Directed | `a_basic.s` (every AMO at its edges, rd forms, LR / SC success and failure, the reservation through a plain store and an AMO, fence / fence.i / a CSR read inside an LR / SC, the drain wait, a wrong-path AMO, younger work and a held load around an A op, cold lines, test 13's generation case; spike lockstep), `a_align.s` (misaligned LR = cause 4, SC / AMO = 6; illegal A encodings; spike lockstep), `a_resv.s` (an SC after ecall, an illegal instruction, a misaligned load or an mret fails; not on spike) |
| Cached | `a_buserr` (an LR's failed read = 5, an AMO's = 7, uncached and amber, spike lockstep), `a_irq` (timer interrupts raised while the head A unit is busy and as an LR commits, capped at 40 a run: AMO counts exact on cacheable and uncached words, uncached reads one per retired read, SCs fail behind an interrupt) |
| Streams | `stream_gen` with `a_ext`: AMOs (through x29) anywhere straight-line code goes, an LR and an `sc.w x0` of the value it read with ALU work between, bare SCs; the baseline streams are byte-identical without it |
| Events | the drain wait at the head, an A op removed on a wrong path, a load held behind an A op, younger work completing around one, a load held behind an earlier A op while a later one is in flight (`ls_a_old`), a late D\$ response to the unit (cached) |

: Stage-6 DV

Three things stage 6 changed in the test infrastructure:
- **`sb_pending` counts only commits that happen.** The write-count check adds the stores committing in the sampled cycle; on the cacheless top a `mem_wait` cycle holds the core, `sq_commit` can read 1 and nothing commits. A run that stopped on such a cycle over-counted by one (latent since stage 1; `a_resv.s` under stalls found it).
- **Gate-level A streams require only that the A ops ran** (an LR, a successful and a failed SC, an AMO): two seeds of 150 shapes did not always retire all nine AMOs or reach the cacheless drain wait; func and full require everything.
- **The aimed interrupt source is capped.** Raising an interrupt after every LR fails every SC, and the retry loop never ends (no forward progress is promised under an interrupt storm): the first `a_irq` run hung.

### Mutation (stage 6)

Each mutant ran the func regression of the A cells (every cell built with `A_EXT = 1`: 70 cells) from a clean build, with no reruns; the baseline passed all of them. The first chain was stopped when its baseline found the generation deadlock (a real bug, fixed; M65 added) and rerun from scratch.

| Mutant | Cells failed | Caught by |
|----------------------------------------------|------:|------------------------------------|
| M41 An interrupt is taken on a started A op | 4 | a_irq |
| M42 A trap keeps the reservation | 8 | a_resv (test 7) |
| M43 Mret keeps the reservation | 8 | a_resv |
| M44 An SC to any word succeeds while a reservation is held | 8 | a_basic |
| M45 The A op starts before older stores drain | 17 | a_basic, a_resv, the A streams |
| M46 Amomin compares unsigned | 21 | rv32ua, arch-test A, a_basic, the A streams |
| M47 An AMO's failed read is a load access fault | 4 | a_buserr |
| M48 A misaligned SC / AMO is a load address misaligned | 8 | a_align |
| M49 A failing SC keeps the reservation | 8 | a_basic |
| M50 The A op's rs2 is read from the wrong register | 54 | nearly every A cell |
| M51 An A op also goes to an ALU station | 54 | nearly every A cell |
| M52 The A unit presents its request again while it waits for the response | 46 | nearly every A cell (the dport and write counts) |
| M53 An AMO sets the reservation too | 8 | a_basic (test 14) |
| M54 The A op starts with the last drain's response outstanding | 9 | a_basic, a_resv, w2_a_sys |
| M55 An LR with rs2 != 0 decodes | 8 | a_align (test 5) |
| M56 A halfword-aligned A op is not misaligned | 8 | a_align |
| M57 The A unit does not wait for a late response (cached build) | 14 | a_basic, a_buserr, a_irq, w2_a_sys |
| M58 The A unit never returns to idle after a commit | 50 | nearly every A cell (hangs) |
| M59 A load is held by a younger A op (the generation ignored) | 16 | a_basic, rv32ua, the A streams (deadlock) |
| M60 Loads behind an A op are not held | 30 | rv32ua, a_basic, a_resv, a_buserr, the A streams |
| M61 A load beside the A op in its dispatch pair is not held | 12 | a_basic, the A streams |
| M62 The A unit's CDB1 claim does not stop ALU1 | 25 | rv32ua, arch-test A, a_basic, the A streams (a lost ALU1 result) |
| M63 An A op killed by a restore stays in flight | 8 | a_basic, w2_a, w2_a_sys (the next A op never dispatches) |
| M64 A second A op dispatches while one is in flight | 49 | nearly every A cell (rs2 overwritten) |
| M65 A killed A op's generation toggle is not undone (an older load can be held by a younger A op) | 4 | a_basic (test 13: deadlock) |

: Stage-6 mutants

**Two survived the first run, and both found a hole in the tests, not the RTL.** M42 (a trap keeps the reservation) passed `a_resv.s` because every handler returns through `mret`, which clears it too; test 7 now runs an SC inside the handler, before its `mret`. M53 (an AMO sets the reservation) passed because the AMO keeps the last LR's address in the mutant, and no test aimed an SC at that word after an AMO; test 14 does (LR X, SC X, AMO Y, SC X must fail). Both are caught on the rerun. M54 (start with the last drain's response outstanding), expected near-equivalent, is caught on the cached build: amber answers a drained store a cycle or more after taking it, the A unit's request goes out behind it, and the drain's response arrives while the unit waits for its own, which it takes as its read (`a_basic` test 1 reads the wrong word; one stream's write count comes up a write short). `lsu_port_idle` in the start condition is what keeps the two responses apart.

**M42's first catch did not count.** Its one failed cell was a gate stream that drew no bare SC (a coverage floor, seed-dependent); gate streams now require only that an LR and a successful SC ran. The same audit made the rare stage-4 events (`nested_older`, `dual_resolve`) gate-optional on the A cells and `nested_older` on the scalar cell: the stage-6 FULL's first run failed `w1` gate on it at seed base 93630 (0 there, 33 at func, 235 at full).

## Planned
- **Targeted formal** (after stage 6): properties in an external `formal/gyrfalcon/` harness (no assertions in the RTL), each mutation-checked: in-order commit, precision, recovery correctness in both modes, free-list conservation (every physical register in exactly one of the free list, the committed map, or an in-flight old mapping), bounded liveness of the head, SC failure and reservation granularity.
