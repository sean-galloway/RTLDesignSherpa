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

# Formal Properties

`formal/basalt/basalt_top/`, SymbiYosys through the house sv2v flatten, at `SETS` 16 (`CACHE_KB` 2, `WAYS` 2), `MSHR_COUNT` 2, `VICTIM_DEPTH` 1, `WR_SLOTS` 3, `RD_INFLIGHT` 3, `SLOT_PICK_T` 2, `AXI_ID_WIDTH` 2, `USE_MONITOR` 0. Properties live in the harness, never in the RTL; the harness sees internals through yosys `expose` after a flatten. Every property group is proven unbounded: k-induction with asserted, mutation-checked helper invariants (`ap_inv_*`), or abc pdr. T1 data integrity is not proven formally (Micro Architect, 2026-12-05); it is validated by focused FPGA tests if needed. The harness is written for any slot count: the Makefile's `FWS` sets the flat's `WR_SLOTS` and the harness's slot count together (default 3, the Genesys2 rig's build), and every per-slot property loops over the slots in age order from the oldest write. `WR_SLOTS` 3 is the proven build below; `WR_SLOTS` 2 reruns clean with `FWS=2` (every prove group, both cold tasks and `init`). `WR_SLOTS` 4 is not run formally; it is covered by simulation (the five multi-slot FUNC cells) and the Genesys2 board. `r_c_ovws_ws` is per slot since TASK-003; `ap_inv_lkc` checks every other owning slot's bit and that the looked-up slot's own bit is 0, and a mutant that leaves the own bit set fails it.

## Environment

- **Data model.** A symbolic tracked byte address `A` (anyconst) and three one-byte shadows of it. `mem_a` is memory's byte, overwritten by a memory W beat that strobes `A`. `up_a` is what an upstream read of `A` must return: memory's initial byte at start (the cache starts empty), then the strobed byte of each upstream write to `A` once its `BRESP` is OKAY. An erroring write to `A` makes `up_a` unknown until the next OKAY write that strobes it. A read beat is checked only when no upstream write to `A`'s line was in flight between the read's AR and the beat, since AXI does not order a read against a write it overlaps.
- **Upstream master.** Legal AXI4 below 4 KB (16 sets on tags 0 to 3, so three lines can compete for a 2-way set): `AxLEN` at most 15 (the AXI4 limit for WRAP and FIXED, INCR held to it as well), `AxSIZE` at most 3, no reserved burst, WRAP of 2, 4, 8 or 16 beats and aligned, INCR inside the 4 KB page. W beats only for an accepted AW, with WLAST on the AW's last beat and strobes only inside the beat's lanes. Valid is sticky and payload stable. `s_axi_rready` and `s_axi_bready` are free.
- **No line window.** A first run held every burst to two sets and `AxLEN` to 7 to save solver time. It reached the same depths, within two steps, and could not show a pass read longer than 8 beats, so the environment is the full space above.
- **Memory.** Legal AXI4 slave: R only for an outstanding ARID, RLAST on the burst's last beat; WREADY only once the beat's AW is accepted (a legal slave choice); B only after the AW's last W beat; no EXOKAY; `A`'s byte returned from `mem_a` whenever no memory write of `A`'s line is in flight. All ready signals are free, and SLVERR / DECERR are allowed on R and B.
- **Warm start.** The `p_*` and `cover` tasks start with the reset sweep done: `r_init_done` resets to 1 and every tag entry starts invalid. The `init` task proves on the unmodified reset that the sweep leaves exactly that tag state (BMC, depth 22, covering the sweep's 19 cycles), and `prove_cold` / `cover_cold` run the unmodified reset, where requests can also arrive during the sweep.

## Properties

| Property | States |
|---|---|
| `ap_t2_dirty` | while a dirty copy of `A`'s line that left the array is not yet written back, the victim entry holds the line |
| `ap_t2_rsv` | a dirty copy of `A`'s line leaves the array only with a victim reservation of that line in the same cycle |
| `ap_vict_err` | a drain answered with an error is counted once (`VICT_ERR`), an OKAY drain never |
| `ap_t3_order` | the beats of a read return in order and whole behind the same-ID reads ahead of it (RLAST on its last beat) |
| `ap_t5_mm`, `ap_t5_mv` | two MSHRs never hold `A`'s line together, nor an MSHR and the victim entry |
| `ap_t5_wsrs` | a write slot's and the read slot's ranges never both cover `A`'s line |
| `ap_t5_ww` | no two write slots' ranges both cover `A`'s line (ISSUE-005) |
| `ap_t5_alloc` | an allocation of `A`'s line starts only when no MSHR, victim entry, read-slot range or write-slot range (other than the allocating slot's own) holds it |
| `ap_dev_endpoint` | a pass access (ARID `MSHR_COUNT` or AWID `VICTIM_DEPTH`) touching `A`'s line reaches memory only when no way, MSHR or victim entry holds the line |
| `ap_fence` | no array write to a `{set, way}` while a hit job naming it has not finished its array read |
| `ap_fill_after_vic` | a fill never writes a way whose victim has not been copied out |
| `ap_fill_ar_after_vic` | a fill AR is never issued before its victim is copied |
| `ap_wr_after_vic` | a write slot's array write into an uncopied victim's `{set, way}` rewrites only a beat the copy-out has already read through port B (TASK-004: the write follows the copy-out beat by beat) |
| `ap_mem_r_why` | behind the R skid, a fill beat waits only while the write slot holds the array write port |
| `ap_mem_r_free` | at the port, a fill beat waits at most `FILL_BEATS` (8) consecutive cycles, except while a pass read longer than 8 beats holds memory R: from its AR until its last beat leaves the R skid (the recorded v1 limit, MAS 2.8; `cp_long_pass_hold` shows it) |
| `ap_park_ovt` | an eligible read-table entry is passed by other read-table picks at most `(SLOT_PICK_T + 1)(RD_INFLIGHT - 1)` = 6 times |
| protocol | memory ARIDs and AWIDs in range and one outstanding per ID; at most two upstream writes at a time (`ap_one_write` keeps its name); B in AW order, only after the write's last W beat, with its AWID; R only for an outstanding ID; no EXOKAY on R or B; R, B, memory AR, AW and W payloads stable until taken |

: Table 5.2: Formal properties

T1 and T4 (a read returns the bytes last written; after `BRESP` the array or an owner holds them) are not proven formally. The data invariants on a tracked byte run through the data array, the victim RAM, both R skids, the response table's buffers and the W buffer, about 17 Kbit of RAM; six k-induction attempts did not converge, and the last bounded result (2026-12-03) was clean through step 24 in the full environment and 27 in a narrowed one. They are validated by focused FPGA tests if needed. `ap_t2_*` still hold a dirty line from the array to memory. T5 is narrower than "one owner of any kind": a slot's range is a claim taken at TAKE_EP before its walk, an MSHR or victim entry can sit inside it, and the walk waits on each; `ap_t5_alloc` and `ap_dev_endpoint` hold the two ends of that.

The MSHR, victim and write-response time bounds are proven in a separate harness, `formal/basalt/basalt_top_bounds` (ISSUE-001, closed 2026-12-18), at `WR_SLOTS` 3. It adds a fair environment: upstream reads of at most 8 beats; upstream W and B, and memory AR, AW, W, R and B, never held off more than one cycle in a row. Under it, k-induction proves:

- an MSHR is busy fewer than 626 cycles in a row;
- the victim entry fewer than 206;
- the read slot fewer than 6778;
- a queued hit job is done within 26;
- every write's `BRESP` comes within N = 5,467,636 cycles of its `WLAST`.

N is the oldest write's service bound T1 = 1,822,546, times the three write slots, minus 2. T1 is the sum of the write's per-stage bounds, and each wait round in them is charged the slowest owner's 6778 cycles. N is therefore loose: it proves that a finite bound exists, not a latency. The owner bounds are proven first (task `b_own`, which assumes none of the write lemmas). The write lemmas then assume exactly those values. The derivation, each task's run time, and the mutants that fail it are in the `.sby` header.

## Tasks and results

One run of every prove target at `WR_SLOTS` 3 after TASK-005 (2026-12-08, flat md5 41e26be7, harness md5 6c2eb7b4), each on freshly cleaned task directories; every one exits 0. The two cover tasks ran in the final run (one-day box), alongside the mutant BMCs below. k-induction is smtbmc bitwuzla at depth 4 (base case 0..3 plus a 4-step induction step); abc pdr is IC3. "PROVED" is unbounded. The unbounded tasks drop the memory read-data assumption, a wider environment, since no remaining property reads data.

| Task | Properties | Environment | Result |
|---|---|---|---|
| `init` | `ap_init_invalid` | cold | PASS, depth 22 (18 s) |
| `p_proto` | protocol (14) | warm | PROVED, k-induction (554 s) |
| `p_proto_exokay` | `ap_no_exokay` | warm | PROVED, abc pdr (358 s) |
| `p_t2` | `ap_t2_dirty`, `ap_t2_rsv` | warm | PROVED, k-induction (492 s) |
| `p_verr` | `ap_vict_err` | warm | PROVED, k-induction (573 s) |
| `p_t3` | `ap_t3_order` | warm | PROVED, k-induction (540 s) |
| `p_t5` | `ap_t5_*` (4) | warm | PROVED, k-induction (553 s) |
| `p_dev` | `ap_dev_endpoint` | warm | PROVED, k-induction (561 s) |
| `p_fence` | `ap_fence`, `ap_fill_after_vic`, `ap_fill_ar_after_vic`, `ap_wr_after_vic` | warm | PROVED, k-induction (512 s) |
| `p_memr` | `ap_mem_r_why`, `ap_mem_r_free` | warm | PROVED, k-induction (523 s) |
| `p_park` | `ap_park_ovt` | warm | PROVED, k-induction (530 s) |
| `prove_cold` | every property but `ap_no_exokay` (55 asserts with helpers) | cold | PROVED, k-induction (472 s) |
| `prove_cold_exokay` | `ap_no_exokay`, helper `ap_inv_resp` | cold | PROVED, k-induction (471 s) |
| `cover` | 28 covers | warm | all reached; the deepest at step 44 (14032 s) |
| `cover_cold` | 28 covers | cold | all reached within depth 64; the deepest at step 59 (1592 s) |

: Table 5.3: Formal results

`ap_fill_ar_after_vic` is stated to the MSHR contract (MAS 2.4): a fill's AR waits for its own victim's copy. A first form, "no victim job busy and uncopied at AR time", was reachable-false: the one victim entry can be re-reserved by another set's dirty line after this fill's victim was copied. That form was stricter than the contract, not an RTL fault.

`ap_inv_resp` (no response-table buffer or upstream R skid beat holds EXOKAY) is the helper that closes `ap_no_exokay` from reset; the `MRAM_X` define maps the table's buffer to flops so the helper can name it.

TASK-004 adds `ap_wr_after_vic` (with the helper `ap_inv_vce` and a ghost mask of the beats the copy-out has read) and the cover `cp_wr_follow` (a write into a line whose copy-out is still running; warm step 25). The run before TASK-004 (2026-12-07, flat 95d17942, harness cfa199eb) proved every group in 355 to 498 s and reached 27 of 27 covers in both tasks (warm deepest step 44, 3707 s; cold 1033 s). The warm `cover` ran alongside `cover_cold` and a mutant BMC this time; it is the one target without a clean result, and every cover it missed is reached cold.

TASK-005 (a fill's AR leaves the cycle after its verdict) adds no property: the fill properties (`ap_fill_after_vic`, `ap_fill_ar_after_vic`, `ap_fence`) already state what the new allocation term `w_m_vd0` must keep. The group times above are 25 to 50 percent longer than TASK-004's, run on a loaded machine. Two mutants of the term: dropping its dirty-victim half fails `p_fence`'s induction on the helper `ap_inv_fen`; dropping its fence half fails every warm group's induction on the same helper. With a one-day box, `p_fence_bmc` kills both: the first fails `ap_fill_ar_after_vic` at step 25 (a fill's AR leaves before its dirty victim is copied), the second fails `ap_fence` at step 27. At the simulation memory latencies the fill's data returns after the victim copy, so the func regression passes every data check on both mutants; formal is the only gate on this term.

The two-slot run before TASK-003 (2026-12-05, flat 3f40dca2) proved every group in 81 to 126 s; the third slot costs about four times that per group. A slot mutant at `WR_SLOTS` 3 (slot 2 never seen as overlapping in `r_c_ovws_ws`) fails `ap_t5_ww` in `p_t5_bmc` at step 18 and `ap_inv_lkc` in `p_t5`'s induction, so the third slot's checks are not vacuous.

The bounded tasks (`p_*_bmc`, `prove_cold_bmc`) stay in the `.sby` as a trace tool, outside `make all`; every group they bound is proven above.

Covers: every write slot owned at once (`cp_ws_all`), the slot pointers wrapping past the last slot (`cp_ws_wrap`), every verdict on both slots (HIT, ALLOC, PASS, TAKE_EP, WAIT, walk clean, walk dirty, walk next), a tracked read beat of `A`, both B channels, an errored fill, a drain error, a fill stalled by the write port, a dirty copy of `A`'s line in the victim entry, a Device access to `A`'s line, a full read table, a fallback victim choice, an entry passed the full `ap_park_ovt` bound, and a fill held more than 8 cycles behind a long pass read (`cp_long_pass_hold`).

## Mutants

Every property was checked against a mutant of the flat (the RTL tree is never edited), with every other assertion removed so the kill is the target's own. All are killed:

| Property | Mutant | Environment | Fails at step |
|---|---|---|---|
| `ap_t2_dirty` | the victim entry freed when its copy completes, not at memory's B | window, narrow | 35 |
| `ap_t2_rsv` | no victim reservation for an allocation that evicts a dirty line | window | 23 |
| `ap_vict_err` | every drain counted as an error | window, depth 52 | 46 |
| `ap_t3_order` | a second read on a busy ID admitted to the read table | window | 17 |
| `ap_t5_mm` | MSHRs dropped from the lookup's owner check | window | 18 |
| `ap_t5_alloc` | MSHRs dropped from the lookup's owner check | window | 17 |
| `ap_t5_mv` | the victim entry dropped from the owner check | window | 30 |
| `ap_t5_wsrs` | a read end point no longer waits on an overlapping write slot | window | 8 |
| `ap_t5_ww` | the write slots dropped from the lookup's owner check (ISSUE-005) | window | 10 |
| `ap_t5_alloc` | the write slots dropped from the lookup's owner check (ISSUE-005) | window | 9 |
| `ap_dev_endpoint` | the read slot skips its walk (TAKE_EP straight to issue) | window | 13 |
| `ap_dev_endpoint` | a walk passes a dirty line without evicting it | window, narrow | 30 |
| `ap_fence` | the write slot's array write ignores the fence | window, narrow | 28 |
| `ap_fill_after_vic` | a fill AR issued without waiting for its victim | window | 28 |
| `ap_fill_ar_after_vic` | a fill AR issued without waiting for its victim | window | 26 |
| `ap_fill_ar_after_vic` | the allocation-time `vd` ignores a dirty victim (TASK-005) | full (`p_fence_bmc`) | 25 |
| `ap_fence` | the allocation-time `vd` ignores the fence (TASK-005) | full (`p_fence_bmc`) | 27 |
| `ap_wr_after_vic` | the write's per-beat gate on the copy-out removed (TASK-004) | full (`p_fence_bmc`) | 24 |
| `ap_wr_after_vic` | the gate off by one (a beat written in the cycle the copy-out reads it) | full (`p_fence_bmc`) | 24 |
| `ap_mem_r_why` | a fill beat held during every lookup's second cycle | window | 13 |
| `ap_mem_r_free` | fill beats held for the whole time the write slot is in W_ARR | window | 26 |
| `ap_park_ovt` | the read-table pick always takes the lowest entry | window | 30 |
| `ap_init_invalid` | the reset sweep stops one set early | cold (init) | 18 |
| `ap_mem_arid` | the pass read issued on ARID 3 | window | 10 |
| `ap_mem_ar_one` | an MSHR's fill AR reissued while it is outstanding | window | 13 |
| `ap_mem_awid` | the pass write issued on AWID 2 | window | 9 |
| `ap_mem_aw_one` | the sequencer holds AWVALID through its W beats | window | 10 |
| `ap_one_write` | AWREADY high whatever the next slot's state (ISSUE-005) | window | 5 |
| `ap_b_after_w` | BVALID also high in the oldest slot's W_LOOK (ISSUE-005) | window | 4 |
| `ap_bid` | BID taken from the younger slot (ISSUE-005) | window | 13 |
| `ap_rid_out` | RID with bit 0 flipped | window | 14 |
| `ap_no_exokay` | BRESP with bit 0 forced | window | 13 |
| `ap_no_exokay` | memory's SLVERR on R passed up as EXOKAY | cold, k-induction | 16 |
| `ap_inv_resp` | memory's SLVERR on R passed up as EXOKAY | cold, k-induction | 14 |
| `ap_inv_resp` | memory's SLVERR on B passed up as EXOKAY | cold, k-induction | 13 |
| `ap_r_stable` | skid payload bit 0 flips when a beat arrives behind a waiting head | window | 15 |
| `ap_b_stable` | BRESP bit 0 follows the lookup cycle | window | 14 |
| `ap_mar_stable` | skid payload flips when the skid holds two entries | window | 13 |
| `ap_maw_stable` | skid payload flips when the skid holds two entries | window | 35 |
| `ap_mw_stable` | skid payload flips when the skid holds two entries | window | 12 |

: Table 5.4: Mutants

The mutants ran on the first run's environment, every burst inside two sets with `AxLEN` at most 7 ("window"); "narrow" adds one upstream ID, full-width beats and OKAY-only memory. A kill in any sound sub-environment shows the property catches the fault; the full-environment tasks above remain the proofs. One mutant was not killed within its budget, and its property has another mutant that is: the write port's fill-priority counter removed (`ap_mem_r_free`; equivalent there, since a write piece is at most one line, 8 beats, which the bound already allows). Every `ap_inv_*` helper was mutation-checked the same way before it was used.
