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

# Caches, Fabric and CLINT (Stage 5)

**Built (stage 5).** PRD §4.5, §4.7, G15, G16. `rtl/top/gyrfalcon_top.sv` (new: the cached build), `rtl/top/gyrfalcon_core.sv` (fetch, the data port, commit), `gyrfalcon_lsu` (the data port), and common-rv32i's `rv32_icache` (a new `PC_FREE` parameter). `CACHE_EN = 1` is the core inside `gyrfalcon_top`; `CACHE_EN = 0` is the cacheless build, unchanged.

## Decisions at review

The Micro Architect's direction (2026-11-29): "follow the choices leading to the best performance."

- **Stalls are per port, not global.** peregrine's cached build holds the whole core (`mem_wait`) on an I\$ or D\$ wait. An out-of-order core exists to overlap work, so here fetch waits on the I\$ while the machine runs on what it holds, and the LSU waits on amber while the ALUs, the other stations and commit continue. `mem_wait` stays an input for the cacheless DV top and is tied low in `gyrfalcon_top`.
- **A store's bus error is imprecise (option a).** A store drains after it commits, so an error on its drain arrives when it and younger instructions have retired. It is reported like amber's failed write-back: platform interrupt 16 with `mbuserr`. Option (b), probing each store's line at execute, costs a D\$ access per store and was rejected.

## gyrfalcon_top

The core plus `rv32_icache` (`FETCH_W = 2`, `AXI_DW = 64`, `PC_FREE = 1`), amber (blocking, MESI with the snoop port tied idle, 1-cycle hit, `MAINT_EN`, `READ_FILL_E`, `BUS_ERR_EN`), `rv32_uc_axi`, `rv32_clint` and `rv32_axi4_arb`, behind one AXI4 master. The interface and the address map are peregrine_top's, so the system glue serves both cores: the CLINT at `0x0200_xxxx`, the uncached window `(addr & UC_MASK) == UC_BASE` (default `0x1000_0000`-`0x1FFF_FFFF`; the CLINT decode wins), the rest amber. Port and parameter tables: HAS Chapter 4.

The wrapper itself holds no core: it decodes the target, routes the valid / ready and the response, and places the 32-bit word on amber's 64-bit beat (no width converter). One access is in flight (`r_outstanding`); a response reaches the core only while one is, so amber's answer to a clean never does.

## Fetch

- **The I\$ stall stops the fetch buffer filling.** `w_f_avail` is 0 while `imem_stall` is high, and the take is 0 with one slot free as well. Stage 4's take assumed a pair was always there and took one word whenever exactly one slot was free; on the cached build that buffered a word the I\$ had not delivered (rv32ui `add` took an illegal-instruction trap on a zero word, the first cached run). Dispatch, execute and commit continue on what is in flight.
- **The PC moves while the I\$ stalls.** A restore, a flush or a decode redirect still steers `r_pc`. peregrine's I\$ assumed a held core: its replay cycle re-read the PC unconditionally, so a PC that moved in that cycle would be hit-tested against the wrong set's tag. `rv32_icache` gained `PC_FREE` (default 0, peregrine's logic exactly): with 1, the read registers read at `fetch_addr_next_nw` (the core's `imem_addr_next`, the PC after the edge) every cycle, the replay included, and `hold` is tied low.
- **A fetch fault** (an I\$ refill answered SLVERR / DECERR) delivers one word, zero, marked `r_fb_flt`; it is not followed by a prediction, and dispatch completes it as `EXC_IFAULT` (mcause 1, mtval the PC), taken at the head.

## The data port (gyrfalcon_lsu)

- **One access in flight, and a request is never withdrawn.** `r_out` marks an accepted access until its response; `r_req_v` is a one-entry skid holding a request the port did not take, which it keeps presenting unchanged. A new request (stage A's load, else a drain) goes only when the skid is empty and the port is free or freeing (`w_can_issue`).
- **Stage A holds** a load that cannot move: B is busy, or the port is. While it holds, the LS station does not select (`ls_elig` and `w_a_hold`), and the held load claims no CDB1 slot, so ALU1 keeps selecting.
- **Stage B waits** on a late response. A hit writes back in B's first cycle on the claim A made. A miss's response is captured (`r_b_have`) and B claims CDB1 for the next cycle (`w_claim_b`) and writes then. An error response completes the load with `EXC_LFAULT` and no register write.
- **A drain** issues when stage A holds no load and the port can take it; the entry leaves the buffer as it issues, and one access in flight orders it ahead of any later load.
- **The cacheless build** ties `dreq_ready` high and answers every request the next cycle. Then nothing holds, every new term reduces to stage 4's, and the cycle counts are stage 4's exactly (checked: every `SEED = 2026` stream cell and the predictor-stream total unchanged).

## Uncached window

A load whose address is in the window (and not the CLINT, whose reads have no side effects) issues only as the ROB head with every committed store drained (`w_uc_ok`). Before that it replays and waits (`r_ucw`, with the entry's ROB index) until it is the head; it never forwards. A store to the window drains after it commits, like any store. The core takes no interrupt while an uncached load is in stage A or B, or in the cycle after it writes back (`lsu_uc_busy`, `r_uc_wb`): it is the head, its read cannot be undone, and in that last cycle it is done and commits. The extra cycle was found by the mutation run (Chapter 5): without it, an interrupt pending as the load completed was taken on the done load, which re-executed and read the window twice.

## fence.i

At the head, once every committed store has drained and been answered (`sq_drained` and `lsu_port_idle`), the core raises `fencei_req`. The wrapper cleans amber (clean-all, issued with nothing in flight), then invalidates the I\$, then raises `fencei_done`; fence.i commits and fetch restarts at `pc + 4` (peregrine's P10 order). No interrupt is taken while `fencei_req` is up. While a clean is wanted (fence.i, or the TB hook) the wrapper takes no core request, which waits in the LSU's skid.

## Bus errors

| Source | Report |
|--------|--------|
| I\$ refill | Instruction access fault, precise (mcause 1, mtval the PC) |
| Load (amber fill, uncached port) | Load access fault, precise (mcause 5, mtval the byte address) |
| Store drain (amber write-allocate fill, uncached port) | Imprecise: platform interrupt 16, `mbuserr` = the word address (the review's option a) |
| amber dirty write-back | Imprecise: platform interrupt 16, `mbuserr` = the line address (peregrine TASK-005) |

: Bus-error reports

The wrapper's store-error sticky and amber's are merged into one report: amber's address when both are set, overflow when a second error arrives before the clear, both cleared by a write to `mbuserr`.

## Verification

- **Every suite on both builds.** The battery, the directed programs, the M stress and latency test, and riscv-arch-test each gain a `sys` build axis (`gyrfalcon_sys_tb_top`: `gyrfalcon_top` on peregrine's behavioral AXI4 memory, same ports as the cacheless top). The random streams gain the cells `w2_sys` and `w2_flush_sys`; the predictor suite gains `ckpt_sys`. Their architectural traces must equal the cacheless cells'.
- **The cached-only programs** (`test_gyrfalcon_sys.py`), in both recovery modes, with and without random memory stalls:
  - peregrine's `clint_basic` (the CLINT's interrupts, fence.i over a store to .text), `irq_basic` (masking, priority, precise interrupts), `irq_lock` (interrupts aimed at a request waiting on the memory), `smc_basic` (code written through the write-back D\$), `io_basic` (the uncached window) and `buserr_wb`;
  - `buserr_sync_g` (precise load and fetch faults, spike lockstep), `buserr_store` (store errors as interrupt 16) and `irq_uc` (interrupts aimed at in-flight uncached loads), gyrfalcon's;
  - an rv32ui soak under random memory stalls.
- **Checks on every cached run**, beyond the trace rules and the write count: the D-side request contract (a request presented and not taken stays presented, unchanged) and the uncached-read count (every read the window took belongs to a retired load or a load fault there).
- Sixteen planted bugs in the new logic (Chapter 5).

## Results

- **Gate:** FULL from a clean build, 264/264 with no reruns (88 tests at gate, func and full): every suite on both builds and both recovery modes, the cached-only programs, seven stream cells and the five-build predictor suite. peregrine's I\$ unit test and cached and bus-error suites pass unchanged at full (36/36).
- **Stage 4 unchanged:** the cacheless build reproduces every stage-4 cycle count on `SEED = 2026` (every stream cell, and the predictor-stream total 113,040).
- **Retire-trace equivalence:** the seven stream cells, the cached two among them, retire identical architectural traces on the 40 seeds; the predictor suite's five builds, `ckpt_sys` among them, retire identical traces on every program.
- **Mutation:** fourteen of sixteen planted bugs caught on the first run; M28's survival exposed the uncached-interrupt bug above, fixed and then caught (with M40) by `irq_uc`; M38 survives as near-equivalent (Chapter 5).
- **Cycles:** on the random streams the cached build takes 382,707 cycles (IPC 0.369) against the cacheless build's 268,843 (0.525), and 416,049 under `FLUSH_RESTART`. Every seed starts from reset with cold caches, so the difference is I\$ refills and amber misses at the AXI4 memory model's latency, not steady state: on peregrine's predictor streams, warm loops, `ckpt_sys` totals 113,896 against 113,040 (0.8% more), and its loops are within a few cycles of the cacheless build.
- **Clock** (G22, out of context, xc7a100t-1, 0.2 ns uncertainty): `gyrfalcon_top` routes at 32.23 ns (WNS -18.900 against 13.333 ns, 31.0 MHz), 57,674 LUTs, 19,437 FFs, nine RAMB36 (amber and the I\$), four DSPs. The core alone routed at 25.05-26.07 ns at stage 4; that figure was not re-measured here, and the path below is in the LSU, so the stage-5 core carries it too (30 to 32 MHz, measured 2026-12-02, HAS Chapter 5). The new worst path is the per-port stall's: stage A's address add, the store-buffer search and the load's outcome, the move / hold decision, the LS station's eligibility and its oldest-first select, into the issue-sequence stamp (`r_iss`, G19): 45 levels, 76% route. G22 reports and does not chase; the structural fix is a register between the LS station and stage A, so the select stops waiting on A's verdict (a follow-up, not built). The routed build predates the one-flop `r_uc_wb` fix, which is not on that path.
