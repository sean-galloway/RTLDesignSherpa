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

# rv32_icache

**File:** `rtl/fub/rv32_icache.sv` (filelist `rtl/filelists/fub/rv32_icache.f`)

## Purpose

The instruction cache (peregrine PRD §4.5, P9): direct-mapped, read-only, blocking, with one AXI4 read master for refills. It carries no dirty state, no coherence and no snoop port; it is the slot a cache-ip I\$ would replace. It meets the consumer's registered-read fetch contract: the word at the PC arrives the cycle after the PC, and `stall` says when it has not.

`FETCH_W = 2` (gyrfalcon's fetch pair, added in common-rv32i TASK-004) returns the whole 8-byte-aligned pair holding `fetch_addr`, slot 0 the word at `{fetch_addr[31:3], 3'b000}`. A pair never crosses a beat (it requires `AXI_DW = 64`) or a line, so the hit test, the refill, the fault and the invalidate are those of `FETCH_W = 1`; only the word select is removed. `FETCH_W = 1` is the pre-move peregrine logic.

## Parameters

<!-- GEN:params:rv32_icache -->

| Parameter | Kind | Type | Default | Legal range | Description |
|----------------|----------|------------|--------------|--------------|------------------------------|
| `FETCH_W` | parameter | `int` | `1` | 1, or 2 with AXI_DW = 64 (\$error otherwise) | Words per fetch: 1, or 2 (the pair; requires AXI_DW = 64) |
| `SIZE_BYTES` | parameter | `int` | `4096` | power of two (\$error), >= 2 x LINE_BYTES | Capacity, a power of two |
| `LINE_BYTES` | parameter | `int` | `64` | power of two >= AXI_DW/8 (\$error), <= 256 x AXI_DW/8 | Line size, a power of two >= AXI_DW/8 |
| `AXI_DW` | parameter | `int` | `64` | 32 or 64 (\$error) | Fabric data width, 32 or 64 |
| `AXI_IW` | parameter | `int` | `4` | >= 1 | AXI id width; the I\$ always issues id 0 |
| `PC_FREE` | parameter | `bit` | `1'b0` | 0 or 1 | 0: the consumer holds while the cache stalls (peregrine); 1: its PC moves on (gyrfalcon), the read registers read at fetch_addr_next_nw every cycle |

: rv32_icache parameters

<!-- /GEN -->

The elaboration checks (`$error`) are: `SIZE_BYTES` a power of two; `LINE_BYTES` a power of two and at least one beat; `AXI_DW` 32 or 64; `FETCH_W` 1, or 2 with `AXI_DW = 64`. Two further limits are not checked: at least two sets (`SIZE_BYTES >= 2 x LINE_BYTES`, or the index is zero-width), and at most 256 beats per line (`arlen` is 8 bits).

## Ports

<!-- GEN:ports:rv32_icache -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Reset (state, valid bits, refill registers) |

: rv32_icache ports: Clock and reset

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `fetch_addr` | input | `[31:0]` | the PC (registered in the core) |
| `fetch_addr_next_nw` | input | `[31:0]` | the next PC if not held |
| `hold` | input | `1` | the core holds (mem_wait) |
| `fetch_rdata` | output | `[FETCH_W-1:0][31:0]` | Word at fetch_addr, the cycle after (FETCH_W=2: the pair, slot i = word i) |
| `fetch_fault` | output | `1` | the fetch's refill failed (TASK-005) |
| `stall` | output | `1` | fetch_rdata is not the word at fetch_addr |

: rv32_icache ports: Fetch side

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `inv_req` | input | `1` | Invalidate request (level, fence.i) |
| `inv_ack` | output | `1` | Pulses in the cycle every valid bit clears |

: rv32_icache ports: Invalidate

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `m_axi_arid` | output | `[AXI_IW-1:0]` | Read address id |
| `m_axi_araddr` | output | `[31:0]` | Read address |
| `m_axi_arlen` | output | `[7:0]` | Burst length - 1 |
| `m_axi_arsize` | output | `[2:0]` | Beat size (log2 bytes) |
| `m_axi_arburst` | output | `[1:0]` | Burst type |
| `m_axi_arvalid` | output | `1` | Read address valid |
| `m_axi_arready` | input | `1` | Read address ready |
| `m_axi_rid` | input | `[AXI_IW-1:0]` | Read data id |
| `m_axi_rdata` | input | `[AXI_DW-1:0]` | Read data beat |
| `m_axi_rresp` | input | `[1:0]` | Read response |
| `m_axi_rlast` | input | `1` | Last read beat |
| `m_axi_rvalid` | input | `1` | Read data valid |
| `m_axi_rready` | output | `1` | Read data ready |

: rv32_icache ports: AXI4 read master (refill)

<!-- /GEN -->

### Figure 2.6: rv32_icache fetch, refill and invalidate

![rv32_icache fetch, refill and invalidate](../assets/graphviz/rv32_icache.png)

## Geometry

| Quantity | Definition | At the defaults (4096, 64, `AXI_DW = 64`) |
|----------|-----------|--------------------------------------------|
| Sets | `SIZE_BYTES / LINE_BYTES` | 64 |
| Beats per line | `LINE_BYTES / (AXI_DW/8)` | 8 |
| Offset, index, tag | `PC[OFF_W-1:0]`, `PC[OFF_W +: IDX_W]`, `PC[31 -: TAG_W]` | PC[5:0], PC[11:6], PC[31:12] |
| Data RAM | `1 << (IDX_W + BEAT_W)` entries of `AXI_DW` bits, addressed `{index, beat}` | 512 x 64 |

: rv32_icache geometry

| Storage | Implementation | Reset |
|---------|----------------|-------|
| Data `r_data` | `ram_style = "block"`: one write port (refill), one synchronous read port (fetch) | None |
| Tags `r_tag` | `ram_style = "distributed"`, one per set, read into `r_tag_q` | None |
| Valid `r_valid` | One flop per set | Cleared |

: rv32_icache storage

With one beat per line (`BEATS = 1`) the beat field of the RAM address is a constant 0 bit, so half the RAM is never used.

## Hit Test and Stall

    w_hit        = (r_state == S_IDLE) & r_valid[PC index] & (r_tag_q == PC tag)
    w_fault_line = (r_state == S_FAULT) & (PC[31:OFF_W] == {r_fill_tag, r_fill_idx})
    w_inv_take   = ((r_state == S_IDLE) | (r_state == S_FAULT)) & inv_req
    w_miss_start = (r_state == S_IDLE) & ~inv_req & ~w_hit
    stall        = ~(w_hit | w_fault_line) | w_inv_take
    fetch_fault  = w_fault_line & ~w_inv_take
    inv_ack      = w_inv_take

The hit is a compare of two flops: the valid bit, and the tag read one edge earlier together with the data (`r_tag_q`, peregrine TASK-001 stage 7), which keeps the tag RAM read off the `stall -> mem_wait -> pipeline enable` path. `stall` is high whenever `fetch_rdata` is not the word at `fetch_addr`: a miss, the refill, the replay cycle and an invalidate cycle.

## Read Timing

    w_rd_pc = (r_state == S_REPLAY) ? fetch_addr : fetch_addr_next_nw
    w_rd_en = ~hold | (r_state == S_REPLAY)

The data, word-select and tag read registers read at `fetch_addr_next_nw`, the next PC as if the consumer were not held, with `~hold` as their enable. A held consumer keeps its PC and the registers keep the PC's word. The one exception is the replay cycle after a refill, which reads at `fetch_addr` unconditionally, because the refill wrote the RAM while the output was held. So `hold` reaches the RAMs only as an enable, never through the address. The tag is written with the last beat; its read happens only while the consumer is not held or in the replay cycle, after the write, never in the last beat's own cycle.

`PC_FREE = 1` (gyrfalcon, its TASK-001 stage 5) is for a consumer that is not held while the cache stalls: its PC keeps `fetch_addr` when it takes nothing and moves on a redirect, so the PC after an edge is always `fetch_addr_next_nw`, and `hold` is its own core-wide hold (tied low in `gyrfalcon_top`). The read registers then read at `fetch_addr_next_nw` in every unheld cycle, the replay included:

    w_rd_pc = hold ? fetch_addr : fetch_addr_next_nw
    w_rd_en = 1

If the PC moves during the replay, the next hit test is against the new PC's tag and data, not the refilled line's (with the replay re-reading `fetch_addr`, a PC that moved in that cycle would be compared against the wrong set's tag). A read in the last beat's cycle returns the old tag and is replaced by the replay's. `PC_FREE = 0`, the default, is the logic above, unchanged.

`fetch_rdata` at `FETCH_W = 1` is the 32-bit lane `r_rd_wsel` of the registered beat, where `r_rd_wsel = w_rd_pc[2 +: WSEL_W]` is registered with it (no select at `AXI_DW = 32`). At `FETCH_W = 2` it is the whole 64-bit beat and PC bit 2 is not read.

## Refill Sequencer

| State | Does | Leaves when | To |
|-------|------|-------------|----|
| `S_IDLE` | Hit test; on `w_miss_start` latch the PC's index and tag into `r_fill_idx` / `r_fill_tag`, beat counter and error flag to 0 | `w_miss_start` | `S_AR` |
| `S_AR` | `arvalid` with `araddr = {tag, index, 0}`, `arlen = BEATS - 1`, `arsize = log2(AXI_DW/8)`, INCR, id 0 | `arready` | `S_FILL` |
| `S_FILL` | `rready`; each beat written to `{r_fill_idx, r_fill_beat}`; `rresp[1]` of any beat sets `r_fill_err` | The beat with `rlast` | `S_FAULT` if any beat failed (`r_fill_err \| rresp[1]`), else `S_REPLAY` |
| `S_REPLAY` | Re-read the PC's word (`w_rd_pc = fetch_addr`) | Always, one cycle | `S_IDLE` |
| `S_FAULT` | `fetch_fault` with `stall` low for every fetch in the failed line | `inv_req`, or the PC outside the failed line | `S_IDLE` |

: rv32_icache refill states

- The burst starts at the line's first beat; there is no critical-word-first.
- The last beat writes the tag and sets valid for a good refill. A **failed** refill (peregrine TASK-005) clears the set's valid bit instead: its beats have already overwritten whatever line the set held.
- `rid` is not read (one burst at a time), and neither is `rresp[0]`.
- `rlast` is trusted: the sequencer does not count beats against `arlen`.

### Fetch fault

In `S_FAULT`, any fetch from the failed line sees `fetch_fault = 1` and `stall = 0`, held or not, so the consumer takes the faulted fetch into its pipeline whenever it is ready, and a sequential fetch behind it in the same line faults without another refill. `fetch_rdata` is not meaningful with `fetch_fault`; the consumer discards it. The first fetch outside the line costs one stall cycle and returns to `S_IDLE`; a later fetch from the line refills it again. The fault is a property of that one refill.

### Invalidate

`inv_req` is a level, taken in `S_IDLE` or `S_FAULT`, never during a refill or the replay. The cycle it is taken clears every valid bit and pulses `inv_ack`, holds `stall` high, and wins over a miss starting in the same cycle. An invalidate is taken in `S_FAULT` because a `fence.i` may follow a faulted fetch that is already in the pipeline. `peregrine_top` raises it as the second step of `fence.i` (after the D\$ clean).

## Consumers

- peregrine (`peregrine_top`): `FETCH_W = 1`, `PC_FREE = 0`, `SIZE_BYTES = ICACHE_BYTES` (4096), `LINE_BYTES = ICACHE_LINE` (64), `AXI_DW` (64), `AXI_IW` (4); `fetch_addr` / `fetch_addr_next_nw` from the core's `imem_addr` / `imem_addr_next_nw`, `hold = mem_wait`; the AXI read master is `rv32_axi4_arb` port 0, and its write channels are tied off by the top.
- gyrfalcon (`gyrfalcon_top`, stage 5): `FETCH_W = 2`, `PC_FREE = 1`, the same geometry and fabric port; `fetch_addr_next_nw` is the core's `imem_addr_next` (the PC after the edge, redirects included), `hold` tied low.

## Verification

- `peregrine-rv32im/dv/tests/test_rv32_icache.py` (4096 B, 64 B lines, `AXI_DW = 64`; `FETCH_W` 1 and 2): directed phases with an exact AR-burst count each (cold sweep, warm sweep, a conflict pair, invalidate, a miss on each line's last word, an invalidate during a refill, and the fetch-fault cases: a DECERR line, a failed refill over a valid line, one SLVERR beat, an invalidate while a faulted line is fetched), then a random phase over a 16 KiB working set with a slow memory and random invalidates, every fetched word checked against the memory model.
- In context, `PC_FREE = 1`: every gyrfalcon suite on `gyrfalcon_sys_tb_top` (the batteries, riscv-arch-test, the directed programs, the random streams, the predictor streams and the cached-only programs), where restores and flushes move the PC while the I$ refills; the stage-5 mutation run includes the replay reading `fetch_addr` (gyrfalcon MAS Chapter 5).
- In context: peregrine's system tests on `peregrine_sys_tb_top` (rv32ui, rv32um, rv32mi, the interrupt and `fence.i` programs), `test_peregrine_buserr` (instruction access faults), and `formal/peregrine/top_props`, whose `ap_i_fetch_word` proves that an instruction retiring from any address X is the word the fabric holds at X, against a fabric with free RRESP and valid timing (the I$ shrunk to 64 B with 16 B lines for the solver).
- Contracts workbook: the stall / fault / invalidate / miss table and the `S_FILL` exit.

---

**Last Updated:** 2026-11-29
