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

# AXI4 Master Read CRC Checker

**Module:** `axi4_master_rd_crc_check.sv`
**Location:** `rtl/amba/shared/`
**Status:** Production Ready

---

## Overview

`axi4_master_rd_crc_check` is a CSR-programmed AXI4 read *master* and integrity checker for memory-controller characterization. It walks the *same* algorithmic address mix (via `dma_address_gen`) and the *same* LFSR / hash schedule as `axi4_master_wr_injector`, so each returned R beat can be compared bit-for-bit against a locally regenerated pattern. It also accumulates a CRC-32 over the *received* data, so the harness can compare `o_actual_crc` against the writer's `o_expected_crc`.

The read half of a memory-controller integrity loop has to know what it *should* receive. This block regenerates the writer's exact data locally — either from the same LFSR phase counter or from the same address hash — and compares every returned R beat against it, latching any mismatch. It also rolls the received data into a CRC-32 that equals the writer's expected CRC when, and only when, the memory returned what was written. Together those give you both a per-beat pinpoint (which beat disagreed) and a whole-run summary (the CRC compare).

**Use cases:**
- Reading back a DDR / memory controller and verifying the data written by `axi4_master_wr_injector`
- Address-pattern integrity sweeps sharing one descriptor with the write generator
- Multi-id / out-of-order read validation using hash (address-derived) expected data
- On-chip (FPGA) read checker in the DDR2 characterization harness

**Key benefit:** end-to-end integrity in one block — the per-beat compare localizes corruption while the CRC-32 gives a single comparable summary, both derived from exactly the writer's algorithm.

### Key Features

- CSR-programmed read workload with the *same descriptor shape* as the write pattern generator (one CSR word drives both)
- Fully decoupled AR and R paths — two independent `dma_address_gen` instances walk the same descriptor in parallel
- Three expected-data sources: 32-bit Fibonacci LFSR (phase counter), address-derived rotate-XOR hash (out-of-order-safe), or a fill pattern
- Compare on the R handshake itself: the hash is wiring, the beat address comes from a register, and only the bit-flip popcount is a cycle behind
- Three AR-ID generation modes: FIXED, COUNTER, LFSR
- Sticky `o_data_error` on any per-beat data mismatch, mismatch counter, and sticky `o_rresp_error` on non-OKAY R beats
- CRC-32 over the received data (`o_actual_crc`) comparable to the writer's expected CRC
- Every run-scoped result (`o_err_bits`, `o_beats_mismatched`, `o_data_error`, `o_rresp_error`, the CRC) cleared by an accepted `cfg_start`
- Optional debug FIFO capturing `(actual, expected, mismatch)` per R beat for ground-truth disagreement logging

---

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| SKID_DEPTH_AR | int | 2 | AR skid depth |
| SKID_DEPTH_R | int | 4 | R skid depth |
| AXI_ID_WIDTH | int | 8 | AXI ID width |
| AXI_ADDR_WIDTH | int | 32 | AXI address width |
| AXI_DATA_WIDTH | int | 64 | AXI data width |
| AXI_USER_WIDTH | int | 1 | AXI user width |
| LFSR_WIDTH | int | 32 | LFSR width (must match writer) |
| LFSR_SEED | logic [31:0] | 32'hDEADBEEF | LFSR seed default (must match writer) |
| LFSR_TAPS | logic [47:0] | {12'd23, 12'd3, 12'd2, 12'd1} | Maximal-length Fibonacci taps (library-table primitive set) |
| BURST_LEN_MULTIPLE | int | 1 | Sim-only guard: cfg_start errors if `cfg_burst_len % BURST_LEN_MULTIPLE != 0` (set to the DRAM burst multiple) |
| CRC_REFIN | int | 1 | CRC input reflection -- MUST match the slave-side blocks or writer-vs-slave CRC compares can never match |
| CRC_REFOUT | int | 1 | CRC output reflection (same constraint) |
| CRC_WIDTH | int | 32 | CRC width (must match writer) |
| CRC_DATA_WIDTH | int | 32 | Bits per CRC update |
| CRC_POLY | logic [CRC_WIDTH-1:0] | 32'h04C11DB7 | CRC polynomial |
| CRC_POLY_INIT | logic [CRC_WIDTH-1:0] | '1 | CRC initial value |
| CRC_XOROUT | logic [CRC_WIDTH-1:0] | '1 | CRC final XOR |
| TXN_COUNT_WIDTH | int | 16 | Width of `cfg_txn_count` |
| INDEX_WIDTH | int | 16 | `dma_address_gen` index width |
| STRIDE_WIDTH | int | 24 | `dma_address_gen` signed stride width |
| GAP_WIDTH | int | 4 | Width of `cfg_rd_gap`; 4 gives 0..15 idle cycles. `char_gen_unit` builds 11 (`gap << gap_shift`, up to 1920), the same as the writer |
| DBG_FIFO_DEPTH | int | 0 | >0 elaborates a debug FIFO capturing per-beat records; 0 ties `dbg_*` off |
| IW / AW / DW / UW | int | — | Aliases for id/addr/data/user widths |

**Note:** LFSR + CRC parameters must match `axi4_master_wr_injector` or the compare and CRC roll-up are meaningless. Internally `REPLICATION_FACTOR = (DW+31)/32` and `HSTAGES = 4` compare-pipeline stages.

---

## Ports

### Clock and Reset

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| aclk | input | 1 | AXI clock |
| aresetn | input | 1 | Active-low asynchronous reset |

### Configuration (CSR) — same shape as the write generator

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| cfg_start_addr | input | AW | Base address for `dma_address_gen` |
| cfg_addr_stride_0 | input | signed STRIDE_WIDTH | Address stride, dimension 0 |
| cfg_addr_stride_1 | input | signed STRIDE_WIDTH | Address stride, dimension 1 |
| cfg_addr_wrap_mask_0 | input | AW | Address wrap mask, dimension 0 |
| cfg_addr_wrap_mask_1 | input | AW | Address wrap mask, dimension 1 |
| cfg_burst_len | input | 8 | Beats per burst (1..255; the port is 8 bits, so 256 is not expressible -- it truncates to 0); `arlen = len − 1` |
| cfg_txn_count | input | TXN_COUNT_WIDTH | Total bursts to issue |
| cfg_axi_id | input | IW | FIXED-mode id / seed for COUNTER+LFSR modes |
| cfg_id_mode | input | 2 | AR-ID mode: 0=FIXED, 1=COUNTER, 2=LFSR |
| cfg_axi_size | input | 3 | `arsize` |
| cfg_axi_burst | input | 2 | `arburst` |
| cfg_lfsr_seed | input | LFSR_WIDTH | Seed override (0 → use param) |
| cfg_data_mode | input | 1 | 0 = phase-counter LFSR; 1 = address hash (OOO-safe) |
| cfg_hash_seed0/1/2 | input | 32 each | hash mixer seeds (one per rotate-XOR round) |
| cfg_hammer_en | input | 1 | Rowhammer pair mode: addresses alternate base / base+stride_0 per transaction |
| cfg_idx1_shift | input | 4 | Index split (TASK-049): the low k bits of the transaction index go to dimension 0, the rest to dimension 1; 0 = one-dimensional walk |
| cfg_addr_lfsr | input | 1 | Replace the transaction counter with a maximal INDEX_WIDTH-bit LFSR |
| cfg_idx1_bit | input | 1 | One-bit split (pumice TASK-060): dimension 1 is the single bit `idx1_shift` of the index, dimension 0 the index with that bit removed |
| cfg_rd_gap | input | GAP_WIDTH | Inter-burst idle cycles (0..2^GAP_WIDTH-1; 0..15 at the default width), independent of the writer's gap |
| cfg_gap_sweep | input | 1 | Gap sweep (pumice TASK-060): the gap after burst n is `cfg_rd_gap + (n mod 8)`, saturating at the port width |
| cfg_start | input | 1 | Pulse to begin the workload |
| cfg_done | output | 1 | High when all bursts complete and the compare pipeline drains |

### Telemetry

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| o_actual_crc | output | CRC_WIDTH | CRC-32 over lane 0 of every received R beat, inverted if any beat's 32-bit lanes disagree (see CRC Accumulation) |
| o_actual_crc_valid | output | 1 | High with `cfg_done` (LFSR mode) |
| o_data_error | output | 1 | Sticky on any per-beat data mismatch |
| o_rresp_error | output | 1 | Sticky on any non-OKAY R beat |
| o_beats_mismatched | output | TXN_COUNT_WIDTH | Count of mismatching R beats; cleared by an accepted `cfg_start` |
| o_err_bits | output | 32 | Popcount of mismatching bits summed over the run, saturating at all-ones; lands two cycles after the beat; cleared by an accepted `cfg_start` (before 2026-12-05 it was not, see below) |
| o_stray_beat_error | output | 1 | Sticky: an R beat arrived outside any expected transaction (drained and counted, never wedges the engine). Detection rides the FUB side of the internal skid -- the pre-2026-08-13 pin-side detect counted the stray but PARKED it in the skid, poisoning the next run's first compare |
| o_stray_beats | output | TXN_COUNT_WIDTH | Count of stray beats drained |

### M-Side AXI4 Read (out to fabric/controller)

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| m_axi_arid … m_axi_arvalid | output | — | AR channel (id, addr, len, size, burst, lock, cache, prot, qos, region, user, valid) |
| m_axi_arready | input | 1 | AR ready |
| m_axi_rid, m_axi_rdata, m_axi_rresp, m_axi_rlast, m_axi_ruser, m_axi_rvalid | input | — | R channel |
| m_axi_rready | output | 1 | R ready |

### Debug Observability (active when DBG_FIFO_DEPTH > 0)

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| dbg_valid | output | 1 | A captured record is available |
| dbg_ready | input | 1 | Bench pops a record |
| dbg_actual | output | DW | Returned data for this beat |
| dbg_expected | output | DW | Locally regenerated expected data |
| dbg_mismatch | output | 1 | This beat disagreed |

---

## Functional Description

### Block diagram

![axi4_master_rd_crc_check block diagram](../../assets/rtl-amba/graphviz/axi4_master_rd_crc_check.png)

This block is a read master; the memory under test is the bottom bar. The AR
address generator walks the programmed descriptor, and AR issue applies the
outstanding cap, the inter-burst gap and the ID mode before
`axi4_master_rd` sends each burst. R beats come back up into the beat
checker. A second address generator walks the same descriptor in lockstep so
the expected-data source (LFSR phase, address hash or fill pattern) produces
each beat's expected word. Each beat is compared, mismatches are counted and
optionally captured, and `dataint_crc` rolls up the received data.
`o_actual_crc` therefore matches the writer's `o_expected_crc` only when
the memory returned what was written.

### Workload FSM

A four-state FSM (`S_IDLE`, `S_RUN`, `S_GAP`, `S_DONE`) mirrors the write generator. `cfg_start` latches the CSR program and enters `S_RUN` (or `S_DONE` if `cfg_txn_count == 0`). `S_RUN` runs the AR and R paths concurrently; `S_GAP` inserts `cfg_rd_gap` idle cycles between bursts (pausing both AR and R together); `S_DONE` holds until re-armed. Because the config shape is identical to the writer, one harness CSR word drives both blocks.

### Decoupled AR and R Address Generation

Two independent `dma_address_gen` instances (`u_addr_gen_ar`, `u_addr_gen_r`) walk the same descriptor. The AR path issues one AR per index as fast as `arready` and the address pipeline allow; `arvalid` stays asserted from its first cycle to the last AR handshake at `cfg_rd_gap = 0`. The R path produces the current burst's base address (popped on `rlast`) so the hash-mode expected-data regen has the right anchor for the following beat. R beats are absorbed only after the AR for that burst is on the wire and the R address generator has produced the base.

Index shaping mirrors the writer exactly (`cfg_idx1_shift`, `cfg_addr_lfsr`, `cfg_idx1_bit`, hammer mode), so a reader programmed like the writer reads the halves of a one-bit-split walk in the writer's order; the address-hash data mode is the one that validates such a walk, since the order is not the memory order. `cfg_gap_sweep` makes the gap after burst n `cfg_rd_gap + (n mod 8)`, saturating at the port width, like the writer's sweep; `GAP_WIDTH` widens the gap port like the writer's, and `char_gen_unit` drives both from `gap << gap_shift`.

### Expected Data: LFSR vs Address Hash

Muxed by `cfg_data_mode`:

- **Mode 0 (LFSR):** a 32-bit Fibonacci LFSR advances on every accepted R beat — the same logic as the writer, so with the same total beat count the two streams stay phase-aligned and match bit-for-bit. Replicated across the bus for the compare.
- **Mode 1 (address hash):** each 32-bit slice is `f_addr_hash32` of the beat's bus-aligned byte address and the three hash seeds, four seeded rotate-XOR rounds identical to the writer's — a pure function of the address, so out-of-order returns still validate. A narrow beat is checked only on the lanes its address selects.
- **Mode 2 (fill):** `cfg_fill_pattern` replicated across the bus.

### Compare at the Handshake

The hash is a chain of rotations and XORs, so the expected value is available in the cycle the beat arrives and the compare happens on the R handshake: a mismatch sets `o_data_error` and increments `o_beats_mismatched` in the next cycle, and `rresp` is checked at the same beat into `o_rresp_error`. (An earlier text chained two 32-bit multiplies through a four-stage pipeline with `rdata` dragged alongside; that pipeline, its DSPs, and its drain condition are gone.)

Two registers keep the cone short at 100 MHz. The beat's byte address is not recomputed from the beat counter every beat: the first beat of a burst sits at the R address generator's base, and `r_beat_addr` holds each later beat's address, advanced by one beat on every handshake (the adder feeds the register, not the hash; without it the beat counter -> adder -> hash -> 64-bit compare path was 18 levels and the largest harness class on the Nexys A7 granite build, 2026-10-28). The per-beat XOR vector is registered before the bit-flip popcount (`r_beat_xor`, TASK-043), so `o_err_bits` lands two cycles after the beat, long before `cfg_done` can be sampled over a bus.

### CRC Accumulation

A `dataint_crc` accumulates over the **received** `rdata`: the CRC word is lane 0 (bits `[31:0]`) of every accepted R beat. In LFSR mode the writer replicates one 32-bit LFSR word across every lane and hashes that word once per beat, so lane 0 of a clean beat is the writer's CRC word and a clean run reproduces `o_expected_crc` exactly; the writer, and the writer-vs-slave interchange, are unchanged. A wrong lane-0 word changes the CRC with CRC-32 strength. The upper lanes are checked against lane 0 (the replication contract): if any beat's lanes disagree, a sticky `r_lane_split` inverts the reported CRC, so an error confined to the upper lanes still breaks the match. Inverting the result, rather than feeding another word into the CRC, keeps a clean run's value identical to the writer's. `o_actual_crc_valid` sets with `cfg_done` in LFSR mode only; hash and fill modes rely on the per-beat compare (`o_data_error`, `o_beats_mismatched`, `o_err_bits`).

**History (memory-controllers ISSUE-011, fixed 2026-12-05).** Until then the CRC hashed the regenerated *expected* stream, not `rdata`. Its value was a pure function of the seed and the beat count, so it equalled the writer's CRC on every completed run whatever came back: three gabbro write/read alignment mutants (30, 46 and 64 of 64 beats wrong) and unleveled gabbro silicon (64 of 64 wrong) all reported a CRC match. Only `o_beats_mismatched`, `o_data_error` and `o_err_bits` saw the data. The same fix made a start clear `o_err_bits`: its accumulate was the last assignment in the block and overrode the `cfg_start` clear, so `RD_GENn_ERR_BITS` grew run over run. Results read from a bitstream built before the fix should be judged on `beats_mismatched`, not the CRC, and differenced across a run for `err_bits`.

**Restart contract.** An accepted `cfg_start` (in `S_IDLE` or `S_DONE`) clears the CRC, the lane-split flag, `o_err_bits`, `o_beats_mismatched`, `o_data_error`, `o_rresp_error` and the stray-beat pair (`o_stray_beat_error`, `o_stray_beats`); the per-beat updates stand aside on that cycle so the clear wins. A stray that arrives after `cfg_done` stays visible until the next start. (Until 2026-12-05 a re-arm from `S_DONE` kept the stray pair, so one stray stuck to every later run: memory-controllers ISSUE-013.)

### AR-ID Generation

`arid` is muxed by `cfg_id_mode` exactly like the writer's `awid`: FIXED, an 8-bit COUNTER, or an 8-bit Fibonacci LFSR (taps `{7,6,5,1}`, seeded `cfg_axi_id[7:0] | 1`).

### Out-of-Order Completion — Known Limitation

Here's the part that gets everyone. The v1 LFSR mirror advances on *arrival* index, so it is only correct with a single outstanding AR, or when all ARs share one ID (AXI4 mandates in-order R per id). With multiple outstanding ARs at distinct IDs the controller may return bursts interleaved / fully OOO, which reorders R beats versus the writer's W phase and breaks both the per-beat compare and the CRC roll-up. The header documents the v2 plan (per-address hash expected function + commutative CRC roll-up). Until then, the harness CSR must keep the read block single-outstanding (or all-same-id) when the controller has OOO enabled — or use hash data mode, which is inherently OOO-safe for the per-beat compare.

### Optional Debug FIFO

When `DBG_FIFO_DEPTH > 0` a `gaxi_fifo_sync` captures `(actual, expected, mismatch)` at each compare-pipeline output so the bench can walk the exact disagreements instead of inferring from `o_data_error`. When depth is 0 the generate `else` arm ties the `dbg_*` outputs off and the FIFO is not built.

### Standard Protocol Handler

AR/R skid buffering and AXI compliance are delegated to an `axi4_master_rd` instance; the FSM/LFSR/hash/compare logic drives its FUB side and the `m_axi_*` ports pass straight out to the fabric.

---

## Timing Characteristics

| Skid parameter | Default depth |
|---|---|
| `SKID_DEPTH_AR` | 2 entries |
| `SKID_DEPTH_R` | 4 entries |

Each channel traverses one `gaxi_skid_buffer`, which registers both `rd_valid`
and its storage. The **1-cycle input-to-output latency therefore applies on
every transfer, including the unstalled case** -- there is no combinational
bypass. Depth buys backpressure absorption, not throughput; full rate is
sustained once the pipeline is primed. Legal range is 2..8 inclusive, odd
values included.

Clocking: `aclk`, reset `aresetn` (active-low asynchronous).

Both `dma_address_gen` instances are built with `INPUT_REG = 1` (three cycles
request to address) and the per-beat address comes from `r_beat_addr`: see
"Compare at the Handshake" above for the measurements behind both.

No synthesis numbers are quoted here. Frequency and area depend on the target
device and the parameters you elaborate with; run your own build.

---

## Usage Examples
```systemverilog
// Read checker paired with the write generator on a DDR2 sweep.
axi4_master_rd_crc_check #(
    .AXI_ID_WIDTH   (8),
    .AXI_ADDR_WIDTH (32),
    .AXI_DATA_WIDTH (64),
    .DBG_FIFO_DEPTH (0)
) u_rd_chk (
    .aclk    (aclk),
    .aresetn (aresetn),

    // SAME descriptor word as the write generator
    .cfg_start_addr       (csr_base_addr),
    .cfg_addr_stride_0    (csr_stride_0),
    .cfg_addr_stride_1    (24'sd0),
    .cfg_addr_wrap_mask_0 (csr_wrap_0),
    .cfg_addr_wrap_mask_1 ('0),
    .cfg_burst_len        (8'd16),
    .cfg_txn_count        (16'd1024),
    .cfg_axi_id           (8'd0),
    .cfg_id_mode          (2'd0),      // FIXED / single-outstanding-safe
    .cfg_axi_size         (3'd3),
    .cfg_axi_burst        (2'd1),
    .cfg_lfsr_seed        (32'd0),
    .cfg_data_mode        (1'b0),      // LFSR (CRC comparable to writer)
    .cfg_hash_seed0       (32'd0),
    .cfg_hash_seed1       (32'd0),
    .cfg_hash_seed2       (32'd0),
    .cfg_rd_gap           (4'd0),
    .cfg_start            (csr_start_pulse),
    .cfg_done             (rd_done),

    .o_actual_crc         (rd_actual_crc),
    .o_actual_crc_valid   (rd_actual_crc_valid),
    .o_data_error         (rd_data_error),
    .o_rresp_error        (rd_rresp_error),
    .o_beats_mismatched   (rd_beats_bad),

    // M-side AXI from the controller
    .m_axi_arid (arid), /* ... AR ... */ .m_axi_arready(arready),
    .m_axi_rid  (rid),  /* ... R  ... */ .m_axi_rready (rready),

    // Debug FIFO tied off (DBG_FIFO_DEPTH == 0)
    .dbg_valid (), .dbg_ready (1'b0),
    .dbg_actual(), .dbg_expected(), .dbg_mismatch()
);

// Clean-wire check: per-beat compare clean and CRCs agree (the CRC is
// over the received data, so it is a real second check, not a formality).
assign integrity_ok = !rd_data_error && (rd_actual_crc == wr_expected_crc);
```

---

## Design Notes

- **Mirror the writer exactly:** LFSR seed schedule, CRC config, address descriptor, and ID modes are all mirror images of `axi4_master_wr_injector` — that symmetry is what makes the CRCs and per-beat expected values comparable.
- **Per-beat compare + CRC are complementary:** the compare localizes the failing beat; the CRC gives a single-register whole-run summary. Both are provided so a failure can be both detected and pinpointed.
- **Compare pipeline aligns delayed expected with delayed rdata:** the returned data is intentionally delayed the same `HSTAGES` as the hash so the compare is apples-to-apples, and `cfg_done` waits for the pipeline to drain.
- **OOO is a real v1 limitation:** with multi-id OOO completion, use hash data mode (`cfg_data_mode = 1`) or hold the read block single-outstanding — the header spells out the v2 per-address-hash fix.
- **Debug FIFO is opt-in:** `DBG_FIFO_DEPTH > 0` adds ground-truth per-beat capture at essentially no cost when disabled.

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 1949 |
| Combinational cells | 17455 |
| Area excluding SRAMs | 2,262.20 um^2 (sequential 710.41, combinational 1,551.79) |
| Memories built from flops | 8x8 (12R2W, async read), 8x8 (12R1W, async read), 8x3 (12R1W, async read), 8x36 (1R1W), 2x70 (2R3W, async read), 4x76 (5R6W, async read) |

: axi4_master_rd_crc_check ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

### Used By
- `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_harness.sv` — on-chip read checker
- DDR2 characterization macro / harness CSR blocks under `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/`

### Uses
- **axi4_master_rd.sv** — standard AXI4 read master protocol handler (AR/R skid + compliance)
- **dma_address_gen.sv** — algorithmic address sequence generator (×2, decoupled AR/R), built with `INPUT_REG = 1`: the shaped index is registered before the multiplier, three cycles request to address (two without it); see the writer's page for the timing measurement behind it.
- **shifter_lfsr_fibonacci.sv** — expected-data LFSR and 8-bit AR-ID LFSR
- **dataint_crc.sv** — CRC-32 accumulator
- **gaxi_fifo_sync.sv** — optional debug capture FIFO

### See Also
- **axi4_master_wr_injector.sv** — the matching write-side driver (same LFSR/CRC/hash/descriptor config)
- **axi4_slave_rd_injector.sv** — the slave-side read pattern source

---

## Testing

Covered from `val/amba/` with the rest of the shared area — run everything with `make -C val/amba clean-all && make -C val/amba run-all-func-parallel`. The characterization masters carry an independent software CRC cross-check in their TBs.

---

## References

- Könemann, B., Mucha, J., Zwiehoff, G. "Built-in Test for Complex Digital Integrated Circuits." *IEEE J. Solid-State Circuits*, 15(3):315–319, June 1980. DOI: [10.1109/JSSC.1980.1051391](https://doi.org/10.1109/JSSC.1980.1051391) — the built-in-test architecture of an LFSR pattern generator paired with a signature compactor; this block plays the generator role and keeps a CRC-32 signature instead of a MISR.
- Koopman, P. "32-Bit Cyclic Redundancy Codes for Internet Applications." *Proc. Int. Conf. Dependable Systems and Networks (DSN 2002)*, pp. 459–468, 2002. DOI: [10.1109/DSN.2002.1028931](https://doi.org/10.1109/DSN.2002.1028931) — error-detection properties of the IEEE 802.3 CRC-32 polynomial (0x04C11DB7) used for the signature.
- Arm. *AMBA AXI and ACE Protocol Specification*, ARM IHI 0022, Issue H, 2020. [developer.arm.com/documentation/ihi0022/h](https://developer.arm.com/documentation/ihi0022/h), sec. A3.4.1 "Address structure" — the burst rules the issued AW/AR sequence follows.
- Roy, S. *Advanced Digital System Design*, Springer, 2024, ch. 4 "Basic Sequential Circuits", sec. 4.5 "Pseudo Noise Sequence Generator" — textbook treatment (secondary source).
- Moon, T.K. *Error Correction Coding*, 2nd ed., Wiley, 2021, ch. 4 "Cyclic Codes, Rings, and Polynomials", sec. 4.13 "Binary CRC Codes" — textbook treatment (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `Crc32InternetApplications__Koopman2002.pdf`)

### Source Code
- RTL: `rtl/amba/shared/axi4_master_rd_crc_check.sv`
- Protocol Handler: `rtl/amba/axi4/axi4_master_rd.sv`

### Documentation
- Architecture: `docs/markdown/rtl-amba/shared/README.md`
- Index: `docs/markdown/rtl-amba/index.md`
- Harness: `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/README.md`

---

**Last Updated:** 2026-07-15

---

## Navigation

- [Back to Shared Infrastructure Index](README.md)
- [Back to rtl-amba Index](../index.md)
