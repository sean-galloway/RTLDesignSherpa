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

# AXI Master Write Splitter

**Module:** `axi_master_wr_splitter.sv`
**Location:** `rtl/amba/shared/`
**Status:** Production Ready

---

## Overview

The write half of the splitter pair earns its keep. Splitting a boundary-crossing read is mostly bookkeeping — the responses flow back upstream as they arrive. Splitting a write is harder: the downstream slave returns one B-channel response per split, but the upstream master issued exactly one transaction and expects exactly one response. This module detects the crossing, splits the transaction, keeps the AW and W channels synchronized while it does it, and folds N responses into one consolidated response with proper error priority handling.

### Key Features

- Automatic boundary crossing detection for write transactions
- AW + W channel forwarding with synchronized address/data flow
- B channel response consolidation (N responses → 1 consolidated response)
- Error priority handling (DECERR > SLVERR > EXOKAY > OKAY)
- The consolidated response combines the registered fold with the IN-FLIGHT
  final response combinationally (`fub_bresp = w_is_final_response ?
  w_resp_with_current : OKAY`), so an error on the LAST split is included --
  the historical error-on-last-reads-as-success defect was fixed and
  mutation-proven with the splitter cluster (vault/tracking/rtl/amba)
- WLAST regeneration for split boundaries
- Zero added latency for non-split transactions
- Full AXI4 protocol compliance with user extensions

Write transactions couple three channels — address (AW), data (W), and response (B) — that handshake on independent timing. That coupling is what makes write splitting a genuinely different problem from read splitting, and it's the problem this module solves without bending the protocol.

**Problem Statement:**
- Upstream master issues write (ADDR=0x0FC0, LEN=7, 8 data beats, 64-byte beats -- AXI_DATA_WIDTH=512; at the default 32-bit width this burst would not cross)
- Transaction crosses 4KB boundary at 0x1000
- Downstream requires separate transactions per boundary
- Each split generates independent response
- Upstream expects single consolidated response

**Solution:**
- Module detects boundary crossing using combinational split logic
- AW channel: Generates N split address transactions
- W channel: Regenerates WLAST at split boundaries
- B channel: Consolidates N responses into 1 (error priority)
- Example split:
  - Split 1: ADDR=0x0FC0, LEN=0 (1 beat) → Response: OKAY
  - Split 2: ADDR=0x1000, LEN=6 (7 beats) → Response: OKAY
  - Consolidated: OKAY (worst error across all splits)

**Key Invariants:**
- Upstream sees exactly ONE write transaction with ONE response
- Downstream sees N split transactions with N responses
- Consolidated response reflects worst error status
- Write data flows through unchanged (WLAST regenerated)
- All AXI signaling preserved across splits

---

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| AXI_ID_WIDTH | int | 8 | Width of AXI ID signals (AWID, BID) |
| AXI_ADDR_WIDTH | int | 32 | Width of AXI address bus (AWADDR) |
| AXI_DATA_WIDTH | int | 32 | Width of AXI data bus (WDATA), must be power of 2 (32-1024 bits) |
| AXI_USER_WIDTH | int | 1 | Width of AXI user extension fields (AWUSER, WUSER, BUSER) |
| SPLIT_FIFO_DEPTH | int | 4 | Depth of split information tracking FIFO |
| IW | int | AXI_ID_WIDTH | Shorthand alias for ID width |
| AW | int | AXI_ADDR_WIDTH | Shorthand alias for address width |
| DW | int | AXI_DATA_WIDTH | Shorthand alias for data width |
| UW | int | AXI_USER_WIDTH | Shorthand alias for user width |

---

## Ports

### Clock and Reset

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| aclk | input | 1 | Global clock for all AXI interfaces |
| aresetn | input | 1 | Active-low asynchronous reset |

### Configuration Interface

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| alignment_mask | input | 12 | 12-bit boundary alignment mask (e.g., 0xFFF for 4KB boundaries) |
| block_ready | input | 1 | Backpressure from error monitor (suppresses fub_awready when asserted) |

### Master AXI Write Interface (Downstream)

**AW Channel (Address Write):**

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| m_axi_awid | output | IW | Transaction ID for split write transactions |
| m_axi_awaddr | output | AW | Calculated address for current split (boundary-aligned) |
| m_axi_awlen | output | 8 | Calculated burst length for current split (AXI encoding: beats-1) |
| m_axi_awsize | output | 3 | Transfer size (preserved from original transaction) |
| m_axi_awburst | output | 2 | Burst type (preserved from original, typically INCR) |
| m_axi_awlock | output | 1 | Lock type (preserved from original) |
| m_axi_awcache | output | 4 | Cache attributes (preserved from original) |
| m_axi_awprot | output | 3 | Protection attributes (preserved from original) |
| m_axi_awqos | output | 4 | Quality of Service (preserved from original) |
| m_axi_awregion | output | 4 | Region identifier (preserved from original) |
| m_axi_awuser | output | UW | User-defined extension (preserved from original) |
| m_axi_awvalid | output | 1 | Valid signal for current split transaction |
| m_axi_awready | input | 1 | Ready signal from downstream slave |

**W Channel (Write Data):**

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| m_axi_wdata | output | DW | Write data payload (pass-through from fub) |
| m_axi_wstrb | output | DW/8 | Write strobes (pass-through from fub) |
| m_axi_wlast | output | 1 | Last beat indicator (regenerated at split boundaries) |
| m_axi_wuser | output | UW | User-defined extension (pass-through from fub) |
| m_axi_wvalid | output | 1 | Valid signal for write data (fub_wvalid gated on r_aw_issued) |
| m_axi_wready | input | 1 | Ready signal from downstream slave |

**B Channel (Write Response):**

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| m_axi_bid | input | IW | Response transaction ID (matches AWID) |
| m_axi_bresp | input | 2 | Response status (OKAY=00, EXOKAY=01, SLVERR=10, DECERR=11) |
| m_axi_buser | input | UW | User-defined extension for response |
| m_axi_bvalid | input | 1 | Valid signal for response |
| m_axi_bready | output | 1 | Ready signal to downstream slave (controlled during consolidation) |

### Slave AXI Write Interface (Upstream / FUB)

**AW Channel (Address Write):**

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| fub_awid | input | IW | Original transaction ID from upstream master |
| fub_awaddr | input | AW | Original starting address (may cross boundaries) |
| fub_awlen | input | 8 | Original burst length (may span multiple boundaries) |
| fub_awsize | input | 3 | Transfer size per beat |
| fub_awburst | input | 2 | Burst type (FIXED, INCR, WRAP) |
| fub_awlock | input | 1 | Lock type for atomic operations |
| fub_awcache | input | 4 | Cache attributes |
| fub_awprot | input | 3 | Protection attributes |
| fub_awqos | input | 4 | Quality of Service priority |
| fub_awregion | input | 4 | Region identifier |
| fub_awuser | input | UW | User-defined extension |
| fub_awvalid | input | 1 | Valid signal for original transaction |
| fub_awready | output | 1 | Ready signal to upstream master (suppressed until all splits complete) |

**W Channel (Write Data):**

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| fub_wdata | input | DW | Write data payload from upstream master |
| fub_wstrb | input | DW/8 | Write strobes from upstream master |
| fub_wlast | input | 1 | Last beat indicator from upstream master |
| fub_wuser | input | UW | User-defined extension |
| fub_wvalid | input | 1 | Valid signal for write data |
| fub_wready | output | 1 | Ready signal to upstream master (m_axi_wready gated on r_aw_issued) |

**B Channel (Write Response):**

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| fub_bid | output | IW | Consolidated response transaction ID (original AWID) |
| fub_bresp | output | 2 | Consolidated response status (worst error across all splits) |
| fub_buser | output | UW | User-defined extension (from original transaction) |
| fub_bvalid | output | 1 | Valid signal for consolidated response (only after all splits received) |
| fub_bready | input | 1 | Ready signal from upstream master |

### Split Information Interface

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| fub_split_addr | output | AW | Original transaction starting address |
| fub_split_id | output | IW | Original transaction ID |
| fub_split_cnt | output | 8 | Number of split transactions generated (2+ if split occurred) |
| fub_split_valid | output | 1 | Valid signal for split information |
| fub_split_ready | input | 1 | Ready signal from split information consumer |
| o_split_fifo_overflow | output | 1 | STICKY: a split-info record was dropped because the FIFO was full; stays high until reset |

---

## Functional Description

### Block diagram

![axi_master_wr_splitter block diagram](../../assets/rtl-amba/graphviz/axi_master_wr_splitter.png)

The original AW comes down the center into split control, which uses
`axi_split_combi` to issue one downstream AW per piece and holds
`fub_awready` low until the final piece issues. W beats go through the beat
counter, which raises `m_axi_wlast` at the end of every piece. `fub_wready`
follows `m_axi_wready`, but only once the current AW has been issued. B
responses come back up the right lane into the consolidation logic. It counts
one response per piece, keeps the worst `bresp`, and sends a single `fub_b`
for the original burst. One split-info record per original burst goes out
through the split-info FIFO, with a sticky overflow flag.

### Write Transaction Splitting Overview

Write splitting is a juggling act: three independent AXI channels with different timing characteristics, one transaction that has to stay coherent. The module has two paths through it.

**Non-Split Path (Fast):**
- Transaction fully contained within single boundary
- AW/W signals pass directly from fub to m_axi
- fub_awready = m_axi_awready (immediate acceptance)
- B channel passes through directly
- Split count = 1

**Split Path (Multi-Transaction + Response Consolidation):**
- Transaction crosses one or more boundaries
- AW signals buffered and regenerated for each split
- W channel WLAST regenerated at split boundaries
- B channel: Collect N responses, consolidate into 1
- fub_awready suppressed until final split accepted
- Split count = N (number of splits)

### State Machine Architecture

Same skeleton as the read splitter, with extra bookkeeping for the W channel:

**IDLE State:**
- Awaits new transactions on fub_aw interface
- Combinational split logic evaluates boundary crossing
- If no split: pass-through mode (single response)
- If split: buffer transaction, setup response consolidation, transition to SPLITTING

**SPLITTING State:**
- Issue current split using buffered address/length
- Track W channel beats to regenerate WLAST correctly
- Collect B channel responses (consolidate errors)
- Update next_addr and remaining_len for next split
- Return to IDLE when final split accepted

### Write Data Channel Management

**WLAST Regeneration:**

This is the part that bites people. When a burst gets cut at a boundary, the WLAST that arrived with the original stream lands in the wrong place for every split except the last — so the module regenerates it.

**Beat Counter Tracking:**
- r_expected_beats: Beats required for current split (from split_len + 1)
- r_beat_counter: Current beat being transferred
- w_split_boundary_reached: Counter matches expected beats

**WLAST Logic:**
```
If splitting:
    WLAST = (beat_counter + 1 >= expected_beats)
Else:
    WLAST = fub_wlast (pass-through)
```

**Example (8 beats split into 1 + 7):**
- Original: 8 beats with WLAST on beat 8
- Split 1: Beat 1 → Generate WLAST (boundary reached)
- Split 2: Beats 2-8 → Original WLAST on beat 8

### Response Consolidation Logic

**CRITICAL FEATURE:** the N split responses have to come back upstream as one.

**Consolidation State:**
- r_expected_response_count: Total splits generated
- r_received_response_count: Responses received so far
- r_waiting_for_responses: Consolidation active flag
- r_consolidated_resp_status: Aggregated error status
- r_original_txn_id: Transaction ID for consolidated response

**Response Priority (Worst Error Wins):**
```
Priority: DECERR (11) > SLVERR (10) > EXOKAY (01) > OKAY (00)

if (m_axi_bresp > r_consolidated_resp_status):
    r_consolidated_resp_status = m_axi_bresp
```

**Consolidation Flow:**

1. **Setup (at transaction start):**
   - Capture original AWID
   - Initialize consolidated_resp_status = OKAY
   - Set expected_response_count = estimated splits
   - Assert waiting_for_responses flag

2. **Collection (each B response):**
   - Accept response even if fub_bready not asserted
   - OR error status into consolidated_resp_status
   - Increment received_response_count
   - Keep fub_bvalid suppressed

3. **Completion (final response):**
   - Check: received_response_count >= expected_response_count
   - Assert fub_bvalid with consolidated status
   - Wait for fub_bready handshake
   - Clear waiting_for_responses flag

**Pass-Through Mode (No Split):**
- waiting_for_responses = 0
- Direct connection: fub_b* = m_axi_b*
- Single response, no aggregation needed

### Boundary Crossing Detection

Same combinational engine the read splitter uses (axi_split_combi) — one way to compute a boundary, shared by both.

**Inputs:**
- current_addr, current_len, ax_size, alignment_mask
- Same calculation as read splitter

**Outputs:**
- split_required, split_len, next_boundary_addr, remaining_len_after_split
- Used for both AW channel splitting and W channel beat tracking

### AW Channel Forwarding Logic

**Address/Length Calculation:**
- IDLE state: Use live fub_awaddr and calculated split_len
- SPLITTING state: Use buffered r_current_addr and split_len

**Control Signals:**
- IDLE state: Pass through from fub_aw* signals
- SPLITTING state: Use buffered r_orig_aw* signals

**Valid Signal:**
- IDLE: m_axi_awvalid = fub_awvalid
- SPLITTING: m_axi_awvalid = 1 (asserting next split)

### Ready Signal Management

**fub_awready Logic:**
- IDLE + split needed: fub_awready = 0 (suppress)
- IDLE + no split: fub_awready = m_axi_awready && !block_ready &&
  !r_waiting_for_responses -- the `r_waiting_for_responses` term is the
  ACCEPTANCE FENCE: no new transaction is accepted while a previous one's
  response consolidation is still open (one consolidation state set exists;
  unfenced acceptance was one of the splitter-cluster defects)
- SPLITTING + intermediate: fub_awready = 0
- SPLITTING + final split: fub_awready = w_is_final_split && m_axi_awready && !block_ready

**W Channel Ready:**
- Gated on address issue: `fub_wready = m_axi_wready && r_aw_issued` (and
  `m_axi_wvalid = fub_wvalid && r_aw_issued`) -- W data is HELD until its AW
  has been accepted downstream, enforcing the repo-wide AW-before-W rule so
  WLAST regeneration can never run ahead of the address stream
- Backpressure otherwise propagates naturally through the AXI protocol

**B Channel Ready:**
- Consolidation mode: m_axi_bready = fub_bready || !w_is_final_response -- intermediate split responses are always accepted, but the FINAL split's response waits on the upstream's fub_bready
- Pass-through mode: m_axi_bready = fub_bready
- Intermediate responses are accepted even if the upstream is not ready; the final response is not

---

## Timing Characteristics

This module is **sequential**: it contains 1 `always_ff` block(s),
clocked on `aclk` with active-low asynchronous reset `aresetn`. Outputs derived
in those blocks are registered and therefore appear one clock after the inputs
that produced them.

Per-path cycle counts are not enumerated here; read the block that drives the
signal you care about. No synthesis frequency or area figures are quoted --
none have been measured against a target device.

---

## Usage Examples

### Basic Integration (4KB Boundary, Response Consolidation)

```systemverilog
axi_master_wr_splitter #(
    .AXI_ID_WIDTH       (8),
    .AXI_ADDR_WIDTH     (32),
    .AXI_DATA_WIDTH     (64),
    .AXI_USER_WIDTH     (1),
    .SPLIT_FIFO_DEPTH   (16)
) u_wr_splitter (
    .aclk               (axi_clk),
    .aresetn            (axi_rst_n),

    // 4KB boundary alignment
    .alignment_mask     (12'hFFF),

    // Error monitor backpressure
    .block_ready        (error_detected),

    // Upstream AXI write interface (from master)
    .fub_awid           (master_awid),
    .fub_awaddr         (master_awaddr),
    .fub_awlen          (master_awlen),
    .fub_awsize         (master_awsize),
    .fub_awburst        (master_awburst),
    .fub_awlock         (master_awlock),
    .fub_awcache        (master_awcache),
    .fub_awprot         (master_awprot),
    .fub_awqos          (master_awqos),
    .fub_awregion       (master_awregion),
    .fub_awuser         (master_awuser),
    .fub_awvalid        (master_awvalid),
    .fub_awready        (master_awready),

    .fub_wdata          (master_wdata),
    .fub_wstrb          (master_wstrb),
    .fub_wlast          (master_wlast),
    .fub_wuser          (master_wuser),
    .fub_wvalid         (master_wvalid),
    .fub_wready         (master_wready),

    .fub_bid            (master_bid),
    .fub_bresp          (master_bresp),
    .fub_buser          (master_buser),
    .fub_bvalid         (master_bvalid),
    .fub_bready         (master_bready),

    // Downstream AXI write interface (to memory)
    .m_axi_awid         (mem_awid),
    .m_axi_awaddr       (mem_awaddr),
    .m_axi_awlen        (mem_awlen),
    .m_axi_awsize       (mem_awsize),
    .m_axi_awburst      (mem_awburst),
    .m_axi_awlock       (mem_awlock),
    .m_axi_awcache      (mem_awcache),
    .m_axi_awprot       (mem_awprot),
    .m_axi_awqos        (mem_awqos),
    .m_axi_awregion     (mem_awregion),
    .m_axi_awuser       (mem_awuser),
    .m_axi_awvalid      (mem_awvalid),
    .m_axi_awready      (mem_awready),

    .m_axi_wdata        (mem_wdata),
    .m_axi_wstrb        (mem_wstrb),
    .m_axi_wlast        (mem_wlast),
    .m_axi_wuser        (mem_wuser),
    .m_axi_wvalid       (mem_wvalid),
    .m_axi_wready       (mem_wready),

    .m_axi_bid          (mem_bid),
    .m_axi_bresp        (mem_bresp),
    .m_axi_buser        (mem_buser),
    .m_axi_bvalid       (mem_bvalid),
    .m_axi_bready       (mem_bready),

    // Split information tracking
    .fub_split_addr     (split_addr),
    .fub_split_id       (split_id),
    .fub_split_cnt      (split_count),
    .fub_split_valid    (split_valid),
    .fub_split_ready    (split_ready)
);
```

### Response Consolidation Example

**Scenario: 2-way split with error in second split**

**Original Transaction:**
- ADDR=0x0FC0, LEN=7 (8 beats), ID=0x42

**Split Transactions:**
1. Split 1: ADDR=0x0FC0, LEN=0 (1 beat) → Response: OKAY (00)
2. Split 2: ADDR=0x1000, LEN=6 (7 beats) → Response: SLVERR (10)

**Consolidation Logic:**
```
Initial: consolidated_resp = OKAY (00)
Split 1 response: OKAY (00)
    → 00 > 00? No → Keep OKAY
Split 2 response: SLVERR (10)
    → 10 > 00? Yes → Update to SLVERR

Final consolidated response: SLVERR (10)
```

**Upstream View:**
- Master issues 1 write transaction (ADDR=0x0FC0, LEN=7, ID=0x42)
- Receives 1 response (ID=0x42) with BRESP=SLVERR: the last split's error is combined combinationally with the accumulated fold (`w_resp_with_current`), so error-on-last upstreams correctly (the historical one-cycle-late fold was the closed splitter-cluster defect)
- Behavior: error propagated despite partial success -- the final split's in-flight BRESP is combined combinationally, so error-on-last upstreams correctly (the historical loss was TASK-063, closed)

---

## Design Notes

### AXI Protocol Assumptions

Same assumptions as read splitter:

**Assumption 1: Address Alignment**
- All addresses aligned to data bus width

**Assumption 2: Fixed Transfer Size**
- AWSIZE matches data width

**Assumption 3: Incrementing Bursts Only**
- Only INCR burst type supported

**Assumption 4: No Address Wraparound**
- Transactions never wrap address space
- The boundary above a transaction may still land at `2**AW`; `axi_split_combi`
  carries it in AW+1 bits so the top alignment window does not split spuriously
  (TASK-095)

### Response Consolidation Details

**Why Consolidation is Critical:**
- AXI protocol: 1 address transaction → 1 response
- Splitting creates N address transactions → N responses
- Upstream expects exactly 1 response
- Must aggregate N responses into 1 consolidated response

**Error Priority Rationale:**
```
DECERR (Decode Error):     Transaction to invalid address
SLVERR (Slave Error):      Valid address, processing error
EXOKAY (Exclusive Okay):   Exclusive access succeeded
OKAY:                      Normal successful completion

Worst error wins → System sees most severe failure
```

**Consolidation Timing:**
- Must wait for ALL split responses before asserting fub_bvalid
- Prevents partial success reports
- Ensures atomicity from upstream perspective

### Performance Characteristics

**Latency:**
- No split: Zero added cycles (pass-through)
- Split required: 1 cycle per split + response consolidation
- Response consolidation adds latency equal to slowest split

**Throughput:**
- AW channel: Limited by split calculation (1 cycle/split)
- W channel: Full bandwidth (pass-through with WLAST regeneration)
- B channel: Responses accumulated (no upstream throughput impact)

**Area:**
- Overhead: State machine + transaction buffer + response consolidation logic
- Major components: Split FIFO + response tracking registers

### Error Handling

**Split Response Timeout:**
- Module waits indefinitely for all split responses
- No timeout mechanism (relies on downstream protocol compliance)
- Recommendation: Implement system-level timeout monitor

**FIFO Overflow:**
- Split FIFO can fill if consumer stalls
- block_ready suppresses fub_awready; the split-info FIFO does not
  backpressure acceptance -- instead a push to a full FIFO sets the sticky
  `o_split_fifo_overflow` output (a record was lost; treat as fatal).
  Sizing the FIFO for the true maximum outstanding splits remains a
  correctness requirement
- Size FIFO >= max outstanding writes

**Data Channel Synchronization:**
- W channel must deliver exact beat count per split
- WLAST regeneration critical for correctness
- Assertions validate beat counter operation

### Integration Considerations

**Response Consolidation Requirements:**
- Downstream must return exactly 1 response per split
- Response IDs must match split transaction IDs
- All responses must eventually arrive

**WLAST Timing:**
- Generated combinationally based on beat counter
- Timing-critical path in high-speed designs
- Consider registering if timing closure issues

**Backpressure Handling:**
- B channel: intermediate split responses accepted unconditionally; the final one handshakes with the upstream (can backpressure the downstream B channel)
- Upstream backpressure (fub_bready=0) only delays final consolidated response
- Internal buffering for responses: Single register (r_consolidated_resp_status)

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 394 |
| Combinational cells | 5616 |
| Area excluding SRAMs | 608.38 um^2 (sequential 143.61, combinational 464.77) |
| Memories built from flops | 4x48 (1R1W, async read) |

: axi_master_wr_splitter ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

### Used By
- Memory controller wrappers with boundary constraints
- Multi-bank DRAM controllers requiring aligned writes
- Bridge modules interfacing heterogeneous memory systems
- DMA engines with address range restrictions

### Uses
- **axi_split_combi.sv** - Combinational splitting logic (shared with read splitter)
- **gaxi_fifo_sync.sv** - Split information tracking FIFO
- **reset_defs.svh** - Standard reset macro definitions

### See Also
- **axi_master_rd_splitter.sv** - Read channel splitting (AR + R channels)
- **axi_split_combi.sv** - Combined read/write splitting wrapper

---

## Testing

`val/amba/test_axi_master_wr_splitter.py` exercises this module. It collects 1 parameter cases at the default `REG_LEVEL`.

```bash
source env_python
pytest val/amba/test_axi_master_wr_splitter.py -v
```

---

## References

- Arm. *AMBA AXI and ACE Protocol Specification*, ARM IHI 0022, Issue H, 2020. [developer.arm.com/documentation/ihi0022/h](https://developer.arm.com/documentation/ihi0022/h), sec. A3.4.1 "Address structure" ("A burst must not cross a 4KB address boundary"), A3.3.1 "Dependencies between channel handshake signals", and A3.4.5 "Read and write response structure" — the boundary rule the splitter enforces and the response it consolidates.
- Chipressian. *Crack the Hardware Interview - from RTL Designers' Perspective*, ch. 7 "Common On-Chip Bus Protocols" (AXI burst length, size and type) — textbook treatment (secondary source).
- Indexed in `rtl/amba/references/README.md`

### Source Code
- RTL: `rtl/amba/shared/axi_master_wr_splitter.sv`
- Tests: `val/amba/test_axi_master_wr_splitter.py`
- Testbench: `bin/TBClasses/amba/axi_master_wr_splitter_tb.py`

### Documentation
- Architecture: `docs/markdown/rtl-amba/shared/README.md`
- AXI Specification: AMBA AXI and ACE Protocol Specification, ARM IHI 0022, Issue H (sec. A3.4.1, 4KB boundary)
- Design Guide: `docs/markdown/rtl-amba/index.md`

---

**Last Updated:** 2025-10-24

---

## Navigation

- [Back to Shared Infrastructure Index](README.md)
- [Back to rtl-amba Index](../index.md)
