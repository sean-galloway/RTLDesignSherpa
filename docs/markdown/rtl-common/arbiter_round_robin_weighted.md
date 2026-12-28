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

**[← Back to Main Index](../index.md)** | **[rtl-common Index](index.md)**

# Weighted Round Robin Arbiter

A credit-based weighted round-robin arbiter with Quality of Service (QoS) support. Clients get bandwidth proportional to their weights, and no client can starve.

## Overview

The `arbiter_round_robin_weighted` module layers configurable per-client weights on top of fair round-robin arbitration, giving you proportional bandwidth allocation. Each client receives grants proportional to its assigned weight while starvation is prevented. The module supports an optional acknowledgment protocol and dynamic weight changes with atomic update semantics.

```systemverilog
module arbiter_round_robin_weighted #(
    parameter int MAX_LEVELS = 16,      // Maximum weight value per client
    parameter int CLIENTS = 4,          // Number of requesting clients
    parameter int WAIT_GNT_ACK = 0      // Enable ACK protocol (0=No-ACK, 1=ACK)
) (
    // Derived parameter - in the list for port-range use; do not override:
    // localparam int MAX_LEVELS_WIDTH = $clog2(MAX_LEVELS);  // Credit counter width
    // localparam int N = $clog2(CLIENTS);                     // Client ID width
    // localparam int C = CLIENTS;                             // Convenience alias
    // localparam int MTW = MAX_LEVELS_WIDTH;                  // Weight width alias
    // localparam int CXMTW = CLIENTS * MAX_LEVELS_WIDTH;      // Packed weight array width

    input  logic              clk,              // Clock input
    input  logic              rst_n,            // Active-low asynchronous reset
    input  logic              block_arb,        // Block all arbitration
    input  logic [CXMTW-1:0]  max_thresh,       // Packed weight values for all clients
    input  logic [C-1:0]      request,          // Request signals from clients
    input  logic [C-1:0]      grant_ack,        // Grant acknowledgment (ACK mode only)
    output logic              grant_valid,      // Grant output valid
    output logic [C-1:0]      grant,            // Grant vector (one-hot)
    output logic [N-1:0]      grant_id          // Grant client ID (binary encoded)
);
```

## Parameters

### User-Settable Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| MAX_LEVELS | int | 16 | Sizes the weight/credit fields at `$clog2(MAX_LEVELS)` bits. **The largest usable weight is `MAX_LEVELS-1`** (15 for the default 16), *not* MAX_LEVELS: a weight of `MAX_LEVELS` truncates to 0 in the field and silently **disables** that client (`w_valid_clients[j] = client_weight[j] > 0`). Usable weight range per client: `1 .. MAX_LEVELS-1` (0 = disabled). |
| CLIENTS | int | 4 | Number of requesting clients (range: 2-32) |
| WAIT_GNT_ACK | int | 0 | Enable ACK protocol (0=No-ACK, 1=ACK required) |

### Derived Parameters

| Parameter | Default | Description |
|-----------|---------|-------------|
| MAX_LEVELS_WIDTH | $clog2(MAX_LEVELS) | Credit counter width in bits |
| N | $clog2(CLIENTS) | Client ID width in bits |
| C | CLIENTS | Convenience alias for port widths |
| MTW | MAX_LEVELS_WIDTH | Convenience alias for weight width |
| CXMTW | CLIENTS * MAX_LEVELS_WIDTH | Total packed weight array width |

**Note:** MAX_LEVELS_WIDTH, N, C, MTW, and CXMTW are derived `parameter`s —
declared in the parameter list so the port declarations can use them (strict
front ends reject body localparams in port ranges). They *can* be overridden
at instantiation, and must not be; leave them to their derivations. (The
[arbiter_priority_encoder](arbiter_priority_encoder.md) page describes the
same pattern.)

## Ports

### Inputs

| Port | Width | Description |
|------|-------|-------------|
| clk | 1 | System clock |
| rst_n | 1 | Active-low asynchronous reset |
| block_arb | 1 | Block all arbitration (external gate) |
| max_thresh | CXMTW | Packed weight values: {weight[N-1], ..., weight[1], weight[0]} |
| request | C | Request signals from clients |
| grant_ack | C | Grant acknowledgment signals (ACK mode only) |

### Outputs

| Port | Width | Description |
|------|-------|-------------|
| grant_valid | 1 | Valid grant indicator |
| grant | C | Grant vector (one-hot encoded) |
| grant_id | N | Grant client ID (binary encoded) |

## Functional Description

### Block diagram

![arbiter_round_robin_weighted block diagram](../assets/rtl-common/graphviz/arbiter_round_robin_weighted.png)

Requests drop down the center through the `block_arb` gate into the
eligibility and fairness mask, which passes clients that still hold credit (or
that a replenish round is about to refill). The masked requests feed the base
`arbiter_round_robin` (the trapezium), whose registered grant goes straight to
the outputs. The credit counters sit on the right: each completed grant climbs
the right edge to spend one credit, and when no requester has credit left all
counters reload from their weights. A change on `max_thresh` goes through the
change sequencer, which holds the pick until the new weights are loaded.

### Credit-Based Weighting

Weighted bandwidth allocation here runs on a credit system:

1. **Credit Initialization**: reset loads **1 credit** per client
   (`r_credit_counter[i] <= MTW'(1)`) — but the shadow weight register resets
   to all-ones, so for any normal configuration the weight-change FSM runs
   immediately after reset (with the sub-arbiter blocked) and loads the
   CONFIGURED weights into the credits at WEIGHT_STABILIZE, before the first
   grant can issue. The first post-reset round IS weighted; only a config
   equal to the all-ones reset value skips the init pass
2. **Grant Completion**: When a grant completes, the client's credit counter decrements
3. **Credit Eligibility**: Only clients with non-zero credits are eligible for round-robin arbitration
4. **Global Replenishment**: When no requesting clients have credits, all credits are reloaded

### Arbitration Stages

1. **Credit Eligibility**: Filter requests to only clients with credits > 0
2. **Round-Robin Selection**: Base arbiter (`arbiter_round_robin`) selects among eligible clients
3. **Grant Output**: Winning client receives one-hot grant signal
4. **Credit Update**: Winner's credit decrements on completion (immediate or ACK-based)

### Weight Ratio Example

For weights [4, 2, 1, 1] with all clients requesting continuously:
- **Client 0**: 4 credits per round
- **Client 1**: 2 credits per round
- **Client 2**: 1 credit per round
- **Client 3**: 1 credit per round
- **Pattern**: grants are **interleaved, not bursty**. The masking logic
  excludes the just-granted client whenever more than one client is still
  eligible (`w_mask_multi_req[j] = w_requesting_eligible[j] && !grant[j]`), so
  client 0 does **not** receive 4 back-to-back grants while others are eligible.
  A representative sequence is `C0, C1, C2, C3, C0, C1, C0, (bubble), C0,
  [replenish], repeat` — client 0 still gets 4 grants per round, but spread out.
- **Bandwidth** (the quantity that actually holds): C0=50%, C1=25%, C2=12.5%,
  C3=12.5% per round.

Consecutive per-client grants only occur once a client is the **sole** eligible
requester (e.g., others have exhausted their credits), at which point the
`w_mask_last_client` term lets it keep the resource.

### Zero-Weight Client Handling

Clients with `max_thresh = 0` are effectively disabled:
- Never accumulate credits
- Never participate in arbitration
- Credit counters remain at zero

### ACK Protocol Support

When `WAIT_GNT_ACK = 1`:
- Grant remains asserted until `grant_ack` received
- Credit decrement waits for ACK
- Weight change FSM waits for pending ACKs
- Enables pipelined/posted transaction masters

When `WAIT_GNT_ACK = 0`:
- Grant completes immediately (1 cycle)
- Credit decrements same cycle as grant
- Optimal for simple masters (no pipeline)

### Starvation Prevention

The arbiter guarantees starvation-free operation:
- All non-zero weight clients eventually served
- Maximum starvation time: Sum of all other clients' weights
- Global replenishment ensures fairness

### Dynamic Weight Changes

#### Weight Management FSM

A finite state machine handles atomic weight updates:

| State | Description |
|-------|-------------|
| WEIGHT_IDLE | Normal operation |
| WEIGHT_BLOCK | Detect weight change, block new grants |
| WEIGHT_DRAIN | Wait for pending ACK completion (timer 2 → 3 cycles in state) |
| WEIGHT_UPDATE | Atomic weight update, reset credits |
| WEIGHT_STABILIZE | System stabilization (timer 3 → 4 cycles in state) |

#### Weight Update Sequence

1. **Detection**: FSM detects `max_thresh` change from shadow register
2. **Block**: New grants blocked, pending grants drain
3. **Drain**: Wait for ACK completion (ACK mode) or fixed delay
4. **Update**: Atomic update of weights, credit counters reset
5. **Stabilize**: System stabilization period
6. **Resume**: Return to normal operation

**Total Latency**: 10 cycles minimum (DRAIN occupies 3 cycles, STABILIZE 4 — each timed state runs timer+1 cycles); up to ~25 with the 15-cycle BLOCK timeout on a pending ACK

#### Safety Features

- **Shadow Register**: Active weights stored in `r_safe_max_thresh` for race-free updates
- **Timeout Protection**: 15-cycle timeout prevents FSM lockup
- **Credit Reset**: Credits reset to new weights during WEIGHT_STABILIZE state
- **ACK Awareness**: FSM waits for pending `grant_ack` before updating weights

### Credit Management

```systemverilog
// Credit decrement on grant completion
if (w_grant_completed[i] && r_credit_counter[i] > 0) begin
    w_credit_counter[i] = r_credit_counter[i] - 1;
end
```

**Grant Completion Modes:**
- **No-ACK Mode**: Completion when `grant[i] && grant_valid` (same cycle)
- **ACK Mode**: Completion when `grant[i] && grant_valid && grant_ack[i]` (delayed)

### Global Replenishment Logic

```systemverilog
// Replenish when no requesting clients have credits.
// Note w_req_post, not request: w_req_post = block_arb ? '0 : request, so while
// block_arb is high there are no requests to replenish for.
assign w_global_replenish = (w_normal_operation && !w_pending_grants &&
                             (|w_req_post) && !w_requesting_clients_with_credits);

// On replenish: reload all credit counters to their weights
if (w_global_replenish) begin
    w_credit_counter[i] = client_weight[i];
end
```

### Request Masking for Fairness

```systemverilog
// Only pass eligible clients to round-robin arbiter. Again w_req_post, so a
// blocked arbiter makes every client ineligible rather than merely ungranted.
assign w_requesting_eligible[i] = w_req_post[i] &&
                                   ((w_has_crd[i]) ||
                                    (w_global_replenish && w_valid_clients[i]));

// Apply masking for fairness among multiple eligible clients.
// The two terms are OR'd, NOT selected by a ternary: the "eligible && !grant"
// term is ALWAYS active, so a lone eligible client can never be masked to 0.
assign w_mask_multi_req[i]   = w_requesting_eligible[i] && !grant[i];
assign w_mask_last_client[i] = !multiple_eligible &&
                               w_requesting_eligible[i] &&
                               (r_credit_counter[i] > 1);
assign w_mask_req[i] = w_mask_multi_req[i] || w_mask_last_client[i];
```

> **Do not re-implement this as a ternary** (`multiple_eligible ? ... : ...`).
> Dropping the unconditional `eligible && !grant` term would leave a lone
> eligible client on its last credit (`r_credit_counter == 1`) with
> `w_mask_req = 0` forever: no grant, so no decrement, so no replenish — a
> deadlock. The OR form grants it every other cycle.

### Sub-Module: arbiter_round_robin

The base `arbiter_round_robin` module handles fair selection among eligible clients:

```systemverilog
arbiter_round_robin #(
    .CLIENTS      (CLIENTS),
    .WAIT_GNT_ACK (WAIT_GNT_ACK)
) u_base_arbiter (
    .clk        (clk),
    .rst_n      (rst_n),
    .block_arb  (w_sub_block_arb),
    .request    (w_mask_req),
    .grant_ack  (grant_ack),
    .grant_valid(grant_valid),
    .grant      (grant),
    .grant_id   (grant_id),
    .last_grant (r_last_grant)
);
```

## Timing Characteristics

### Latency and Throughput

- **Latency**: 1 cycle in steady state. Credit calculation, eligibility masking
  and the round-robin decision are all combinational (`request` ->
  `w_req_post` -> `w_requesting_eligible` -> `w_mask_req`); the only register
  stage is the base arbiter's `grant <= w_next_grant`. Measured on this RTL: a
  request sampled at edge N produces `grant_valid` at edge N+1. Two exceptions
  add cycles -- the first grant after reset waits for the weight-init FSM,
  10 cycles to return to IDLE traced from the FSM constants (detect 1 +
  BLOCK 1 + DRAIN 3 + UPDATE 1 + STABILIZE 4) plus one for the grant
  register, ~11 cycles total -- and a global replenish inserts a one-cycle
  bubble.
- **Throughput**: 1 grant per cycle (maximum)
- **Grant Hold**: No-ACK=1 cycle, ACK=Until grant_ack asserted
- **Weight Update**: 10-25 cycles (FSM: BLOCK→DRAIN→UPDATE→STABILIZE)
- **Reset**: Asynchronous (all credits→1, weights→default)

### Critical Paths

1. **Credit Comparison**: Credit counter → eligibility logic
2. **Request Filtering**: Eligible clients → masked requests
3. **Round-Robin**: Base arbiter selection logic

### Resource Utilization

| CLIENTS | MAX_LEVELS | FFs (Est.) | LUTs (Est.) |
|---------|------------|------------|-------------|
| 4 | 16 | ~40 | ~50 |
| 8 | 16 | ~70 | ~90 |
| 4 | 32 | ~45 | ~55 |
| 8 | 32 | ~80 | ~110 |

### Maximum Frequency

- **Typical**: 300-500 MHz (modern FPGAs)
- **Limiting Factor**: Credit comparison and request filtering logic

## Usage Examples

### Basic QoS Arbiter (No-ACK Mode)

```systemverilog
// 4-client arbiter with QoS weights: 8:4:2:1
localparam int NUM_CLIENTS = 4;
localparam int MAX_WEIGHT = 16;
localparam int WEIGHT_W = $clog2(MAX_WEIGHT);

logic [NUM_CLIENTS-1:0] client_req, client_grant;
logic grant_vld;
logic [$clog2(NUM_CLIENTS)-1:0] grant_idx;
logic [NUM_CLIENTS*WEIGHT_W-1:0] qos_weights;

// Assign QoS weights (high priority = higher weight)
assign qos_weights = {4'd1, 4'd2, 4'd4, 4'd8};  // {C3, C2, C1, C0}

arbiter_round_robin_weighted #(
    .CLIENTS(NUM_CLIENTS),
    .MAX_LEVELS(MAX_WEIGHT),
    .WAIT_GNT_ACK(0)           // No-ACK mode
) u_qos_arbiter (
    .clk        (clk),
    .rst_n      (rst_n),
    .block_arb  (1'b0),
    .max_thresh (qos_weights),
    .request    (client_req),
    .grant_ack  ('0),           // Unused in No-ACK mode
    .grant_valid(grant_vld),
    .grant      (client_grant),
    .grant_id   (grant_idx)
);
```

### Dynamic Weight Adjustment

Slice exactly one client's field. Client `j` owns bits
`[(j+1)*MAX_LEVELS_WIDTH-1 : j*MAX_LEVELS_WIDTH]`, so with `MAX_LEVELS=16`
(4-bit weights) client 0 is `[3:0]` and client 1 is `[7:4]`. Writing a 4-bit
value into a wider slice zero-extends across the neighbour: `r_qos_weights[7:0]
<= 4'd15` sets client 1's weight to 0, and `w_valid_clients[j] =
(client_weight[j] > 0)` means a zero-weight client is never granted again.

```systemverilog
// Adjust weights based on priority events
logic [NUM_CLIENTS*WEIGHT_W-1:0] r_qos_weights;

always_ff @(posedge clk) begin
    if (high_priority_event) begin
        r_qos_weights[3:0] <= 4'd15;  // Boost Client 0 weight
    end else if (normal_priority) begin
        r_qos_weights[3:0] <= 4'd4;   // Reset Client 0 weight
    end
end

arbiter_round_robin_weighted #(
    .CLIENTS(NUM_CLIENTS),
    .MAX_LEVELS(MAX_WEIGHT),
    .WAIT_GNT_ACK(0)
) u_dynamic_arbiter (
    .clk        (clk),
    .rst_n      (rst_n),
    .block_arb  (1'b0),
    .max_thresh (r_qos_weights),  // Dynamic weights
    .request    (client_req),
    .grant_ack  ('0),
    .grant_valid(grant_vld),
    .grant      (client_grant),
    .grant_id   (grant_idx)
);
```

### ACK Mode for Pipelined Masters

```systemverilog
// ACK mode arbiter for pipelined masters
arbiter_round_robin_weighted #(
    .CLIENTS(2),
    .MAX_LEVELS(8),
    .WAIT_GNT_ACK(1)            // ACK required
) u_ack_arbiter (
    .clk        (clk),
    .rst_n      (rst_n),
    .block_arb  (bus_busy),
    .max_thresh ({3'd3, 3'd5}),  // client1=3, client0=5; fields are $clog2(8)=3 bits each
    .request    (m_req),
    .grant_ack  (m_done),        // Master completion signal
    .grant_valid(m_grant_vld),
    .grant      (m_grant),
    .grant_id   (m_id)
);
```

## Design Notes

### When to Use Each Mode

**No-ACK Mode (WAIT_GNT_ACK=0):**
- Simple masters without pipelining
- Combinational logic masters
- Maximum throughput (1 grant/cycle)
- Caveat: Grant completes same cycle (no hold)

**ACK Mode (WAIT_GNT_ACK=1):**
- Pipelined masters (e.g., AXI)
- Posted transaction buses
- Multi-cycle operations
- Caveat: Reduced throughput (grant held until ACK)

### Weight Selection Guidelines

- **Finer QoS Control**: Increase `MAX_LEVELS` (but more credit counter bits)
- **Typical Range**: MAX_LEVELS=8 to 32 for most applications
- **Weight Ratio**: Should reflect desired bandwidth ratios
- **Zero Weights**: Effectively disable clients (never granted)

### Dynamic Weight Change Best Practices

- **DO NOT** change weights every cycle (causes FSM thrashing)
- **Recommended**: Change weights on policy updates (millisecond timescale)
- **Safe**: FSM ensures atomic updates without race conditions
- **Timeout**: 15-cycle timeout prevents lockup

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 51 |
| Combinational cells | 435 |
| Area excluding SRAMs | 56.91 um^2 (sequential 18.59, combinational 38.32) |

: arbiter_round_robin_weighted ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **arbiter_round_robin.sv** - Base round-robin arbiter (used internally)
- **arbiter_round_robin_simple.sv** - Lightweight RR arbiter (no weights)
- **arbiter_priority_encoder.sv** - Fixed priority arbiter

## Testing

From the test suite (`val/common/test_arbiter_round_robin_weighted.py`):

- **Coverage**: 94%
- **Key Test Scenarios**:
  - Weight ratio verification ([4,2,1,1] patterns)
  - Global credit replenishment
  - Dynamic weight changes (atomic updates)
  - ACK mode timing and weight updates
  - Zero weight handling (client disable)
  - Single client optimization
  - FSM timeout protection
  - Starvation prevention

**Test Command**: `pytest val/common/test_arbiter_round_robin_weighted.py -v`

## References

- Katevenis, M., Sidiropoulos, S., Courcoubetis, C. "Weighted Round-Robin Cell Multiplexing in a General-Purpose ATM Switch Chip." *IEEE Journal on Selected Areas in Communications*, 9(8), Oct. 1991. DOI: [10.1109/49.105173](https://doi.org/10.1109/49.105173) — the seminal hardware weighted round-robin with interleaved (not bursted) per-weight service, the behavior this module's credit scheme produces. A preprint is on the author's group site: [archvlsi.ics.forth.gr](http://archvlsi.ics.forth.gr/muqpro/wrr_cam_kate_jsac91.ps) (PostScript).
- Dally, W.J., Towles, B. *Principles and Practices of Interconnection Networks*, Morgan Kaufmann, 2004, ch. 18 "Arbitration", §18.4.4 "Weighted Round-Robin Arbiter" — textbook treatment of weighted shares (secondary source).
- Indexed in `rtl/common/references/README.md`

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
