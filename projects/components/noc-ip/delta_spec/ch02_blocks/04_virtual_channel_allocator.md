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

# 4. Virtual Channel Allocator

## 4.1 Virtual Channel Concept

Two virtual channels (VCs) per physical link prevent protocol-level deadlock and provide QoS:

**VC0 - High Priority:**
- PKT_DESC, PKT_CONFIG, PKT_STATUS
- Control/monitoring traffic has priority, bounded by the starvation threshold
- Lower buffer depth (4 flits) - less latency critical

**VC1 - Standard Priority:**
- PKT_DATA
- Bulk data transfers
- Larger buffer depth (8 flits) - more throughput critical

## 4.2 Credit-Based Flow Control

Each router uses credit-based flow control to prevent buffer overflow:

### Initialization

- Downstream router has a 4-flit VC0 input buffer and an 8-flit VC1 input buffer
- Upstream router initialized with 4 VC0 credits and 8 VC1 credits
- Credits represent available buffer slots

### Operation

```
1. Upstream wants to send flit
   - Check if credits[vc] > 0
   - If yes: send flit, decrement credits[vc]
   - If no: stall (wait for credit return)

2. Downstream receives flit
   - Store in input buffer
   - Process/forward flit
   - Send credit back upstream (increment credits[vc])

3. Steady state:
   - Credits flow opposite to flits
   - No overflow possible (guaranteed by credits)
   - Backpressure propagates naturally
```

## 4.3 Arbitration Logic

VC0 has strict priority over VC1 until VC1 has been starved for
`cfg_starve_thresh` cycles. The allocator then runs one weighted round and
returns to strict priority.

- **Age:** counts cycles in which VC1 has a flit and a credit but is not
  granted, inside a weighted round or out of it. It holds while VC1 has no
  credit, and clears on a VC1 grant or when VC1 is empty.
- **Weighted round:** VC1 goes first, then the two alternate until each has
  used its weight in flits. A weight of 0 is treated as 1. A VC that cannot
  send never blocks the other.
- **End of round:** VC1 has used its weight and VC0 has used its weight or has
  nothing to send, or VC1 is empty.
- **Disable:** `cfg_starve_thresh = 0` selects pure strict priority.

| Setting | Width | Reset value | Meaning |
|---|---|---|---|
| `cfg_starve_thresh` | 16 | 64 | VC1 wait, in cycles, that starts a weighted round |
| `cfg_vc0_weight` | 8 | 4 | VC0 flits per weighted round |
| `cfg_vc1_weight` | 8 | 1 | VC1 flits per weighted round |

: VC arbitration settings

With a non-zero threshold, a VC1 flit therefore loses at most
`max(cfg_starve_thresh, cfg_vc0_weight + 1)` cycles in which it held a credit
before it is granted (a zero weight counts as 1). Nothing is promised while the downstream
buffer has no credit to give.

```verilog
// Per output port. grant_vc0/grant_vc1 are the send_flit strobes of 4.4.
logic        wrr_active, prefer_vc0;
logic [15:0] vc1_age;
logic [7:0]  vc0_left, vc1_left, vc0_left_next, vc1_left_next;

wire vc0_req = vc0_has_packet && (vc0_credits > 0);
wire vc1_req = vc1_has_packet && (vc1_credits > 0);

always_comb begin
    grant_vc0 = 1'b0;
    grant_vc1 = 1'b0;
    if (!wrr_active) begin
        if (vc0_req)      grant_vc0 = 1'b1;   // strict priority
        else if (vc1_req) grant_vc1 = 1'b1;
    end else begin
        if (vc1_req && (!vc0_req || vc0_left == 0 ||
                        (!prefer_vc0 && vc1_left != 0)))
            grant_vc1 = 1'b1;
        else if (vc0_req)
            grant_vc0 = 1'b1;
    end
    vc0_left_next = vc0_left - 8'(grant_vc0 && vc0_left != 0);
    vc1_left_next = vc1_left - 8'(grant_vc1 && vc1_left != 0);
end

always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
        wrr_active <= 1'b0;
        prefer_vc0 <= 1'b0;
        vc1_age    <= '0;
        vc0_left   <= '0;
        vc1_left   <= '0;
    end else begin
        if (grant_vc1 || !vc1_has_packet)
            vc1_age <= '0;
        else if (vc1_req && vc1_age != '1)
            vc1_age <= vc1_age + 16'd1;

        if (!wrr_active) begin
            if (cfg_starve_thresh != 0 && vc1_req && !grant_vc1 &&
                vc1_age >= cfg_starve_thresh - 16'd1) begin
                wrr_active <= 1'b1;
                prefer_vc0 <= 1'b0;
                vc0_left   <= (cfg_vc0_weight == 0) ? 8'd1 : cfg_vc0_weight;
                vc1_left   <= (cfg_vc1_weight == 0) ? 8'd1 : cfg_vc1_weight;
            end
        end else begin
            vc0_left <= vc0_left_next;
            vc1_left <= vc1_left_next;
            if (grant_vc0) prefer_vc0 <= 1'b0;
            if (grant_vc1) prefer_vc0 <= 1'b1;
            if (!vc1_has_packet ||
                (vc1_left_next == 0 && (vc0_left_next == 0 || !vc0_req)))
                wrr_active <= 1'b0;
        end
    end
end
```

Arbitration is per flit between the two VCs. Choosing the input port within a VC
is [output arbitration](05_crossbar_switch.md).

## 4.4 Credit Management

```verilog
// Per output port, per VC
always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
        vc0_credits <= VC0_BUFFER_DEPTH;  // Initialize to 4
        vc1_credits <= VC1_BUFFER_DEPTH;  // Initialize to 8
    end else begin
        // One assignment per counter: a send and a credit return in the
        // same cycle must cancel
        vc0_credits <= vc0_credits + $bits(vc0_credits)'(credit_return_vc0)
                                   - $bits(vc0_credits)'(send_flit_vc0);
        vc1_credits <= vc1_credits + $bits(vc1_credits)'(credit_return_vc1)
                                   - $bits(vc1_credits)'(send_flit_vc1);
    end
end
```

## 4.5 VC Assignment by Packet Type

```verilog
always_comb begin
    case (pkt_tuser)
        PKT_DATA:   vc_select = VC1;  // Standard priority
        PKT_DESC:   vc_select = VC0;  // High priority
        PKT_CONFIG: vc_select = VC0;  // High priority
        PKT_STATUS: vc_select = VC0;  // High priority
    endcase
end
```

## 4.6 Performance Characteristics

- **Arbitration latency:** 1 cycle
- **Credit loop latency:** 2-3 cycles (depends on wire delay)
- **Maximum throughput:** 100% (non-blocking when credits available)
- **Resource cost:** ~150 LUTs, ~100 FFs per router

---

**Next:** [Crossbar Switch](05_crossbar_switch.md)
