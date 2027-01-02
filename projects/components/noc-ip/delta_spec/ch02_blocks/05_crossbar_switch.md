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

# 5. Crossbar and Output Arbitration

Proposed.

## 5.1 Structure

Every input port has two FIFOs, one per virtual channel: 4 flits for VC0 and 8
for VC1. Each FIFO is its own crossbar input, so the crossbar is 10×5.

```
        N0 N1  S0 S1  E0 E1  W0 W1  L0 L1     (input FIFOs: port, VC)
          |      |      |      |      |
   N  ----+------+------+------+------+---- 10:1 mux -> output register
   S  ----+------+------+------+------+---- 10:1 mux -> output register
   E  ----+------+------+------+------+---- 10:1 mux -> output register
   W  ----+------+------+------+------+---- 10:1 mux -> output register
   L  ----+------+------+------+------+---- 10:1 mux -> output register
```

Each output moves at most one flit per cycle. Because the two FIFOs of an input
port have separate crossbar inputs, two outputs can take from both in the same
cycle, and no output waits on another output's choice.

## 5.2 Packets and Flits on a Link

- A packet is never interleaved with another packet **of the same VC**.
- Flits of a VC0 packet and a VC1 packet may interleave on any link, including
  delivery to a tile, RAPIDS or HIVE-C.
- TUSER gives the VC, so TUSER, TDEST and TID are held on every beat.
- A receiver reassembles by packet type. The two VCs carry different types, so
  one reassembly context per type is enough.
- A packet is at most `MAX_PKT_FLITS` flits (build parameter, 64). Injectors
  split longer transfers into several packets.

## 5.3 Routing an Input FIFO

The head flit at the front of a FIFO selects the output from its TDEST. The FIFO
keeps that choice until its TLAST flit leaves. A PKT_CONFIG flit instead selects
one or more outputs from its tile mask
([multicast](03_packet_classifier.md)). Route tables change only while the
network is empty, so no packet sees two tables.

If the chosen output is blocked, the FIFO discards the packet one flit per cycle
without arbitrating, through its TLAST flit even if the port is unblocked
meanwhile, and counts it as described in
[section 2.4](../ch04_programming_models/02_context_switching.md). Blocking an
output also frees both of its VCs, because the owner's TLAST flit will never be
sent there.

## 5.4 Output Arbitration

Each output decides in two stages, both in the same cycle.

**Stage 1, one input per VC.** An output VC is either free or owned by one input.

- Free: pick round-robin among the input FIFOs of that VC whose head flit is
  routed here, starting after the last input that started a packet.
- Owned: the owner is the only candidate, even while its FIFO is empty.
- Ownership starts when a head flit without TLAST is sent and ends when the
  TLAST flit is sent. A single-flit packet never takes ownership.

**Stage 2, one VC.** The [VC arbiter](04_virtual_channel_allocator.md) chooses
between the two candidates: strict VC0 priority until VC1 has waited too long,
then one weighted round.

Nothing is owned until a flit is actually sent, so a VC with no credit locks
nothing. A stalled owner blocks its own VC on that output and never the other VC.

```verilog
// Stage 1, per output port. Index i is an input port, v a VC.
// want[v][i]: FIFO (i,v) is not empty and is routed to this output.
// tail[v][i]: the flit at its front has TLAST.
// blocked: this output is blocked; want is then 0.
// vcN_has_packet = has_flit[N]; grant[N] = grant_vcN.
logic [4:0] want [2], tail [2];
logic       owned [2], has_flit [2], grant [2];
logic [2:0] owner [2], last [2], pick [2];
logic       blocked;

always_comb begin
    for (int v = 0; v < 2; v++) begin
        pick[v]     = owner[v];
        has_flit[v] = owned[v] && want[v][owner[v]];
        if (!owned[v]) begin
            for (int k = 5; k >= 1; k--) begin     // nearest after last wins
                automatic int i = (int'(last[v]) + k) % 5;
                if (want[v][i]) begin
                    pick[v]     = 3'(i);
                    has_flit[v] = 1'b1;
                end
            end
        end
    end
end

always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
        for (int v = 0; v < 2; v++) begin
            owned[v] <= 1'b0;
            owner[v] <= '0;
            last[v]  <= 3'd4;
        end
    end else begin
        for (int v = 0; v < 2; v++) begin
            if (grant[v]) begin
                if (!owned[v]) last[v] <= pick[v];
                owned[v] <= !tail[v][pick[v]];
                owner[v] <= pick[v];
            end
            if (blocked) owned[v] <= 1'b0;
        end
    end
end
```

A grant loads the front flit of FIFO `(pick[v], v)` into the output register and
pops it. A multicast flit is popped only when its last branch has been granted,
and each copy carries its own `out_mask` in TDATA[15:0].

## 5.5 Flow Control at the Output

- **Link to a router:** a grant needs a credit for that VC and spends it. The
  downstream FIFO therefore always has room, and the link never stalls.
- **Delivery to a tile, RAPIDS or HIVE-C:** AXIS has one TREADY for both VCs.
  The output register holds its flit until TREADY, and a grant needs the
  register free (it stands in for the credit). A receiver that stops accepting
  one packet type also stops the other, so receivers must always accept
  eventually.
- **Injection from a tile or entity:** TREADY is high when the FIFO selected by
  TUSER has room.

There are no output buffers beyond the one register.

## 5.6 What Is Guaranteed

- **Between inputs:** a head flit waits for at most 4 other packets of its VC at
  that output, provided the downstream side keeps taking flits.
- **Between VCs:** the bound of the VC arbiter.
- **Across hops:** round-robin is per router. A source many hops from a busy
  destination gets a smaller share than a source next to it.
- **Deadlock:** a packet holds VC FIFOs along its path. XY and up\*/down\* routes
  have no cyclic channel dependency, and neither VC can block the other.

A terminator beat added after a link failure
([section 2.4](../ch04_programming_models/02_context_switching.md)) is written
into the open FIFO as an ordinary TLAST flit and releases ownership as it passes.
FLUSH_BUFFERS clears all ownership.

## 5.7 Cost

The 10:1 muxes are roughly twice the size of the 5:1 muxes assumed in the
resource estimates. Neither the area nor the timing of the two-stage decision
has been synthesized.

---

**Back to:** [Block Overview](00_block_overview.md) | **Next Chapter:** [AXIS Interface Specification](../ch03_interfaces/01_axis_interface_spec.md)
