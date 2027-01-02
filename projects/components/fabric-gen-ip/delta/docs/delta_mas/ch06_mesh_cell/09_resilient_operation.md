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

# Resilient Operation (Proposed)

> **PROPOSED 2027-01-01, not implemented.** The behaviour and the reasons are in
> the HAS chapter Resilient Operation. This chapter lists what changes in
> `delta_mesh_cell`.

## Additions to the Cell

![Proposed additions to the mesh cell](../assets/graphviz/delta_mesh_cell_resilience.png)

| Block | State | Function |
|---|---|---|
| Path timer | Per output: cycle count, strike count | Counts cycles with a flit offered and refused; two expiries set the blocked bit. The local port reports only |
| Blocked mask | 9 bits | Removes an output from arbitration on both VCs and releases its packet grant |
| Discard | Per input and VC | Drains, through TLAST, a packet routed to a blocked output and counts its head |
| Abort tail | Per input and VC: packet open | Closes a packet half received over a dead link, without using the link |
| Shadow table | One more route-table bank, active-bank bit, degraded flag | Loaded by command while traffic runs |
| Flood and echo | Parent port, pending mask, running sums, epoch | Command distribution and replies |
| Command queue | Per output, small | Feeds commands to the output ahead of latency and bulk data |
| Link and drain counters | Heads sent and received per link; heads created, retired and discarded | Network-empty test |
| Event source | Pending bits | MonBus events |

: Added blocks

## Ports

| Port | Direction | Width | Meaning |
|---|---|---|---|
| `monbus_valid`, `monbus_ready`, `monbus_packet`, `monbus_timestamp` | out (`ready` in) | 1, 1, 128, 64 | Standard Ocelus event stream |
| `s_xfer_open` | in | 1 | Local source has a transfer in progress |
| `cfg_path_timeout` | in band | 16 | 0 disables detection |

: Added ports and settings

## Rules

- A blocked output drops TVALID even with a beat stalled. This breaks the
  AXI-Stream hold rule on a link taken to be dead. The fix for BUG-002 must
  allow this case and no other.
- The abort marker is TUSER bit 0 on a tail beat that is not also a head. On a
  head that bit is part of the destination; a single-beat packet cannot be cut.
  Body and tail TUSER are zero today by sender convention, and the cell does not
  check it.
- The commit command names the bank to make active, so that repeating it is
  safe.
- The drain counters count data packets only. A multicast fork to N outputs adds
  N-1 to the created count. The existing Ocelus counters include config traffic
  and every port.
- Multicast retires a copy only on its handshake. BUG-001 must be fixed first,
  or the counts will not match.
- While degraded, every unicast head reads the active bank, whatever `r_mode`,
  the DFT override, `sr_ptr[0]` or a source route say, and multicast heads are
  dropped and counted.

## Verification Needed

- Dead link under load, failed both ways and one way: detection, fence, reroute,
  and no packet counted twice or missed.
- A second dead link during a command.
- A packet cut on a dead link does not block a healthy port downstream.
- Congestion shorter than `cfg_path_timeout` never blocks a port.
- Rerouted tables pass the VC0 acyclicity check before they are loaded.
