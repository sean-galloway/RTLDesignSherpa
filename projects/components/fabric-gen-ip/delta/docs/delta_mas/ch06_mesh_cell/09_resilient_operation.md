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
| Path timer | Per output: cycle count, strike count | Counts cycles with a flit waiting and no transfer; two expiries set the blocked bit |
| Blocked mask | 9 bits | Removes an output from arbitration on both VCs and releases its packet grant |
| Discard | Per input and VC | Drains, through TLAST, a packet routed to a blocked output |
| Abort tail | Per input and VC: packet open | Closes a half-received packet from a fenced link |
| Shadow table | One more route-table bank, one active-bank bit | Loaded while traffic runs |
| Flood and echo | Parent port, pending mask, running sums, epoch | Command distribution and replies |
| Link and drain counters | Heads sent and received per link; packets created and retired at the local port | Network-empty test |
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
- The abort marker is TUSER bit 0 set on the tail beat; body and tail TUSER are
  zero today.
- The commit command names the bank to make active, so that repeating it is
  safe.
- The drain counters count data packets at the local port only. The existing
  Ocelus counters include config traffic and every port.
- Multicast retires a copy only on its handshake. BUG-001 must be fixed first,
  or the counts will not match.

## Verification Needed

- Dead link under load: detection, fence, reroute, and no packet counted twice
  or missed.
- A second dead link during a command.
- Congestion shorter than `cfg_path_timeout` never blocks a port.
- Rerouted tables pass the VC0 acyclicity check before they are loaded.
