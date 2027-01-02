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

> **PROPOSED 2027-01-01, not implemented.** Nothing in this chapter is in
> `delta_mesh_cell`. It was carried over from the retired `noc-ip` draft and
> fitted to this mesh. It proposes rulings for the hazards in Resilient Routing:
> Open Hazards (DELTA-013).

## Requirements

1. A path that times out twice is blocked from arbitration.
2. Software (HIVE) computes the new routes.
3. One drain procedure serves both rerouting and context switching.
4. The initiator of a transfer retries it. HIVE reissues the descriptor.
5. HIVE and RAPIDS each have a second attachment point.
6. No new inter-cell wires.

## Detection

A path is one output port and the link behind it. It times out when a flit is
waiting for the port and nothing transfers for `cfg_path_timeout` cycles. Two
consecutive timeouts block the port, and any transfer clears the count. The
cell reports the event on MonBus.

With no new wires a cell cannot ask a silent neighbor whether it is congested or
broken, so `cfg_path_timeout` must exceed the longest legitimate stall. Blocking
a healthy link costs bandwidth but not correctness, because software can unblock
it.

## Commands

Commands are class-0 config packets on VC0, flooded the way the mode-switch
message already is. Each is addressed one hop, to the neighbor. A cell takes the
first sender as its parent, forwards to every other unblocked neighbor, waits for
one message from each, and then replies to its parent, adding in the replies it
received.

This replaces the current acknowledgement, which is routed by dimension order
back to the origin and would cross the failed link.

## Reroute and Context Switch

| Step | Action |
|---|---|
| 1 | Fence each failed link: both cells stop using it. A cell with a packet half received from it closes that packet with a tail beat marked aborted |
| 2 | Load the shadow route-table bank while traffic runs |
| 3 | Stop accepting data packets at each local port, between transfers |
| 4 | Count packets until the network is empty |
| 5 | Make the named bank active in every cell |
| 6 | Resume |

: Reconfiguration sequence

The network is empty when the packets retired in one counting wave, plus the
packets lost on fenced links, equal the packets created in the next. Each end of
a link counts packet heads, so the packets lost on a fenced link are those sent
less those received.

## Rerouting

Software computes **up\*/down\*** routes on the surviving links: a route goes
toward the root of a spanning tree zero or more times and then away from it, and
never turns back. Each cell takes a down-only path when one exists and otherwise
goes up. This works with the existing table key of destination and class. No
port or entry format changes.

A script check covered every failure of up to three links on the 4x4 mesh, with
and without the P_DIA tetrad diagonals: every connected case reached all
destinations with no channel dependency cycle. P_DIA2 was not modelled.

## Effect on the Open Hazards

| Hazard | Proposed ruling |
|---|---|
| R1 mixed tables | Tables change only while the network is empty |
| R2 escape connectivity | Up\*/down\* on the surviving graph, for both VCs |
| R3 config crosses the failure | Commands flood hop by hop and replies follow parents |
| R4 drops lose credits | The drain establishes that the tile is quiescent, then the TILE_SPEC 11.10 resync restores the credits |
| Design fork | Pinned forward. The mesh cell routes both directions from the table, so there is no adaptive return |
| Ordering | No packet is in flight across a table change, so a failover does not reorder |

: Proposed rulings

This replaces the primary-and-alternate table entry of DELTA-013: software
writes a new table instead of the cell choosing an alternate.

## Retry

A fenced link loses packets. RAPIDS already times out a stalled transfer and
software reissues it (TILE_SPEC 11.4). To that this proposal adds:

- After a reconfiguration, HIVE compares bytes sent with bytes received for each
  outstanding transfer.
- One transfer is outstanding per receiving channel, so data from a later one
  cannot fill the gap in an earlier one.
- The receiver discards what arrived before the transfer is sent again. In the
  RAPIDS Beats design the per-channel reset does not reach the sink data path;
  the tile variants have not been checked.

## Second Attachments

HIVE and RAPIDS each attach at two boundary cells and use one at a time. With
`level` 3 addressing (DELTA-011), moving RAPIDS is a table change. With the
interim addressing by cell coordinate, HIVE gives senders the other coordinate,
and the transfers it reissues carry it. In the tile this is the root failover of
TILE_SPEC 11.4.

## Open Points

- The value of `cfg_path_timeout`, and whether a long timeout is enough.
- Commands share VC0 with data, so one can wait behind data until that drains.
- The aborted-packet marker for the CXS interface.
- A dead cell is not detected.
- The shadow bank doubles the route-table storage.
