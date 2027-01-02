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

A path is one output port and the link behind it. Its timer runs while the cell
has a flit to send and the link refuses it (no ready, no credit). A granted
input with nothing to send does not count, so a packet cut upstream does not
make healthy ports downstream expire. Two consecutive expiries of
`cfg_path_timeout` block the port, any transfer clears the count, and the cell
reports the event on MonBus. The local port reports but is never blocked.

With no new wires a cell cannot ask a silent neighbor whether it is congested or
broken, so `cfg_path_timeout` must exceed the longest legitimate stall. Blocking
a healthy link costs the packet in flight, which its initiator retries, and the
bandwidth of the link until a reconfiguration restores it. A blocked port is
never released on its own, because the receiver must first close the packet it
was taking.

## Commands

Commands are class-0 config packets on VC0, flooded one hop at a time over every
routed link, including P_DIA and P_DIA2. A cell takes the first sender as its
parent, forwards to every other live neighbor, waits for one message from each,
and then replies to its parent, adding in the replies it received. This replaces
the current acknowledgement, which is routed by dimension order back to the
origin and would cross the failed link.

- **Dead links travel in the command.** The fence lists every dead link. A cell
  at either end stops using it in both directions and does not wait for a reply
  across it. Without this a link that has failed one way leaves the healthy end
  waiting for ever.
- **A command that does not finish is issued again.** After a software time
  limit HIVE sends it with a higher epoch and a longer dead-link list, which
  covers a second link failing during the wave. A cell abandons the older epoch.
- **Commands do not use the local injection buffer.** Today's fabric-generated
  copies enter only when the local source is idle. Each output instead takes
  commands from its own small queue, ahead of latency and bulk data.

## Reroute and Context Switch

| Step | Action |
|---|---|
| 1 | Fence: send the dead-link list. A cell with a packet half received over a dead link closes it itself, with a tail beat marked aborted |
| 2 | Load the shadow route-table bank while traffic runs: one command for each target cell, carrying that cell's destination-to-port list |
| 3 | Stop accepting data packets at each local port, between transfers |
| 4 | Count packets until the network is empty |
| 5 | Make the named bank active in every cell, and set or clear the degraded flag |
| 6 | Resume |

: Reconfiguration sequence

A command is needed to load the bank because a cell accepts a table write only
from its own local port.

A sender waiting for a lost packet's credits may never reach a transfer
boundary. Step 3 therefore has a software time limit, after which the port stops
where it is and the open transfer is abandoned and reissued.

### Network-Empty Test

| Count | Taken at |
|---|---|
| Created | A head injected at a local port; plus N-1 where a multicast head is copied to N outputs |
| Retired | A head delivered at a local port |
| Discarded | A head dropped by any cell: blocked output, no route, or any other drop |
| Lost | Heads sent less heads received, over each dead link |

: Drain counts, data packets only

The network is empty when the retired, discarded and lost total from one
counting wave equals the number created in the next.

## Rerouting

Software computes **up\*/down\*** routes on the surviving links: a route goes
toward the root of a spanning tree zero or more times and then away from it, and
never turns back. Each cell takes a down-only path when one exists and otherwise
goes up. This works with the existing table key of destination and class.

A table swap only moves traffic that reads the table, which today means unicast
data in mode 0. While the **degraded** flag is set:

- all unicast, including control-class packets that now use dimension order,
  routes from the active table;
- the fixed-image modes 1-10, the DFT override and source routing are off;
- multicast is off, and HIVE sends unicast copies. The multicast tree is fixed,
  would stop at the dead link, and combined with up\*/down\* routes can close a
  dependency cycle on VC0.

A script check of unicast routes covered every failure of up to three links on
the 4x4 mesh, with and without the P_DIA tetrad diagonals: every connected case
reached all destinations with no channel dependency cycle. P_DIA2 was not
modelled.

## Effect on the Open Hazards

| Hazard | Proposed ruling |
|---|---|
| R1 mixed tables | Tables change only while the network is empty |
| R2 escape connectivity | Up\*/down\* on the surviving graph, for both VCs |
| R3 config crosses the failure | Commands flood hop by hop and replies follow parents |
| R4 drops lose credits | Drops are counted. The TILE_SPEC 11.10 resync restores the credits once the tile is quiescent |
| Design fork | Pinned forward. The mesh cell routes both directions from the table, so there is no adaptive return |
| Ordering | No packet is in flight across a table change, so a failover does not reorder |

: Proposed rulings

The network-empty test covers data packets only. TILE_SPEC 11.9 carries `credit`
packets on their own interface, so the tile must show separately that it is idle
before it sends a `set`.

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
- Commands share the VC0 buffers with data, so one can wait behind data in a
  neighbor until that moves.
- Loading takes one flood for each target cell.
- How the tile shows that its `credit` interface is idle.
- The aborted-packet marker for the CXS interface.
- A dead cell is not detected.
- The shadow bank doubles the route-table storage.
