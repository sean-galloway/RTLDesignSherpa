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

# 6. Dynamic Rerouting (Proposed)

A path that times out twice is blocked from arbitration, and software computes
new routes around it.

## 6.1 Detection

- **Path:** one router output port and the link behind it.
- **Suspect, router link:** some VC has credits outstanding and no credit has
  come back for `cfg_path_timeout` cycles. A VC with nothing waiting in the
  neighbor is never suspect, so a packet stalled upstream does not implicate
  this link.
- **Timeout:** the router holds that VC and probes the neighbor, which answers
  with the number of free slots in that input FIFO. It is a timeout if there is
  no answer, or if the neighbor has more free slots than the sender has credits,
  which means flits or credits were lost. Equal numbers mean the neighbor is
  congested, not broken.
- **Delivery link to RAPIDS or HIVE-C:** suspect when TVALID waits for TREADY for
  `cfg_path_timeout` cycles. It is a timeout if the entity does not answer a
  probe or answers that it has room.
- **Two strikes:** two consecutive timeouts block the port. A returned credit
  (or an accepted beat) clears the count.
- **Blocked:** the port leaves arbitration on every VC until software unblocks
  it.
- **Commands:** a router also probes a link that keeps it waiting while it
  handles a command (see [Control Channel](07_control_channel.md)).

## 6.2 Rerouting

1. The router raises a port-blocked event on the Ocelus monitor bus, which does
   not share the mesh links.
2. HIVE-C computes new tables that avoid the link, in both directions.
   For a failed external link, the tables send that destination ID to the
   standby attachment. A packet entering from an external port is looked up like
   one from the local port.
3. HIVE-C runs the [drain and reconfiguration](../ch04_programming_models/02_context_switching.md)
   sequence.

## 6.3 Route Tables and Deadlock Freedom

Each router has an active and a shadow table of 90 entries, keyed by **input port
and destination** (`index = in_port * 18 + destination`). An entry is an output
port, or 7 for no route (discard). The boot table is XY.

A detour takes turns that XY forbids, so software computes tables by
**up\*/down\*** routing:

1. Build a breadth-first tree of the surviving links from router 3.
2. A link direction is *up* if it goes to a router nearer the root (the lower ID
   breaks a tie).
3. A legal route goes up zero or more times, then down zero or more times. It
   never turns from down back to up.

No cycle of channel dependencies can form, and every router stays reachable
while the mesh is connected. The input port in the key is what tells a router
whether a packet has already turned downward. A script check of every one, two
and three link failure that leaves the 4x4 mesh connected found all pairs
reachable and no dependency cycle.

Up\*/down\* routes can be longer than XY and load the links near the root more
heavily. Systolic, tree and custom modes assume a healthy mesh, so only table
routing is used while any port is blocked.

## 6.4 Limits

- RAPIDS and HIVE-C survive the loss of one attachment link each, through the
  [standby attachment](../ch03_interfaces/03_external_entities.md). Losing both
  cuts the entity off.
- A dead router, corrupted data, and a router stuck with full buffers are not
  detected by this scheme.
- A flit corrupted in place, with its credit still returned, is not detected.

---

**Back to:** [Index](../delta_index.md)
