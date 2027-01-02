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

# Routing and Configuration

## Routing Tables

> **IMPLEMENTED** — `delta_mesh_cell` contains a RAM routing table. The design is per the delta mesh design spec dated 2026-10-13 (`docs/superpowers/specs/2026-10-13-delta-mesh-design.md`).

Each `delta_mesh_cell` holds a RAM routing table. The lookup key is `(destination coordinate, QoS class)` and the result is `(output port mask, VC)`. Because QoS classes are isolated, each class can have an independent route to the same destination, giving path diversity without changing the cell datapath. The output port mask is 9 bits wide, one bit per cell port.

The table is a standard node-table implementation: one lookup per hop. That lookup penalty is why source-route mode (§7.3) exists for latency-critical systolic schedules.

## Reset Default

At reset every cell loads a hardwired dimension-ordered route toward the rapids boundary. The route is connected and acyclic by construction, so it forms a safe bootstrap path even before software loads custom tables. In-band config packets ride this default route.

## Table Constraints

The generator and the table-load checker enforce three rules that keep the mesh deadlock-free:

- VC0 entries must form a connected, acyclic subrelation in the extended channel-dependency graph. This is checked at table-load time, not just at reset.
- VC1 entries must be minimal, or must carry a misroute budget and create no indirect dependence on VC0.
- VC1→VC0 transitions are permitted at any hop; VC0→VC1 transitions are forbidden.

## In-Band Configuration

A config packet is one addressed to the cell itself and injected at that cell's own local port; the cell consumes it instead of delivering it. The config format is `{op (read/write), entry index, entry data}`. Reads return response packets on the local port so software can load-verify.

Per-cell loading is the primary way to install custom routes: N cells × M entries are written at boot, and individual entries can be rewritten at runtime. A cell takes a table write only from its local port, so a packet arriving from a neighbor cannot load it.

## Broadcast Mode-Switch

A broadcast mode-switch message switches the entire fabric to one of the standard modes. Every cell stores generator-emitted images for the standard modes in ROM or preloaded RAM. Each cell changes mode as soon as it consumes the message and returns a config read-response ack; the injector treats the mode as active when all acks are in. Packets in flight during the switch can be routed partly by each mode.

Mode 0 is custom — the per-cell unicast tables. Modes 1-10 are the standard fabric modes (modes 9 and 10 added 2026-10-15 for the P_DIA/P_DIA2 diagonal-axis K4 images). Switching among standard modes does not touch the custom tables.
