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

# 7. Control Channel (Proposed)

The control channel carries reconfiguration commands, path probes and transfer
retry requests. It does not use the mesh data path: the routes may be what is
changing, and a stalled AXIS link must hold its data stable, so nothing can be
inserted into it.

## 7.1 Physical Link

Each direction of every router link and of every entity attachment has:

| Signal | Width | Meaning |
|---|---|---|
| `ctl_data` | 8 | Message byte |
| `ctl_valid` | 1 | A byte is present |
| `ctl_start` | 1 | First byte of a message |

: Control channel signals

A message is 13 bytes, sent in consecutive cycles, byte 0 first. There is no
ready signal. A receiver always has room: it keeps one register for each of
command, echo, probe, probe answer and entity report, and the rules below never send a second
message of a class before the first has been used. Probe traffic is sent ahead
of commands and echoes.

## 7.2 Message Format

| Bits | Field | Meaning |
|---|---|---|
| [3:0] | type | 1 command, 2 echo, 3 probe, 4 probe answer, 5 entity report |
| [7:4] | epoch | Number of the command |
| [23:8] | command | Code from [Appendix B](../appendix_b_commands.md) |
| [28:24] | target | Router 0-15, RAPIDS 16, all 31 |
| [31:29] | status | Echo: 0 good, other values an error |
| [95:32] | body | Command payload, echo data or probe fields |
| [103:96] | crc | CRC-8, polynomial 0x07, over bytes 0-11 |

: Control message format

A message with a bad CRC is dropped and reported (section 7.6).

## 7.3 Commands and Echoes

HIVE-C issues one command at a time and gives each a new epoch.

1. A router that receives a command with a new epoch takes the sender as its
   **parent**, applies the command if it is the target, and sends it on every
   other link that is not fenced.
2. It then waits until it has received one message of that epoch on each of
   those links: an **echo**, or a copy of the command from a neighbor that
   already had a parent. A copy carries no data.
3. When every link has answered and its own work is done, it sends one echo to
   its parent, adding in the data from the echoes it received.
4. The echo reaching HIVE-C from the first router means every reachable router
   is done.

Echoes only travel parent-ward, so nothing is counted twice and no routing table
is used. Epochs are compared only for equality. HIVE-C never reuses the epoch of the
command before, and its deadline is longer than any flood, so no message of an
abandoned command is still in flight. A router receiving a different epoch while
still waiting abandons the old command, and ignores later messages of it.

**A link that does not answer.** A router still waiting on a link after
`cfg_probe_timeout` probes it. With no probe answer it blocks the port, raises
PORT_BLOCKED, stops waiting, and sets status 1 in its echo. Status is combined
into the parent's echo, so HIVE-C learns that the command met a new fault and
fences that link.

Commands are not sent to external ports. For a command targeted at RAPIDS, the
router holding the active attachment passes it over that attachment and waits
for the answer. For a command targeted at a tile, the router passes it to the
local network interface. Router commands act on router n; READ_RX_COUNT,
READ_TX_COUNT, CANCEL_RX and RESEND with target n act on the network interface
of tile n. SELECT_ATTACHMENT is passed over both RAPIDS attachments.

**Fenced links.** FENCE_PORT names one end of a link. Each of the two routers on
that link stops using it, in both directions and for data and control, **as it
receives the command**, so neither waits for a message that cannot arrive. Both
close any open packet from it. UNBLOCK_PORT reverses this.

**Every command can be repeated.** If an echo misses its deadline, HIVE-C sends
the command again with a new epoch. CONFIG_COMMIT therefore names the bank to
make active rather than asking for a swap.

## 7.4 Command Bodies and Echo Data

| Command | Body | Echo data |
|---|---|---|
| FENCE_PORT | [3:0] router, [6:4] port | [31:0] heads sent, [63:32] heads received |
| UNBLOCK_PORT | [3:0] router, [6:4] port | none |
| UPDATE_ROUTE_TABLE | [0] bank, [3:1] input port, [57:4] 18 output ports of 3 bits, destination 0 first | none |
| SET_ROUTING_MODE | [1:0] context, [2] bank | none |
| CONFIG_PREPARE, CONFIG_ACTIVATE, FLUSH_BUFFERS | none | none |
| CONFIG_COMMIT | [0] bank | none |
| DRAIN_COUNT | none | [31:0] created, [63:32] retired |
| READ_RX_COUNT | [3:0] channel (ignored by a tile) | [31:0] bytes received |
| READ_TX_COUNT | [3:0] channel (ignored by a tile) | [31:0] bytes sent |
| CANCEL_RX | [3:0] channel (ignored by a tile) | none |
| RESEND | [4:0] destination of the transfer | none |
| SELECT_ATTACHMENT | [0] 0 = A, 1 = B | none |

: Command bodies

The number of routers counted does not fit in a DRAIN_COUNT echo beside two
32-bit sums, so each echo carries it in the target field, which has no other use
in an echo. The sums wrap modulo 2^32 and are compared for equality.

## 7.5 Probes

A probe asks the far end of one link about one VC. The body of a probe is [0] VC;
the body of the answer is [0] VC and [4:1] free slots in that input FIFO (an
entity answers nonzero if it has room). Probes
use no epoch, are never forwarded, and each port has at most one outstanding. No
answer within `cfg_probe_timeout` cycles counts as a dead link. RAPIDS and
HIVE-C answer probes on their attachments. Delivery links to tiles are not
monitored.

An **entity report** tells HIVE-C that an entity's injection has stalled for
`cfg_path_timeout` cycles. RAPIDS sends it on the control channel of its other
attachment, and that router raises ENTITY_STALL. HIVE-C then moves the entity
with SELECT_ATTACHMENT.

## 7.6 Ocelus Events

Routers report on the [Ocelus monitor bus](../ch02_blocks/06_dynamic_rerouting.md),
which HIVE-C reads through a monitor group. Packets use `PROTOCOL_CORE`, with the
NoC's unit ID, the router number as agent ID and the port as channel ID.

| Event code | Name | Packet type |
|---|---|---|
| 0x01 | PATH_TIMEOUT (first strike) | Timeout |
| 0x02 | PORT_BLOCKED | Error |
| 0x03 | PACKET_DISCARDED | Error |
| 0x04 | CONTROL_CRC_ERROR | Error |
| 0x05 | ENTITY_STALL | Error |

: NoC event codes

**Gathering.** The monitor path is separate wiring, so it works while the mesh is
stopped or broken. It uses the existing blocks in `rtl/amba/ocelus`:

- Each router is one monitor bus source.
- `monbus_arbiter` merges the 16 sources, as one stage or as four groups of four
  feeding a fifth arbiter.
- `monbus_axil4_axil4_group` sits beside HIVE-C. It supplies the timestamp, holds
  the records in its error FIFO, and raises `irq_out` while the FIFO is not
  empty. HIVE-C reads the records over AXI4-Lite.

HIVE-C must program the group so that these events reach the error FIFO: clear
bits 0 (Error) and 3 (Timeout) of `cfg_core_pkt_mask`, set the same bits of
`cfg_core_err_select`, and clear the event-code bits in `cfg_core_error_mask`
and `cfg_core_timeout_mask`.

**No event is lost at the router, and data never waits for one.** A router holds
a pending flag per port and event until the monitor bus accepts it. Discards are
counted while waiting, and the record carries the count in `event_data[31:0]`.

## 7.7 Time per Command

A message takes 13 cycles per hop. With HIVE-C at router 3, the farthest router
is seven links from HIVE-C, so a command and its echo take about 200 cycles on a
healthy mesh. A full set of route tables is 80 messages, about 16,000 cycles.
Both figures are calculated, not measured.

---

**Back to:** [Index](../delta_index.md)
