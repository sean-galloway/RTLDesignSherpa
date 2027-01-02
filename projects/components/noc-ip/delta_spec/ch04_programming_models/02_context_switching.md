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

# 2. Drain and Reconfiguration (Proposed)

One protocol covers both reasons to change how packets are routed: a context
switch, and a reroute around a blocked path. Software (HIVE-C) drives it. New
routing is loaded alongside the old, the network is emptied, and every router
then swaps at a point where no packet can see both.

## 2.1 Control Channel

The commands travel on the [control channel](../ch02_blocks/07_control_channel.md),
a separate narrow link beside each data link. HIVE-C floods one command at a time
through the routers and waits for a single echo that confirms all of them.

## 2.2 Sequence

| Step | Command | Each router, before it echoes |
|---|---|---|
| 1 | FENCE_PORT (reroute only) | Fences the named link if it is on it; see 2.4 |
| 2 | UPDATE_ROUTE_TABLE / SET_ROUTING_MODE | Writes the shadow bank; traffic is unaffected |
| 3 | CONFIG_PREPARE | Stops accepting from each local and external port at a packet boundary where that source has no transfer open |
| 4 | DRAIN_COUNT (repeated) | Adds its packet counters into the echo |
| 5 | CONFIG_COMMIT | Makes the named bank active |
| 6 | CONFIG_ACTIVATE | Resumes injection |

: Reconfiguration sequence

Step 6 is separate from step 5 so that no router injects under the new routing
while another still holds the old. A repaired link is returned with UNBLOCK_PORT
after step 4, while the network is empty.

**Transfers are not split by a switch.** Each source drives `xfer_open` from the
first beat of a transfer to its last, and drops it for at least one cycle between
transfers. So when the network has drained, every transfer that had started has
been injected whole. A compute element must therefore mark its transfer
boundaries to its network interface.

## 2.3 Knowing the Network Is Empty

A router being empty proves nothing, because a packet may still be on its way to
it. Instead each router keeps two free-running packet counters:

- **created:** packets accepted from a local or external port, plus each extra
  copy made by multicast.
- **retired:** packets delivered in full to a local or external port, plus
  packets discarded.

Each DRAIN_COUNT echo returns the two sums and the number of routers counted.
HIVE-C runs waves one after another. The network is empty when the **retired sum
of one wave, plus the packets lost on fenced links, equals the created sum of the
next**, and both waves counted every router.

**Packets lost on a link.** For each link direction the sender counts packet
heads sent and the receiver counts heads received. The FENCE_PORT echo returns
both sums for the two ends of the link, and sent less received is the number of
packets that crossed and never arrived. Both counts are frozen by then, because
neither end uses a fenced link. HIVE-C adds the difference once for each link it
fences.

The counters only rise, and retired plus lost never exceeds created. A match across two
waves therefore means the two were equal at some instant between them, and with
injection stopped nothing can appear afterwards. This holds for any routing and
for multicast.

Tiles and external entities must keep accepting packets, or the drain cannot
finish.

## 2.4 Blocked Paths During a Drain

A packet caught on a dead path can never drain, so it is removed. A fenced link
is blocked at both of its ends.

- **Sending side:** a packet routed to a blocked port is discarded. The router
  retires it only if its head had not crossed the link. Once the head has
  crossed, either the far end retires it or it appears in the lost count. On a
  delivery link to RAPIDS or HIVE-C there is no router beyond, so the sender
  retires it either way.
- **Receiving side:** on FENCE_PORT, at both ends of the link, an open packet
  from that link is closed with a terminator beat (`TLAST = 1`, `TKEEP = 0`).
  Every receiver must discard a packet that ends this way. The router that
  delivers it retires it.
- **Credits:** UNBLOCK_PORT, applied while the network is empty, reloads the
  credit counters at both ends to the full FIFO depth and clears the link's
  head counts.

The network does not retransmit a discarded packet. The initiator of the
transfer retries it (section 2.6).

## 2.5 Failure of the Procedure Itself

If an echo or the drain does not finish within a HIVE-C deadline, HIVE-C first
fences any newly reported link and repeats the step with a new epoch. If that
also fails it flushes:

1. **FLUSH_BUFFERS.** Each router stops accepting at once, empties its FIFOs,
   frees all output ownership and multicast state, sends nothing, and drops
   everything that arrives.
2. **CONFIG_COMMIT**, naming the shadow bank if it was fully loaded, otherwise
   the active bank. Each router reloads all credits, clears the packet and link
   counters and leaves the flush state.
3. **CONFIG_ACTIVATE.** A source whose transfer was cut short keeps being
   drained and discarded until its `xfer_open` is low.

HIVE-C then sets its lost count to zero and checks every outstanding transfer.

## 2.6 Retrying Lost Transfers

Retry is end to end. Routers keep no copy of a packet.

**Finding the losses.** A terminator beat shows only a packet that was cut off.
A packet discarded before its head crossed a link leaves no trace at the
receiver. So after every reconfiguration that had a blocked port, and after
every flush, HIVE-C reads the byte count at both ends of each outstanding
transfer.

| Count | Meaning |
|---|---|
| Sent equals the length, received equals it | Complete |
| Sent equals the length, received is short | Lost: retry |
| Nothing sent | Not started: leave it outstanding |

: Judging an outstanding transfer

| Transfer | Byte counts from | Retry |
|---|---|---|
| MM2S, memory to tile | RAPIDS (sent), tile (received) | HIVE-C reissues the descriptor |
| S2MM, tile to memory | Tile (sent), RAPIDS (received) | HIVE-C cancels and reissues the descriptor, then the tile resends |
| Tile to tile | Both tiles | HIVE-C asks the source tile to resend |
| PKT_CONFIG | No reply | HIVE-C sends it again |
| PKT_STATUS | No reply | Not retried |

: Retry by transfer type

A transfer found lost is cancelled and retried whole. A lost PKT_DESC shows as a
descriptor that RAPIDS does not hold.

A tile counts bytes sent and received since its last CANCEL_RX, which clears
both. HIVE-C compares each with its own running total for that tile, adding the
length at every issue or resend and restarting the total after CANCEL_RX. RAPIDS
counts per descriptor.

**Rules that make a retry safe:**

- **One outstanding transfer per receiving channel.** Data carries no transfer
  number. If two were queued, data from the second could fill the gap in the
  first, and a damaged transfer would count as complete. A tile is one receiving
  channel.
- **The source keeps its data** until HIVE-C releases it: the DDR buffer for
  MM2S, the tile output buffer for S2MM and tile to tile.
- **A tile does not use partial input.** It starts computing only when the full
  length has arrived.
- **Cancel before reissue.** On CANCEL_RX the receiver resets its count and write
  position, so the retry overwrites whatever the first attempt wrote.

No sequence numbers are needed: the drain guarantees that nothing from the first
attempt can arrive after the retry starts.

**What RAPIDS needs.** The sink side of RAPIDS does not yet support this.

- CANCEL_RX must discard the data already buffered for the channel, as well as
  reset its scheduler. RAPIDS has a per-channel reset, but in the Beats design it
  does not reach the sink data path or its SRAM controller.
- READ_RX_COUNT needs a count per channel of bytes received for the current
  descriptor. The existing received-beat counter covers all channels together.

## 2.7 Firmware Outline

```c
// flood(command, body) targets all routers and returns the echo.
// lost_total survives between calls; a flush clears it.
int reconfigure(const route_set_t *routes, fault_list_t *faults) {
    for (int i = 0; i < faults->n; i++) {           // each newly blocked link
        counts_t c = flood(CMD_FENCE_PORT, faults->link[i]);
        lost_total += c.sent - c.received;
    }
    int bank = load_shadow(routes);                 // traffic still running
    flood(CMD_CONFIG_PREPARE, 0);

    counts_t prev = flood(CMD_DRAIN_COUNT, 0);
    while (!deadline_passed()) {
        counts_t next = flood(CMD_DRAIN_COUNT, 0);
        if (prev.retired + lost_total == next.created &&
            prev.routers == NUM_ROUTERS && next.routers == NUM_ROUTERS) {
            unblock_repaired_links();
            flood(CMD_CONFIG_COMMIT, bank);
            flood(CMD_CONFIG_ACTIVATE, 0);
            if (faults->n)
                retry_lost_transfers();             // section 2.6
            return 0;
        }
        prev = next;
    }
    return -1;                                      // section 2.5
}
```

How long a switch takes depends on the traffic in flight and has not been
measured.

---

**Next:** [Configuration Commands](03_configuration_commands.md)
