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
| 3 | CONFIG_PREPARE | Stops accepting new packets from its local and external ports, at a packet boundary |
| 4 | DRAIN_COUNT (repeated) | Adds its packet counters into the echo |
| 5 | CONFIG_COMMIT | Makes the named bank active |
| 6 | CONFIG_ACTIVATE | Resumes injection |

: Reconfiguration sequence

Step 6 is separate from step 5 so that no router injects under the new routing
while another still holds the old.

## 2.3 Knowing the Network Is Empty

A router being empty proves nothing, because a packet may still be on its way to
it. Instead each router keeps two free-running packet counters:

- **created:** packets accepted from a local or external port, plus each extra
  copy made by multicast.
- **retired:** packets delivered in full to a local or external port, plus
  packets discarded.

Each DRAIN_COUNT echo returns the two sums and the number of routers counted.
HIVE-C runs waves one after another. The network is empty when the **retired sum
of one wave equals the created sum of the next** and both counted every router.

The counters only rise and retired never exceeds created. A match across two
waves therefore means the two were equal at some instant between them, and with
injection stopped nothing can appear afterwards. This holds for any routing and
for multicast.

Tiles and external entities must keep accepting packets, or the drain cannot
finish.

## 2.4 Blocked Paths During a Drain

A packet caught on a dead path can never drain, so it is removed.

- **Sending side:** a packet routed to a blocked port is discarded. The router
  retires it only if its head had not crossed the link. On a delivery link to
  RAPIDS or HIVE-C there is no router beyond, so the sender retires it either
  way; otherwise the counts could never match.
- **Receiving side:** on FENCE_PORT, at both ends of the link, an open packet from that link is closed with
  a terminator beat (`TLAST = 1`, `TKEEP = 0`). Every receiver must discard a
  packet that ends this way. The router that delivers it retires it.

The network does not retransmit a discarded packet. The initiator of the
transfer retries it (section 2.6).

## 2.5 Failure of the Procedure Itself

If an echo or the drain does not finish within a HIVE-C deadline, HIVE-C starts
again with a new epoch. If that also fails it issues FLUSH_BUFFERS, which
discards everything in flight and clears the counters.

## 2.6 Retrying Lost Transfers

Retry is end to end. Routers keep no copy of a packet.

**Finding the losses.** A terminator beat shows only a packet that was cut off.
A packet discarded before its head crossed a link leaves no trace at the
receiver. So after every reconfiguration that had a blocked port, and after
every FLUSH_BUFFERS, HIVE-C checks each outstanding transfer with
READ_RX_COUNT. The network has drained, so the byte counts of the first attempt
are final. A tile counts received bytes since its last CANCEL_RX; RAPIDS counts
them for the descriptor on a channel.

| Transfer | Who reports the byte count | Retry |
|---|---|---|
| MM2S, memory to tile | Destination tile | HIVE-C reissues the descriptor |
| S2MM, tile to memory | RAPIDS channel | HIVE-C cancels and reissues the descriptor, then the tile resends |
| Tile to tile | Destination tile | HIVE-C asks the source tile to resend |
| PKT_CONFIG | No reply | HIVE-C sends it again |
| PKT_STATUS | No reply | Not retried |

: Retry by transfer type

A transfer whose count is short of its length is cancelled and retried whole.
A lost PKT_DESC shows as a descriptor that RAPIDS does not hold.

**Rules that make a retry safe:**

- **One outstanding transfer per receiving channel.** Data carries no transfer
  number. If two were queued, data from the second could fill the gap in the
  first, and a damaged transfer would count as complete.
- **The source keeps its data** until HIVE-C releases it: the DDR buffer for
  MM2S, the tile output buffer for S2MM and tile to tile.
- **A tile does not use partial input.** It starts computing only when the full
  length has arrived.
- **Cancel before reissue.** On CANCEL_RX the receiver resets its count and write position,
  so the retry overwrites whatever the first attempt wrote.

No sequence numbers are needed: the drain guarantees that nothing from the first
attempt can arrive after the retry starts.

## 2.7 Firmware Outline

```c
// flood(command, body) targets all routers; fault is NULL for a context switch
int reconfigure(const route_set_t *routes, const fault_t *fault) {
    if (fault)
        flood(CMD_FENCE_PORT, fault->far_end);
    int shadow_bank = load_shadow(routes); // traffic still running
    flood(CMD_CONFIG_PREPARE, 0);

    counts_t prev = flood_count();
    while (!deadline_passed()) {
        counts_t next = flood_count();
        if (prev.retired == next.created &&
            prev.routers == NUM_ROUTERS && next.routers == NUM_ROUTERS) {
            flood(CMD_CONFIG_COMMIT, shadow_bank);
            flood(CMD_CONFIG_ACTIVATE, 0);
            if (fault)
                retry_short_transfers();   // section 2.6
            return 0;
        }
        prev = next;
    }
    return -1;                             // retry, then FLUSH_BUFFERS
}
```

How long a switch takes depends on the traffic in flight and has not been
measured.

---

**Next:** [Configuration Commands](03_configuration_commands.md)
