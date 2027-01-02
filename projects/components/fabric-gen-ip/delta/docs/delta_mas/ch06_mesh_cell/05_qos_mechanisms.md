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

# QoS Mechanisms

> **IMPLEMENTED:** This chapter describes the `delta_mesh_cell` QoS mechanisms as built. The design is per the 2026-10-13 design spec (`docs/superpowers/specs/2026-10-13-delta-mesh-design.md`).

Delta decodes three QoS classes from the head flit. The output arbiter serves
class 0 first, then latency over bulk [Q4][Q5].

| Class | Name | Arbitration | Typical use |
|---|---|---|---|
| 0 | Config / control | Strictly highest | In-band table loads, mode switches, rapids control |
| 1 | Latency | Above bulk | Compute traffic with deadline requirements |
| 2, 3 | Bulk | Lowest | Background data movement |

: QoS class mapping

A head is class 0 when its qos field is 0, or when it is on VC0 with `sr_ptr`
equal to 1, which marks the mode-switch acks. A class-0 head beats aged
heads and the bulk reservation, so a sustained class-0 load starves the other
classes; keeping that load small is the sender's job. It still waits for the
packet that holds the output. A config packet addressed to the cell from its
local port is consumed there and is never arbitrated.

Two limits apply. A class-0 packet queued behind a lower-class head in the same
FIFO cannot pass it, so an unbroken class-0 stream from elsewhere can hold back
the acks and config writes queued there until it stops. A multicast waiting for
its children does not pass through the arbiter, and new grants on its child
outputs, class 0 included, wait for it.

## Strict Priority and Aging

Each input has a wait counter that runs while its head is eligible and not
granted. Once it exceeds the build parameter `AGING_LIMIT` (64) the head beats
every head that is not aged [D13].

## Bulk Minimum Reservation

Each output counts the cycles in which bulk is eligible and holds no grant. Near
the `AGING_LIMIT` horizon the next grant goes to bulk, ahead of aged heads, and
any bulk grant clears the count [D1][Q5].

## Threshold Then Weighted Round (Proposed)

> **PROPOSED 2027-01-01, not implemented.** Replaces aging and the bulk minimum
> reservation described above (Micro Architect direction: strict priority until a
> time threshold, then weighted arbitration).

Class 0 stays above this scheme. Each output serves latency over bulk strictly,
until an eligible bulk head has
waited `cfg_starve_thresh` cycles. It then runs one weighted round: a bulk packet
first, then the two classes alternate until each has used its weight. Weights
count packets, because a grant is held to TLAST. Inputs within a class are still
picked by `arbiter_matrix`.

| Setting | Reset | Meaning |
|---|---|---|
| `cfg_starve_thresh` | 64 | Bulk wait, in cycles, that starts a round; 0 = strict priority only |
| `cfg_lat_weight` | 4 | Latency packets per round |
| `cfg_bulk_weight` | 1 | Bulk packets per round |

: Proposed arbitration settings

The settings are written by config packet, in place of the `AGING_LIMIT`
parameter, and each weight is at least 1. The wait is counted per input, so a
bulk head already past the threshold starts the next round at once.

With k bulk inputs waiting on one output (at most 8), the last is granted within
about threshold + ceil(k / bulk weight) x (latency weight + bulk weight) packet
times, plus the packet already holding the output. The figure excludes
downstream stalls, multicast replication and config responses, which do not pass
through this arbiter. With a threshold of 0 there is no bound.

## Class Non-Interference

Priority alone does not isolate classes that share buffers: tree saturation in
one class can block unrelated traffic in a shared input buffer [P14: §15.5].
Delta's classes do share them. Each port has one FIFO per VC, and the VC comes
from the head flit independently of the class. Classes affect arbitration only.
Each class can have its own route, since the table key includes the class.

## Failure Mode: Aging Limit

If `AGING_LIMIT` is set too large, bulk waits a long time. If it is set too
small, latency traffic loses its advantage. The verification suite checks that
bulk keeps being served under a tree-saturation attack.

## References

- Duato, Yalamanchili, Ni, *Interconnection Networks: An Engineering Approach*, 2nd ed., Morgan Kaufmann, 2003 — starvation under priority and bulk reservation need [D1][D13].
- Dally & Towles, *Principles and Practices of Interconnection Networks*, Morgan Kaufmann, 2004 — separation of resources to avoid tree saturation [P14].
- Franklin et al. (eds.), *Network Processor Design: Issues and Practices, Vol. 1*, Morgan Kaufmann, 2002 — NPU QoS practice and ASPEN scheduler starvation prevention [Q4][Q5].
