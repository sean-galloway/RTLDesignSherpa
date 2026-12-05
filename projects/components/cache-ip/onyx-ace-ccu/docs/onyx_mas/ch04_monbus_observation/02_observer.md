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

# Class Queues, Drop-and-Count and the Mask Layers

**RTL:** `onyx_monlite.sv:219-245` (class geometry, `TS_LO_W`), `248-330` (input stage),
`331-360` (grant time, window), `361-393` (lock-wait episodes), `395-491`
(classes, stored fields, layers), `493-641` (class queues, drain, losses,
the stamp), `642-725` (output queue, drop report, `USE_MONITOR`).

`onyx_monlite` is a drop-and-count observer: it drives nothing in the
measured path, a packet the MonBus will not take is dropped and counted,
and nothing backpressures `onyx_ccu` (handbook
`design/observers-do-not-drive.md`).

## Datapath

```
evt_* taps -> input stage (r_ev_*) -> admission (layers, window) -> per-instance queue,
              HOLD_DEPTH deep (g_cls[c].u_hold, the class's stored fields only)
           -> round-robin drain, one a cycle, payload rebuilt (unpack_pay)
           -> gaxi_fifo_sync u_out_q (OUT_DEPTH)
           -> monbus_valid / monbus_packet / monbus_timestamp
```

**Input stage.** Every event pulse and its payload are registered on
entry (`r_ev_*`; the valids reset, the payloads do not). The CCU's
same-cycle grant, gather and lock logic and the observer's window compare,
class queues and drop count are then separate timing paths: on the Genesys2
rig the worst onyx path had run from a cache's request address through the
grant into `r_dropped`, 23 levels. Every packet leaves one cycle later;
counts, per-class order and the gather latency (a difference of two
delayed events) are unchanged.

**Class queues.** Each of the `N_CL` class instances has its own
`gaxi_fifo_sync`, `HOLD_DEPTH` deep (`MON_HOLD_DEPTH` in `onyx_top`,
default 32): an unreset array read through its own pointer, so
distributed RAM on the FPGA. A queue stores only the fields its class's
packet carries (`c_pay`, `cls_pay_w(c)` bits: a gather's slot, verdict and
latency, a grant's requester, class and slot, a lock wait's requester and
duration, a slot for `MEM_READ` and `ABSORB`, nothing for `READ_WASTED`);
the class fixes the rest (a per-port class's port), and `unpack_pay`
rebuilds the 64-bit payload at the head. An admitted event is written if
its queue's `wr_ready` is high; an event at a full queue is **lost** and
counted (`w_lost`, up to 4 bits a cycle). The queue's `wr_ready` is its
registered not-full, so a full queue refuses even in a cycle it is popped;
at 32 deep that case is never reached on the rig's traffic.

| Class | Stored fields | Payload rebuilt |
|---|---|---|
| `GATHER_DONE` p | latency[15:0], PD, DT, slot | slot, DT << 8, PD << 9, p << 12, latency << 16 |
| `READ_WASTED` p | none (one unused bit) | p << 12 |
| `MEM_READ`, `ABSORB` | slot | slot |
| `TXN_START` | slot, class[2:0], requester | requester, class << 5, slot << 8 |
| `WRITEBACK` | requester | requester |
| `LOCK_WAIT` d | duration[15:0] | d, duration << 8 |

: Table 4.1a: Class queue contents (`onyx_monlite.sv` `c_pay` / `unpack_pay`)

Every entry also carries the low `TS_LO_W` bits of its event cycle's time
above these fields (see Timestamps below).

The mapping is an index transform and is proved, not only simulated:
`formal/onyx/onyx_monlite` asserts for every class that rebuilding the
stored fields gives the payload the first cut sent, written out
independently (`ap_pay_roundtrip`), and four mutants of the mapping each
fail it.

**Drain.** One queue a cycle, the first non-empty instance in rotating
order from the instance after the last one taken (`r_pick_rr`). The
picked head is written into the output queue only when the queue's own
`wr_ready` is high (`w_take`); otherwise it stays in its class queue. The take
is gated on the FIFO's `wr_ready`, not a shadow count: an earlier cut
lost a packet when a refused write vanished uncounted.

**Why class queues.** onyx's events cluster: a grant, a gather and a
memory AR routinely land in one cycle. The caches' two-intake engine lost 9
of 66 `TXN_START` packets in the first pair-rig run with a four-deep queue
and exactly the same with a sixteen-deep one, so the intake was the limit,
not the depth.

**Why 32 deep.** The first cut's class holders were two deep. Once the
reference rig gave each MonBus client its own tally lane, ready every
cycle, those holders were the observer's whole loss. A TB-side probe
recorded the observer's event vector each cycle on the three FULL
`observer_exact_test` cells, and a replay of the holder logic reproduced
the RTL's losses to the event:

| Cell | Cycles | Lost (2 deep) | By class | Longest run, TXN / MEM | Shared backlog | Least depth, round-robin |
|---|---|---|---|---|---|---|
| `r128k_we64` | 127,129 | 1,052 | MEM 518, TXN 395, GATHER 139 | 16 / 14 | 27 | 11 |
| `disjoint64k_we64` | 88,384 | 671 | MEM 358, TXN 261, GATHER 52 | 10 / 8 | 22 | 9 |
| `hot16_we179` | 164,237 | 478 | TXN 349, MEM 101, GATHER 28 | 8 / 6 | 10 | 6 |

: Table 4.1b: Where the two-deep holders lost events (FULL, depth 16, 10,000 a side)

The replay used the nine-class layout of that cut. `LOCK_WAIT` has since
become a class per requester (ch04/01), which adds two classes to the
rotation that are almost never busy (59 releases in the whole
`r128k_we64` cell). The rig measurements below are on the eleven-class
RTL.

The output queue never held more than one packet and never refused a
write, so the drain was not the limit: a grant and a memory AR each fire
every cycle for up to 16 cycles running with the gathers behind them,
about 2.5 events a cycle into a drain of one. The other four classes never
held more than two. A fullest-first drain needs 8 entries on the worst
cell, but it starves the rare classes behind deep ones and puts a compare
tree in the pick; round-robin needs 11. 32 costs the same distributed RAM
as 16 (a RAM32M is 32 deep), and on the replay it carries every cell with
each burst stretched to 1.25x, 1.5x and 2x its length (peak 20 of 32 at 2x
on `r128k_we64`), where 16 loses 15 events at 2x. With 32 the three cells
lose nothing in simulation and onyx's bins equal its exact counters, with
the measured path cycle-identical (the same event trace, cycle for cycle).

**Timestamps.** A class packet carries the `i_mon_time` of the cycle its
tap fired (for `LOCK_WAIT`, the release), not the cycle it leaves its
queue: on
`r128k_we64` an event waits up to 33 cycles there (12 at the 99th
percentile), and stamping on the way out let a `GATHER_DONE` carry an
earlier time than the `TXN_START` that opened its slot. The drop report
carries the cycle it is sent.

The encoding is the cheapest exact one: each queue entry stores the low
`TS_LO_W` bits of its event cycle's time (`r_ev_time_lo`, the input
stage's copy: every admitted event was registered there), and the head
rebuilds the 64-bit stamp:

```
stamp = { wrapped ? r_ts_hi_prev : now[63:TS_LO_W],  stored_lo }
wrapped = stored_lo > now[TS_LO_W-1:0]
```

`r_ts_hi_prev` takes the high part in each cycle whose low bits are all
ones. `i_mon_time` must advance exactly one a cycle (a free-running cycle
counter, as on both rigs), so every epoch ends on such a cycle and the register holds the
previous epoch's high part for the whole of the next. Nothing stored is
above all ones, so no head is wrapped during those cycles. There is no
carry chain between the pick and the output queue.

The rebuild is exact while an entry's age is below `2 ** TS_LO_W`.

- **With a drain that takes a packet every cycle**, an entry leaves within
  `HOLD_DEPTH * N_CL` cycles: under round-robin, it and each entry ahead of
  it wait at most `N_CL` picks. Add the input register:
  `TS_AGE_BOUND = HOLD_DEPTH * N_CL + 1`. `TS_LO_W = $clog2(TS_AGE_BOUND +
  2)` puts the last representable age above it: 9 bits at the defaults, a
  353-cycle bound against 511. (A tenth bit
  would cost no distributed RAM, since a RAM32M packs 6 bits, but it would
  double the depth a formal BMC needs to reach an age-out.)
- **Under backpressure** (`monbus_ready` low, so nothing is taken), the
  queue depth does not bound the age. A head whose stored bits equal
  `now + 1` is `2 ** TS_LO_W - 1` cycles old, the last representable age,
  and it leaves that cycle (`w_age_out`): it is taken if picked, otherwise
  dropped and counted in `w_lost`. Ages rise one a cycle. A class fires at
  most once a cycle and the time advances every cycle, so the stamps in a
  class queue strictly increase: the entry behind is at least a cycle
  younger, and it is checked from the cycle it reaches the head. No head
  ever passes that age. A time source that stalls would break this, since
  two entries could share a stamp; hence the cycle-counter requirement. No stamp can alias; a MonBus held off for 511 cycles costs
  events, counted, instead of wrong times.

The stamp is checked end to end by a BMC from reset against a shadow of
the class queues that keeps every event's full time (`ap_ts_exact`), in
two flats.

- **`formal/onyx/onyx_monlite_ts`** keeps the RTL's `TS_LO_W` and checks
  the stamp path, a wrap and same-cycle lock-wait releases to depth 10. It
  also checks that a drain ready from reset ages nothing out
  (`ap_no_age_ready`), and its cover reaches an age-out at step 33.
- **`formal/onyx/onyx_monlite_ts_l3`** forces `TS_LO_W` to 3 in its prep
  copy only, so heads pass the age the stamp cannot represent within depth
  18. With the age-out disabled, or moved off its age, `ap_ts_exact` fails
  at step 10.

The first `_l3` run failed on the RTL itself: the parked lock-wait
releases put two entries with one stamp, out of order, in one queue. That
is why `LOCK_WAIT` is now a class per requester (ch04/01). The reference
rig's three FULL cells match all 139,362 packets' stamps to their tap
cycles in simulation.

**Output queue.** `gaxi_fifo_sync`, `DATA_WIDTH` = packet + timestamp,
`DEPTH = OUT_DEPTH` (`MON_OUT_DEPTH` in `onyx_top`, default 16, a power of
two of at least 2). `r_eff_q` tracks its occupancy for the drop report.

## Drop-and-count

`r_dropped` is an 8-bit count of lost events (an event refused by a full
class queue, or a head aged out, up to `2 * N_CL` a cycle in `w_lost`),
saturating at `0xFF`. It is reported as a `PktTypeError` /
`AMBER_EV_DROPPED` packet carrying the count when it is non-zero, no event
was refused at an intake this cycle (`w_lost_in`; an age-out needs a
waiting head, which already blocks the report), no class queue is waiting, the output queue is empty and can take a write, and the error
layer is open; the report clears the count. `dropped_count`
(`mon_dropped`) is the live count. A masked drop report leaves the count
accumulating.

## The mask layers

The house MonBus is a low-bandwidth channel
(`vault/handbook/design/monbus-is-a-low-bandwidth-channel.md`), and every
per-transaction class floods it under sustained traffic, so the
integrator picks what is transmitted. Enables are 1 = on; masks drop the
bits that are set.

```
w_perf_on = cfg_mon_enable & cfg_perf_enable & ~cfg_pkt_mask[PktTypePerf]
w_err_on  = cfg_mon_enable & cfg_error_enable & ~cfg_pkt_mask[PktTypeError]
          & ~cfg_error_mask[DROP_CODE[3:0]]
fire[c]   = event[c] & w_perf_on & ~cfg_perf_mask[code[c][3:0]]
          & ~port_masked[c] & in_window[c]
```

| Layer | Input | Notes |
|---|---|---|
| observer | `cfg_mon_enable` | 0 is silent; nothing counts as lost |
| packet type | `cfg_perf_enable`, `cfg_error_enable`, `cfg_pkt_mask[type]` | Perf for the classes, Error for the drop report |
| class | `cfg_perf_mask[code[3:0]]` | bit 0 `TXN_START`, 2 `GATHER_DONE`, 3 `MEM_READ`, 4 `READ_WASTED`, 5 `ABSORB`, 6 `WRITEBACK`, 7 `LOCK_WAIT` |
| error code | `cfg_error_mask[code[3:0]]` | bit 9 the drop report |
| requester | `cfg_port_mask[N_REQ-1:0]` | `TXN_START` by the requester, `GATHER_DONE` / `READ_WASTED` by the answering port, `LOCK_WAIT` by the waiter, `WRITEBACK` only for the IO's (a cache write-back carries no port); `MEM_READ` and `ABSORB` are never port-masked |
| content | `cfg_addr_win_enable`, `cfg_addr_win_low`, `cfg_addr_win_high` | inclusive address window; disabled = everything |

: Table 4.2: Admission layers (`onyx_monlite.sv:430-491`)

A masked or out-of-window event is dropped **at the source**: it enters
no queue and is not counted as lost. The drop report says only what the
channel lost.

## The address window

onyx attributes its events by slot, so the window is evaluated once per
transaction:

- **At the grant** the grant address is compared with the window and the
  result stored in the slot's watch bit `r_slot_watch[slot]`. In the grant
  cycle itself the live compare is used (a memory AR may be taken in the
  grant's cycle).
- `GATHER_DONE`, `READ_WASTED`, `MEM_READ` and `ABSORB` read their slot's
  watch bit; `TXN_START` uses the live compare.
- `WRITEBACK` compares its own AW address; `LOCK_WAIT` the waiting
  candidate's address, latched when the episode starts.
- The drop report is never windowed.

## USE_MONITOR

`USE_MONITOR = 0` (`gen_no_monitor`) drives `monbus_valid`,
`monbus_packet`, `monbus_timestamp` and `dropped_count` to zero and never
reads the queue.
