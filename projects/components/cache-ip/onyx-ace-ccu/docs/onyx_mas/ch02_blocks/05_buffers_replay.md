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

# Snoop-Data Buffers and Replay Engines

**RTL:** `onyx_ccu.sv:1126-1293` (replay candidates, buffers, R select),
`1796-1856` (replay sequential).

## The buffers

One buffer per requester, `N_REQ = N_PORTS + 1` in all (`g_buf[a]`,
`onyx_ccu.sv:1218-1230`):

| Property | Value |
|---|---|
| Depth | `BUF_DEPTH = SLOTS * FILL_BEATS` words of `BUS_WIDTH` |
| Address | `{slot, beat}` (`BUF_AW = SLOT_W + BEAT_INDEX_WIDTH`) |
| Write port | one: the CD beat the buffer's CD pick chose (ch02/03), at `{w_sni_head[src], r_cd_beat[src]}` |
| Read ports | two, asynchronous: the requester's replay at `{r_rpl_slot, r_rpl_beat}`, and the absorption at `{r_w_slot, r_w_beat}` |
| Implementation | `(* ram_style = "distributed" *)`, `ramstyle = "MLAB"`; no reset; payload only |

: Table 2.6: Snoop-data buffer

The supplier's line lands in the buffer of the slot's **requester**, not of
the supplier: the replay reads only its own requester's buffer, and the
absorption reads the buffer of `r_dir[r_w_slot]`. A slot's rows are written
once per transaction (its one supplier's beats) and read after the gather.

At `SLOTS = 18` and `FILL_BEATS = 8` (64-byte lines on a 64-bit bus) each
buffer is 144 words, three buffers at two ports.

## The replay engine (one per requester)

| State | Content |
|---|---|
| `r_rpl_vld[d]` | the engine holds a slot |
| `r_rpl_slot[d]` | the slot |
| `r_rpl_beat[d]` | the buffer beat being presented |
| `r_rpl_cnt[d]` | beats replayed so far (the IO's RLAST) |
| `r_rpl_hold[d]` | the current replay beat was presented and not taken |
| `r_rpl_prio[d]` | the waiting replay has lost `RPL_PRIO_BURSTS` whole memory bursts: it goes at the next memory burst boundary |
| `r_rpl_lost[d]` | whole memory bursts the waiting replay has lost so far (saturates at `RPL_PRIO_BURSTS`) |
| `r_rpl_inb[d]` | the requester's current memory burst began while the replay waited (it will count) |
| `r_mem_own[d]` | memory owns the requester's R channel: a beat presented, its RLAST not yet taken |
| `r_mem_mid[d]` | a memory burst to the requester has had a beat taken and not yet its RLAST |

: Table 2.7: Replay engine state

**Candidate** (`onyx_ccu.sv:1170-1195`): requester `d` considers its
slots that are gathered, have their AR taken, are supplied or carry no
data (`r_dt | r_nodata`), are not an IO write, are not yet replayed, and
are not the one the engine already holds. It chooses among them with the
**hybrid slot pick** (Chapter 2.4). That is the lowest such slot by
default, and the turn-holder from the requester's pointer `r_rplc_ptr[d]`
once `r_rplc_ovt[d]` has reached `SLOT_PICK_T`. Each requester, the caches
and the IO, has its own pointer and counter, reset to 0. A take is the
engine **loading** the slot (`onyx_ccu.sv:1843-1848`). A ready slot is
overtaken by at most `(SLOT_PICK_T + 1)(SLOTS - 1)` loads of its
requester. This is onyx BUG-008. A plain lowest-first scan let two lower
slots that alternated keep a higher one waiting without bound (`ap_l2_rpl`
at K = 1, `ap_l2_rplovt` at K = 4). BUG-006's K-burst rule does not help here: it
bounds the memory preempting a replay that is already loaded, not this
pick. An idle engine loads the candidate, starting at
beat 0 for a cache and at the IO's address offset within the line
(`r_io_araddr[OFFSET_W-1 -: BEAT_INDEX_WIDTH]`) for the IO.

**Beats:**

- a no-data slot (CleanUnique, MakeUnique) replays one beat: data 0,
  RLAST 1;
- a cache's supplied slot replays the whole line, beats 0 to
  `FILL_BEATS - 1`, RLAST on the last;
- the IO's supplied slot replays `io_arlen + 1` beats from its offset,
  RLAST when `r_rpl_cnt == r_io_arlen` (the read lies within the line; the
  simulation check enforces it, ch02/07).

Replay beats carry `RID = r_arid[slot]`, `RRESP = OKAY`, `RUSER = 0`. On
the last beat's handshake `r_rpl_done` sets and the engine frees.

## The R select (one per requester)

Each requester's R channel is driven by one of two sources
(`onyx_ccu.sv:1232-1293`):

```
mem_want  = the router forwards a memory beat to this requester
rpl_pres  = r_rpl_vld & (r_rpl_hold | ~mem_want | (r_rpl_prio & ~r_mem_own))
mem_pres  = mem_want & ~rpl_pres
```

A memory beat has priority over a replay beat that has not yet been
presented; once a replay beat is presented and not taken (`r_rpl_hold`), it
stays presented, so the R payload never changes under RVALID (AXI
stability, `ap_r_stable`). A memory beat refused this way waits on the
memory R channel (`mem_rready` low).

That priority alone starves a replay (onyx BUG-006, found by the liveness
harness): `r_rpl_hold` arms only after a replay beat was presented, and a
requester whose fills stream back to back from memory always has a memory
beat wanting its channel, so a pending upgrade's one beat was never
presented. So a waiting replay counts the memory bursts it loses, and
after `RPL_PRIO_BURSTS` of them it takes priority:

- a burst counts when its first beat is taken while the replay waits
  (`r_rpl_inb`, from `r_mem_mid` low at that beat) and its RLAST is then
  taken (`r_rpl_lost` steps); the burst already running when the replay
  loaded does not count;
- on the `RPL_PRIO_BURSTS`-th counted burst `r_rpl_prio` sets, and from
  the next memory burst boundary for the requester -- never while memory
  owns the channel (`r_mem_own`, set by any beat presented to the requester
  and cleared when the beat with RLAST is taken, so it covers both a burst
  in progress and a beat presented and refused) -- the replay is presented
  ahead of memory and keeps the priority to its last beat, so it goes out
  whole;
- the replay's load and its last beat clear the count and the priority.

A presented beat of either source is never replaced by the other before
its handshake: `r_rpl_hold` holds a replay beat, `r_mem_own` a memory beat
(keyed on the handshake alone, a refused memory beat lost the channel to
the replay and RID changed under RVALID -- the safety prove's
`ap_r_stable`) (`onyx_ccu.sv:1138-1168`, `1243-1248`, `1796-1856`).

**Bound.** A loaded replay waits at most the remainder of the burst
running when it loaded plus `RPL_PRIO_BURSTS` whole bursts --
`(RPL_PRIO_BURSTS + 1) * FILL_BEATS` memory beats for a cache -- plus the
requester's RREADY and the memory's stalls, then goes out contiguously.
Until then the order is the pair fabric's (memory first), so cycles change
only where more than `RPL_PRIO_BURSTS` bursts for the requester run back to
back while a replay waits. The R channel of a cache already carries beats
of different IDs interleaved (a replay presented in a gap of a memory
burst), which jet_prime_fill demuxes by ID; the boundary rule only avoids
adding more.

**Why `RPL_PRIO_BURSTS = 4`.** Giving the replay priority at the first
boundary (A, replay, B where the pair fabric runs A, B, replay) cost the
reference rig's thrash cells up to 3 % on the board (r64k_we64 depth 8
+3.13 %; 27 of 55 sweep cells identical to the pair fabric, against 42
before the fix). The sweep in simulation (onyx_hot_set_test as the cell
reproducer, run cycles against the pre-fix design):

| Cell | Priority at first boundary | K = 2 | K = 4 | K = 8 |
|---|---|---|---|---|
| r64k_we64, depth 8 | +2.0 % | +0.8 % | +0.16 % | +0.08 % |
| r128k_we64, depth 8 | | +0.5 % | +0.18 % | 0 |

: Table 2.8: Replay priority burst count (`RPL_PRIO_BURSTS` = K), run cycles vs pre-fix

With the priority term removed altogether r64k_we64 is +0.08 %, so the
remaining cost at K = 4 is under 0.2 % and K = 8 buys at most 0.1 % more for
a bound nearly twice as long. r64b_we64 depth 4 keeps the BUG-004 grant
order's -3.2 % at K = 4 (that gain disappears with the same-line defer
removed, not with the replay rule).

The R outputs are a combinational mux
of the memory R inputs and the buffer's asynchronous read: a cache's or the
IO's `RVALID`, `RDATA` and `RLAST` follow `mem_rvalid` and `mem_rdata` in
the same cycle when the memory beat is selected.

## Why per requester

A requester with a supplied line and a memory read on another slot may be
offered both in one cycle; one engine per requester, and the memory beat
first until a waiting replay has lost `RPL_PRIO_BURSTS` bursts, keeps each
requester's R channel a single AXI stream while
different requesters' channels proceed in parallel. `ap_route_rpl` states
that a replayed beat belongs to a gathered slot of that requester that was
supplied or needs no data.

## Relationship to the HAS

HAS Chapter 3.4 says the replay engine "serves the port's oldest slot".
The RTL serves the lowest eligible slot, with a bounded turn for the
others (the hybrid pick, Chapter 2.4). That is not necessarily the
oldest. Correctness does not depend on age, because a cache demuxes by
ID. Fairness has a bound instead: a ready slot waits for at most
`(SLOT_PICK_T + 1)(SLOTS - 1)` other loads (BUG-008).
