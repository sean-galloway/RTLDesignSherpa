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

# Memory Read Path: AR Stage, Hold and R Router

**RTL:** `onyx_ccu.sv:1047-1107` (AR candidate, hold, payload),
`1109-1124` (R router), `1776-1794` (sequential).

## The AR candidate

The memory AR stage picks a slot that is ready to read using the
**hybrid slot pick** described below (`w_marc_elig`, `w_marc_vld`,
`w_marc_slot`, `onyx_ccu.sv:1071-1090`). A slot is ready when:

```
r_vld & r_ar_taken & ~r_nodata & ~r_mem_issued & ~r_dt
  & (DEFER_AR ? w_gathered : w_ac_all)
  & ~(write port holds a burst to this line)
```

- `DEFER_AR = 0`: once every peer has **accepted** its AC. With idle peers
  the CRs return before the first memory beat and nothing waits; this is
  the pair fabric's timing.
- `DEFER_AR = 1`: once every CR is **in** with no DataTransfer
  (`~r_dt` and `w_gathered`). Every issued read is a necessary one; every
  miss served from memory pays the gather first.
- A slot with no peers (the IO's ReadNoSnoop) is all-accepted and gathered
  from the grant, so its read is a candidate as soon as its AR is taken.
- **The write-in-flight hold (onyx BUG-002).** While the write port holds a
  burst (`w_wfly_vld = r_wstate != W_IDLE`) to the slot's line
  (`r_wfly_line`, captured at the burst's selection), the slot is not a
  candidate. AXI orders nothing between a read and a write in flight, and a
  snooped cache that has already completed its own write-back answers
  Invalid or Shared, so stale beats would be forwarded. The simulation
  check (`onyx_ccu.sv:2003-2005`) applies to reads whose bytes are used: a
  supplied slot's read, presented alongside its own absorption, is
  discarded.

### The hybrid slot pick

Three choices among table slots use the same rule: the memory AR (here),
each requester's replay load (Chapter 2.5), and the absorption
(Chapter 2.6). The rule is `slot_pick`, `onyx_ccu.sv:596-638`.

- **Default: the lowest eligible slot.** This is what onyx did before
  2026-11-29. It keeps the write combining that the low slots give.
- **Turn-holder.** Each pick keeps a rotating pointer (`r_mar_ptr`,
  `r_rplc_ptr[d]`, `r_absc_ptr`). The turn-holder is the first eligible
  slot at or after the pointer, wrapping from `SLOTS - 1` to 0. It is
  computed with a double-width masked priority encode: two lowest-first
  scans side by side and a 2:1 mux, with no modulo.
- **Overtake counter.** `r_mar_ovt`, `r_rplc_ovt[d]` and `r_absc_ovt`
  count the takes that went to a slot other than the turn-holder. Each
  saturates at `SLOT_PICK_T` (default 64). At `SLOT_PICK_T` the pick is
  forced to the turn-holder. The mux select is a compare on the counter
  flop, so it does not depend on the eligibility vector.
- **Advance.** The pointer moves only when the turn-holder itself is
  taken, by default or forced. It moves to the turn-holder plus one, and
  the counter clears.

A take is the AR handshake here, the replay load in Chapter 2.5, and the
write port selecting the absorption in Chapter 2.6. The turn-holder is
recomputed from the pointer every cycle. If it leaves eligibility without
being taken, the next eligible slot becomes the turn-holder and the
counter keeps its count. Clearing the counter there would let a
turn-holder that flickers, as the memory AR's does through the
write-in-flight hold, reset it forever. An AR that has been presented is
held until its handshake (`r_mar_vld`, `r_mar_slot`; `ap_mar_stable`),
whatever the pointer says. `r_mar_th` records whether it was the
turn-holder when it was presented, and that is what the handshake uses.

**Bound.** Write `T` for `SLOT_PICK_T`. Between two pointer advances, at
most `T` other slots are taken, then the turn-holder. While a slot `s`
stays eligible, the turn-holder lies cyclically between the pointer and
`s`. Each advance therefore shortens the pointer's distance to `s` by at
least one and never passes it. The distance starts at no more than
`SLOTS - 1`, so after at most `SLOTS - 1` advances `s` is the
turn-holder, and it is taken within `T` more takes. A take that is not the
turn-holder's goes to the lowest eligible slot, which lies below the
turn-holder. So the interval whose turn-holder is slot 0 has no such
takes, and a run through all `SLOTS` turn-holders spends at most
`(SLOTS - 1) T` of them. `s` is overtaken at most `(T + 1)(SLOTS - 1)`
times, which is 1105 at the defaults. An exhaustive model (SLOTS 1 to 5,
T 1 to 4, adversarial eligibility, with the held memory AR) reaches
exactly that bound. The AR that was already presented when `s` became
eligible does not raise it.

The bound holds for as long as `s` stays eligible. The replay eligibility
terms only fall when the slot is taken. The absorption's can drop and
return through the old write-back hold (`w_abs_old_wb`, which follows the
caches' AW channels; Chapter 2.6), and the memory AR's through the
BUG-002 hold. Either restarts the count.

A pure rotation (always the turn-holder) has a bound of `SLOTS - 1`. On
the board it cost up to 19 % more cycles on the all-write 4 KB hot set,
because it lost lowest-first's combining. In the sim sweep (2, 4, 8, 16,
32, 64), 32 was the smallest value within 0.5 % of the lowest-first cycles
on every swept reference-rig hot-set cell. On the board, 32 still cost
3.6 % on the all-write 4 KB set at depth 8 (210,512 against 203,161
cycles). 64 was tried on the board and cost 3.1 % on the same cell
(209,409 cycles) and 1.3 % at depth 2, with every other cell within
0.5 % of lowest-first on SEL 4 and within 1.5 % on SEL 5. Raising `T`
does not recover that cell: lowest-first's 203,161 is one particular
schedule (SEL 5 ran the same cell in 208,937 cycles before the change),
and any change to the pick order moves off it. `SLOT_PICK_T = 64` is the
default (accepted 2026-11-30, Sean). At 8 and 16
the all-write 4 KB set still cost up to 4.1 % and 1.7 %. From 16 up the
cost is no longer systematic: cells move by up to about 2 % in either
direction (64 is 0.7 % slower on one cell). A pure lowest-first scan has no
bound at all: the liveness harness showed it failing at the absorption and
the replay (onyx BUG-007, BUG-008).

## The AR hold

```
w_mar_vld  = r_mar_vld | w_marc_vld
w_mar_slot = r_mar_vld ? r_mar_slot : w_marc_slot
```

A candidate presented and not taken is latched (`r_mar_vld`, `r_mar_slot`)
and presented again, unchanged, every cycle until `mem_arready`
(`ap_mar_stable`). A DataTransfer arriving while the AR is presented does
not withdraw it; the read issues and its beats are dropped. The handshake
sets `r_mem_issued` and clears the hold.

`mem_arvalid` and the AR payload are functions of registers only (the
table, the hold, the write port's state): no memory-side input reaches them
combinationally.

## The AR payload

| Field | A cache's read | The IO's read |
|---|---|---|
| `mem_arid` | `IW'(slot)` | `IW'(slot)` |
| `mem_araddr` | `{r_line, OFFSET_W'(0)}` | `r_io_araddr` |
| `mem_arlen` | `FILL_BEATS - 1` | `r_io_arlen` |
| `mem_arsize` | `BYTE_W` (full width) | `r_io_arsize` |
| `mem_arburst` | INCR | `r_io_arburst` |
| `mem_arlock` | 0 | `r_io_arlock` |
| `mem_arqos`, `mem_arregion` | 0 | `r_io_arqos`, `r_io_arregion` |
| `mem_arcache`, `mem_arprot`, `mem_aruser` | the slot's, from the requester's AR | the slot's |

: Table 2.5: Memory AR payload (`onyx_ccu.sv:1093-1107`)

The IO's fields come from one capture register set, valid because one IO
read is in flight at a time (ch02/07).

## The R router

A memory beat names its slot by `mem_rid[SLOT_W-1:0]`; the upper ID bits
are ignored. The router classifies it (`onyx_ccu.sv:1120-1124`):

```
live = mem_rvalid & r_vld[s] & r_mem_issued[s] & ~r_mem_done[s]
fwd  = live & w_gathered[s] & ~r_dt[s]     -> to requester r_dir[s]
drop = live & r_dt[s]                      -> consumed, discarded
else                                       -> held (mem_rready low)
```

- **Forward:** the beat goes to the requester's R select (ch02/05) with the
  slot's `r_arid` as RID and the memory's RRESP, RUSER and RLAST.
  `mem_rready` is that requester's RREADY when the R select presents the
  memory beat, so the memory R channel waits on the requester
  combinationally.
- **Drop:** a peer supplied the line; `mem_rready = 1` and the beat is
  discarded.
- **Hold:** the gather is not complete (only possible with `DEFER_AR = 0`).
  The memory R channel stalls for the bounded remainder of the slowest
  peer's service; with idle peers it does not happen. The bound needs each
  peer to answer its snoop without waiting on its own reads, which
  IHI0022E C6.6.1 requires of an ACE master. The interconnect may hold AR
  progress behind snoops, and amber, jet and jet-prime are proven to
  answer with their fill's R held anywhere. A cache that withheld the
  answer until its own fill completed would deadlock here behind a memory
  that interleaves read bursts. Memory presents another slot's beat and
  must hold it. onyx holds that beat for the gather. The gather waits on
  the cache, and the cache's remaining beats are queued behind the held
  one. This is the onyx ISSUE-006 counterexample (`prove_mf_ilv`), and
  basalt below onyx (rig SEL 6) interleaves. `DEFER_AR = 1` has no hold.
- **No read outstanding:** `live` requires the slot to have a read issued
  and undrained. A beat for anything else is a memory fault: it is held,
  never routed, and the simulation check names it
  (`onyx_ccu.sv:2006-2007`). The qualifier was added at onyx's first formal
  run, where a beat nobody asked for was forwarded to whatever port a stale
  slot named (TASK-001 step 4).

`RLAST` on a consumed beat (forwarded and taken, or dropped) sets
`r_mem_done`. Beats of different slots may interleave on a cache's R
channel; AXI permits it per ID, and jet-prime's fill engine demuxes by ID.

## What the harnesses state here

`ap_mar_legal` (the AR only for a slot with every AC accepted and no
DataTransfer known, unless held), `ap_mar_stable`, `ap_mar_no_wr_race`
(BUG-002), `ap_route_mem` (a forwarded beat belongs to a gathered slot with
no supplier and carries the requester's own ID), `ap_r_inflight` /
`ap_r_beats` (each cache sees exactly the IDs it issued, none after their
last beat, and every AR gets its beats), and `ap_mo` (the memory bookkeeping matches the reads
actually outstanding).
