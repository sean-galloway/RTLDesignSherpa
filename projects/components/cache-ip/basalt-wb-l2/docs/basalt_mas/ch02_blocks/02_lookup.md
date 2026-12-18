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

# Lookup and the Verdict

**Unit:** `basalt_ctrl`.

## The pick

In each pick cycle (the cycle after a verdict, or any idle cycle):

1. **An errored fill's invalidation** takes the cycle first: one tag write, no lookup (Chapter 2.4).
2. Otherwise **the read slot's walk holding a victim claim** takes the cycle once its wait has cleared (ISSUE-001, below).
3. Otherwise **a write slot that was sent back to `WAIT`** takes the cycle once its wait has cleared, ahead of the round robin (ISSUE-001), except on the read slot's turn when the read slot is a candidate. Every write pick hands the turn to the read slot, so a run of claimed write picks, each woken by an owner's release, cannot hold off the read slot's walk; a claimed write loses at most one pick to it (ISSUE-001, Micro Architect 2026-12-18; the `rsturn` cells of `test_basalt_reblock`).
4. Otherwise **round robin by class** among: the read table, the write slot (its first lookup, from the cycle after its AW; a deferred lookup once its WLAST is in; or a step of its walk), and the read slot's walk.
5. **Within the read table**, onyx's `slot_pick`: the lowest eligible entry, or the turn-holder (first eligible at or after `r_rt_ptr`) once `r_rt_ovt` reaches `SLOT_PICK_T`, so an eligible entry is passed at most `(SLOT_PICK_T + 1)(RD_INFLIGHT - 1)` times (Chinnakonda §9.3 asks for oldest-first; this is the bounded form the family uses).

**Reads on different IDs complete out of AR order** (AXI allows it; only same-ID reads are ordered, Chapter 2.1). The pick is by entry index, not by age, so a new read that lands in a freed low entry is looked up ahead of older reads still waiting. Where the reads serialize through one resource the effect is wholesale: in a flush (Device reads over dirty lines, every read an EP access through the one read slot), each read waits on the slot, and when it frees the lowest eligible entry, usually the one just refilled, takes it. With eight reads in flight on distinct IDs, 248 of 256 flush bursts complete ahead of an older AR (`test_basalt_flush`). A master or checker above basalt must match R bursts to its reads by `RID`. The rigs' read checker matched them in AR order and counted the reordered, correct beats as wrong (BUG-001); it now matches by `RID` (rtl/amba BUG-043), and the rigs judge their multi-ID rows with its order-free address-hash compare.

## The verdict

| Verdict | When | Action |
|---|---|---|
| `WAIT` | the line has an owner; or a resource is missing (see below) | record the wait vector |
| `HIT` | Valid tag match, no owner, class `LINE` or `PART` | read: a hit job into the entry's hit buffer, `l1_repl` hit. Write: the write slot owns the way; Dirty set at the verdict; the beats are merged under their strobes (Chapter 2.6) |
| `ALLOC` | `LINE`, miss, a free MSHR (reads only), a victim way, a free victim entry if the victim is dirty | the victim way takes the new tag at the verdict (Valid, Dirty for a write), owned by the MSHR or the write slot until its data is in; a dirty victim takes a victim entry; `l1_repl` update |
| `PASS` | `PART` miss, the read slot free (a read) | the slot owns the line until memory answers |
| `TAKE` | `EP`, the slot free, and no overlap with any other write slot's range | the slot owns the burst's whole line range and starts its walk |

: Table 2.2: Verdicts

**Resource waits.** An allocating read with no free MSHR waits on every MSHR bit (`MSHR_FULL`); a dirty victim with no free entry waits on every victim bit (`VICT_FULL`); a set whose ways are all reserved waits on the owners that reserve them; a `PASS` or `TAKE` with the slot busy waits on the slot.

**A waiting write keeps its claim** (ISSUE-001). Once a write slot's lookup is told `WAIT`, and until its next verdict, the write holds a claim. The claim stops later lookups from blocking the write again.

- **Reads yield.** While the claim is held, a read-table lookup is told `WAIT` instead if it would:
  - reserve a way of the write's set;
  - take a victim entry while the write waits for one;
  - take the read slot for a pass or end-point read over the write's range;
  - take the read slot for an end-point read while the write waits for victims.

  The read waits on the write slot's claim bit (busy bit `B_WP + q`). A parked entry holds nothing, so the wait cannot close a cycle. The read slot's walk never waits on a claim, and a walking write with a claim waits only on owners and victim entries, never on a read-table entry or a younger write.
- **A walking write keeps the victim part.** An end-point write walking its range that is told `WAIT` on a victim entry (a dirty line with no free entry, or a victim entry that owns a line of the range) holds the claim too, until its next walk verdict. Reads then may not take a victim entry, and the walk takes the next pick. It needs no set or range part: the walk owns its range, so a read overlapping it already waits on the owner. Without it, reads with a dirty victim could take each freed entry ahead of the walk, and the walk's rounds would be bounded only by the dirty lines in the whole cache (ISSUE-001, Micro Architect 2026-12-16).
- **Younger writes yield the victim entries too.** While an older write slot holds a claim and waits for a victim entry, a younger write slot's lookup that would take one (an allocation with a dirty victim, or its own walk's dirty line) is told `WAIT` on the older slot's claim bit (`w_wpb_old`). Only an older claim holds a write back. The older slot's next verdict waits only on victim entries and the owners of its own range, and no younger slot can own in that range (it would have waited on the older owner), so the wait cannot close a cycle. Without it, a younger write whose lookup is in flight when the entry frees takes it ahead of the claimed walk, and the freed write slot is refilled by a new AW that can do the same again, so the walk's victim rounds have no bound (ISSUE-001, 2026-12-17).
- **The read slot's walk keeps a victim claim too.** A walk step of the read slot (an end-point read) that is told `WAIT` because no victim entry is free holds a claim until its next verdict (`r_rs_vc`). Meanwhile any other lookup that would take a victim entry (a read's or a write's allocation with a dirty victim, or a write's walk reaching a dirty line) is told `WAIT` on the victim entries instead, and once the read slot is a candidate it takes the next pick, ahead of a claimed write slot. The read slot already passes write claims at its own verdict, so the two claims never wait on each other. The wait after a dirty line's own copy (`WALK_DIRTY`) holds no claim. Without it, a read whose lookup was in flight when the entry freed took it ahead of the read slot's walk at every round. The read slot then had no bound under steady read traffic, and neither did any write waiting on it (ISSUE-001, Micro Architect 2026-12-18; the `rswalk` cells of `test_basalt_reblock`).
- **The write goes first.** Once its wait clears, its claim takes the next pick for the write slots ahead of the round robin (the pick, step 3), unless the read slot's victim claim takes it (step 2). The slot picked is the oldest candidate that holds a claim or walks. Every walking slot is older than every slot in `W_LOOK`, since a younger slot is not picked while an older one is in `W_LOOK`. So a walk that is a candidate is never passed over for a younger write's claim, and a claimed `W_LOOK` slot goes first otherwise. Without the walking part, a walk woken from an MSHR wait (it holds no claim) lost the pick to every younger `W_LOOK` slot whose claim woke in the same cycle. Its pick was then bounded only by those slots' own rounds (ISSUE-001, W_WALK, Micro Architect 2026-12-17).
- **The wake sticks.** A waiting slot (a write slot, the read slot's walk, or a read-table entry) is a pick candidate from the first cycle in which any bit it waits on is clear, and stays one until its next verdict (`r_ws_wk`, `r_rs_wk`, `basalt_rtab`'s `r_wk`). Without this, a new owner could take the freed bit before the slot is picked and leave it waiting again: a read lookup already in flight when the read slot frees can take the slot for an end-point read elsewhere, and a read in another set can take a freed MSHR. The read table had the same gap (a parked read could be passed over without bound by reads taking the freed slot or MSHR first). Neither new owner blocks the write, so the re-lookup checks the real state; a new owner that would block it is one the read rules above already hold back. A formal cover found this case after the claim was in (2026-12-15).

**No claim** is held while the write waits on another write slot or on an older slot's claim, or after an early lookup's `DEFER` (waiting for its own last W beat). Both waits end on upstream W. A claim held through them would make reads wait on upstream W, through the write. Without the claim, a read waits on a write only when the write owns its line.

**The bound.** Once the write holds a claim, every further `WAIT` comes from one of three sources:
- an owner, reservation or walk already in place when the claim was taken;
- the one victim entry it finds it needs only after its earlier wait clears;
- a fresh epoch after a `DEFER` or a wait on an older write slot.

There is at most one `DEFER` per write, and at most `WR_SLOTS - 1` older slots it can wait on. So the write's lookup rounds are bounded. Without the claim, a read could win the race to a freed way of the write's set, or to the read slot, and send the write back to `WAIT` with no bound on how often (the `cp_ws_relost` cover of `formal/basalt/basalt_top_bounds`).

**The victim way** is `l1_repl`'s choice, as amber's (no invalid-way preference, which keeps the cache_sim parity of PRD criterion 2), unless that way is **reserved**: held by an MSHR or the write slot, or still being copied out by a victim entry. Then the first unreserved way is taken and `cnt_repl_fallback` counts it.

**Allocation writes the tag early.** Writing the new tag at the verdict, owned, means the old line has left the array at once (its dirty copy in the victim entry, which owns it) and no install write is needed when the data is in: an owner's release touches no tag.

## The walk (EP accesses)

The slot that took an EP access looks up each line of its range in turn:

| Line found | Action |
|---|---|
| owned by another owner | wait on it |
| held clean | invalidate; next line |
| held dirty | invalidate into a free victim entry, then wait on that entry until memory's `BRESP` (or wait for a free entry) |
| not held | next line |

: Table 2.3: Walk steps

After the last line the burst goes to memory whole (a read through the read slot, a write through the master write side). Because the slot owns the whole range from its first lookup, no access can re-allocate a walked line before the burst completes, and a dirty line's drain completes before the burst is issued: memory holds the newest bytes when the Device access reaches it (T7, Chinnakonda §9.10.7, §7.14).

**Non-allocating, modifiable hits** (`PART`) are served from, or merged into, the line basalt holds (Chinnakonda §9.10.12).

## Tag writes

The one write port is shared by the reset sweep, an errored fill's invalidation (in a pick cycle) and the verdict (in its own cycle); they never coincide. The write is registered and lands the cycle after (ISSUE-004: the verdict's write enables to the tag RAMs were the Artix-7's worst path once the owner compares were registered). The pick waits out that cycle, since a tag RAM read of the set being written returns the old entry.

**The owner compares are registered in the compare cycle** (ISSUE-004): each MSHR's and victim entry's line and set against the request's, and the write and read slots' ranges. The verdict cycle combines them with the owners' live busy and state bits. This is exact. Every compared field is written only by a verdict, which lands before the next pick, or by an AW, which needs the write slot idle, so a write slot that took an AW during the lookup owns nothing at its verdict. ISSUE-003 had registered the busy bits as well, and that was stale: a release in that cycle looked busy, and the onyx pair rig measured more replacement fallbacks and MSHR-full waits.
