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

# Serializer and Point of Serialization

**Status:** architecture recorded 2026-11-21 (D5 decided 2026-11-20, PRD v0.7).

## The transaction table is the point of serialization

onyx holds every transaction in flight in one table of SLOTS entries shared by all ports; a slot is the manager's unit of serialization. A slot carries the requester port, the line, the request class, the taken AR's ID and attributes, the counts of peers yet to accept the AC and yet to answer, the verdict bits (`DataTransfer`, `PassDirty`), and the completion bits (memory read issued and drained, replay done, absorption issued and done, retire seen). The memory read ID is the slot index, so a memory beat names its slot directly and the requester sees its own AR ID back.

SLOTS defaults to 18 (`onyx_ccu.sv:287`), which is N_PORTS times (MSHR_COUNT plus 1) at two ports and jet-prime's MSHR_COUNT of 8: every entry of every cache and every upgrade can be in flight at once and no cache waits for a slot. The IO port's one read and one write are not in that sum.

## The per-line rule

Two transactions on the same line never proceed together. A grant candidate whose line is held by any valid slot, whichever port holds it, waits ungranted in its port's pending queue; different lines interleave freely (D5). Because the loser's AR stays at its cache, the loser's MSHR entry is pre-AR, and the cache's own pre-AR rule answers any snoop to that entry at the Invalid row: the loser's later grant then resolves against the winner's committed line. The lock is held from the grant to the winner's retire pulse, not to its last beat; the argument for the retire rather than the beat is jet-prime delta 02's, and it holds unchanged for N ports.

`SERIAL_MODE = 1` is the bring-up shape the PRD row named: a candidate waits while any slot is valid, so one transaction is in flight system-wide.

## Fairness

Three arbiters rotate, and the slot picks below take a bounded turn:

- the grant, over the N_PORTS caches and the IO port (requester N_PORTS): priority starts one past the last granted requester, so a requester that lost a cycle wins the next contested one (`onyx_ccu.sv:886-901`, `1698`). Requesters that want the same line are not left to the rotation: each candidate carries its age from its first presented cycle and the oldest candidate for a line is the only one eligible for it, so no same-line requester overtakes a waiting one more than once, however long the line stays locked (onyx BUG-004; Chapter 2.2 of the MAS);
- the write port, over the N_PORTS write-back channels, the absorption and the IO write (N_PORTS + 2 candidates), the same way (`onyx_ccu.sv:647`, `1467-1479`);
- the CD write into each requester port's snoop-data buffer, over the peers wanting it (Chapter 3.4).

There are three picks among table slots: the absorption, each requester's replay load, and the memory AR. Each takes the lowest eligible slot by default. Each also keeps its own turn pointer: once SLOT_PICK_T (default 64) takes have gone to other slots ahead of the turn-holder, the pick is forced to it. A slot that stays eligible is therefore overtaken at most (SLOT_PICK_T + 1) x (SLOTS - 1) times. Until onyx BUG-007 and BUG-008 these picks were plain lowest-first scans, and the liveness harness showed those scans unbounded. A pure rotation, tried first, lost the low-slot write combining (up to +19 % cycles on an all-write hot set).

No fixed-priority path exists, so a single busy port cannot starve another of grants, of the write port, or of a buffer. A port is held back from a second grant only while its own AR from the previous grant is untaken, which is the cache's pace, not another port's.

## What the per-line rule guarantees

- One valid slot per line at any time (the formal harness's first property).
- A grant never goes to a held line.
- The lock drops only after the requester's retire, and the retire bit is set only by the requester's own pulse naming the slot's read ID.
- A write-back is selected for the memory write port only when no slot on its line has an incomplete gather or a pending absorption.
- Two write-backs to one line are forwarded in the order they were presented: one presented while another port already presents one to the same line yields until that one is taken (jet-prime BUG-002: a victim whose drain had started when a snoop passed its line on still drains, and must land before the new owner's write-back of the line). The order is the presentation age, kept while both stay presented: a port that is taken and presents its next AW to the line is younger than every AW still waiting, so the oldest presented write-back of a line never yields and the yield cannot form a cycle (onyx BUG-005: the earlier re-armed yield flag let two same-line write-backs yield to each other forever).

The first four are stated and proven on the onyx formal harness at N_PORTS 2 (TASK-001 step 4), carried over from the pair fabric's 27-property argument; the fifth is `ap_wb_order` on the same harness (2026-11-24). All five are restated at N_PORTS 3 and 4 in `formal/onyx/onyx_ccu_n3` and `_n4` (one N-generic harness, commit c6273863b): cover 41/41 and `prove_fast` (17 properties, BMC depth 32) PASS at both N, 19 mutants fail at both N, the N = 3 `prove` (29 properties, depth 20) PASS; the N = 4 `prove` and both `prove_book` runs: running, see onyx TASK-001.
