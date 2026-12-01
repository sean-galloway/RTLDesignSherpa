---
title: An instruction that stops serializing loses every "nothing else is in flight" guarantee; list them before the first run
summary: gyrfalcon's LR/SC/AMOs (riscv-ip/gyrfalcon-rv32ima TASK-001 stage 6) were first built as serializing instructions executed at the ROB head, like the CSR ops. Measured, that cost 6-10% of the cycles in A-heavy streams, so they were changed to dispatch normally while still executing at the head. The first run hung: the head unit wrote rd on CDB0 at commit, a slot the CSR unit can use only because nothing else is in flight, and a younger ALU0 or M result on CDB0 in the same cycle was silently dropped. Then a random stream deadlocked on the 1-bit generation that keeps loads behind "the" A op: it counted dispatches, and an A op killed on a wrong path let the bit come back round. Rule: when an instruction stops serializing, list every shared resource it used without arbitration and give each one an arbitration, a claim or a proof; and a wrap-around tag counts what can still retire, not what was issued.
---

# Unserializing breaks "alone at the head"

**The setting (gyrfalcon stage 6, 2026-12-01).** gyrfalcon executes CSR
ops, `mret` and `fence.i` at the ROB head with nothing else in flight
(G17). They dispatch only into an empty ROB and block dispatch behind them,
so the head CSR unit borrows resources without asking: CDB0 at commit,
PRF read port 7, and (for fence.i) the data port. The A extension was first
built the same way. The head A unit borrowed one more PRF port (8, commit
slot 1's), the data port, and CDB0.

**The measurement.** The stream test counted the cycles an A op held
dispatch: waiting at dispatch for the ROB to empty (23% of an A-heavy run),
then at the head with dispatch blocked behind it (10%). The approved plan
had younger work dispatching around the A op, so the A op became an
ordinary ROB entry with no station, still executed by the head unit. On the
same programs (`SEED = 2026`, full): 10.5% fewer cycles (cacheless,
default recovery), 8.6% (cached), 5.9% (flush recovery).

**The failure.** The first run of the A cells hung: 18 of 70 cells timed
out, the trace stopping a few instructions after an SC. The head unit still
wrote rd on CDB0 at commit, with priority over the M unit and ALU0. That was
safe only while nothing else could be on CDB0. Now a younger ALU0 result
could land in the same cycle: its completion port marked it done, its CDB
broadcast was dropped, and the instruction that read it never woke.

**What else had been borrowed, and how each was settled:**

| Resource | Why it was free | Settled by |
|----------|-----------------|------------|
| CDB0 at commit | nothing in flight | moved to CDB1 with a claim a cycle ahead (`am_cdb1_claim`, the LSU's mechanism), so ALU1 does not select into that cycle |
| The data port | the LSU was empty | a younger load is held out of the LS select until the A op leaves (`ls_a_blk`); younger stores only write their buffer entry |
| PRF port 8 (rs2) | no slot-1 commit behind a serializing head | still true: the head is not done, so slot 1 cannot commit |
| One rs2 tag register | one A op in the machine | one A op in flight: dispatch holds a second |
| Loads held behind "the" A op | there was only one | a generation bit in the LS payload, so an older load is never held by a younger A op (without it, deadlock), counting the A ops that *survive* dispatch: toggled at dispatch and back when a restore kills one (counting dispatches deadlocked too, below) |
| Interrupts | the head was the only candidate | unchanged: no interrupt once the unit starts |

**The second failure: count survivors, not dispatches.** The 1-bit generation was first toggled at every A dispatch. The argument for one bit was that the next A op is younger than any load held behind the current one, so it commits only after that load does, and the bit cannot come round again while the load waits. That holds only for A ops that commit. A killed one breaks it: a load waiting behind A1 (held off by a partial overlap), A2 dispatched on a wrong path and killed by the restore, then A3 toggles the bit back to the load's value, and A3 holds an older load forever. The mutation run's *unmutated* baseline hit it on a random stream at seed 38697001 with memory stalls; the func cells had passed on other seeds. The fix undoes the toggle when a restore kills the A op in flight. A directed case now builds the shape: the load is held by an older store whose address comes from a divide, because a restore clears replay waits and let the first version of the test slip past.

**Rule.** Before an instruction stops serializing (or any unit stops being
alone), grep every resource it touches without an arbiter: buses, ports,
single-copy registers, "the" pending operation. For each one, write down why
it was free. Then give it an arbitration, a claim, or a written proof that it
is still free. The mutation run should plant the removal of each one; here
those mutants (M59-M65) are the CDB claim, the load hold, the generation
bit and its undo on a kill, the in-flight limit and the kill. Any wrap-around
tag, a 1-bit generation included, counts the things that can still retire;
check every path that removes one without retiring it.

Related: [[per-port-stalls-break-held-consumer-contracts]] (the same
failure from the other side: a consumer that stops holding),
[[valid-ready-contracts]].
