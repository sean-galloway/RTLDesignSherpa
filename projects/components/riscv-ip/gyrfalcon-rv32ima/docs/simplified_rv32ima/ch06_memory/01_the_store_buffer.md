# The Store Buffer

A register result can be undone by moving a map pointer. A store to
memory cannot. So a store may execute out of order, but it may not write
memory until it commits. The structure that holds it in between is the
store buffer, and every load has to look in it.

## A queue in program order (S&L §5.3.3)

gyrfalcon adopts S&L's organization outright (alignment memo R1, PRD
G7). The buffer has eight entries (G14) and is also the store queue: a
store takes the tail entry at dispatch, in program order. Three pointers
split it:

| Range | S&L's name | Contents |
|-------|-----------|----------|
| `[r_sq_head, r_sq_cmt)` | completed | committed, not yet in memory |
| `[r_sq_cmt, r_sq_tail)` | finished, once executed | not committed; may be on a wrong path |

: The store buffer's two portions

A store executes when its operands are ready: stage A writes its word
address, lane-aligned data and byte strobes into its entry. Commit moves
`r_sq_cmt` forward, up to two stores a cycle. The head drains to memory
in order. A flush drops the uncommitted portion; a checkpoint restore
drops only the stores younger than the branch (Chapter 5). The committed
portion always drains: those stores are architecture.

S&L's store enters the buffer when it finishes. gyrfalcon's enters at
dispatch, so the buffer knows which stores are older than a load before
any of them has an address. The disambiguation rule reads exactly that.

## No load passes an unknown address (G14)

A load records the buffer tail at dispatch: the stores before it are
the stores older than the load. It is eligible to issue only when every
one of them has its address (`ls_elig`). Loads and stores issue out of
order from one LS station, so a load can pass an older store whose
address is known and different. It cannot pass one whose address is not
yet computed. There is no memory-dependence prediction and no replay on
a violation, because no violation can occur.

## The load after issue: stage A and stage B

A load takes two cycles after it issues (HAS Chapter 5).

**Stage A** adds base and offset, checks alignment, and searches the
buffer associatively: the load's bytes against every older entry with
its address, committed or not. The youngest overlapping entry decides.

| Youngest older overlap | Result |
|-------------------|-----------------------------------------|
| none | read memory; the word arrives in B |
| covers every byte | forward the entry's data to B |
| covers some bytes | replay: back to the station until the buffer drains an entry |
| (misaligned) | complete in A with the exception, no access |

: Load outcomes in stage A (MAS Chapter 4)

**Stage B** shifts the word by the byte offset, extends it, and drives
it on CDB1, which the LSU claimed while the load was in A.

Forwarding from the youngest overlap is correct only when it covers
every byte; then no older store contributes. A partial cover would need
a merge of entries and memory, so it waits for the drain. A stage-1
mutant that forwarded from the oldest overlap instead was caught by
`mem_basic` and rv32ui `ld_st`.

## Replay, not a stall

A partial overlap could hold the load in stage A until the store
drains. Stage 1 rejected that: a stalled A blocks the LS pipe, an older
load still in the station could never issue, and the overlapping store,
behind that older load in program order, could never commit to drain.
Replay sends the load off the pipe, and the drain proceeds.

`fence` has the same shape of trap. It commits once every committed
store has drained, not when the buffer is empty: a younger store may
already hold an entry behind it. Stage 1's first version waited for
empty and deadlocked on exactly that.

## One port, one access in flight

A load in A and the drain share one data port; the drain goes whenever
A holds no load. amber is blocking (G15): one D\$ access in flight,
however many memory operations wait in the station and the buffer. The
next section is what that port costs on the cached build.

## The next step, not built

The conservative rule leaves performance behind: a load whose older
store waits on a divide for its address waits too, even if the two never
alias. S&L give the way past it: issue the load speculatively, keep it
in a finished load buffer, have each committing store search that
buffer, and replay the load and everything after it on a hit. A
memory-dependence predictor then decides which loads to hold back; S&L
name the store-set predictor (Chrysos and Emer).

PRD §2 names store-set prediction and load replay as gyrfalcon's next
step and does not build them. The cost of the conservative rule was not
measured either: the directed tests count the loads it holds, as
coverage, but there is no build without it to compare against.
