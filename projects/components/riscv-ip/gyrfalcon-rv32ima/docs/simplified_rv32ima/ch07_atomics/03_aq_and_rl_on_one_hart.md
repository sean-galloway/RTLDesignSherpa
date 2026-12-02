# aq and rl on One Hart

Every A instruction carries two ordering bits. `aq` (acquire) says no
later memory operation of this hart may be seen to happen before the A
op; it is how a lock acquire keeps the critical section inside the lock.
`rl` (release) says no earlier memory operation may be seen to happen
after it; it is how a release publishes the critical section's stores
before the lock is free. Both together make the A op sequentially
consistent with the hart's other accesses (RISC-V Volume I, the A
extension).

gyrfalcon-A does nothing with them (G21). That is a decision, not an
omission.

## Satisfied by construction

G20 already places every A op where both bits hold:

- **Older work is finished.** The A op executes at the ROB head, so every
  older instruction has committed, and the unit starts only once every
  committed store has drained to memory and the data port is idle. No
  older access can be seen after the A op: that is `rl`.
- **Younger loads have not run.** A load dispatched behind an A op is
  held out of the LS select until the A op leaves the ROB. A younger
  store may execute, but it only writes its buffer entry; it cannot
  drain until it commits, after the A op. No younger access can be seen
  before the A op: that is `aq`.
- **The A op itself is indivisible.** It has the data port to itself,
  amber is blocking, and no interrupt is taken once the unit starts.

So the ordering the bits ask for holds on every A op, set or not. The
cost was paid once, for atomicity, and the bits ride on it for free.
The previous section measured that cost against the stricter
serializing build.

## Decoded, carried, reported

The bits are not discarded at decode. `rv32i_decode` accepts every
`aq` / `rl` combination on every A op, and its unit test walks them all.
They travel with the instruction word and reach RVFI in
`rvfi_insn[26:25]`, so the trace shows exactly what the program asked
for. Nothing in the core reads them. `a_basic.s` runs A ops with each
setting, locked to spike.

## Why one hart cannot tell

A hart always sees its own accesses in program order. That does not mean
gyrfalcon performs them in order. A plain load issues past an older
store to a different address and reads memory while the store still
sits in the buffer; a `fence` commits once the committed stores have
drained, and a younger load may already have read memory by then. Each
is a real reordering. None is visible to the program: a load to the same
bytes as an older store forwards from it or waits for it (Chapter 6), so
every value the hart reads is the one program order would give.

Ordering bits constrain only what another observer can see. With one
hart there is no other observer: the CLINT and the uncached devices do
not watch memory, and uncached loads already execute only at the head.
No test on this core can make `aq` or `rl` change a result, which is why
G21 records them as unobservable rather than as verified.

## What a second agent would change

Put a second hart, or a coherent rig that drives amber's snoop port,
behind the same memory, and three things change.

- **The bits become testable.** Another agent can watch the order of
  this hart's stores and A ops, so a litmus test can tell a correct
  release from a broken one.
- **The plain reorderings become visible.** A load passing an older
  store to a different address is what another hart can see. RISC-V's
  memory model allows it, but a `fence` exists to forbid it, so the
  fence would have to keep younger loads from issuing until the older
  stores drain, not only wait for them at commit.
- **The reservation needs its snoop hook** (onyx N2, the first section
  of this chapter).

As long as A ops execute at the head, the bits still hold by
construction. PRD G21 names the case where they stop being free: the
spec's "acquire at execute, release at commit" becomes real only with
speculative A ops or a second observer. A core that executes A ops early
must then honour `aq` by holding younger loads and `rl` by waiting for
older stores, for exactly the A ops that set them, and not for the rest.
gyrfalcon pays that wait on every A op instead, and on one hart nothing
can tell the difference.
