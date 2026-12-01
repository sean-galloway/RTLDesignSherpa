---
title: Moving from a global hold to per-port stalls breaks every "the consumer is held" assumption; find them before the first run
summary: gyrfalcon's cached build (riscv-ip/gyrfalcon-rv32ima TASK-001 stage 5) stalls fetch on the I$ and the LSU on amber instead of holding the whole core. Two assumptions written for the held core broke - the fetch buffer took a word whenever one slot was free (the memory always delivered), and peregrine's I$ re-read the PC in its replay cycle (the PC never moved while it stalled). The first buffered a word the I$ had not delivered; the second needed a parameter (rv32_icache PC_FREE). Rule: when a consumer stops holding on a stall, list every rule on both sides that assumed it held, before simulating.
---

# Per-port stalls break held-consumer contracts

**The setting (gyrfalcon stage 5, 2026-11-30).** peregrine's cached build
holds the whole core (`mem_wait`) whenever the I$ or the D$ waits.
gyrfalcon, an out-of-order core, does not: an I$ refill stops only the
fetch buffer filling, and a D$ miss stops only the LSU, while dispatch,
execute and commit run on what is in flight (the stage-5 review decision).
The blocks were reused from peregrine or built in the cacheless stages, and
both sides carried rules that were true only because the consumer held.

**Failure 1: "the memory always delivers."** The fetch buffer's take was
`rem == 2 ? 0 : rem == 1 ? 1 : avail`. Cacheless, a pair is always there,
so with one slot free the take is always one. With the I$ stalled the take
was still one: the first cached run of rv32ui `add` buffered the zero word
the I$ presented during the refill and trapped on it as an illegal
instruction (the PC also advanced past the word it never fetched). The fix
was one term (`avail != 0`); finding it took a per-cycle probe of the I$
state against the fetch buffer.

**Failure 2: "the PC does not move while I stall."** `rv32_icache` reads
its tag and data at the next PC, but in the replay cycle after a refill it
re-reads the CURRENT PC unconditionally, because peregrine's core is held
then. gyrfalcon's PC moves on a restore or a flush while the I$ stalls; a
move in the replay cycle would leave the next hit test comparing the new
PC against the tag of the old PC's set. That one was found by reading the
contract, not by a failure, and fixed with a parameter (`PC_FREE = 1`: read
where the PC goes, every cycle), so peregrine's logic did not change at
all.

**Rule.** When a consumer stops holding on a stall:

- On the consumer's side, find every rule that counts on the producer
  having delivered (take counts, "the response is next cycle", a claim
  made a cycle ahead) and give each an explicit not-there case.
- On the producer's side, read its contract for "the consumer holds" or
  "the address is stable while I stall", and give each a mode, not a
  silent change, when the block is shared (peregrine's gate is unchanged
  because its netlist is).
- Keep the old timing provable: with the handshake tied to the old
  behaviour (ready high, response next cycle) the new logic must reduce to
  the old; gyrfalcon checked it by reproducing every stage-4 cycle count
  exactly before the first cached run.

Related: [[valid-ready-contracts]] (a request presented and not taken stays
presented, which is why gyrfalcon's LSU has a one-entry skid),
[[holds-that-wait-on-the-fabric]].
