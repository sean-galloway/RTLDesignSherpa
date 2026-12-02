# AMOs at the Head

An AMO reads a word, combines it with `rs2`, and writes the result back,
with nothing allowed between the read and the write. In an out-of-order
core the simple way to guarantee that is not to speculate at all: do the
whole thing at the ROB head, when nothing older is left (G20). Executing
A ops speculatively would put a reservation and a half-done
read-modify-write under rollback, which PRD §4.9 calls "the advanced
version of this lesson, not the honest first one."

## The head A unit

The A op is not executed in the LSU. A head A unit sits beside the CSR
unit in `gyrfalcon_core` and uses the same data port, its request muxed
ahead of the LSU's. That kept the A op off the LSU's stage-A path, which
was already `gyrfalcon_top`'s critical path (Chapter 6), and
left the LSU untouched.

An A op's life:

1. **Dispatch.** It takes a ROB entry and no station or store-buffer
   entry. One A op is in flight at a time. A load dispatched behind it is
   tagged and kept out of the LS select until the A op leaves the ROB.
2. **At the head**, it waits until every committed store has drained and
   the data port is idle. Then it reads `rs1` and `rs2` from the register
   file and checks alignment; an SC without the reservation is done here,
   with `rd = 1` and no access.
3. **The accesses.** A read (LR, AMO), then for an AMO the new value and
   a write; a successful SC only writes. Each request is presented until
   the port takes it.
4. **Done.** The unit claims CDB1 a cycle ahead, as a load does, then
   commits writing `rd` there.

No interrupt is taken once the unit has started: an AMO interrupted
after its write and run again would apply twice. Cacheless, the A op
spends about six cycles at the head; cached, it adds the D\$ latency of
its line (HAS Chapter 5).

## Serializing first, then dispatching, measured

The first build made the A op a serializing instruction, the CSR
pattern: it dispatched only into an empty ROB and blocked dispatch
behind it until it left. On an A-heavy stream an A op then held dispatch
for a third of the cycles: 23% waiting for the ROB to empty, 10% at the
head. The second build let it dispatch like any instruction, with
younger work running behind it and only younger loads held. Same
programs, same seeds:

| Cell (`SEED = 2026`, 40 A streams) | Serializing | Dispatching | Change |
|------------------------------------|------------:|------------:|-------:|
| Cacheless, `CKPT_RESTORE` | 311,927 | 279,030 | -10.5% |
| Cached | 436,138 | 398,482 | -8.6% |
| Cacheless, `FLUSH_RESTART` | 341,178 | 320,911 | -5.9% |

: A-stream cycles, serializing against dispatching (HAS Chapter 5)

About one instruction in twenty-five in these streams is an A op, by
design; a program that takes the odd lock pays far less either way.

## What unserializing broke

A serializing instruction is alone, so it borrows resources without
asking. The dispatching build lost that, and two bugs came from it.

The first run hung 18 of 70 A cells. The head unit still wrote `rd` on
CDB0 at commit, as the CSR unit does, and a younger ALU0 or M result
could now land on CDB0 in the same cycle and be dropped; the instruction
waiting for it never woke. The unit now claims CDB1 a cycle ahead.

The second was a deadlock in a random stream. Loads are held behind
"their" A op by a one-bit generation. It toggled at each A dispatch, so
an A op killed on a wrong path let the bit come round: a younger A op
then held an older load forever. The bit now toggles back when a restore
kills the A op in flight. It counts A ops that can still retire, not A
ops dispatched.

## What it costs a build without it

`A_EXT = 0` generates none of this. Every `SEED = 2026` stream cell and
the predictor total reproduce stage 5 to the cycle (268,843 cacheless,
382,707 cached, 113,040 predictor among them), and a SAT miter proves the
decoder at `A_EXT = 0` equal to the previous one for every 32-bit word.

| `gyrfalcon_top` | MHz | LUTs | FFs |
|-----------------|----:|-----:|----:|
| `A_EXT = 0` | 30.1 | 57,677 | 19,424 |
| `A_EXT = 1` | 32.1 | 58,211 | 19,671 |

: G22, both builds from one snapshot (HAS Chapter 5)

gyrfalcon-A costs 534 LUTs (0.9%) and 247 flip-flops. The A build is
the faster one, which is routing, not logic: the worst path in both is
stage A into the LS select, the A unit is not on it, and the part is 91%
full.
