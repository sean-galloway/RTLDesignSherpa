# Caches and Per-Port Stalls

Stage 5 put gyrfalcon behind real memory. `gyrfalcon_top` is the core
plus peregrine's I\$ (`rv32_icache`, moved to common-rv32i, at
`FETCH_W = 2` so it delivers a fetch pair), amber as the D\$ (blocking,
MESI with the snoop port tied idle, 1-cycle hit), the uncached port, the
CLINT and an AXI4 arbiter. The interface and address map are
peregrine_top's, so the same system glue serves both cores.

## The decision: stall one port, not the core

peregrine's cached build holds the whole core (`mem_wait`) whenever
either cache waits. That is right for an in-order pipeline: nothing
behind the stall can move anyway. An out-of-order core exists to overlap
work, so the stage-5 review chose per-port stalls:

- An I\$ refill stops only the fetch buffer filling. Dispatch, execute
  and commit run on what is already in flight.
- A D\$ miss stops only the LSU. A load that cannot reach the port holds
  stage A, a load waiting on a miss waits in stage B, and the ALUs, the
  other stations and commit continue.

The LSU's port became a valid / ready handshake with one access in
flight and a one-entry skid, so a request is never withdrawn. Tied to
the old timing (ready high, answer next cycle), every new term reduces
to stage 4's: the cacheless build reproduced every stage-4 cycle count
exactly.

A global hold was not built, so the cycles per-port stalls save are not
measured. What was found is what the change broke: two rules written
for a held consumer. The fetch buffer took a word whenever one slot was
free, and buffered a zero word the I\$ had not delivered (the first
cached rv32ui run trapped on it). peregrine's I\$ re-read the PC in its
replay cycle, assuming it never moved; `PC_FREE = 1` reads where the PC
goes, every cycle, and leaves peregrine's logic unchanged at 0.

## The uncached window at the ROB head

An MMIO read can have side effects, so a load in the uncached window
(`UC_BASE` / `UC_MASK`) issues only as the ROB head with every committed
store drained (G15). Before that it replays and waits; it never
forwards. No interrupt is taken while it is in flight, or in the cycle
after it writes back. That last cycle came from the mutation run: an
interrupt pending as the load completed was taken on the done load,
which re-executed and read the device twice.

## The cycles

The same 40 `SEED = 2026` random streams and peregrine's predictor
programs, with identical architectural traces:

| Build | Stream cycles | IPC | Predictor-stream cycles |
|---------------------|-------------:|------:|--------------------:|
| Cacheless, `CKPT_RESTORE` | 268,843 | 0.525 | 113,040 |
| Cached, `CKPT_RESTORE` | 382,707 | 0.369 | 113,896 |
| Cached, `FLUSH_RESTART` | 416,049 | 0.339 | - |

: Cacheless and cached cycles (HAS Chapter 5)

The 42% is mostly cold misses: every stream starts from reset, a stream
is a few thousand instructions, and a 64-byte I\$ line holds only 16
instructions. The predictor programs are loops that warm both caches in
their first pass, and there the cached build costs 0.8% more.

## The clock

Per-port stalls had a price, and it was paid in the clock. A load held
in stage A means the LS station must know this cycle whether A will be
free next cycle. So A's whole classification sits in front of the
select: the address add, the store-buffer search, the load's outcome,
the move-or-hold decision (can B take it, can the port), then the
station's eligibility and oldest-first select, into the ROB's
issue-sequence stamp (`r_iss`, G19).

| Build | Period (ns) | MHz | Levels | Worst path |
|----------------------|--------:|-------:|-----:|-----------------|
| Core, stage 4 | 26.07 | 38.4 | 31 | commit decode into wakeup and select |
| Top, stage 5 | 32.23 | 31.0 | 45 | stage A into the LS select |
| Finished design, best routed run per build (TASK-004) | 31.05 to 31.73 | 31.5 to 32.2 | 40 to 47 | stage A into the LS select |

: G22, out of context on xc7a100t-1, 0.2 ns uncertainty (HAS Chapter 5)

That path became every build's worst. The finished design, measured once
in TASK-004, runs at 31 to 32 MHz as core or cached top in either
recovery mode, about 42% of the 75 MHz floor, with 74% to 78% of the
delay in routing. The LSU is in the core, so the cacheless core carries
the path too: with gyrfalcon-A off it routes at 30.0 MHz. The 38 MHz
stage-4 figure was never re-measured at stage 5; TASK-004 found the loss.

The structural fix is a register between the LS station and stage A:
the select writes a holding slot and A takes from it, so the select no
longer waits on A's verdict. G22 says report, don't chase. The fix is a
follow-up, not built.
