# TASK-004: gyrfalcon FPGA measurement (G22): the shipped builds out of context on the Nexys A7 part

**Priority:** P2
**Status:** closed 2026-12-02 (filed, started and closed the same day)
**Owner:** Claude (owner, 2026-12-02: "push to main and continue" after TASK-003; PRD §7 item 3)

## What

G22, ruled 2026-11-29: report, don't chase. Measure out of context on the
Nexys A7 part (xc7a100tcsg324-1) with the 0.2 ns setup-uncertainty budget,
against the 75 MHz floor (13.333 ns). Stages 4-6 each measured the build
they changed; this item measures the finished design once, on one
snapshot, in every shipped configuration.

## Plan

- One snapshot of the pushed tree (ab9b67a75; no RTL change since stage
  6, fe935c359). `A_EXT = 1` everywhere (gyrfalcon-A is the shipped core).
- Four builds: `gyrfalcon_core` (cacheless) and `gyrfalcon_top` (cached),
  each with `RECOVERY_MODE` 1 (`CKPT_RESTORE`, default) and 0
  (`FLUSH_RESTART`).
- Each build routed twice: the Default directives, and place
  `ExtraTimingOpt` / phys_opt and route `AggressiveExplore`. The second run
  is not a closure attempt; it measures how far the tool alone moves the
  number, which the stage-4 note put at about 1 ns.
- Report period, MHz, LUT, FF, RAMB36, DSP and the worst path's family and
  levels per build; results CSV under the gyrfalcon `docs/csv/`; HAS
  Chapter 5 table; PRD §7 item 3 and history.

## Progress

### Measured -- 2026-12-02

Ten routed OOC runs on snapshot ab9b67a75 (`docs/csv/g22_ooc_2026-12-02.csv`;
the four builds under Default and Timing directives, the default core
again under the Spread placer, and the core with `A_EXT = 0` as the
control). HAS Chapter 5, "The finished design (G22, measured)".

- **31 to 32 MHz** for the core and the cached top, both recovery modes,
  under the 0.2 ns budget: 42% of the 75 MHz floor. Reported, not chased.
- One path family limits every build: stage 5's stage-A hold (address
  add, store-buffer search, move / hold) into the LS select and the ROB's
  `r_iss` stamp, 40 to 47 levels, 74-78% routing. It is in the LSU, so
  the cacheless core carries it: the core's 38 MHz stage-4 figure was
  never re-measured at stage 5 (the MAS stage-5 page now says so). With
  `A_EXT = 0` the core is at 30.0 MHz, so the loss is stage 5's.
- The default core (`CKPT_RESTORE`) does not route under Default
  directives (7,093 signals, congestion, 87% LUTs); it routes at 31.5 MHz
  under AltSpreadLogic_high. The Timing set (ExtraTimingOpt,
  AggressiveExplore) was 5 to 9 ns worse and failed to route the cached
  top. Vivado reproduced stage 6's top run exactly.
- Build-log finding: `gyrfalcon_rs`'s parameter `KEEP` collides with
  Vivado's `keep` attribute (`[Netlist 29-72]` critical warning on every
  build). Reported in the HAS, not changed.
- Handbook: `fpga/cmn-infra/timing-closure.md`, "Far from closure on a
  nearly full part".

### Closed -- 2026-12-02

PRD §7 item 3 is measured and written down (PRD G22 row, §7, history;
HAS Chapter 5 and build plan). The structural fix (a register between
the LS station and stage A) stays the follow-up the stage-5 HAS text
names; G22 does not ask for it.
