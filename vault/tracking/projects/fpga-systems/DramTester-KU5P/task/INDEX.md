<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/fpga-systems/DramTester-KU5P — tasks

**Next ID: TASK-008** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 7 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 0 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **TASK-001** ([page](open/TASK-001.md)) — import the Antmicro reference designs (ddr5-tester rev 2.x, LPDDR4 Test Board, testbeds) with hashes and the Apache 2.0 attribution.
- **TASK-002** ([page](open/TASK-002.md)) — confirm the XCKU5P is a drop-in for the XCAU25P in FFVB676: pin diff, the 80-DQ ECC pin budget, power, thermal, Vivado licence. Gates TASK-004.
- **TASK-003** ([page](open/TASK-003.md)) — carrier specification: memory types, testbed connector, side-band ECC lanes (DDR5 2 x 40-bit, DDR4 72-bit), programmable VCCO with ID interlock, JTAG/UART, clocks.
- **TASK-004** ([page](open/TASK-004.md)) — KiCad schematic for the XCKU5P carrier; ERC clean and a Vivado I/O-planning DRC pass.
- **TASK-005** ([page](open/TASK-005.md)) — PCB layout from Antmicro's rev 2.x; UG583 routing rules; DRC clean.
- **TASK-006** ([page](open/TASK-006.md)) — design review and fabrication package; ordering is the Micro Architect's call.
- **TASK-007** ([page](open/TASK-007.md)) — testbed compatibility with Antmicro's testbeds the DDR5 ECC testbed, and the list of new testbeds.

## Active

(none)

## Deferred

(none)

## Closed

(none)
