# TASK-003: write the carrier specification

**Priority:** P1
**Status:** open
**Owner:** TBD

Filed 2026-12-06 at the Micro Architect's request (area created the same day; see the area INDEX for the decisions settled at creation).

Decide what the KU5P carrier has to do before editing the schematic. The output is a short spec under `projects/fpga-systems/DramTester-KU5P/docs/`, built with the house doc pipeline, with block diagrams per the block-diagrams handbook note.

Contents:

- Memory types and rates targeted: DDR2, DDR3/DDR3L, DDR4, DDR5, LPDDR2, LPDDR3, LPDDR4, each with its I/O voltage and the PHY that will drive it (LiteDRAM `USPDDRPHY` for DDR3/DDR4; Antmicro's DDR5 gateware for DDR5; the repo's own UltraScale+ PHYs for the rest). LPDDR4X and LPDDR5 out of scope (I/O below the HP-bank range).
- Testbed connector: keep Antmicro's connector and pinout if TASK-002 allows, so their existing testbeds plug in; size the bank and pin assignment for the widest case (DDR5, two 32-bit subchannels plus command/address) with DQS on the correct byte-lane pins.
- ECC (an enhancement over Antmicro's design, Micro Architect 2026-12-06): the connector and banks carry the side-band ECC lanes, so DDR5 runs as 2 x 40-bit subchannels (32 data + 8 check each, the EC8 RDIMM layout; x4 parts need their extra DQS pairs) and DDR4 as 72-bit. Spell out which memory types get side-band ECC and confirm the pin budget from TASK-002. LPDDR4/5 have no side-band ECC lanes in JEDEC; their ECC is inline in the controller and is a gateware feature, not a board one. If Antmicro's connector cannot carry the extra lanes, this is where we break compatibility with their testbeds, and TASK-007 records it.
- I/O supply for the memory banks: a programmable VCCO regulator set from an ID EEPROM on each testbed, with a hardware interlock so a supply above the testbed's limit can never be applied (default off until the ID is read and matched). Memory supplies (VDD, VPP, VDDQ where separate) live on the testbed.
- Host interfaces matching the Genesys2 conventions: a USB-JTAG chip with a unique serial (so `board_lock.sh` works unchanged) and a separate USB-UART for the UART harness; configuration flash; LEDs and buttons.
- Clocking: reference clocks for the memory PHY and the system clock, with the frequencies each memory type needs.
- What is dropped from Antmicro's board (Ethernet, extra peripherals) to free banks or cost.

Done when: the spec is reviewed by the Micro Architect and the open choices in it are settled.
