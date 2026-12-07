# TASK-004: schematic capture for the XCKU5P carrier in KiCad

**Priority:** P2
**Status:** open
**Owner:** TBD

Filed 2026-12-06 at the Micro Architect's request (area created the same day; see the area INDEX for the decisions settled at creation).

Edit the working copy from TASK-001 to the spec from TASK-003, applying the pin and power changes from TASK-002.

Scope:

- FPGA symbol and footprint for XCKU5P-FFVB676 (generated from AMD's package file, not hand-entered), replacing the XCAU25P;
- power tree changes from TASK-002's budget; power-on sequencing per the XCKU5P data sheet;
- the programmable memory-bank VCCO regulator, the testbed ID EEPROM and the interlock from TASK-003;
- USB-JTAG and USB-UART per TASK-003;
- testbed connector pin assignment;
- ERC clean, with every waived ERC message listed and justified.

Pin-plan check before handing to layout: build a Vivado I/O-planning project for the XCKU5P with the carrier's pin assignment as an XDC and run its I/O DRC (bank voltage, DQS on byte-lane clock pins, differential pairs). The XDC is a deliverable: it becomes the board's constraint file.

Done when: ERC is clean, the Vivado I/O-planning DRC passes, and the schematic is reviewed.
