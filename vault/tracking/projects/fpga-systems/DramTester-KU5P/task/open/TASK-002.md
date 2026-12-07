# TASK-002: confirm the XCKU5P is a drop-in for the XCAU25P in FFVB676

**Priority:** P1
**Status:** open
**Owner:** TBD

Filed 2026-12-06 at the Micro Architect's request (area created the same day; see the area INDEX for the decisions settled at creation).

The whole plan rests on reusing Antmicro's layout. AMD's rule is that packages with the same footprint code are footprint compatible, and UG575 covers XCKU5P-FFVB676, but footprint compatibility is not pin-function compatibility. Settle it before any schematic work.

Check, pin by pin from the UG575 package files (AMD's ASCII pinout files for both devices):

- power and ground pins: VCCINT, VCCINT_IO, VCCBRAM, VCCAUX, VCCAUX_IO, VCCO per bank, and every transceiver supply (the XCAU25P has GTH, the XCKU5P has GTY and GTH: MGTAVCC / MGTAVTT / MGTVCCAUX differ);
- the I/O banks Antmicro uses for the memory interface: same bank numbers, HP on both, same byte-lane (QBC / DBC) pins for DQS;
- configuration and JTAG pins, the system monitor, and any pins that are NC on one device and used on the other;
- speed grades and temperature grades available in FFVB676 for the XCKU5P, and their price and stock.

Also:

- pin budget for ECC (Micro Architect, 2026-12-06): DDR5 with side-band ECC is 2 x 40 DQ (80 DQ) with x4 parts needing 20 DQS pairs, or 10 with x8 parts, plus command/address for both subchannels. Count the XCKU5P-FFVB676 HP pins available after configuration, clocks, JTAG/UART and the VCCO interlock, and show the 80-bit DDR5 interface fits with every DQS on a byte-lane clock pin. If it does not fit, say what gives (x8-only testbeds, fewer subchannels with ECC) and the Micro Architect decides;

- power budget: run the Xilinx Power Estimator for the XCKU5P with a representative design (the 60,526-LUT basalt + gabbro rig as the logic load) and compare with the rails Antmicro sized for the XCAU25P; note any regulator that must grow;
- thermal: heatsink needs at that power;
- Vivado: confirm whether the XCKU5P is covered by the free Vivado edition.

Done when: a written diff table (pin, XCAU25P function, XCKU5P function, action) and a power/thermal note are committed in the area, and the result is one of: drop-in, drop-in with listed changes, or not a drop-in (then this task proposes the alternative and the Micro Architect decides).
