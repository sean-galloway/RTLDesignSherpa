# TASK-007: testbed compatibility and the first testbed set

**Priority:** P3
**Status:** open
**Owner:** TBD

Filed 2026-12-06 at the Micro Architect's request (area created the same day; see the area INDEX for the decisions settled at creation).

Make sure the carrier works with Antmicro's existing testbeds and decide which new testbeds the repo needs.

Scope:

- confirm Antmicro's LPDDR4 and DDR5 testbeds mate with the carrier's connector and pinout after TASK-003/004, or list what breaks;
- an ID EEPROM scheme every testbed carries (memory type, VCCO limit, part, revision), shared with the TASK-003 interlock;
- an ECC testbed for DDR5: either an RDIMM/UDIMM socket testbed taking an EC8 ECC DIMM, or a component testbed with 10 x8 parts (2 x 40 bits); and whether the DDR4 testbed carries the ninth byte (72-bit);
- the list of new testbeds to design, one per memory type not covered by Antmicro (DDR2, DDR3, LPDDR2, LPDDR3, DDR4 component), each filed as its own task when started.

Done when: the compatibility result and the testbed list are recorded and the new testbed tasks are filed.
