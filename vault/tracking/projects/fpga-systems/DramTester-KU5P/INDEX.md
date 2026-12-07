<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/fpga-systems/DramTester-KU5P — task rollup

Canonical tracker for the DRAM test carrier: a rework of Antmicro's
open-hardware DRAM tester (KiCad, Apache 2.0) around a Kintex UltraScale+
XCKU5P-FFVB676 in place of the Artix UltraScale+ XCAU25P-FFVB676 used by
Antmicro's RDIMM DDR5 Tester rev 2.x. The carrier takes swappable memory
testbeds so one board, one FPGA family and one PHY style cover DDR2, DDR3,
DDR4, DDR5 and LPDDR2/3/4 with the repo's own controllers in front of each.
The hardware sources will live in `projects/fpga-systems/DramTester-KU5P/`
(created by TASK-001).

Created 2026-12-06 at the Micro Architect's request, after the board survey
of that day: no off-the-shelf dev board both runs a custom DDR4/DDR5 PHY
and covers several memory generations; the Kintex-7 testers are I/O-speed
bound; Antmicro already moved its RDIMM DDR5 Tester to UltraScale+ at rev
2.0 (rated 2400 Mb/s).

Settled at creation (Micro Architect, 2026-12-06):

- No Arm cores: a plain FPGA carrier, not a Zynq.
- The FPGA is the XCKU5P in FFVB676, chosen because it shares the package
  code with Antmicro's XCAU25P, so the rev 2.x layout is the starting point.
  Whether it is a true drop-in is TASK-002's question, not an assumption.
- Logic is not the constraint: the full basalt + gabbro Genesys2 rig routes
  at 60,526 LUTs (basalt FPGA-system book, ch03), within either part.
- ECC is an enhancement over Antmicro's design: the carrier routes the
  side-band ECC byte lanes so DDR5 runs with ECC (2 x 40-bit subchannels,
  as on an EC8 RDIMM), and DDR4 with ECC (72-bit) falls out of the same
  wiring. LPDDR4/LPDDR5 have no side-band ECC lanes in JEDEC; ECC there is
  inline (controller-side, stored in the array) and needs no board change.
- LPDDR4X and LPDDR5 are out of scope: their 0.5-0.6 V I/O is below what
  UltraScale+ HP banks support.

**Every item is its own file**, `<ID>.md`, filed under the directory for its
state. Moving an item between states is `git mv`. Each lane carries its own
`Next ID`.

| Lane | open | active | closed | dropped | deferred |
|---|---|---|---|---|---|
| [task/](task/INDEX.md) | 7 | 0 | 0 | 0 | 0 |
| [bug/](bug/INDEX.md) | 0 | 0 | 0 | 0 | 0 |
| [issue/](issue/INDEX.md) | 0 | 0 | 0 | 0 | 0 |

Open counts exclude the reserved `-000` template in each lane.

Cite an item from outside with the area: "DramTester-KU5P TASK-001".
