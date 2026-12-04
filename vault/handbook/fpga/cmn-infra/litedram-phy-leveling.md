---
title: LiteDRAM PHY leveling from the host
summary: Our controllers drive LiteDRAM's a7ddrphy / k7ddrphy without its BIOS, so the host levels the PHY (per-lane read bitslip x IDELAY tap, k7 write bitslip / cdly / wdly); pass = beats_mismatched, never the CRC.
---

# LiteDRAM PHY leveling from the host

**Rule: a bitstream that puts one of our controllers on a LiteDRAM PHY has no
calibration until the host runs one.** LiteDRAM's own cores calibrate in their
embedded BIOS at every boot; our controllers bypass that CPU, so the delay
lines and bitslips sit at reset and reads are garbage. The DDR3 that "ran two
months ago" on the Genesys2 (fabric-benchmark) was LiteDRAM's BIOS calibrating
itself -- not a host flow anyone could reuse.

The flows, by PHY:

- **a7ddrphy (DDR2, Nexys A7, pumice / granite):**
  `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host/` --
  `pumice_master.A7Leveling`, `host_train_per_lane.py`. Two byte lanes.
- **k7ddrphy (DDR3, Genesys2, gabbro):**
  `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/host/gabbro_leveling.py`,
  CLI `host_level.py`, result `results/k7_leveling.json` (gabbro TASK-001,
  2026-12-03). Four byte lanes; adds cdly (CK / command delay), write bitslip
  and wdly_dq / wdly_dqs. Write leveling (the MR1 handshake) was not needed on
  the Genesys2 (two x16 parts point to point): writes land once the write
  bitslip is right.

Method (both): joint sweep of the bitslips x a coarse tap grid with all lanes
together; then per lane, the other lanes held at a clean point so the bus
error count belongs to the swept lane, centre it in its own eye; verify at a
different address range; persist. Sanity-check against LiteDRAM's BIOS log on
the same board (gabbro at 80 MHz matched its read bitslip 2 / write bitslip 6
at 100 MHz; eyes are wider at the lower clock).

## Traps

- **Pass = `beats_mismatched == 0` and the error flags, never the read CRC.**
  The chargen read CRC reported a match with 64 / 64 beats wrong (unleveled
  gabbro, and three sim mutants): memory-controllers ISSUE-011.
- **`RD_GENn_ERR_BITS` never clears between runs** (it only grows), so take
  the delta across each probe or a scan reads as total failure (ISSUE-011).
- **A phase-distinct pattern** (the address hash), never a repeating word: a
  slipped lane reads back "correct" against a repeat.
- **Settings survive the harness soft reset, not a reprogram:** re-level, or
  load the json, after every `make program`.
- If nothing passes anywhere, it is not leveling -- go to the ILA (digital
  path: rate adapter, aligner, read window).
- **A leveled point belongs to one sys clock.** The generated k7ddrphy is a
  function of the clock: gabbro's 100 MHz PHY resets `half_sys8x_taps` (the
  quarter-CK ODELAY) to 8 where the 80 MHz one has 10, and every tap is a
  fraction of a different tCK. A json leveled at 80 MHz is not a starting
  point at 100 MHz (gabbro TASK-001, 2026-12-03).
- **Generating a k7ddrphy needs `litex_boards`** (the Genesys 2 pads), which
  the `/mnt/data/tools/litex-venv` venv does not carry. Install it beside the
  venv, not into it: `pip install --no-deps --target <dir> litex-boards` and
  `make phy LITEX_PYTHONPATH=<dir>` (gabbro's build-gabbro). 2023.12
  regenerated scoria's 80 MHz PHY byte for byte.

Related: [[uart-harness]], [[host-stack]], [[board-vs-rtl]].
