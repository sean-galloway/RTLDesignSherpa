# ISSUE-011: the char framework's read CRC reports "match" while beats mismatch

> Source: gabbro TASK-001 Genesys2 sim gate, 2026-12-03. Three mutants of the
> write/read alignment (WRDATA_LAG 0, t_phy_wrlat 1, t_rddata_en 1) put 64,
> 46 and 30 of 64 beats wrong; in every one the read generator's
> RD_GEN ACTUAL_CRC equalled the expected CRC.

**Priority:** P2 -- any board result that leans on the CRC alone is unproven.
**Status:** closed 2026-12-05 (fixed)
**Owner:** TBD
**Where:** the chargen read-generator CRC in the shared characterization
engines (the char framework the pumice, granite and gabbro harnesses build),
and every host path that reports pass/fail from it.

Only `beats_mismatched` and the error flags caught the bad data. Needed:
find why the CRC is blind to the data (what it actually hashes -- addresses,
expected data, or a register that never sees the read beats), fix it or
retire it, and check which past board conclusions (pumice / granite char
CSVs) rested on the CRC rather than on the mismatch count.

**Second defect, same module** (gabbro Genesys2 bring-up, 2026-12-03):
`rtl/amba/shared/axi4_master_rd_crc_check.sv` never clears
`RD_GENn_ERR_BITS` on a restart -- the accumulate assignment (~:1032) is the
last in the block and overrides the `o_err_bits <= '0` in the `cfg_start`
branches (~:923, :1014), so the count only grows (~4.4k bits per run in
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/host_level_run1_errbits_accumulating.log`).
gabbro's leveling takes the delta per run. On silicon, unleveled gabbro read
64 / 64 beats wrong with the CRC reporting a match -- the first board
confirmation of the CRC finding.

## Resolution (2026-12-05): both defects fixed

- **CRC blind to the data.** `axi4_master_rd_crc_check` now CRCs lane 0 of
  the received `rdata`, with a sticky lane-disagree flag.
  - Guarded for `DW >= 32`.
  - Expected and actual CRCs now differ whenever the beats do: all three
    gabbro alignment mutants fail.
- **ERR_BITS never cleared.** `ERR_BITS` and the other counters now clear on
  start.
  - The stray-beat flags also clear on a re-arm from `S_DONE`, found during
    ISSUE-013.
  - The gabbro leveling host reads `ERR_BITS` directly. A
    `--errbits-accumulate` option keeps old bitstreams usable.
- **Audit.** No committed board pass rested on the CRC alone; every one also
  had `beats_mismatched`. The audit did find ISSUE-013: other readers were
  never checked.

### Tests

- New `val/amba` scenarios fail on the old RTL (4/4).
  - `axi4_master_rd_crc_check`: 182/182.
  - `pat_crc_pair`: 12/12.
- `ddr2_char_framework`: 228 passed + 2 xfail.
- Genesys2 gabbro FUNC: 8/8, with all four leveling mutants killed.
- fb_harness 6/6; rowhammer 17/17.

### Bitstreams

The fix lives in the char harness, so a bitstream carries it only once
rebuilt. Pumice fr38 (`ddr2_char_pumice_sku75_fr38_2026-12-05.bit`) carries
it. The granite and gabbro bitstreams pick it up on their next rebuild.
