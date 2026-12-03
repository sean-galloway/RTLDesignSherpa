# ISSUE-011: the char framework's read CRC reports "match" while beats mismatch

> Source: gabbro TASK-001 Genesys2 sim gate, 2026-12-03. Three mutants of the
> write/read alignment (WRDATA_LAG 0, t_phy_wrlat 1, t_rddata_en 1) put 64,
> 46 and 30 of 64 beats wrong; in every one the read generator's
> RD_GEN ACTUAL_CRC equalled the expected CRC.

**Priority:** P2 -- any board result that leans on the CRC alone is unproven.
**Status:** open
**Owner:** TBD
**Where:** the chargen read-generator CRC in the shared characterization
engines (the char framework the pumice, granite and gabbro harnesses build),
and every host path that reports pass/fail from it.

Only `beats_mismatched` and the error flags caught the bad data. Needed:
find why the CRC is blind to the data (what it actually hashes -- addresses,
expected data, or a register that never sees the read beats), fix it or
retire it, and check which past board conclusions (pumice / granite char
CSVs) rested on the CRC rather than on the mismatch count.
