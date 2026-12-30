# ISSUE-034: pumice and granite read the same `ID.module_id`, 0xD2

**Priority:** P3
**Status:** open 2026-12-29 (found in the DDR4 review, not fixed)
**Owner:** TBD
**Filed:** 2026-12-29 (review of the uncommitted DDR4 work: shared `mc_xddr4_*` blocks, andesite and diorite tops, MC-066)
**Affects:** pumice, granite (host software that tells controllers apart by `ID.module_id`)

## Observed

`granite_csr.rdl` fixes `ID.module_id` at 0xD2 and the other maps' field
descriptions say "pumice and granite 0xD2, gabbro 0xD3, scoria 0xD4, andesite
0xD5", diorite 0xD6. Every other controller has its own value; the two DDR2
controllers share one, so a host that reads `ID` cannot tell a pumice
bitstream from a granite one. The two maps differ (pumice has registers
granite leaves as holes), so the id does not identify the map.

## Open question

Deliberate (one DDR2 family id, the host tells them apart some other way) or
a leftover from granite being cut from pumice's map? If a leftover, one of the
two takes a new value and the char host's checks, the generated docs and every
map's field description follow. Needs the Micro Architect's ruling; a change
touches both DDR2 boards' host programs.

## Not done

Nothing changed. Not checked: whether any host program branches on the value.
