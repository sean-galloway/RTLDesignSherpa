# ISSUE-002: Table 3.0 answers CleanInvalid on a Modified line with IsShared set, while the next state is Invalid

**Priority:** P2
**Status:** open (a Table 3.0 decision for the Micro Architect)
**Owner:** TBD
**Where:** `common-ip/rtl/includes/l1_pkg.sv` `amber_snoop_crresp` (and the
HAS Table 3.0 it encodes; the kmap workbook carries the same row).

Filed 2026-12-12 from the fresh review of jet BUG-010 (finding L5).

## What

`amber_snoop_crresp(M, CLEAN_INVALID)` returns DataTransfer, PassDirty and
**IsShared**; `amber_snoop_next_state(M, CLEAN_INVALID)` is Invalid.
IHI0022 C5 defines IsShared as the snooped master keeping a copy, so the
answer contradicts the state it leaves. (The M row also never sets
WasUnique, which a Modified line was.)

## Why it matters now

The row predates jet BUG-010 but was rarely reached: jet_pair_fabric
mapped a CleanUnique to MakeInvalid until that fix, which now sends
CleanInvalid (as onyx and jet_prime_pair_fabric already did). The rig
fabrics ignore IS, so nothing on the rigs miscomputes; an ACE interconnect
behind `jet_ace_top` / `amber_ace_top` would see the contradictory answer
and might return a shared state to the requester.

## Decision needed

Table 3.0 is a decided contract (the cocotb-framework ACE BFM's default
handler, bit for bit), so the row changes only on the Micro Architect's
word. If it changes: IS=0 (and WU=1 for the M rows) in `l1_pkg.sv`, the
kmap workbook, the BFM handler, and every TB carrying `_CRRESP_TABLE`.
