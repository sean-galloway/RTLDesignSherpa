# ISSUE-002: Table 3.0 answers CleanInvalid on a Modified line with IsShared set, while the next state is Invalid

**Priority:** P2
**Status:** closed 2026-12-19 (the Micro Architect ruled: IS=0 on M x CleanInvalid, WU=1 on every answering M row)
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

## Resolution (2026-12-19)

The Micro Architect took the recommendation: Modified + CleanInvalid answers
`DT+PD+WU` (no IsShared: the line ends Invalid, IHI0022 C5), and every
answering Modified row (ReadShared, ReadOnce, ReadUnique, CleanShared,
CleanInvalid) sets WasUnique. Modified + MakeInvalid stays 0, as do the E
and S CleanInvalid / MakeInvalid rows (unchanged; not part of the ruling).

Changed together, every copy of the table:
- RTL: `l1_pkg.sv` `amber_snoop_crresp`.
- DV: `l1_fsm_oracle.py`, `test_l1_oracle.py` (incl. the IM / M_I /
  SINK_WB_ACK CleanInvalid rows), `l1_snoop_kmap_tb.py`, the jet and
  jet-prime `_CRRESP_TABLE` (and their PF_GUARD guarded-answer check, now
  derived from the table), `onyx_snoop_gather_tb.py` `amber_crresp`.
- BFM: RDS-DV `components/ace/ace_interfaces.py` default handler (Modified
  rows, same bits; `validate_for_snoop` accepts all 18 MESI cells).
- Formal: the independent spec copies `exp_crresp` in
  `formal_amber_control.sv`, `formal_jet_control.sv`,
  `formal_jet_prime_control.sv`; flats regenerated (amber_control +
  _pfg, jet_control, jet_control_m3, jet_prime_control,
  jet_prime_control_m3; amber_snoop_resp regenerated too, stale before
  this change on an `axi4ace_snoop_slave` SKID_DEPTH_AC parameter).
- Docs: amber HAS Table 3.0 (+ the correction note), amber MAS ch05/01
  kmap verdicts, `gem5_mapping_notes.md` item 7, the kmap workbook
  (`amber_signal_contracts.xlsx`, regenerated).

Not changed: `bin/TBClasses/ace/ace_snoop_monitor_lite_tb.py` and
`ace_snoop_transport_tb.py` carry the old BFM matrix as their own stimulus
handler for the rtl/amba ACE monitor tests; they are traffic, not a
golden for the caches.

Verification (from clean-all, FUNC): common-ip 224/224, amber 83/83,
onyx 21/21, jet 64/64, jet-prime 68/68. The first pass caught the stale
copies (3 oracle rows, 2 jet / 2 jet-prime PF_GUARD cells), fixed above.
Formal: amber_snoop_resp prove PASS; amber_control prove PASS and
prove_pfg PASS (depth 48); covers PASS for amber_control, jet_control and
jet_prime_control; jet_control and jet_prime_control prove (BMC depth 64, the 2026-12-12 records: clean through 60 in a 6 h box / 54 in 2 h) clean through step 55 / 47 at a 90 min box on a loaded host. Before the `exp_crresp` copies were
updated, all four safety units failed their CRRESP cross-check at step
22-23 (ap_grant_crresp / ap_crresp): the copies do their job.
