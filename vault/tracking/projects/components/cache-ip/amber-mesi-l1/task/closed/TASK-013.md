# TASK-013: Refresh amber non-default and liveness formal variants

**Priority:** P2
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip formal audit

## Evidence

The default `amber_control` safety BMC was refreshed and passed depth 48 in 681 seconds. The audit did not obtain fresh verdicts for the PF_GUARD and READ_FILL_E safety variants, their covers, or the bounded-liveness tasks in `amber_control_live.sby`. The committed flats are current, but a current flat alone is not a proof result.

`formal_status.py` also omits the second `.sby` file and lacks same-named targets for several variants; tooling BUG-019 records that runner defect.

## Definition of done

- Run `prove-pfg`, `prove-rfe`, `cover-pfg`, `cover-rfe`, `prove-live`, `cover-live`, and `prove-rstall` through their supported Make targets on the current flats.
- Record engine, depth/bound, runtime, and property/cover counts; distinguish bounded BMC from unbounded proof.
- Recheck the recorded mutation witnesses for the zero-beat/PF_GUARD and liveness properties.
- Update the formal status evidence only with results obtained against the current flat hashes.

## Resolution (2027-01-01)

All variants run on the current flats (md5 prefixes efc00759 base, f60dbc05 pfg, 794f4204 rfe), engine smtbmc boolector, directly through sby on the same tasks the Make targets run. All bounded BMC, none an unbounded proof. Safety, depth 48: prove 463 s, prove_pfg 564 s, prove_rfe 494 s. Covers, depth 80, all reached: cover 16 (126 s), cover_pfg 18 (93 s), cover_rfe 17 (110 s). Liveness, depth 126: prove 111 s, prove_pfg 101 s, cover 8 and cover_pfg 8 reached (9 s each). prove_rstall and prove_rstall_pfg depth 80 (27 s each), cover_rstall_pfg 10 reached, depth 60 (9 s). Mutants re-run in a scratch copy, each failing on the recorded property at the recorded step: ap_zb_not_present 22, ap_zb_no_bypass 23, ap_zb_no_pend 24, ap_zb_fill_own 32, and no snoop grant in MISS_FILL fails ap_sn_wait_bounded at 44.
