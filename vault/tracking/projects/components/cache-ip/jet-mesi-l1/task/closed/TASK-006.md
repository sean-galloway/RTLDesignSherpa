# TASK-006: Close jet control safety and liveness proof gaps on the current flat

**Priority:** P2
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip formal audit

## Evidence

Current `jet_control_flat.v` MD5 is `9dc119f32f5f26d5fc9ddafb0611875f`. The historical safety/live results in `jet_control.sby` name earlier flats (including `34a5ad680`) and record repeated safety and liveness TIMEOUTs, not completed proofs. The audit freshly passed the safety cover (196 seconds) and live cover (47 seconds), but did not obtain a deep safety or liveness verdict on the current flat.

The current cover results are useful reachability evidence; they are not substitutes for the missing proofs.

## Definition of done

- Run the depth-64 safety BMC and depth-176 liveness BMC on the current flat with budgets based on the recorded solver growth, and preserve clean-through-step evidence if they time out.
- Run `prove-rstall` and the pinned `cover-ku` flow on the current inputs.
- Keep the E-row mutation limitation and bounded-versus-unbounded claims explicit.
- Either close the proof gap or record a justified current bound and remaining unproven arc in the owning status documents.

## Resolution (2027-01-01)

No proof gap closed; bounds recorded, all bounded BMC and none unbounded. Flat md5 a25b0635 (jet_control), 167b7b23 (M3); 48-core shared host, 2026-12-31 to 2027-01-01. Safety: no failure through step 55, cut in step 56 of depth 64 at a 6 h box (previous record 60). Liveness: no failure through step 148, cut in step 149 of 176 at 6 h (previous 153). cover PASS (233 s), live cover PASS (221 s), cover-ku PASS (1966 s), prove_rstall PASS (2457 s). M3: bmc cut in step 49 at 3 h, cover cut in step 64 at 2 h. Unproven: every safety arc deeper than step 55 and liveness deeper than 148; the E-row mutation limitation recorded in jet_control.sby stands.
