# TASK-010: Make the BCH golden-model self-check enforce its verdict

**Priority:** P2
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, focused ecc-ip audit

## Evidence

`bch_model.py:298-339` returns agreement counts but never asserts a required outcome; the main loop at `:342-358` prints them and exits zero. On 2026-12-31 it printed 45 disagreements: 28 CCSDS, 4 flash, and 13 narrow-sense.

Independent classification showed all 45 are beyond `t`; within-radius disagreements were respectively 0/121, 0/16, and 0/122. The model's correctable-region arithmetic is confirmed, but the current self-check neither explains its expected beyond-radius differences nor fails on an unexplained/within-radius regression.

Reproduction: `python3 projects/components/ecc-ip/bch/dv/tbclasses/bch_model.py`. Full logs: `golden-bch.log.gz` and `bch-model-classification.log.gz` in the ecc-ip audit archive.

## Definition of done

Separate within-radius equality from beyond-radius acceptable miscorrection/strict-uncorrectable behavior as the RS model already does, assert zero within-radius and unexplained disagreements, return nonzero when validation fails, and rerun all BCH model-dependent clean regressions.
