# ISSUE-029: the model's AR-order column gate livelocks at 6 or more tag-bound queues

**Priority:** P3
**Status:** open
**Owner:** TBD
**Filed:** 2026-12-25 (MC-051 queue sweep)

## Observed

The MC-051 queue sweep (1 to 8 tag-bound queues per direction, pool 8, the
four 75 MHz presets) runs the `argate` form: every read column in AR order
across the queues, ACT / PRE free. That form is not monotonic in the queue
count. More queues should never cost bandwidth, and in the `ring` and `arhide`
forms they do not.

| `argate`, geomean of granite p16 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|
| all 208 cells | 0.839 | 0.890 | 0.861 | 0.678 | 0.712 |
| bank interleave | 0.553 | 0.698 | 0.612 | 0.235 | 0.286 |

46 of 208 cells lose more than 5 % from 5 to 7 queues. The worst are not a
slowdown, they barely move:

- `aplq7_argate_sku75_bi_sibhold_p8` / `mixed_bl8`: 2.1 MB/s over 587,893,390
  cycles (262.8 MB/s at 5 queues).
- The same config, every `evict_*_d050_*` cell: about 20 MB/s, a tenth of the
  5-queue figure.

Deterministic: the model has no randomness beyond the trace seed.

## Suspected

Every read column waits on the AR-oldest read. From 6 or 7 queues something
stops that read issuing for long stretches: a bank-cap or tag-binding
interaction, or the oldest read's queue starved by the pick. Not diagnosed.

## Why it matters

The `argate` form is the one MC-051 needs the pick's GATED_ROW made safe on a
lagged store for, so it is not buildable today. If that scheduler change is
taken, this must be explained first. If the same mechanism exists in the
RTL's GATED_ROW path, it is a liveness bug.

## Repro

```
PYTHONPATH=vendor/ramulator2/python python3 \
  projects/components/mem-ctrl-ip/references/ramulator2/bin/char_model.py sweep \
  --configs aplq7_argate_sku75_bi_sibhold_p8 --suite everything --only mixed_bl8 --out /tmp/x.csv
```

Data: `char_results/csv/model_mc051_aplite_tagq_sweep_sku75_2026-12-25.csv`.
