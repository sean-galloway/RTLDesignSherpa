# Cache-IP focused audit — 2026-12-30

Base commit: `bf9c051cab4a5220eb008bae6507ca79fa3badff`.

This directory contains the complete focused cache-ip RTL/DV/formal audit evidence. All 108 log files are preserved in full as gzip streams. Each stream was verified by comparing the SHA-256 of its decompressed contents with the original log.

## Contents

- `audit-logs/*.log.gz` — complete regression, clean-build, deterministic replay, formal, lint, filelist, test-review, tracker, and verification logs.
- `coverage/` — the six current FULL Markdown coverage reports and their merged JSON summaries.
- `results/regression-summary.tsv` — command return codes and wall times for all six areas and levels.
- `results/formal-*.json` — captured formal task verdicts and runtimes.
- `results/filelist-*.txt` and `results/signal-naming.txt` — mechanical baseline evidence.
- `audit-ledger.md` — execution ledger, decisions, and per-task completion records.
- `SHA256SUMS` — checksums for every archived file.

To read a compressed log:

```bash
gzip -dc reports/cache-ip-audit/2026-12-30/audit-logs/regression-jet-mesi-l1-full.log.gz | less
```

To verify the archive:

```bash
cd reports/cache-ip-audit/2026-12-30
gzip -t audit-logs/*.gz
sha256sum -c SHA256SUMS
```

## Regression and FULL coverage summary

| Area | Gate | Func | FULL | Line coverage |
|---|---:|---:|---:|---:|
| common-ip | 201 passed | 248 passed | 295 passed | 86.2% |
| amber | 39 passed | 83 passed | 126 passed, 1 failed | 78.7% |
| jet | 21 passed | 64 passed | 144 passed, 11 failed | 82.2% |
| jet-prime | 23 passed | 68 passed | 149 passed, 12 failed | 86.0% |
| onyx | 13 passed | 21 passed | 75 passed | 84.3% |
| basalt | 47 passed | 95 passed | 444 passed | 89.7% |

Every test file collected at every level. There were no skips, xfails, or unexpected deselections. The three default-seed failure replays are preserved as `amber-seed32870-replay.log.gz`, `jet-seed11804-replay.log.gz`, and `jet-prime-seed20079-replay.log.gz`.

## Formal summary

The audit obtained 50 fresh PASS results: 49 proof/cover tasks plus basalt's init task. All 25 committed flats were current. Onyx N=4 `prove_fast` passed at Boolector BMC depth 32 in 10,534 seconds.

A complete `formal_status.py` sweep remains blocked by `tooling BUG-019`. Remaining deep-proof work is tracked in `amber TASK-013`, `jet TASK-006`, `jet-prime TASK-007`, and `onyx TASK-003`.

## Finding index

- common-ip: `TASK-004`.
- amber: `ISSUE-001`, `ISSUE-002`, `TASK-011`, `TASK-012`, `TASK-013`.
- jet: `ISSUE-006`, `ISSUE-007`, `BUG-015`, `TASK-004`, `TASK-005`, `TASK-006`.
- jet-prime: `ISSUE-002`, `BUG-008`, `TASK-005`, `TASK-006`, `TASK-007`.
- onyx: `TASK-002`, `TASK-003`.
- basalt: `TASK-009`.
- tooling: `BUG-019`.

The owning records under `vault/tracking/` contain expected behavior, observed evidence, source locations, and reproduction commands.
