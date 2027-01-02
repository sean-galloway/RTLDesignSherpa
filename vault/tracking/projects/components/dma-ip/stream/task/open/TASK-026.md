# TASK-026: reconcile STREAM HAS/MAS/PRD with current RTL and generated books

**Status:** OPEN
**Priority:** P2
**Found by:** 2026-12-31 DMA-IP correctness audit

## Findings

- `PRD.md` still says nearly complete, maximum eight channels, estimated 8-10 modules, and config/top integration pending despite the implemented 8/16-channel FSM and stream-g trees.
- Multiple MAS chapters claim complete port references but omit current prefetch, commit, timeout, monitor, debug and status ports. Examples: `ch02_blocks/04_scheduler.md`, `03_scheduler_group.md`, `02_scheduler_group_array.md`, `05_descriptor_engine.md`, and `12_axi_write_engine.md`. Mechanical comparison: `reports/dma-ip-audit/2026-12-31/logs/doc-interface-audit.md`.
- `CLAUDE.md` contains stale bare-pytest instructions, obsolete descriptor claims and emojis contrary to current documentation rules.
- `docs/gen_signal_contracts_kmaps.py` fails its own citation guard with 88 stale file/line/snippet citations (`logs/stream-workbook-check.log` in the audit bundle), so the published `stream_signal_contracts.xlsx` cannot be regenerated or trusted as a current RTL-derived workbook without revalidation.
- Book generator defaults (`0.92`) do not match current HAS/MAS indexes (`0.99`/`0.103`) or newer published revisions.

All six DMA books rebuilt successfully during the audit and the link checker passed; these are content/version findings rather than build/link failures.

## Completion evidence

Port tables are regenerated or checked against RTL, PRD status/descriptor/channel claims are current, generator revisions match their books, and the documentation standards checks pass.
