# TASK-022: close Legacy-IP coverage and formal verification gaps

**Status:** OPEN
**Priority:** P2
**Found by:** 2027-01-01 Legacy-IP correctness audit

## Findings

- Existing formal covers only five units: RTC config registers and four IOAPIC companion blocks. There are no current units for HPET, PIT counter/core, PIC core/cascade, GPIO, UART, SMBus, PM/ACPI, IOAPIC core, or `rlb_top` integration.
- Passing proofs mix bounded BMC and unbounded PDR; mutation evidence and property completeness must be stated before using them as production sign-off.
- `test_environments.toml` sets `coverage = false` for `retro-legacy` although the local shared conftest supports `COVERAGE=1`; global aggregation therefore omits available Legacy-IP coverage.
- The audit's active RTC false-green scenario is filed separately as RLB/rtc BUG-001. Review other legacy return-True paths and ensure configuration skips are explicit pytest skips rather than silent scenario success.
- Nine peripheral runners still use non-`cocotb_test_*` entry-point names; seven newer runners follow the prefix convention. Migrate the legacy entry points and remove stale comments claiming they are expected RED against an old uncommitted design.

## Completion evidence

Prioritized external formal properties cover timer/event conservation, register W1C and CDC reset behavior, interrupt routing/EOI, and integration decode; mutations fail; global coverage dispatch includes Legacy-IP and publishes line/protocol results with valid denominators.
