# TASK-007: implement HPET TB reset methods and mid-test reset coverage

**Status:** OPEN
**Priority:** P2
**Found by:** 2027-01-01 Legacy-IP correctness audit

## Finding

`dv/tbclasses/hpet/hpet_tb.py:376` derives directly from `TBBase`. It implements `setup_clocks_and_reset()` at `:440-466` by driving `presetn` and `hpet_resetn` directly, but does not implement the mandatory `assert_reset()` and `deassert_reset()` methods. Generic base methods cannot encode this block's two reset pins and release ordering.

The IOAPIC AST findings were adjudicated as inherited implementations from `IOAPICTB`; HPET has no equivalent project-specific parent implementation.

## Completion evidence

HPETTB implements all three mandatory methods using both reset domains, setup reuses them, and directed mid-test reset scenarios prove independent and coincident reset recovery without losing APB or timer-event accounting.
