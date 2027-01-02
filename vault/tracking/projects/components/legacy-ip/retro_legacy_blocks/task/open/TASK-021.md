# TASK-021: reconcile Legacy-IP PRD, README and MAS status with current behavior

**Status:** OPEN
**Priority:** P2
**Found by:** 2027-01-01 Legacy-IP correctness audit

## Findings

- `PRD.md:193,625` still says RTC production time-set is broken, `:626` says the SMBus transfer engine is non-functional, and the table lists old issue #46/#50/#52/#54/#56/#58/#60 defects as current even where current MAS/tracker records say fixed.
- `PRD.md:609-610,723-729` accepts FULL pass rates below 100%, conflicting with `/GLOBAL_REQUIREMENTS.md` 3.3's 100% requirement.
- `README.md:246-257,282-287` instructs bare pytest despite the area's mandatory clean Make dispatch; its roadmap still lists shipped blocks and the shipped `rlb_top` as future work.
- `docs/uart_16550_mas/ch04_programming/04_examples.md:28` says `no DLAB remap`, while `:39-40`, the register chapter and `uart_16550_config_regs.sv:83-92,129-136` implement and describe DLAB remapping.
- UART stop-bit documentation is internally inconsistent: `uart_16550_core.sv:21,327-330,370-380` and the whole-unit figure implement 1.5 stop bits for 5-bit words, while `ch05_registers/01_register_map.md:149` still says 1.5 stop bits are not implemented.
- Historical HPET test-status/known-issue tables need regeneration from the clean audit matrix rather than retaining 5/6 and 92% headlines.
- The root RLB tracker INDEX's duplicated counts/status lag its lane indexes; the beside-code `known_issues/README.md` still presents the retired HPET-only tracking layout.
- `rtl/smbus/simple_fifo.sv:81-87,209-212` and the SMBus README still say RESET_ACTIVE_HIGH is broken until common BUG-012 lands. common BUG-012 closed on 2026-09-16 and the current FIFO family uses `RST_ASSERTED`; these comments describe the old defect, not current behavior.

## Completion evidence

One current status source drives reader-facing summaries; command examples use standard Make targets; DLAB and implemented-feature text matches RTL; stale issue headlines are replaced by dated current evidence; tracker rollup counts match the lanes.
