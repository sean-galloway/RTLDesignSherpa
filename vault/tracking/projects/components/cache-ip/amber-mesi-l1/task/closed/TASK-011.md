# TASK-011: Convert amber pair-fabric reset blocks to the global macros

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip audit

## Evidence

`projects/components/cache-ip/amber-mesi-l1/rtl/top/amber_pair_fabric.sv:917` and `:1155` contain hand-written `always_ff @(posedge clk or negedge rst_n)` blocks with `if (!rst_n)`. `GLOBAL_REQUIREMENTS.md` 1.1 requires `ALWAYS_FF_RST` and `RST_ASSERTED` for all synthesizable RTL, with no exception for this fabric.

## Definition of done

- Convert both blocks through the established reset-macro flow and include `reset_defs.svh` as required.
- Keep assertion asynchronous and behavior cycle-identical.
- Verify no hand-written asynchronous reset block remains in amber RTL.
- Run clean amber gate/func/full regressions and the relevant formal checks.

## Resolution (2026-12-30)

Both `amber_pair_fabric` blocks use `ALWAYS_FF_RST` / `RST_ASSERTED`;
`reset_defs.svh` included and the incdir added to `amber_pair_fabric.f`. No
hand-written asynchronous reset block remains in amber RTL. Amber gate 39,
func 84, full 129 passed; the fabric proof in `formal/amber/amber_pair_fabric`
passes (bounded).
