# diorite - DDR4 / LPDDR4 perf-efficient controller

The v4 member of the perf-efficient class: the common planes (axi4-plane,
bank-FIFO store, scheduler plane, DFI 4.0 plane, shared `mc_xddr4_*` blocks) wired
as `rtl/top/diorite_core.sv` and `diorite_top_geared.sv`.

State: RTL, register block and simulation suites (macro and top) exist since
2026-12-29; no board yet. Open work is tracked in memory-controllers MC-066.

- Spec: [`../../docs/diorite_mas/diorite_mas_index.md`](../../docs/diorite_mas/diorite_mas_index.md)
- Tracker: `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/` (MC-066)
