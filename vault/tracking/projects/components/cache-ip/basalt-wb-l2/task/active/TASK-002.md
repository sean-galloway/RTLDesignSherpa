# TASK-002: move basalt's larger-cache FPGA testing to the Genesys2 with the gabbro DDR3 controller

**Priority:** P2
**Status:** active (2026-12-05)
**Owner:** TBD

Filed 2026-12-04 at the Micro Architect's request.

Rig (b) (Nexys A7, granite DDR2) is where basalt's write-back behaviour
against a real controller is measured today, but the Artix-7 and its DDR2
bound the cache sizes and traffic that rig can hold. The larger-cache
configurations move to the Genesys2, with basalt in front of the gabbro DDR3
controller (mem-ctrl-ip product-ip/gabbro-ddr3-lpddr3) in place of granite.

Scope, to settle when started:

- the rig: basalt between the traffic engines and gabbro on the Genesys2,
  built on the repo's FPGA flow and UART harness, with a bypass build for
  the A/B like rig (b);
- which basalt configurations move (CACHE_KB, WAYS, MSHR_COUNT above the
  PRD default) and which stay on rig (b);
- the A/B rows: the rig (b) sequences, with regions sized against the
  larger caches so the fit and over-capacity cases both appear.

DDR2 work stays on rig (b); gabbro is the DDR3 product controller (Micro Architect
decision 2026-12-03), and this task does not change gabbro.

**Scope widened (Micro Architect, 2026-12-04).** Not only the larger caches: cache-ip's
board work as a whole moves to the Genesys2 with gabbro. gabbro is not fully
tuned, but its first cut performs well, and the Kintex-7 gives more timing
margin and far more space than the Nexys A7. The riscv-ip work is to follow
the same move later (its own area). Order: after the basalt formal timeouts
are root-caused and fixed (Micro Architect: they come before anything else), then the
observer work after ISSUE-005, then this task.

## Started (2026-12-05): build decisions

Settled with the Micro Architect on 2026-12-05:

- **Insertion point.** `EXT_AXI` (default 0) is added to gabbro's board rig
  (`gabbro_char_macro`, `gabbro_char_harness`, `gabbro_char_top`), as rig (b)
  added it to granite's. An `EXT_AXI = 0` build is unchanged. The gabbro
  controller is not touched.
- **Register window.** gabbro gets its own generated 1x4 config bridge:
  scoria's three windows at the same bases (controller 0x0, `harness_csr`
  0x10000, chargen 0xA0000) plus `obs_apb` at 0x90000, the rig (b) address,
  so the basalt client's host regmap carries over. scoria's bridge is not
  changed.
- **Width.** basalt builds only at `BUS_WIDTH` 64 (MAS 6.1 elaboration
  check). The rig builds the engines and basalt at 64 bits, and
  `gabbro_top_geared`'s own width converters gear 64 to the 256-bit DFI
  word. The rig (b) sequences (64 B lines in 8-beat bursts) carry over
  unchanged. Both sides of the A/B go through the same converters.
