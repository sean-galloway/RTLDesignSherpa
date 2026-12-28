<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# DDR3 / LPDDR3 Family Memory Controller

Unified parameterized memory controller targeting both DDR3 SDRAM and
LPDDR3 SDRAM via DFI v3.1. Successor to the pumice DDR2/LPDDR2 controller,
from which its architecture is derived.

## Status

**2026-12-27, memory-controllers MC-060 / MC-062:** scoria_core builds the
single axi4-plane every controller builds (`mc_axi4_plane`, with the
issue-order return FIFO, `RD_RETURN_RING = 0`), the record CAM
storage-plane `mc_store_cam`, and `mc_scheduler_plane` with the BANK_PICK
core, wired as `pumice_core`. `mc_storage_plane` and its per-burst CAMs are
archived. scoria no longer has narrow-transfer support, write or read
combining, snarf or the FR-FCFS core: each is an elaboration error
(`SCHED_CORE` must be BANK_PICK; `NARROW_EN`, `WR_MERGE_EN`, `RD_MERGE_EN`
and `HAS_SNARF` must be 0). The 2026-12-05 entry below describes the build
before that.

**2026-12-05, scoria TASK-010:** scoria_core is rebuilt on the common-ip plane
stack -- pumice's composition (mc_axi4_plane, mc_storage_plane CAM store,
mc_scheduler_plane with FR-FCFS by default / BANK_PICK selectable,
mc_ocelus_plane) with gabbro's DDR3 blocks (mc_xddr3_init_sequencer /
mode_register / refresh_ctrl, mc_xddr3_training_plane, mc_dfi_3p1_plane). The
scoria-only FUBs and scoria_scheduler_plane are retired. scoria_csr's timing /
MR / init resets are the Genesys2 board point; the Genesys2 sim gate is
`projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/dv/tests/` (gabbro's host
flow). The history below predates the rebuild.

**Implemented and verified in simulation; board work in progress.**

- HAS v0.8 (2026-10-03): `docs/scoria_has/` — reconciled against the RTL
  and the first board work; Q1-Q5 resolved. The published book is
  `docs/DDR3_LPDDR3_HAS_v0.13.pdf`.
- RTL complete: AXI4 slave and APB CSR in, DFI v3.1 master out. Measured
  2026-10-01: 221 tests passing, 9 formal blocks, and a top tier running
  AXI in and DFI out with data through the whole datapath.
- Target design point: Digilent Genesys 2, K7DDRPHY, 2 x MT41J256M16,
  DDR3-800 — 3200 MB/s theoretical peak. See HAS Chapter 2.4.
- Board build flow exists (`projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/build-scoria/`,
  board top + harness, passing lint); no bitstream yet. First out-of-context
  synthesis found the design point missing 100 MHz by ~2 ns
  ([BUG-003](../../../../../vault/tracking/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/bug/closed/BUG-003.md), P1).

## Deltas vs DDR2/LPDDR2 (pumice)

Delivered against the original plan; the HAS marks every block INHERITED,
MODIFIED or NEW:

- Write leveling support (DDR3 and LPDDR3 both add it) — interface in RTL,
  search in firmware, per decision D2
- ZQ calibration via dedicated ZQCS/ZQCL commands (`scoria_zq_ctrl`)
- Faster data rates (DDR3-1600, LPDDR3-1866/2133)
- LPDDR3 inherits LPDDR2 10-bit CA bus encoding (no protocol break)
- CSR field set largely inherited from DDR2/LPDDR2, plus ZQ, write-leveling
  and refresh-mode groups

## See Also

- [PRD](PRD.md) — product requirements
- [Design requirements](docs/design-requirements.md) — the binding delta
  analysis against JESD79-3F / JESD209-3C / DFI v3.1
- [HAS index](docs/scoria_has/scoria_has_index.md)
- Parent: [`../README.md`](../../README.md)
- Work items: [`vault/tracking/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/`](../../../../../vault/tracking/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/INDEX.md)
- DDR2/LPDDR2 predecessor: `../pumice-ddr2-lpddr2/`
