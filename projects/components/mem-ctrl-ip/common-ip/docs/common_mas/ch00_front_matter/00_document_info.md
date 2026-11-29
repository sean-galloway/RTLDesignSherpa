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

# Document Information

| Field | Value |
|---|---|
| Document | mem-ctrl-ip Common IP — Micro-Architecture Specification |
| Version | 0.75 |
| Date | 2026-11-29 |
| Status | Partner-review draft, land-and-review with the common_has v0.1 book |
| Owner | mem-ctrl-ip family (common-ip/docs/) |
| Scope | One chapter per common block: package, eight planes, and the shared FUBs inside their owning plane's chapter |

## Revision history

| Version | Date | Change |
|---|---|---|
| 0.1 | 2026-10-10 | First edition, written against the Phase-2 extraction as landed: `mc_common_pkg`, eight planes (`mc_axi4_plane`, `mc_storage_plane`, `mc_scheduler_plane`, `mc_training_plane`, `mc_ras_plane`, `mc_dfi_2p1_plane`, `mc_dfi_3p1_plane`, `mc_dfi_4p0_plane`), and seventeen shared FUBs. Skeleton blocks (`mc_ras_plane`, `mc_training_plane` shell, per-generation DFI deltas) are documented honestly thin. |
| 0.2 | 2026-10-20 | Block diagrams redrawn to the repo element key (v3): class fills, double-bordered registered blocks, green return paths and a generated key under each figure. No technical content changed. |
| 0.3 | 2026-10-20 | Section (h2) headings now open a new page, the pipeline default. No technical content changed. |
| 0.75 | 2026-11-29 | Revision set by the owner. Brings the book to the RTL as of 2026-11-29. Read latency (granite TASK-003): fast read release, the return-ring head bypass, and the store and DFI fall-throughs. Bank-pick direction ownership. Ocelus observability (granite TASK-008). Narrow AXI bursts through `mc_axi4_narrow_pack` (granite TASK-007). The pick cores renamed to `mc_cmd_arb_frfcfs` and `mc_cmd_arb_bank`. The DUAL_ISSUE row lane as one block, `mc_row_lane`, for both cores (pumice TASK-047, memory-controllers MC-028), drawn in the scheduler-plane and DFI 2.1 figures with a lane off / on slot waveform (MC-029). The title page and page footers now carry the revision (they had said 0.1 since the first edition). |

## Chapter conventions

- RTL citations use `path:line` against `common-ip/rtl/` unless noted.
- Provenance citations use the rock books (`pumice_mas`, `scoria_mas`,
  `andesite_mas`) and the rock bug/issue records (pumice BUG-021, scoria
  BUG-001/002, ISSUE-002, and the campaign ledger).
- Parameter/knob detail lives in the knobs inventories
  (`mc_*_knobs.md` beside this book) and is summarized, not duplicated.
- The evidentiary rule (index "Read this first") applies to every chapter.
