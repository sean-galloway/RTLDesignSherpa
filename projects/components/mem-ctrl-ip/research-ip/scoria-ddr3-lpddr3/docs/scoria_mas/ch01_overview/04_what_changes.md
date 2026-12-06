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

# What Changes vs pumice and gabbro

The 0.3 edition marked every block INHERITED, MODIFIED or NEW against pumice.
That marking described a scoria with its own copies of pumice's blocks. Those
copies are gone: the DDR3 blocks were promoted into common-ip as `mc_xddr3_*`
(gabbro TASK-001 phase 1a), pumice moved onto the common planes, and scoria
TASK-010 moved scoria's last own macro onto them. The useful comparison now is
against the two controllers scoria is assembled from.

## Against pumice (same research stack, different generation)

| Concern | pumice (DDR2 / LPDDR2) | scoria (DDR3 / LPDDR3) |
|----------------|------------------------------|----------------------------------|
| Host and store | `mc_axi4_plane`, `mc_storage_plane` (CAM store) | the same planes |
| Pick core | `mc_cmd_arb_frfcfs` default, BANK_PICK selectable | the same choice (`scoria_core.sv:102`) |
| Init and MR shadow | `mc_init_plane` (xDDR2 sequencer and mode register) | `mc_xddr3_init_sequencer` + `mc_xddr3_mode_register` at core level; `mc_init_plane` is xDDR2 only |
| Refresh | `mc_xddr2_refresh_ctrl` inside the scheduler plane | `mc_xddr3_refresh_ctrl` at core level, external refresh port |
| Training | `mc_training_plane`: LPDDR2 ZQ (MRW MR10) and MRR DQ calibration on the maintenance slot | `mc_xddr3_training_plane`: ZQCS on the scheduler's ZQ port, write-leveling interface on the DFI pins; maintenance slot tied off |
| DFI | `mc_dfi_2p1_plane` | `mc_dfi_3p1_plane` (per-CS leveling, data-phase chip selects), plus gabbro's static-ODT and `tphy_wrdata` stages |
| Formatter | `mc_xddr2_cmd_formatter` | `mc_xddr3_dfi_cmd_formatter`: adds ZQCL, ZQCS, PREA; A12 never driven (Chapter 3.2) |
| Row lane | `DUAL_ISSUE` | `DUAL_ISSUE = 1` built; effective only on DDR3, with `row_phase` clear of both column phases and one column per DFI word (`scoria_core.sv:446-453`) |
| Observability | `mc_ocelus_plane` | the same plane (`scoria_core.sv:1354`) |

: Table 1.3: scoria against pumice

## Against gabbro (same DDR3 blocks, different store and core)

| Concern | gabbro (DDR3 product) | scoria |
|----------|------------------------------------|---------------------------------|
| Store | per-bank FIFO store (`mc_bank_fifo_store`, `STORE_BACKEND = 1`) | CAM store (`mc_storage_plane`); BANK_PICK uses its head records |
| Pick core | `mc_cmd_arb_bank` (BANK_PICK) | `mc_cmd_arb_frfcfs` (FR-FCFS) by default |
| Runtime init restart | `RESTART_QUIESCE = 1` (needs BANK_PICK, external sequencer, one rank: `mc_scheduler_plane.sv:374-377`) | not quiesced: `RESTART_QUIESCE` stays 0 on every scoria build, BANK_PICK included (`scoria_core.sv:813`, `quiesce_done_i` tied 1 at `:832`); a restart is safe only from an idle, precharged controller (`scoria_core.sv:61-65`, `mc_xddr3_init_sequencer.sv:8-29`) |
| DDR3 blocks | `mc_xddr3_init_sequencer`, `_mode_register`, `_refresh_ctrl`, `_training_plane`, `mc_dfi_3p1_plane`, static ODT, `tphy_wrdata` | the same blocks, wired the same way |
| Research knobs | product defaults; telemetry CSRs partly absent (`PP_TELEMETRY = 0`, `HAS_STALL_STATS = 0`) | pumice's mode and telemetry CSR set (Chapter 5) |
| Top-level ports | `gabbro_top_geared` | `scoria_top_geared`, port- and knob-compatible (`scoria_top_geared.sv:55-58`) |

: Table 1.4: scoria against gabbro

## What scoria TASK-010 retired

Each of these was deleted from `research-ip/scoria-ddr3-lpddr3/rtl/` in the
working tree, with its filelist, its fub / macro tests and TB classes, and its
formal directory (Chapter 2.13).

| scoria block | Replaced by | Note |
|---------------------------|-----------------------|------------------------------|
| `scoria_scheduler_plane` | `mc_scheduler_plane` instantiated directly, DDR3 blocks at core level | the wrapper was the last scoria macro |
| `scoria_cmd_arbiter` | `mc_cmd_arb_frfcfs` / `mc_cmd_arb_bank` | `formal/scoria/cmd_arbiter` deleted with it |
| `scoria_page_policy` | `mc_page_policy` (`HAS_PAGE_POLICY = 1`, the plane default) | was instantiated inside the wrapper |
| `scoria_addr_mapper` | `mc_addr_mapper` (inside the intakes) | `formal/scoria/addr_mapper` deleted with it |
| `scoria_powerdown_ctrl`, `scoria_dfi_signal_pack` | nothing (power-down is not in the family stack) | the dormant pair, Chapter 2.13 |

: Table 1.5: scoria-only RTL that TASK-010 retired

## The common-core rule for new DDR3 work

The four DDR3 modes of Chapter 3 follow one rule, stated in each of
memory-controllers MC-037 to MC-040: a mode attaches at a scheduler-plane
interface that both pick cores already consume (`mc_cmd_arb_frfcfs` on the CAM
store, `mc_cmd_arb_bank` on per-bank head records), not inside one arbiter.
Where a core needs its own term, the term goes in both cores behind the same
parameter. Each mode defaults off, and pumice and granite build bit-identical
with it off. scoria is the first consumer and gabbro the second.
