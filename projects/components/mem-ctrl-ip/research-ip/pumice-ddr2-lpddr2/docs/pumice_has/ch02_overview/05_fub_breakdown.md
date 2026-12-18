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

# FUB Breakdown

This section lists the pumice block breakdown as of 2026-12-17. Pumice
consumes the common-ip memory-controller stack and owns no leaf FUBs. The
family-wide architecture, ownership rules and plane stack are documented in
[common-ip HAS ch05](../../../../../common-ip/docs/common_has/ch05_lineup/01_common_ip_layout.md).
Per-block microarchitecture is in
[common-ip MAS](../../../../../common-ip/docs/common_mas/common_mas_index.md).
This chapter records only which common blocks pumice uses and where they are
wired. Line numbers are those of `rtl/top/pumice_core.sv` at the 2026-12-17
RTL.

## 1. What pumice consumes from common-ip

Pumice imports the family package and instantiates the common planes
directly, with no pumice-side wrappers. Its choices are parameters on those
planes. The leaf FUBs live inside the planes; pumice does not instantiate
them directly.

| Common block | common_mas chapter | Pumice instantiation site |
|---|---|---|
| `mc_common_pkg` | [ch01 package](../../../../../common-ip/docs/common_mas/ch01_package/01_mc_common_pkg.md) | imported at [`pumice_core.sv:35`](../../../rtl/top/pumice_core.sv) |
| `mc_axi4_rec_plane` | [ch12 record plane](../../../../../common-ip/docs/common_mas/ch12_rec_plane/01_mc_axi4_rec_plane.md) | [`pumice_core.sv:832`](../../../rtl/top/pumice_core.sv) (`u_rec_plane`) |
| `mc_rec_wr_intake`, `mc_rec_rd_intake` | ch12 | inside `mc_axi4_rec_plane`; each holds `axi4_slave_wr` / `axi4_slave_rd`, `mc_rec_page_split` and `mc_addr_mapper` |
| `mc_rec_wr_cam`, `mc_rec_rd_cam` | ch12 | inside `mc_axi4_rec_plane` |
| `mc_rec_rd_return` | ch12 | inside `mc_axi4_rec_plane` |
| `mc_bank_head_records` (x2) | ch12 | inside `mc_axi4_rec_plane` (`u_wr_heads`, `u_rd_heads`) |
| `mc_agg_wr`, `mc_agg_rd` (each with `mc_agg_cam`) | [mc_agg_cam.md](../../../../../common-ip/docs/mc_agg_cam.md) | inside `mc_axi4_rec_plane`, only when `AGG_DEPTH > 0` |
| `mc_init_plane` | [ch10 init plane](../../../../../common-ip/docs/common_mas/ch10_init_plane/01_mc_init_plane.md) | [`pumice_core.sv:999`](../../../rtl/top/pumice_core.sv) (`u_init_plane`) |
| `mc_xddr2_init_sequencer`, `mc_xddr2_mode_register` | ch10 | inside `mc_init_plane` |
| `mc_scheduler_plane` | [ch04 scheduler plane](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md) | [`pumice_core.sv:1041`](../../../rtl/top/pumice_core.sv) (`u_sched_plane`) |
| `mc_cmd_arb_bank` (with `mc_row_lane`) | ch04 | inside `mc_scheduler_plane` (`g_bank_pick`) |
| `mc_bank_timers` / `mc_bank_timer`, `mc_global_timers` | ch04 | inside `mc_scheduler_plane` |
| `mc_sched_blk_mask`, `mc_cmd_release` | ch04 | inside `mc_scheduler_plane` |
| `mc_xddr2_refresh_ctrl`, `mc_page_policy` | ch04 | inside `mc_scheduler_plane` |
| `mc_training_plane` | [ch05 training plane](../../../../../common-ip/docs/common_mas/ch05_training_plane/01_mc_training_plane.md) | [`pumice_core.sv:1296`](../../../rtl/top/pumice_core.sv) (`u_train_plane`) |
| `mc_lpddr2_zq_ctrl`, `mc_lpddr2_dq_cal`, `mc_training_shell` | ch05 | inside `mc_training_plane` (the two clients only when `HAS_LPDDR2 = 1`) |
| `mc_dfi_2p1_plane` | [ch07 DFI 2.1 plane](../../../../../common-ip/docs/common_mas/ch07_dfi_2p1_plane/01_mc_dfi_2p1_plane.md) | [`pumice_core.sv:1344`](../../../rtl/top/pumice_core.sv) (`u_dfi_plane`) |
| `mc_dfi_cdc`, `mc_dfi_cmd_path` (with `mc_xddr2_cmd_formatter`), `mc_dfi_wr_serializer`, `mc_dfi_rd_aligner` | ch07 | inside `mc_dfi_2p1_plane` |
| `mc_perf_counters` | ch04 / [mc_common_pkg](../../../../../common-ip/docs/common_mas/ch01_package/01_mc_common_pkg.md) | [`pumice_core.sv:1440`](../../../rtl/top/pumice_core.sv) (`g_perf.u_perf`, only when `PUMICE_PERF_CNT = 1`) |
| `mc_ocelus_plane` | [ch11 Ocelus plane](../../../../../common-ip/docs/common_mas/ch11_ocelus_plane/01_mc_ocelus_plane.md) | [`pumice_core.sv:1495`](../../../rtl/top/pumice_core.sv) (`u_ocelus_plane`; monitors only when `HAS_MON = 1`) |
| `mc_dfi_3p1_cmd_path`, `mc_dfi_4p0_cmd_path` | ch08, ch09 | not used by pumice |
| `mc_axi4_plane`, `mc_storage_plane`, `mc_cmd_arb_frfcfs` | ch02, ch03, ch04 | not used by pumice since MC-043 (gabbro and scoria still use them) |

## 2. What pumice owns

Pumice owns the tops (`pumice_top_geared`, `pumice_top`, `pumice_core`),
`pumice_pkg`, the `pumice_csr` register description, and the build-time
selection of the common children. `pumice_core` itself adds three pieces of
logic beyond wiring:

- the elaboration guards that reject a retired configuration
  (`pumice_core.sv:585-622`, Ch 5.2);
- the restart-quiesce in-flight counters (`g_rq`, built only when
  `RESTART_QUIESCE = 1`, Ch 3.5);
- the effective-value localparams it passes to the planes (`CMD_DELAY_EFF`,
  `REC_COL_STRIDE`, the BANK_PICK constants in Ch 3.2).

`pumice_top` adds the CSR-to-config decode: the tRTW floor (pumice BUG-014)
and the `REFRESH_TUNING.page_policy_or` decode (Ch 5.4).

## 3. Retired and absorbed blocks

The old names may still appear in retired sentinel tests and filelist
comments. They are not part of the current pumice build.

| Retired block | Status |
|---|---|
| `mc_axi4_plane` (`mc_wr_splitter`, `mc_axi_burst_chopper`, `mc_wr_intake`, `mc_rd_intake`, `mc_rd_return_ring`, `mc_rd_return_ring_id`) | Replaced on pumice by `mc_axi4_rec_plane` in MC-043 (2026-12-10). Still in common-ip. |
| `mc_storage_plane` (`mc_wr_data_cam`, `mc_rd_cmd_cam`, the lagged head-record store) | Replaced on pumice by the record CAMs and exact head records of `mc_axi4_rec_plane` (MC-043). Still in common-ip. |
| `mc_cmd_arb_frfcfs` (per-entry FR-FCFS) | Pumice's default from 2026-10-22 to 2026-12-08; retired on pumice in MC-043. `SCHED_CORE = 0` now stops elaboration. |
| Snarf, write merge, read merge, narrow transfers | Retired with `mc_storage_plane`; the parameters must be 0 (Ch 5.2). |
| `pumice_axi4_plane`, `pumice_wr_intake` / `pumice_rd_intake`, `pumice_wr_data_cam` / `pumice_rd_cmd_cam` | Pre-Phase-2 pumice-local blocks, replaced 2026-10-09 by the common planes. |
| `pumice_bank_timers` (local) | Replaced by common `mc_bank_timers`. |
| `pumice_cmd_arbiter` | Replaced by common `mc_cmd_arb_frfcfs`, itself retired on pumice in MC-043. The wrapper was removed 2026-10-11. |
| `pumice_scheduler_plane`, `pumice_training_plane` | Removed 2026-10-11. Their children moved to common-ip. |
| `pumice_dfi_cdc` / `pumice_dfi_cmd_path` / `pumice_dfi_wr_serializer` / `pumice_dfi_rd_aligner` | Replaced by common `mc_dfi_2p1_plane`. |
| `txn_queue`, `wr_cmd_cam` | Replaced by the common CAMs, now by the record CAMs. |
| `bank_machine`, `xbank_timers` | Replaced by FSM-free `mc_bank_timer` and `mc_global_timers`. |
| `cmd_encoder` | Replaced by common `mc_dfi_cmd_path` with `mc_xddr2_cmd_formatter`. |
| `odt_ctrl` | ODT handling lives in `mc_xddr2_cmd_formatter` / `mc_xddr2_mode_register`. |
| `page_predictor` | Runtime policy is common `mc_page_policy`. The adaptive modes retired 2026-09-27 (encodings 4/5 fall through to the build default). |
| `scheduler`, `gear_dfi`, `axi_frontend` / `axi_intake` | Replaced by the common planes and the generated `pumice_csr`. |
| `powerdown_ctrl` | Removed 2026-10-11; never wired into the default build. No replacement. |
| `dfi_signal_pack` | Removed 2026-10-11; `mc_dfi_cmd_path` drives the bus from the formatter's registered outputs. |
| `addr_mapper` (local copy) | Removed 2026-10-11; address mapping is common `mc_addr_mapper`. |

Host-width freedom through [`pumice_top_geared`](../../../rtl/top/pumice_top_geared.sv)
is covered by `dv/tests/top/test_pumice_top_geared.py` (Ch 6.4).
