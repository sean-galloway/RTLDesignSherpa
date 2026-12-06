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

This section records which common-ip blocks scoria consumes, where each is
wired in `scoria_core` and in the reference cores, and what TASK-010 retired.
The per-block microarchitecture is in the common MAS
(`common-ip/docs/common_mas/`); the DDR3 blocks, which scoria wrote first, are
detailed in the scoria MAS.

## What scoria consumes from common-ip

| Common block | Wired in scoria | Reference cores | Notes |
|--------------------------------------|---------------------|-------------------------------------|------------------------------------|
| `mc_common_pkg` | imported by every scoria module; `scoria_pkg` re-exports it (`scoria_pkg.sv:31-32`) | every core | |
| `mc_axi4_plane` | `scoria_core.sv:571` | `pumice_core.sv:628`; `gabbro_core.sv:549` | |
| `mc_storage_plane` (CAM store) | `scoria_core.sv:699` | `pumice_core.sv:770` | also emits the per-bank head records BANK_PICK reads (`scoria_core.sv:798-801`) |
| `mc_scheduler_plane` | `scoria_core.sv:927`, instantiated directly | `pumice_core.sv:925`; `gabbro_core.sv:1112` | external init / mode register / refresh, `HAS_ZQ = 1` (`scoria_core.sv:937-941`); `SCHED_CORE` FR-FCFS default (`:102`) |
| `mc_cmd_arb_frfcfs` | inside the plane (`mc_scheduler_plane.sv:1031`) | pumice | scoria default |
| `mc_cmd_arb_bank` | inside the plane (`mc_scheduler_plane.sv:883`) | gabbro, granite | selectable with `SCHED_CORE = MC_SCHED_BANK_PICK` |
| `mc_page_policy` | inside the plane (`mc_scheduler_plane.sv:673-712`) | pumice, gabbro | replaced `scoria_page_policy` |
| `mc_bank_timers`, `mc_bank_timer`, `mc_global_timers` | inside the plane | all | |
| `mc_xddr3_init_sequencer` | `scoria_core.sv:810` | `gabbro_core.sv:991` | core level, `RESTART_QUIESCE` off (`scoria_core.sv:813`) |
| `mc_xddr3_mode_register` | `scoria_core.sv:848` | `gabbro_core.sv:1029` | core level |
| `mc_xddr3_refresh_ctrl` | `scoria_core.sv:888` | `gabbro_core.sv:1070` | core level |
| `mc_xddr3_training_plane` (`mc_xddr3_zq_ctrl`, `mc_xddr3_wrlvl_ifc`) | `scoria_core.sv:1150` | `gabbro_core.sv:1315` | |
| `mc_dfi_3p1_plane` (`mc_dfi_cdc`, `mc_dfi_3p1_cmd_path`, `mc_xddr3_dfi_cmd_formatter`, `mc_dfi_wr_serializer`, `mc_dfi_rd_aligner`) | `scoria_core.sv:1218` | `gabbro_core.sv:1379` | row-lane formatter with `DUAL_ISSUE` |
| `mc_ocelus_plane` | `scoria_core.sv:1354` (`HAS_MON`) | `pumice_core.sv:1273`; `gabbro_core.sv:1522` | |

: Common-ip blocks scoria consumes

**Not consumed:** `mc_init_plane` (xDDR2 init only; pumice uses it at
`pumice_core.sv:886`), `mc_training_plane` with the LPDDR2 clients,
`mc_dfi_2p1_plane`, `mc_bank_fifo_store` / `mc_bank_head_records` (the per-bank
FIFO store pairs only with BANK_PICK, `gabbro_core.sv:687-690`), and
`mc_ras_plane`.

**A store and core pairing rule.** The FR-FCFS core needs the CAM store's
per-entry vectors and never pairs with the FIFO store; BANK_PICK runs on
per-bank head records. Gabbro feeds them to BANK_PICK from its CAM build
through a separate `mc_bank_head_records` adapter (`gabbro_core.sv:904-945`,
`STORE_BACKEND = 0`); scoria, as pumice, takes them straight from
`mc_storage_plane`'s `wr_head_o` / `rd_head_o` outputs (`scoria_core.sv:798-801`,
consumed at `:1082-1085`). So scoria with `SCHED_CORE = BANK_PICK` keeps its
CAM store, and that build is how a scoria result is compared against gabbro's
core on identical storage. The per-bank CAM store (`BANK_CAM_DEPTH > 0`) is
BANK_PICK only and elaborates an error otherwise (`scoria_core.sv:411-413`).

## What scoria owns

| Block | Role | Status |
|---------------------|-----------------------------------------------------|------------------------------------|
| `scoria_top_geared` | host-width wrapper with the formally verified AXI width converters; port- and knob-compatible with `gabbro_top_geared` (`scoria_top_geared.sv:55-58`) | Built |
| `scoria_top` | `scoria_csr` plus `scoria_core`; configuration by name from the CSR, one `reset_sync` per clock domain | Built |
| `scoria_core` | the plane composition and parameter choices | Built; recomposed in TASK-010 |
| `scoria_pkg` | re-export of `mc_common_pkg`, plus the Genesys 2 board-point constants `SCORIA_G2_*` (`scoria_pkg.sv:40-50`) | Built |
| `scoria_csr.rdl` | the register description | Built; regenerated in TASK-010 through `bin/peakrdl_generate.py` |

: Blocks scoria owns

## Retired in TASK-010

| Block | Why it went |
|------------------------------|-----------------------------------------------------------------|
| `scoria_scheduler_plane` | a wrapper whose children moved to core level as in gabbro |
| `scoria_page_policy` | `mc_page_policy` is the common engine (open, close, fixed-open timeout, drain-timeout) |
| `scoria_cmd_arbiter` | never instantiated; the pick is common |
| `scoria_addr_mapper` | never instantiated; mapping is `mc_addr_mapper` in the intakes |
| `scoria_powerdown_ctrl`, `scoria_dfi_signal_pack` | the dormant pair kept for a future LPDDR3 power-down (scoria TASK-003); power-down returns, if at all, as a common scheduler maintenance concern, as pumice decided when it removed its copies on 2026-10-11 |

: Scoria-only RTL that TASK-010 retired

All six are deleted from the working tree with their filelists, their fub and
macro tests and TB classes, and the `formal/scoria/cmd_arbiter` and
`formal/scoria/addr_mapper` proofs. Scoria TASK-006 and TASK-007, which were
about that RTL, close or are rescoped by TASK-010.
