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

# DDR3 Training Plane (`mc_xddr3_training_plane`, common-ip)

**Module:** `common-ip/rtl/macro/mc_xddr3_training_plane.sv` / **Instance:** `scoria_core.sv:1150` (`u_train_plane`); gabbro `gabbro_core.sv:1315` / **Status:** built

> **Owned by common-ip.** The shell it wraps is
> `common-ip/docs/common_mas/ch05_training_plane/01_mc_training_plane.md`.
> Its two leaf FUBs are DDR3 blocks with pages in this book: ZQ controller
> (Chapter 2.15) and write-leveling interface (Chapter 2.18).

## Purpose

The DDR3 wrapper around the common `mc_training_shell`. It owns the two
training clients DDR3 needs and nothing else:

- `mc_xddr3_zq_ctrl` (`u_zq`, `:98`) raises periodic ZQCS. It drives the
  scheduler's dedicated ZQ port (`zq_req_o` / `zq_grant_i`), not the generic
  maintenance slot. The shell's slot 1 is tied off.
- `mc_xddr3_wrlvl_ifc` (`u_wrlvl`, `:115`) owns the DFI v3.1 write-leveling pins
  directly and uses no command channel at all.

## Ports by group

| Group | Signals |
|--------------------|------------------------------------------------------------|
| enable and build guard | `init_done_i`, `memtype_i`; ZQ runs only when `zq_enable_i && init_done_i && memtype == MEMTYPE_DDR3` (`:96`) |
| ZQ CSRs | `zq_enable_i`, `zq_interval_i[31:0]`, `t_zqcs_i[15:0]`, `zq_placement_i[1:0]`, `zq_overdue_max_i[12:0]` |
| ZQ channel | `zq_req_o`, `zq_grant_i` |
| ZQ telemetry | `zq_busy_o`, `zq_total_o[15:0]`, `zq_interval_cnt_o[31:0]`, `zq_overdue_o` |
| write-leveling CSRs | `wrlvl_en_i` (from MR1[7] decode), `wrlvl_strobe_i`, `wrlvl_cs_sel_i[3:0]`, `t_wldqsen_i`, `t_wlmrd_i`, `t_wlmrd_max_i`, `t_wlo_i`, `t_wloe_i` (16 each) |
| DFI leveling pins | `dfi_phylvl_req_cs_n_o`, `dfi_phylvl_ack_cs_n_i`, `dfi_phy_wrlvl_cs_n_o` (`NUM_CS` each), `dfi_wrlvl_strobe_o`, `wrlvl_prime_dq_i` |
| leveling status | `wrlvl_result_valid_o`, `wrlvl_result_o`, `wrlvl_attempts_o`, `wrlvl_flips_o`, `wrlvl_timeout_o`, `wrlvl_ever_done_o`, `wrlvl_state_o[2:0]` |

: Table 2.5.1: mc_xddr3_training_plane port groups

## Open defect: ZQ placement 1 is inert (memory-controllers BUG-008)

`mc_xddr3_zq_ctrl` implements the TASK-001 Mode C placement policy: with
`placement_i == 1` it defers a due ZQCS while `demand_i` is high, up to
`overdue_max_i` cycles (`mc_xddr3_zq_ctrl.sv:152`, `:176`, `:194`). The
training plane ties that input off: `.demand_i (1'b0)` with the comment
"mc_xddr3_zq_ctrl does not use demand" (`mc_xddr3_training_plane.sv:104`).
The comment is wrong and the tie makes `ZQ_CFG.placement = 1` behave exactly
like placement 0 in every build that goes through this plane: gabbro, and
scoria after TASK-010 (`scoria_core.sv:1150-1189` has no demand connection
because the plane has no such port). The 0.3 edition and the HAS described
Mode C as working.

The defect was found writing this edition and is filed as memory-controllers
BUG-008 (open). The fix is a `demand_i` port on the plane, driven in
`gabbro_core` and `scoria_core` from the same demand term the refresh
controller takes (`scoria_core.sv:880`; `gabbro_core.sv:1063-1068`). It changes
nothing for placement 0, which is the reset value (`ZQ_CFG.placement = 0`).
Until it lands, software should treat placement 1 as unavailable.

## Why ZQCS uses its own port and not the maintenance slot

ZQCS needs the tZQCS quiet window after its grant, and both pick cores enforce
that in their final safety gate behind the ZQ port (scoria BUG-002, now in the
common cores). The maintenance slot has a different contract: a request/grant
pipe plus a `maint_busy_i` demand block driven by the client. Keeping ZQ on its
own port means the slot stays free for MC-040 on DDR3.
