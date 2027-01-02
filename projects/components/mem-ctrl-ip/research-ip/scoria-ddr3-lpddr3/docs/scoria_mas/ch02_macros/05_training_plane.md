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
> `docs/shared_mas/ch_training_plane_shell/01_training_plane_shell.md`.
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
| demand | `demand_i`: reads or writes are queued |
| ZQ channel | `zq_req_o`, `zq_grant_i` |
| ZQ telemetry | `zq_busy_o`, `zq_total_o[15:0]`, `zq_interval_cnt_o[31:0]`, `zq_overdue_o` |
| write-leveling CSRs | `wrlvl_en_i` (from MR1[7] decode), `wrlvl_strobe_i`, `wrlvl_cs_sel_i[3:0]`, `t_wldqsen_i`, `t_wlmrd_i`, `t_wlmrd_max_i`, `t_wlo_i`, `t_wloe_i` (16 each) |
| DFI leveling pins | `dfi_phylvl_req_cs_n_o`, `dfi_phylvl_ack_cs_n_i`, `dfi_phy_wrlvl_cs_n_o` (`NUM_CS` each), `dfi_wrlvl_strobe_o`, `wrlvl_prime_dq_i` |
| leveling status | `wrlvl_result_valid_o`, `wrlvl_result_o`, `wrlvl_attempts_o`, `wrlvl_flips_o`, `wrlvl_timeout_o`, `wrlvl_ever_done_o`, `wrlvl_state_o[2:0]` |

: Table 2.5.1: mc_xddr3_training_plane port groups

## Demand for ZQ placement 1

With `placement_i == 1`, `mc_xddr3_zq_ctrl` defers a due ZQCS while `demand_i`
is high, up to `overdue_max_i` cycles. The plane's `demand_i` port carries the
core's queued-work term, the one the refresh controller takes. The plane tied
it to 0 until 2027-01-02, so placement 1 behaved as placement 0
(memory-controllers BUG-008). Placement 0, the reset value, does not depend on it.

## Why ZQCS uses its own port and not the maintenance slot

ZQCS needs the tZQCS quiet window after its grant, and both pick cores enforce
that in their final safety gate behind the ZQ port (scoria BUG-002, now in the
common cores). The maintenance slot has a different contract: a request/grant
pipe plus a `maint_busy_i` demand block driven by the client. Keeping ZQ on its
own port means the slot stays free for MC-040 on DDR3.
