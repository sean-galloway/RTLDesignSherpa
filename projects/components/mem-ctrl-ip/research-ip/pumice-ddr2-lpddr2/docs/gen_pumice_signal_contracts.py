#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Generate pumice_signal_contracts.xlsx -- the ONE pumice signal-contract and
K-map workbook.

Merged 2026-09-10 from four workbooks that had drifted apart:

    docs/pumice_signal_contracts.xlsx        (grid K-maps + AXI/scheduler contracts)
    design/kmaps/pumice_cmd_path_kmap.xlsx   (command-path decision tables)
    design/kmaps/pumice_data_path_kmap.xlsx  (data-path decision tables)
    design/kmaps/pumice_write_path_kmap.xlsx (write drain/commit detail)

They overlapped on the arbiter and the bank timers while each held material the
others did not, and they were emitted by three generators in two directories,
so nobody could say which one was current. One file, one generator, one place
to look.

Two kinds of page live here, and the difference matters:

  * DECISION TABLES (CMD_DECISION, WR_DRAIN, ...) are the SPEC. One row per
    decision case in priority order, with the effect spelled out. Spec-first:
    RTL is written to match these, not the other way round. Some carry an
    explicit "broken today" note where the RTL does not yet match.
  * COMPUTED K-MAPS (K-maps arbiter / bank timer / refresh+top) are the
    AS-BUILT evidence. Every cell is evaluated from a python mirror of the
    exact RTL expression, file:line cited, so grid and RTL agree by
    construction; the inspection note says what a healthy map looks like so a
    bad edit shows on sight. Cells are computed, never drawn.

Regenerate from scratch (idempotent -- the old flow LOADED the workbook and
appended rows, so re-running it silently duplicated them; the committed
Scheduler sheet had accumulated 8 duplicate rows that way):

    python3 docs/gen_pumice_signal_contracts.py

Coverage is not yet complete against vault/handbook/design/signal-contracts-and-kmaps.md
-- see pumice TASK-028 (was PUMICE-KMAP) for what is still missing (axis equations and implicants on
the grid pages).
"""
from __future__ import annotations
import os
import sys

import openpyxl
from openpyxl import Workbook
from openpyxl.styles import Alignment, Border, Font, PatternFill, Side

HERE = os.path.dirname(os.path.abspath(__file__))
# docs -> pumice-ddr2-lpddr2 -> research-ip -> mem-ctrl-ip -> components ->
# projects -> repo: SIX levels. It said five from the 2026-10 move of pumice
# under research-ip until 2026-12-08, so every citation read "unreadable" and
# the generator could not run at all.
REPO = os.path.abspath(os.path.join(HERE, *([".."] * 6)))
sys.path.insert(0, os.path.join(REPO, "bin"))
# Shared machinery promoted to bin/kmaps (tooling TASK-006 item 5); what stays
# here is what describes pumice: the RTL cites, the CITES registry, the builders.
from kmaps.citations import verify_citations  # noqa: E402
from kmaps.writer import KmapWriter  # noqa: E402

# Citation registry (bin/kmaps/citations.py): every file:line a map cites, with
# the text that line carried when the map was written. Generation fails if
# the RTL moved under a quote -- a stale citation reads as evidence.
# RETIRED_CITES: the 28 quotes the legacy computed pages ("K-maps arbiter",
# "K-maps bank timer", "K-maps refresh+top") were written against. Their RTL is
# gone -- pumice_cmd_arbiter.sv (deleted 67ef589b3), refresh_ctrl.sv and
# pumice_scheduler_plane.sv (moved to common-ip as mc_xddr2_refresh_ctrl /
# mc_scheduler_plane) -- or rewritten (mc_bank_timer.sv: none of its ten quoted
# lines is where the quote says, six no longer exist anywhere). They cannot be
# verified, so they are NOT in the gate; the three pages carry a RETIRED banner
# saying so instead of reading as evidence (found 2026-12-08, TASK-063 doc pass).
RETIRED_CITES = [
    ('projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_bank_timer.sv', 88, ');'),
    ('projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_bank_timer.sv', 96, 'logic w_ap_fire;'),
    ('projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_bank_timer.sv', 106, "else if (r_rcd != '0)  r_rcd <= r_rcd - 1'b1;"),
    ('projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_bank_timer.sv', 115, 'if (set_pre_i || w_ap_fire) r_rp <= t_rp_i;'),
    ('projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_bank_timer.sv', 116, "else if (r_rp != '0)        r_rp <= r_rp - 1'b1;"),
    ('projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_bank_timer.sv', 120, 'else if (set_wr_i)         r_preblk <= t_wr_i;'),
    ('projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_bank_timer.sv', 133, "r_ap_pending <= 1'b0;"),
    ('projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_bank_timer.sv', 135, 'r_ap_pending <= set_ap_i;'),
    ('projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_bank_timer.sv', 138, ')'),
    ('projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_bank_timer.sv', 144, "assign safe_rd_o  = r_row_valid && (r_rcd == '0) && !r_ap_pe"),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/pumice_cmd_arbiter.sv', 300, '// enforced HERE; everything upstream is advisory.'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/pumice_cmd_arbiter.sv', 302, '// A rejected pick is DROPPED, never held. Holding it would '),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/pumice_cmd_arbiter.sv', 346, '//  - an in-flight (registered) ACT/PRE keeps ITS bank guard'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/pumice_cmd_arbiter.sv', 361, '// the ONE exception is an auto-precharge column, which does'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/pumice_cmd_arbiter.sv', 383, '//'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/pumice_cmd_arbiter.sv', 421, "w_if_preact_out = w_inflight_preact ? (NUM_BANKS'(1) << r_ba"),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/pumice_cmd_arbiter.sv', 562, '// FIFO frees) WHILE a same-bank PRE is already committed in'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/pumice_cmd_arbiter.sv', 574, '// The global turnaround oks are FLOPPED in global_timers (a'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/pumice_cmd_arbiter.sv', 581, '// flopped ok reflects the event. Same-direction pacing rema'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/pumice_cmd_arbiter.sv', 1052, '// covering across the added stage; precharge is per-bank (g'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/pumice_cmd_arbiter.sv', 1054, 'assign w_act_gate_live = !w_rfc_busy && tfaw_ok_i[RK0] && tr'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/refresh_ctrl.sv', 79, "// mirrors the DEVICE'S internal counter, which advances per"),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/refresh_ctrl.sv', 98, ');'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/refresh_ctrl.sv', 126, '// accumulator to exceed it:'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/refresh_ctrl.sv', 133, '//   number, so any latency between the request and the gran'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/fub/refresh_ctrl.sv', 186, "else if (pend_n < MAX_PENDING) pend_n = pend_n + 4'd1;"),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_scheduler_plane.sv', 529, '.stall_turnaround_o        (stall_turnaround_o),'),
    ('projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_scheduler_plane.sv', 576, 'end else begin : g_cmd_nodelay'),
]

# The live registry: every file:line the BANK_PICK / CAM_LOOKUP / per-ID ring
# pages cite (pumice TASK-063). Generation fails if any of these drift.
_ARB = 'projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_cmd_arb_bank.sv'
_RID = 'projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_rd_return_ring_id.sv'
_HRS = 'projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_bank_head_records.sv'
_SPL = 'projects/components/mem-ctrl-ip/common-ip/rtl/macro/mc_scheduler_plane.sv'
CITES = [
    (_ARB, 307, "age_exceed flag is NOT a term"),
    (_ARB, 616, "w_cand[p]    = r_shadow[p] ? w_rec2[p] : w_rec1[p];"),
    (_ARB, 625, "if (LU_ROW_HIT && w_rech[p].vld && !r_shadow[p]"),
    (_ARB, 560, "&& !(w_rec1[p].vld && (w_rec1[p].hit || w_rec1[p].age_exceed))) begin"),
    (_ARB, 636, "if (r_shadow_lu[p]) begin"),
    (_ARB, 637, "w_cand[p]    = w_rech[p].vld ? w_rech[p] : w_rec1[p];"),
    (_ARB, 638, "w_cand_lu[p] = w_rech[p].vld;"),
    (_ARB, 1006, "w_req_col    [p] = w_req_ok[p] && r_is_col[p];"),
    (_ARB, 1199, "if (w_req_col[2*b])   w_rd_col_any = 1'b1;"),
    (_ARB, 1234, "w_xdir_ok = w_adapt_on ? w_adapt_go"),
    (_ARB, 1235, ": (!((r_dir ? w_wr_col_pend : w_rd_col_pend) || w_dir_hold_idle)"),
    (_ARB, 1236, "|| w_dir_batch_done);"),
    (_ARB, 2176, "assign w_rp = HAS_RD_PRIO && rd_prio_en_i;"),
    (_ARB, 1842, "r_wr_starved <= rd_prio_en_i && (wr_starve_i != 12'd0) && (r_wr_wait >= wr_starve_i);"),
    (_ARB, 2239, "w_wr_depth = w_wr_depth + 6'(wr_head_i[b].vld) + 6'(wr_head2_i[b].vld);"),
    (_ARB, 2241, "w_cur_live = r_dir ? w_wr_live : w_rd_live;"),
    (_ARB, 2242, "w_oth_live = r_dir ? w_rd_live : w_wr_live;"),
    (_ARB, 2245, "w_turn = r_dir ? dir_t_wtr_i : dir_t_rtw_i;"),
    (_ARB, 2246, "w_thr  = (dir_idle_i > w_turn) ? dir_idle_i : w_turn;"),
    (_ARB, 2264, "if ((w_dir_nxt != r_dir) || (w_col_fire_now && (w_sel_is_wr == r_dir)))"),
    (_ARB, 2267, "if ((w_dir_nxt != r_dir) || !w_oth_live"),
    (_ARB, 2287, "r_stalled <= (r_cur_idle >= w_thr);"),
    (_ARB, 2288, "r_own_blk <= (r_cur_idle >= 8'(dir_close_i));"),
    (_ARB, 2289, "r_starved <= (dir_starve_i != 12'd0) && (r_oth_wait >= dir_starve_i);"),
    (_ARB, 2291, "if ((dir_wr_hi_i == 6'd0) || (w_wr_depth <= dir_wr_lo_i)) r_drain <= 1'b0;"),
    (_ARB, 2292, "else if (w_wr_depth >= dir_wr_hi_i)                       r_drain <= 1'b1;"),
    (_ARB, 2295, "assign w_adapt_on = dir_adapt_en_i;"),
    (_ARB, 2299, "assign w_own_blk  = dir_adapt_en_i && r_own_blk && w_cur_live"),
    (_ARB, 2300, "&& !(dir_close_excl_i && (r_dir ? w_wr_col_any : w_rd_col_any));"),
    (_ARB, 2301, "assign w_adapt_go = w_oth_live"),
    (_ARB, 2302, "&& (!w_cur_live || r_stalled || r_starved"),
    (_ARB, 2303, "|| (!r_dir && r_drain && !r_rd_turn)"),
    (_ARB, 2304, "|| (r_dir && !r_drain && w_dir_batch_done));"),
    (_ARB, 2320, "if (w_col_fire_now && (w_sel_is_wr != r_dir) && r_dir_flip) begin"),
    (_ARB, 2322, "end else if (w_col_fire_now && (w_sel_is_wr != r_dir)) begin"),
    (_ARB, 2323, "w_dir_nxt       = w_sel_is_wr;"),
    (_ARB, 2325, "end else if (w_rp && !r_dir && w_wr_starved) begin"),
    (_ARB, 2330, "end else if (w_adapt_on) begin"),
    (_ARB, 2333, "if (w_adapt_go && (r_dir ? w_rd_col_any : w_wr_col_any)) begin"),
    (_ARB, 2334, "w_dir_nxt       = ~r_dir;"),
    (_ARB, 2583, "r_shadow <= (!EXACT_REC && w_col_fire_now) ? (NPAIR'(1) << w_win_pair) : '0;"),
    (_ARB, 2585, "r_shadow_lu <= ((CAM_LOOKUP != '0) && !EXACT_REC && w_col_fire_now"),
    (_ARB, 2586, "&& w_cand_lu[w_win_pair]) ? (NPAIR'(1) << w_win_pair) : '0;"),
    (_HRS, 351, "w_ho[i]  = w_cand[i] && r_lu_hit[i] && !w_popv[i]"),
    (_HRS, 409, "rs = blk_chg_i || (ev_i.rsync"),
    (_HRS, 411, "h.vld  = 1'b0;"),
    (_HRS, 606, "hr.vld          = hr.vld && hr.hit;"),
    (_SPL, 1231, "if (w_wr_blk[PTRW'(wr_head_i[b].slot)])  c_wr_head[b].vld  = 1'b0;"),
    (_RID, 25, "a shadow (read combining, pumice TASK-060) pins its"),
    (_RID, 160, "w_rdy[i]  = r_shadow[i] ? r_ready[r_src[i]]"),
    (_RID, 161, ": (r_ready[i] || (w_ret_fire && dfi_ret_last_i && (w_iq_rd_ticket == TW'(i))));"),
    (_RID, 162, "w_elig[i] = r_pend[i] && w_rdy[i] && !r_pnew[i]"),
    (_RID, 163, "&& !(r_pred_vld[i] && !(r_tk_vld && (r_pred[i] == r_tk)));"),
    (_RID, 174, "assign w_m      = w_elig & w_at_head;"),
    (_RID, 175, "assign w_sel_oh = (|w_m) ? (w_m & (~w_m + 1'b1)) : (w_elig & (~w_elig + 1'b1));"),
    (_RID, 176, "assign w_sel_vld = |w_elig;"),
    (_RID, 269, "assign w_fetch = r_fvld && w_room;"),
    (_RID, 270, "assign w_fin   = w_fetch && (r_fbeat == BCW'(AXI_BEATS_PER_BURST - 1));"),
    (_RID, 272, "assign w_take  = w_sel_vld && (!r_fvld || w_fin);"),
    (_RID, 282, "assign w_free_slot_vld = w_dr_fire && drain_last_o;"),
    (_RID, 288, "assign w_head_adv = !w_empty && (r_done[r_head] || (w_free_slot_vld && (w_free_slot == r_head)));"),
    (_RID, 320, "r_ready[w_iq_rd_ticket] <= 1'b1;"),
    (_RID, 331, "r_pend <= r_pend & ~w_sel_oh;"),
    (_RID, 340, "if (r_pred_vld[i] && (r_pred[i] == r_tk)) r_pred_vld[i] <= 1'b0;"),
    (_RID, 345, "r_pred_vld[r_nslot] <= w_pred_live;"),
    (_RID, 346, "r_pnew    [r_nslot] <= 1'b0;"),
    (_RID, 356, "r_ready   [r_tail] <= 1'b0;"),
    (_RID, 358, "r_pend    [r_tail] <= 1'b1;"),
    (_RID, 359, "r_done    [r_tail] <= 1'b0;"),
    (_RID, 360, "r_pnew    [r_tail] <= 1'b1;"),
    (_RID, 392, "if (w_free_slot_vld) r_done[w_free_slot] <= 1'b1;"),
    (_RID, 394, "r_done[r_head] <= 1'b0;"),
    (_RID, 404, "r_src [r_tail] <= (!MERGE_MARK_REG && alloc_merge_i) ? alloc_src_i : r_tail;"),
]

XLSX = os.path.join(HERE, "pumice_signal_contracts.xlsx")

# shared styling for the index + carried contract sheets
IX_TITLE = Font(bold=True, size=13)
IX_HDR = Font(bold=True, color="FFFFFF")
IX_HDR_FILL = PatternFill("solid", fgColor="374151")
IX_NOTE = Font(italic=True, color="6B7280")
IX_WRAP = Alignment(horizontal="left", vertical="top", wrap_text=True)
IX_THIN = Border(*[Side(style="thin", color="D1D5DB")] * 4)

CONTRACT_SHEETS = {'AXI to CAMs': [['pumice_axi4_plane — AXI <-> CAM signal contracts',
                  None,
                  None,
                  None,
                  None,
                  None,
                  None,
                  None],
                 ['Legal behavior of every signal at the AXI-to-CAM boundary (board x16 cfg: '
                  'AXI=64b, DRAM_BEAT=32b, DEVICE=16b, DFI_RATE=2, ROW=13, COL=10). Red rows = '
                  'current on-board read-corruption suspects (device-word de-interleave). AXI4 '
                  'VALID/READY rule applies to all channels.',
                  None,
                  None,
                  None,
                  None,
                  None,
                  None,
                  None],
                 [None, None, None, None, None, None, None, None],
                 ['Group / Channel',
                  'Signal',
                  'Width (x16 cfg)',
                  'Dir',
                  'Driver',
                  'Legal / Correct behavior (contract)',
                  'Key invariant — assertable check',
                  'Notes / bug-suspect'],
                 ['AW (write addr)',
                  's_axi_awvalid',
                  '1',
                  'in',
                  'master',
                  'VALID for a new write cmd; holds until awready. AXI4 handshake: VALID must NOT '
                  'wait for READY; once VALID=1 it stays 1 with STABLE payload until VALID&&READY; '
                  'READY may wait for VALID; transfer occurs on the cycle VALID&&READY.',
                  'awvalid stable; no drop before awready',
                  None],
                 ['AW',
                  's_axi_awready',
                  '1',
                  'out',
                  'wr CAM',
                  'High only when a CAM entry is free to allocate. Backpressure when CAM full.',
                  'awready=0 => CAM full; never accept when NUM valid==NUM_ENTRIES',
                  None],
                 ['AW',
                  's_axi_awaddr',
                  'AW',
                  'in',
                  'master',
                  'Byte address; decoded to {rank,bank,row,col} via bank_lsb/hash. Aligned to '
                  'awsize.',
                  'decoded bank<NUM_BANKS, row<2^ROW, col<2^COL; col LSBs = byte offset',
                  None],
                 ['AW',
                  's_axi_awlen',
                  '8',
                  'in',
                  'master',
                  'Burst beats-1 (AXI). Split into DRAM bursts of DRAM_BL by the intake.',
                  'awlen+1 beats produced on B/■; split count = ceil((awlen+1)/beats_per_DRAM_cmd)',
                  None],
                 ['AW',
                  's_axi_awsize',
                  '3',
                  'in',
                  'master',
                  'Bytes/beat = 2^awsize; must equal AXI_DATA/8 for full-width (=8 for 64b).',
                  '2^awsize <= AXI_DATA/8',
                  None],
                 ['AW',
                  's_axi_awburst',
                  '2',
                  'in',
                  'master',
                  'INCR(01) expected; WRAP/FIXED per config.',
                  'awburst==INCR for linear DRAM mapping',
                  None],
                 ['AW',
                  's_axi_awid/awuser',
                  'IW/UW',
                  'in',
                  'master',
                  'ID/user carried to matching B response.',
                  'bid==awid of the same transaction; in-order per ID',
                  None],
                 ['W (write data)',
                  's_axi_wvalid/wready',
                  '1',
                  'in/out',
                  'master / wr CAM',
                  'One beat/cycle; wready when the CAM data slot can accept. AXI4 handshake: VALID '
                  'must NOT wait for READY; once VALID=1 it stays 1 with STABLE payload until '
                  'VALID&&READY; READY may wait for VALID; transfer occurs on the cycle '
                  'VALID&&READY.',
                  'beats accepted == awlen+1 before wlast',
                  None],
                 ['W',
                  's_axi_wdata',
                  'DW=64',
                  'in',
                  'master',
                  'Write payload, little-endian byte order.',
                  'byte i of wdata -> DRAM byte at (col_byte+i)',
                  None],
                 ['W',
                  's_axi_wstrb',
                  'SW=8',
                  'in',
                  'master',
                  'Per-byte write enable; DFI mask = ~wstrb.',
                  'dfi_wrdata_mask == ~wstrb for the mapped bytes',
                  None],
                 ['W',
                  's_axi_wlast',
                  '1',
                  'in',
                  'master',
                  'Marks final beat of the write burst.',
                  'exactly one wlast per awlen+1 beats; triggers B',
                  None],
                 ['B (write resp)',
                  's_axi_bvalid/bready',
                  '1',
                  'out/in',
                  'wr CAM / master',
                  'B raised after the write is COMMITTED (data safely queued to DFI), one per AW.',
                  'one B per AW; bvalid only after wlast accepted AND wr_commit done',
                  None],
                 ['B',
                  's_axi_bresp',
                  '2',
                  'out',
                  'wr CAM',
                  'OKAY(00) normal.',
                  'bresp==OKAY unless error',
                  None],
                 ['AR (read addr)',
                  's_axi_arvalid/arready',
                  '1',
                  'in/out',
                  'master / rd CAM',
                  'VALID for a new read; arready when a rd-CAM entry is free. AXI4 handshake: '
                  'VALID must NOT wait for READY; once VALID=1 it stays 1 with STABLE payload '
                  'until VALID&&READY; READY may wait for VALID; transfer occurs on the cycle '
                  'VALID&&READY.',
                  'arready=0 => rd CAM full',
                  None],
                 ['AR',
                  's_axi_araddr/arlen/arsize',
                  'AW/8/3',
                  'in',
                  'master',
                  'Same decode + split rules as AW.',
                  'decoded bank/row/col in range; split to DRAM_BL reads',
                  None],
                 ['AR',
                  's_axi_arid/aruser',
                  'IW/UW',
                  'in',
                  'master',
                  'Carried to matching R beats.',
                  'rid==arid; R beats in AR order per ID (rd_in_order)',
                  None],
                 ['R (read data)',
                  's_axi_rvalid/rready',
                  '1',
                  'out/in',
                  'rd CAM / master',
                  'One R beat/cycle as read data returns; rvalid gated by rd_dfi_ret_valid. AXI4 '
                  'handshake: VALID must NOT wait for READY; once VALID=1 it stays 1 with STABLE '
                  'payload until VALID&&READY; READY may wait for VALID; transfer occurs on the '
                  'cycle VALID&&READY.',
                  'beats emitted == arlen+1; exactly one rlast',
                  None],
                 ['R',
                  's_axi_rdata',
                  'DW=64',
                  'out',
                  'rd CAM',
                  'DRAM read data re-assembled to AXI beat order. For x16: each 64b DFI word = 2 '
                  'phases x 2 device-words(16b); the 4 device-words of a BL4 read must appear in '
                  'ASCENDING DDR-beat/address order: {p0.dw0,p0.dw1,p1.dw0,p1.dw1}.',
                  'rdata[beat k] == golden(addr + k*bytes); device-word order matches write order',
                  'RESOLVED 2026-07-22: the on-board device-word/shift story was host config + '
                  'measurement (see #39 close-out) — read path clean at the bring-up tuple '
                  '(wrlat=1/rden=6/rdly=7). Remaining integrity issue = runtime config axes, #42.'],
                 ['R',
                  's_axi_rlast',
                  '1',
                  'out',
                  'rd CAM',
                  'Marks final beat of the read burst.',
                  'one rlast per arlen+1 beats',
                  None],
                 ['R',
                  's_axi_rresp',
                  '2',
                  'out',
                  'rd CAM',
                  'OKAY(00) normal.',
                  'rresp==OKAY unless error',
                  None],
                 ['Config',
                  'bank_lsb_i',
                  '5',
                  'in',
                  'CSR',
                  'Bank field LSB position in the address stack.',
                  'stable during traffic; retire scheme mux',
                  None],
                 ['Config',
                  'hash_en_i/hash_seed_i',
                  '1/8',
                  'in',
                  'CSR',
                  'XOR-hash bank select enable + seed.',
                  'stable during traffic',
                  None],
                 ['wr CAM->sched',
                  'wr_sch_valid_o',
                  'NUM_ENTRIES',
                  'out',
                  'wr CAM',
                  'Bit i=1 => CAM entry i holds a pending write awaiting schedule.',
                  'valid[i] set on alloc, cleared on wr_commit of slot i',
                  None],
                 ['wr CAM->sched',
                  'wr_sch_bank_o/row_o/col_o',
                  'N*BKW / N*ROW / N*COL',
                  'out',
                  'wr CAM',
                  'Per-entry decoded target; REGISTERED, stable while valid[i]=1.',
                  '{bank,row,col}[i] stable from alloc to commit; == decoded awaddr',
                  None],
                 ['wr CAM->sched',
                  'wr_sch_older_o',
                  'N*N',
                  'out',
                  'wr CAM',
                  'Age matrix: older[i*N+j]=1 => entry i inserted before j. Set on INSERT only.',
                  'antisymmetric: older[i,j] ^ older[j,i] for valid i!=j; picker uses '
                  'argmax-oldest',
                  None],
                 ['wr commit',
                  'wr_commit_valid_i',
                  '1',
                  'in',
                  'scheduler',
                  'Scheduler asserts to commit/drain the write at slot.',
                  'valid only for a currently-valid slot',
                  None],
                 ['wr commit',
                  'wr_commit_ready_o',
                  '1',
                  'out',
                  'wr CAM',
                  "CAM ready to drain that slot's data to DFI.",
                  'commit occurs on valid&&ready; frees entry after last data beat',
                  None],
                 ['wr commit',
                  'wr_commit_slot_i',
                  'PTRW',
                  'in',
                  'scheduler',
                  'CAM entry index to commit.',
                  'slot < NUM_ENTRIES and valid[slot]=1',
                  None],
                 ['wr drain->DFI',
                  'wr_cm_rd_valid_o/ready_i',
                  '1',
                  'out/in',
                  'wr CAM / DFI',
                  'Committed write data streamed one DFI-word/cycle to the DFI plane.',
                  'words emitted == DRAM_BL/DFI_RATE per DRAM cmd; one last per burst',
                  None],
                 ['wr drain->DFI',
                  'wr_cm_rd_data_o/strb_o/last_o',
                  'DW/SW/1',
                  'out',
                  'wr CAM',
                  'DFI-word data + strobe; last marks final word of the committed burst.',
                  'data order == ascending device-word/beat (mirror of the read contract)',
                  None],
                 ['rd CAM->sched',
                  'rd_sch_valid_o',
                  'NUM_ENTRIES',
                  'out',
                  'rd CAM',
                  'Bit i=1 => pending read entry i.',
                  'set on alloc, cleared on rd_issue of slot i',
                  None],
                 ['rd CAM->sched',
                  'rd_sch_bank_o/row_o/col_o',
                  'N*BKW/N*ROW/N*COL',
                  'out',
                  'rd CAM',
                  'Per-entry decoded target; REGISTERED, stable while valid[i]=1.',
                  '{bank,row,col}[i] stable alloc->issue; == decoded araddr',
                  None],
                 ['rd CAM->sched',
                  'rd_sch_older_o',
                  'N*N',
                  'out',
                  'rd CAM',
                  'Age matrix (same rule as wr).',
                  'antisymmetric; oldest-first issue when rd_in_order',
                  None],
                 ['rd issue',
                  'rd_issue_valid_i/ready_o/slot_i',
                  '1/1/PTRW',
                  'in/out/in',
                  'scheduler / rd CAM',
                  'Scheduler issues the read at slot; CAM marks it in-flight to DFI.',
                  'issue on valid&&ready; slot valid; entry retires on rd_dfi_ret last',
                  None],
                 ['rd return<-DFI',
                  'rd_dfi_ret_valid_i/ready_o',
                  '1',
                  'in/out',
                  'DFI / rd CAM',
                  'DFI plane returns read data words; CAM re-splits to AXI R beats.',
                  'one word/cycle; total words == issued reads * DRAM_BL/DFI_RATE',
                  'RESOLVED 2026-07-22: the on-board device-word/shift story was host config + '
                  'measurement (see #39 close-out) — read path clean at the bring-up tuple '
                  '(wrlat=1/rden=6/rdly=7). Remaining integrity issue = runtime config axes, #42.'],
                 ['rd return<-DFI',
                  'rd_dfi_ret_data_i',
                  'DW=64',
                  'in',
                  'DFI',
                  'One DFI read word (2 phases x 2 x16 device-words) from the aligner.',
                  'must be de-interleaved to ascending device-word order before R',
                  '*** ILA: raw word OK at DFI boundary; corruption is in the split to R ***'],
                 ['rd return<-DFI',
                  'rd_dfi_ret_resp_i/last_i',
                  '2/1',
                  'in',
                  'DFI',
                  'Response + last-word marker.',
                  'last aligns with the final DFI word of the AXI burst',
                  None],
                 ['status',
                  'busy_o',
                  '1',
                  'out',
                  'ifc',
                  'High while any AXI txn is in flight.',
                  'busy=0 => all CAMs empty, no pending B/R',
                  None]],
 'Scheduler both dirs': [['pumice_scheduler_plane — upstream (<-CAMs) + downstream (->DFI)',
                          None,
                          None,
                          None,
                          None,
                          None,
                          None,
                          None],
                         ['Upstream: consume per-entry CAM vectors, drive commit/issue. '
                          'Downstream: abstract DRAM command stream to the DFI plane. Timing CSRs '
                          'define the legal command spacing (tCCD=2 => the DQ bubble the '
                          'delay-line serializers must honor).',
                          None,
                          None,
                          None,
                          None,
                          None,
                          None,
                          None],
                         [None, None, None, None, None, None, None, None],
                         ['Group / Channel',
                          'Signal',
                          'Width (x16 cfg)',
                          'Dir',
                          'Driver',
                          'Legal / Correct behavior (contract)',
                          'Key invariant — assertable check',
                          'Notes / bug-suspect'],
                         ['UP: sched<-CAM (wr)',
                          'wr_sch_valid_i',
                          'NUM_ENTRIES',
                          'in',
                          'wr CAM',
                          'Per-entry pending-write bitmap the picker arbitrates over.',
                          'combinational read; a set bit MUST have stable bank/row/col',
                          None],
                         ['UP: sched<-CAM (wr)',
                          'wr_sch_bank_i/row_i/col_i',
                          'N*BKW/N*ROW/N*COL',
                          'in',
                          'wr CAM',
                          'Registered per-entry targets used for bank-parallel activate + column '
                          'pick.',
                          'picker only uses fields of currently-valid entries',
                          None],
                         ['UP: sched<-CAM (wr)',
                          'wr_sch_older_i',
                          'N*N',
                          'in',
                          'wr CAM',
                          'Age matrix for oldest-first tie-break.',
                          'argmax-oldest = masked AND older-than-all-masked (1-bit compares)',
                          None],
                         ['UP: sched->CAM (wr)',
                          'wr_commit_valid_o/ready_i/slot_o',
                          '1/1/PTRW',
                          'out/in/out',
                          'scheduler',
                          'Scheduler commits the chosen write slot; gated by CAM ready '
                          '(backpressure).',
                          'commit only on valid&&ready; never commit a non-valid slot; +1 commit '
                          'latency vs pick',
                          'goldens updated for +1 write-commit latency (task #99)'],
                         ['UP: sched<-CAM (rd)',
                          'rd_sch_valid_i / bank_i/row_i/col_i / older_i',
                          'N / N*.. / N*N',
                          'in',
                          'rd CAM',
                          'Mirror of the write vectors for the read picker.',
                          'same stability + antisymmetry rules',
                          None],
                         ['UP: sched->CAM (rd)',
                          'rd_issue_valid_o/ready_i/slot_o',
                          '1/1/PTRW',
                          'out/in/out',
                          'scheduler',
                          'Scheduler issues the chosen read; gated by rd_issue_ready.',
                          'issue only on valid&&ready; rd_in_order => strictly oldest first',
                          'read column mask gated on rd_issue_ready (stale-DRAM fix)'],
                         ['DOWN: sched->DFI',
                          'cmd_valid_o/cmd_ready_i',
                          '1',
                          'out/in',
                          'scheduler / DFI',
                          'One abstract DRAM command per handshake; DFI backpressures via '
                          'cmd_ready.',
                          'VALID stable w/ stable payload until ready; no command dropped under '
                          'backpressure',
                          'arbiter output register: +1 latency, throttles columns to tCCD cadence'],
                         ['DOWN: sched->DFI',
                          'cmd_op_o',
                          'dram_op_e',
                          'out',
                          'scheduler',
                          'ACT / RD / WR / PRE / REF / (RDA/WRA auto-precharge) / MRS / init ops.',
                          'ACT precedes RD/WR to a bank; PRE before re-ACT of a new row; REF '
                          'honored at t_refi',
                          None],
                         ['DOWN: sched->DFI',
                          'cmd_bank_o/cmd_row_o/cmd_col_o',
                          'BKW/ROW/COL',
                          'out',
                          'scheduler',
                          'Target of the command. RD/WR carry col; ACT carries row; PRE carries '
                          'bank.',
                          "RD/WR col only valid if that bank's open row == cmd_row (page hit) or "
                          'just-activated',
                          None],
                         ['DOWN: sched->DFI',
                          'cmd_ap_o',
                          '1',
                          'out',
                          'scheduler',
                          'Auto-precharge flag (RDA/WRA).',
                          'ap set => bank auto-precharges after the access (no explicit PRE)',
                          None],
                         ['DOWN: sched->DFI',
                          'cmd_rank_o',
                          'RKW',
                          'out',
                          'scheduler',
                          'Rank select (1 rank on this board).',
                          'rank < NUM_RANKS',
                          None],
                         ['Timing cfg',
                          't_rcd/t_rp/t_ras/t_rc',
                          '8 each',
                          'in',
                          'CSR',
                          'ACT->RD/WR (tRCD), PRE->ACT (tRP), ACT->PRE (tRAS), ACT->ACT same bank '
                          '(tRC).',
                          'scheduler must not emit RD/WR to a bank < tRCD after its ACT, etc.',
                          None],
                         ['Timing cfg',
                          't_wr/t_rtp/t_wtr/t_rtw/t_ccd',
                          '8 each',
                          'in',
                          'CSR',
                          'Write-recovery, read-to-precharge, write-to-read, read-to-write, '
                          'col-to-col (tCCD).',
                          'consecutive RD/RD or WR/WR to open pages spaced >= tCCD (=2) => the DQ '
                          'bubble the aligner/serializer MUST honor (see delay-line fix)',
                          'tCCD=2 is the read/write pacing'],
                         ['Timing cfg',
                          't_faw/t_rrd',
                          '8 each',
                          'in',
                          'CSR',
                          'Four-activate window; ACT-to-ACT diff bank.',
                          '<=4 ACTs per tFAW; ACTs spaced >= tRRD',
                          None],
                         ['Timing cfg',
                          't_refi/refresh_burst',
                          '16/4',
                          'in',
                          'CSR',
                          'Refresh interval; refreshes per burst.',
                          'REF emitted every t_refi; REF only under w_ref_safe (rows closed + '
                          'nothing in flight/guarded + prior tRFC elapsed); drain REFs tRFC-spaced',
                          None],
                         ['Init',
                          'dfi_init_start_o/dfi_init_complete_i/init_done_o',
                          '1 each',
                          'out/in/out',
                          'sched / DFI',
                          'JEDEC init FSM: start -> PHY calibrates -> complete -> MR programming '
                          '-> init_done.',
                          'no user RD/WR accepted until init_done; MR writes in JEDEC order',
                          'genuine FSM (stateful) — correct use'],
                         ['Init timing',
                          't_init_wait/t_dll_wait/t_mrd_wait/t_rp_wait/t_rfc_wait',
                          '16/16/8/8/8',
                          'in',
                          'CSR',
                          'JEDEC init waits: tINIT, tDLLK, tMRD, tRP, tRFC.',
                          'each init step waits its programmed count',
                          None],
                         ['Mode shadow->DFI',
                          'cl_o/cwl_o/bl_o',
                          '4 each',
                          'out',
                          'scheduler',
                          'CAS latency / CAS write latency / burst length shadow from the MR '
                          'writes. RTL reset = BL8 (MR0.VAL 0x0433); the Nexys board '
                          'runtime-programs BL4 (0x0432).',
                          'CL/CWL match MR0/MR2; BL matches MR0 (BL4 on this board) — the DFI read '
                          'window uses these',
                          'BL/CL feed the read de-interleave depth; verify against MR programmed'],
                         ['status',
                          'busy_o',
                          '1',
                          'out',
                          'scheduler',
                          'High while any command in flight or banks open.',
                          'busy=0 => idle, all banks precharged',
                          None],
                         ['Refresh iface',
                          'refresh_req_i / refresh_drain_i',
                          '1/1',
                          'in',
                          'refresh_ctrl',
                          'Owed-refresh request (pending>0) and burst-drain hold.',
                          'req high => arbiter priority-2 branch; columns/ACTs starve by design '
                          'while high',
                          None],
                         ['Refresh iface',
                          'refresh_grant_o',
                          '1',
                          'out',
                          'scheduler',
                          'Pulsed when the REF command FIRES (w_fire_out && r_grant).',
                          'one grant per issued REF; decrements pending + drain quota',
                          None],
                         ['Timing cfg',
                          't_rfc_i',
                          '16',
                          'in',
                          'CSR (TIMINGS_RFC_REFI.tRFC)',
                          'Mission-mode REF->ACT/REF recovery, MC cycles (reset 16). Loaded into '
                          "the arbiter's r_rfc_cnt on each fired REF.",
                          'no ACT or REF while r_rfc_cnt != 0 (w_rfc_busy) — audited by the '
                          "history checker's positional tRFC check",
                          'added 2026-07-21: previously enforced by NOTHING in mission mode'],
                         ['DV hooks',
                          'CMD_HISTORY_EN / HIST_T_*',
                          'param',
                          '-',
                          'generate',
                          'In-scheduler command-history scoreboard (audit-only shift registers on '
                          'the ISSUED stream; $fatal assertions, sim-only).',
                          'default 0 = zero cost; -GCMD_HISTORY_EN=1 + --assert in DV',
                          'moved into the scheduler 2026-07-22 (was a TB bind)']]}


def build_index(wb):
    """What is in this workbook and what each page is evidence OF."""
    ws = wb.create_sheet("INDEX")
    ws.cell(1, 1, "pumice signal contracts + K-maps").font = IX_TITLE
    ws.cell(2, 1, "One workbook. Generated by docs/gen_pumice_signal_contracts.py "
                  "-- edit the generator, never the sheet.").font = IX_NOTE

    # ---- READ THIS FIRST -------------------------------------------------
    # The spec pages were written 2026-09-07, mid-debug, while the design WAS
    # wedging, and they are phrased in that moment's voice: "today", "the
    # wedge", "the deadlock". ELEVEN RTL commits landed after them and closed
    # those failures. Without this banner the workbook reads as a bug list for
    # a controller that is in fact meeting its targets.
    banner = [
        ("2026-12-08: the three legacy computed pages (K-maps arbiter / bank timer / "
         "refresh+top) describe RETIRED RTL -- see the banner on each. The TASK-063 pages "
         "(BANK_PICK, CAM_LOOKUP, rd ring id) are computed from the current common-ip RTL "
         "and citation-gated.", True),
        ("RTL STATUS 2026-09-10: the controller MEETS ITS TARGETS. This workbook is not a bug list.", True),
        ("  Board (Nexys A7, 75 MHz, DDR2-300, BL4 x16, 600 MB/s peak): write 570.3 MB/s, "
         "read 571.3 MB/s -- both ~95% of peak, 14/14 characterization points integrity-clean.", False),
        ("  Concurrent read+write in one window: 570.1 MB/s total, 2.00x LiteDRAM through the "
         "identical harness (LiteDRAM 285.6).  Timing +0.285 ns, 0 failing of 94060 endpoints.", False),
        ("  Regression: 219 pumice tests green; char-framework board gate 31 passed.", False),
        ("", False),
        ("How to read the SPEC pages: they were authored 2026-09-07 DURING a debugging campaign, "
         "when reads sat at ~15% of peak and the write path wedged. They are written in that "
         "moment's present tense -- 'today', 'the wedge', 'the deadlock'. Eleven RTL commits "
         "landed afterwards and closed those failures.", False),
        ("  Trust the dated 'RTL STATUS 2026-09-10' lines on the individual sheets, not the "
         "surrounding present tense. Where a sheet carries no such line, it describes the "
         "failure a mechanism EXISTS TO PREVENT, not a live defect.", False),
        ("", False),
        ("Genuinely still open against the spec (neither costs measurable bandwidth today):", True),
        ("  1. AP columns are still one-per-bank in flight. Deliberate -- the mask guards a real "
         "stale-row hazard. Non-AP columns are unrestricted.  (SAME_BANK_OUTSTANDING)", False),
        ("  2. The read return is positional with no length check, so a short or lost burst would "
         "desync later reads. A ROBUSTNESS gap under a fault that does not occur in normal "
         "operation, not a defect in running hardware.  (RETURN_TAGGING)", False),
    ]
    r = 3
    for text, bold in banner:
        c = ws.cell(r, 1, text)
        c.alignment = IX_WRAP
        if bold:
            c.font = Font(bold=True, color="B45309")
        r += 1
    r += 1
    hdr_row = r
    for c, (name, w) in enumerate(
            (("sheet", 30), ("kind", 16), ("what it is evidence of", 96)), 1):
        cell = ws.cell(hdr_row, c, name)
        cell.font = IX_HDR; cell.fill = IX_HDR_FILL; cell.border = IX_THIN
        ws.column_dimensions[cell.column_letter].width = w
    rows = [
        ("AXI to CAMs", "contract", "AXI4 slave port -> wr/rd CAM signal contract: width, direction, "
         "owner, meaning, invariant."),
        ("Scheduler both dirs", "contract", "Scheduler interface both directions, including the refresh "
         "interface, t_rfc_i and the DV history-checker hooks."),
        ("READ_PATH_ADMIT", "contract", "AR admit cadence and reads-in-flight. The two limits that held "
         "board read bandwidth at 48.6% of peak until 2026-09-10."),
        ("CMD_DECISION", "spec table", "Per-bank FR-FCFS command decision in priority order."),
        ("AP_DECISION", "spec table", "Auto-precharge / page-policy decision."),
        ("TIMING_GATES", "spec table", "JEDEC timing gate legend: which counter blocks which command."),
        ("FORWARD_STATE", "spec table", "Forward (shadow) bank state the arbiter must schedule against."),
        ("WR_DRAIN", "spec table", "WR command -> dfi_wrdata presentation."),
        ("WR_COMMIT_B", "spec table", "Write commit and B-response gating (agg/last)."),
        ("RD_RETURN", "spec table", "Read return path and AR-order reassembly."),
        ("SAME_BANK_OUTSTANDING", "spec table", "Per-bank outstanding tracker."),
        ("RETURN_TAGGING", "spec table", "Return tagging: how a short/bad return is prevented from wedging."),
        ("DRAIN_HANDSHAKE", "spec table", "Arbiter commit -> drain FIFO -> DFI wr_fire."),
        ("CM_RD_STALL_CANDIDATES", "spec table", "Why the DFI stops accepting writes (the same-bank WR wedge)."),
        ("SERIALIZER_OWED", "spec table", "Serializer owed-beats accounting."),
        ("B_CONSOLIDATION", "spec table", "One B per host burst across split sub-commands."),
        ("K-maps arbiter", "computed", "w_ref_safe, w_rd_turn_block, w_out_ready, w_rfc_busy -- "
         "evaluated from the RTL expression, file:line cited."),
        ("K-maps bank timer", "computed", "w_ap_fire."),
        ("K-maps refresh+top", "computed", "w_grant_accept, w_drain_active."),
        ("BANK_PICK contract", "contract", "mc_cmd_arb_bank CAM_LOOKUP lanes and DIR_ADAPT ports / "
         "internal terms (pumice TASK-063)."),
        ("K-maps BANK_PICK", "computed", "DIR_ADAPT: w_adapt_go (+ omitted age_exceed axis), its "
         "write-pressure term, w_xdir_ok, the w_dir_nxt action and turn, w_own_blk."),
        ("K-maps CAM_LOOKUP", "computed", "BANK_PICK pair candidate with the MC_LU_ROW_HIT lane: "
         "w_cand source, w_cand_lu."),
        ("RD_RING_ID contract", "contract", "mc_rd_return_ring_id: allocation, release state, "
         "choice, drain (the per-ID R contract), free."),
        ("K-maps rd ring id", "computed", "Per-ID release: w_rdy, w_elig, w_take, w_head_adv."),
    ]
    for rr, vals in enumerate(rows, hdr_row + 1):
        for c, v in enumerate(vals, 1):
            cell = ws.cell(rr, c, v)
            cell.alignment = IX_WRAP; cell.border = IX_THIN
    return ws


def build_contract_sheets(wb):
    """The two hand-authored contract tables, carried verbatim.

    These are DATA, not derived: they were authored in the workbook and the old
    generator only patched cells in place, so they existed nowhere else. They
    live here as literals now, deduplicated (the append-on-every-run flow had
    left repeated rows behind).
    """
    for name, rows in CONTRACT_SHEETS.items():
        ws = wb.create_sheet(name)
        for r, vals in enumerate(rows, 1):
            for c, v in enumerate(vals, 1):
                if v is None:
                    continue
                cell = ws.cell(r, c, v)
                cell.alignment = IX_WRAP; cell.border = IX_THIN
                if r == 1:
                    cell.font = IX_HDR; cell.fill = IX_HDR_FILL
        for c, w in enumerate((16, 34, 8, 8, 22, 52, 52, 46), 1):
            ws.column_dimensions[ws.cell(1, c).column_letter].width = w
    return wb


def build_read_path_sheet(wb):
    """AR admit cadence + reads in flight -- the two read-side rate limits.

    Added 2026-09-10 because neither was written down anywhere and both cost
    board bandwidth for months. A sufficiency argument on the admit cone would
    have forced the question "what is the DRAM read rate at THIS geometry?",
    which is the question that was never asked.
    """
    ws = wb.create_sheet("READ_PATH_ADMIT")
    r = 1
    ws.cell(r, 1, "read path: AR admit cadence and reads in flight").font = IX_TITLE; r += 1
    ws.cell(r, 1, "One admitted sub-command is exactly ONE DRAM burst. Sustained read "
                  "bandwidth = admit rate x burst bytes, capped by reads-in-flight / "
                  "round-trip. Board 2026-09-10: 75 MHz, BL4 on x16, 32-bit beat -> one "
                  "burst is ONE AXI beat and 8 bytes, peak 600 MB/s.").font = IX_NOTE
    r += 2

    def _sec(title, cols, widths, rows):
        nonlocal r
        ws.cell(r, 1, title).font = Font(bold=True); r += 1
        for c, name in enumerate(cols, 1):
            cell = ws.cell(r, c, name)
            cell.font = IX_HDR; cell.fill = IX_HDR_FILL; cell.border = IX_THIN
            ws.column_dimensions[cell.column_letter].width = max(
                widths[c - 1], ws.column_dimensions[cell.column_letter].width or 0)
        r += 1
        for vals in rows:
            for c, v in enumerate(vals, 1):
                cell = ws.cell(r, c, v)
                cell.alignment = IX_WRAP; cell.border = IX_THIN
            r += 1
        r += 1

    _sec("TERM LIST", ("term", "defining expression", "citation"), (26, 60, 44), [
        ("fub_arvalid/arready", "AR skid-buffer head handshake",
         "mc_rd_intake.sv (axi4_slave_rd instance)"),
        ("snarf_probe_*", "address presented to the wr CAM for RAW lookup",
         "mc_rd_intake.sv snarf_probe_* assigns"),
        ("snarf_hit_i (w_hit)", "REGISTERED hit; belongs to whatever was probed LAST cycle",
         "mc_wr_data_cam.sv (r_sp_* probe registers -> snarf_hit_o)"),
        ("r_s_valid", "AR staged for admit; its probe went out last cycle",
         "mc_rd_intake.sv admit stage"),
        ("w_can_admit", "w_ord_wr_ready && (w_hit ? 1 : ar_push_ready_i)",
         "mc_rd_intake.sv"),
        ("w_admit", "r_s_valid && w_can_admit", "mc_rd_intake.sv"),
        ("RD_RET_DEPTH", "read return ring ticket count (reads in flight)",
         "mc_rd_return_ring.sv, pumice_top.sv parameter"),
    ])

    _sec("INVARIANTS -- why only these terms", ("invariant", "why it holds"), (58, 78), [
        ("The hit on snarf_hit_i always belongs to the AR probed one cycle earlier.",
         "The probe is registered inside the wr CAM to pipeline the cross-module route. "
         "Admit must therefore lag probe by exactly one cycle -- that is a fact about "
         "the CAM, not a choice."),
        ("An AR held in the stage is re-probed every cycle it is held.",
         "The probe is re-pointed at the stage while it cannot admit, so the compare "
         "that admits is never more than one cycle old. A LATCHED hit would go stale "
         "against writes entering the wr CAM behind it -- the RAW case the probe exists for."),
        ("One admitted sub-command is one DRAM burst.",
         "pumice_axi_burst_chopper splits each AR into single-burst sub-commands; "
         "ar_push is both the rd CAM insert and the ring alloc."),
        ("Sustained reads <= RD_RET_DEPTH / (ticket alloc -> R drain).",
         "Little's law on the ring. The board's PHY read latency is ~49 MC cycles, so "
         "32 tickets bound reads at ~0.78 of the DRAM rate regardless of the admit rate."),
    ])

    _sec("DECISION TABLE -- admit cadence under an AR backlog",
         ("case", "r_s_valid", "w_can_admit", "fub_arvalid", "=> action", "next-cycle probe", "effect"),
         (7, 11, 13, 12, 22, 22, 60), [
        ("1", "0", "-", "1", "load stage", "skid head", "fill: stage takes the head, its probe goes out this cycle"),
        ("2", "1", "1", "1", "ADMIT + reload", "new skid head", "steady state -- one sub-command per cycle"),
        ("3", "1", "1", "0", "ADMIT, stage empties", "none", "backlog drained"),
        ("4", "1", "0", "-", "hold", "the STAGE", "downstream full; re-probe keeps the hit live"),
        ("5", "0", "-", "0", "idle", "none", "no AR"),
    ])

    _sec("BROKEN UNTIL 2026-09-10 -- and what it cost",
         ("what", "detail"), (30, 110), [
        ("the defect", "A single r_armed bit on the skid head marked 'the registered probe belongs "
         "to this AR'. It was CLEARED by its own admit and could only be re-set the next "
         "cycle, so case 2 above was impossible: admits capped at one every TWO cycles."),
        ("why it was invisible", "0.5 sub-cmd/cycle x beats-per-burst is the beat rate. The core "
         "testbench runs BL8 with a 64-bit beat and device == beat, so one burst is FOUR beats "
         "and half-rate admission still fed 2 beats/cycle. The board gets ONE beat per burst."),
        ("board cost", "0.5 x 8 B x 75 MHz = 300 MB/s ceiling; measured 291.7 (97% of it) against "
         "570 for writes, which have no such stage. LiteDRAM read 579 on the same board and PHY."),
        ("second limit", "RD_RET_DEPTH was 32 and ddr2_char_macro never passed the parameter, so "
         "every board build ran the default. At ~49 cycles of read latency that caps reads near "
         "0.78 of the DRAM rate -- exactly where the admit fix left them (470.9 MB/s)."),
        ("after both fixes", "read 571.3 MB/s at ring 64 = write parity (570.2) and 95% of peak. "
         "Timing improved (+0.285 vs +0.039 ns). pumice BUG-011 (was PUMICE-025)."),
        ("guard", "dv/tests/top/test_pumice_core_dfi.py::perf_intake_admit_rate conditions on "
         "'could this intake have admitted', so it is geometry-independent, with the write "
         "intake as the control."),
    ])
    return ws


KM_HDR = Font(bold=True, color="FFFFFF")
KM_HDR_FILL = PatternFill("solid", fgColor="374151")
KM_TITLE = Font(bold=True, size=13)
KM_NOTE = Font(italic=True, color="6B7280")
KM_CENTER = Alignment(horizontal="center", vertical="center")
KM_WRAP = Alignment(horizontal="left", vertical="top", wrap_text=True)
KM_THIN = Border(*[Side(style="thin", color="D1D5DB")] * 4)
# command -> fill (semantic colour so the decision reads at a glance)
KM_CMDFILL = {
    "NOP":  "E5E7EB", "ACT":  "BFDBFE", "PRE":  "FDE68A", "PREA": "FCD34D",
    "RD":   "BBF7D0", "RDA":  "86EFAC", "WR":   "FBCFE8", "WRA":  "F9A8D4",
    "REF":  "FCA5A5", "REFPB":"FECACA",
}


def _km_hdr_row(ws, row, cols, widths=None):
    for c, name in enumerate(cols, 1):
        cell = ws.cell(row=row, column=c, value=name)
        cell.font = KM_HDR; cell.fill = KM_HDR_FILL; cell.alignment = KM_CENTER
        cell.border = KM_THIN
    if widths:
        for c, w in enumerate(widths, 1):
            ws.column_dimensions[ws.cell(row=1, column=c).column_letter].width = w


def _km_row(ws, row, vals, cmd_col=None):
    for c, v in enumerate(vals, 1):
        cell = ws.cell(row=row, column=c, value=v)
        cell.alignment = KM_CENTER if len(str(v)) < 14 else KM_WRAP
        cell.border = KM_THIN
        if cmd_col and c == cmd_col and v in KM_CMDFILL:
            cell.fill = PatternFill("solid", fgColor=KM_CMDFILL[v])
            cell.font = Font(bold=True)


def _km_title(ws, text, sub=None):
    ws.cell(row=1, column=1, value=text).font = KM_TITLE
    if sub:
        ws.cell(row=2, column=1, value=sub).font = KM_NOTE
    return 4  # first data row


# ---------------------------------------------------------------------------
# CMD-PATH workbook
# ---------------------------------------------------------------------------
def cmd_path_sheets(wb):

    # --- Sheet 1: the per-bank FR-FCFS command decision -------------------
    ws = wb.create_sheet("CMD_DECISION")
    r = _km_title(ws,
        "pumice per-bank command decision (FR-FCFS) -- IDEAL",
        "One row = one decision case, in PRIORITY order (top wins). Evaluated "
        "per candidate bank every aclk; the picker emits the highest-priority "
        "ready command across banks, ONE per cycle. '-' = don't-care. Issue "
        "rate is gated ONLY by DRAM timers -- never by pick-pipeline occupancy.")
    cols = ["prio", "refresh_due", "row_active", "row_hit", "col_pending",
            "act_ready\n(tRC/tRP)", "rdwr_ready\n(tRCD)", "pre_ready\n(tRAS)",
            "tCCD_ok", "tRRD/tFAW_ok", "turn_ok\n(tWTR/tRTW)", "=> CMD",
            "why / effect"]
    _km_hdr_row(ws, r, cols,
             widths=[5,11,10,8,11,11,10,10,8,12,11,8,46]); r += 1
    CMD = len(cols)  # cmd column index for fill
    rows = [
        [1,"Y","-","-","-","-","-","Y","-","-","-","REF",
         "refresh due AND all banks precharge-safe -> REFab (see PRE_ALL row)"],
        [2,"Y","Y","-","-","-","-","Y","-","-","-","PRE",
         "refresh due but a row is still open -> precharge it first (all banks), THEN REF"],
        [3,"N","Y","Y","Y","-","Y","-","Y","-","Y","RD/WR",
         "PAGE HIT: row open, column ready, tCCD+turnaround met -> issue column. "
         "The throughput path: back-to-back at tCCD, NO occupancy stall."],
        [4,"N","N","-","Y","Y","-","-","-","Y","-","ACT",
         "PAGE EMPTY: activate the requested row. tRRD/tFAW gate cross-bank ACT rate, "
         "not the column stream."],
        [5,"N","Y","N","Y","-","-","Y","-","-","-","PRE",
         "PAGE CONFLICT: row open but wrong row -> precharge (tRAS met) to reopen"],
        [6,"N","Y","Y","Y","-","N","-","-","-","-","NOP",
         "hit but tRCD not yet met (just ACTed) -> wait; do NOT block other banks"],
        [7,"N","-","-","N","-","-","-","-","-","-","NOP",
         "no pending column for this bank -> idle (page stays OPEN in open-page policy)"],
        [8,"N","Y","Y","Y","-","Y","-","N","-","-","NOP",
         "column ready but tCCD not met -> the ONLY legal reason to space same-bank "
         "columns; == tCCD, not pipeline depth"],
    ]
    for x in rows:
        _km_row(ws, r, x, cmd_col=CMD); r += 1
    r += 1
    ws.cell(row=r, column=1,
            value="RTL STATUS 2026-09-10: LARGELY CLOSED. The arbiter used to AND a blanket "
                        "!w_col_inflight_bank (pick-pipeline occupancy) into rows 3/6/8, forcing "
                        "one same-bank column per ~pipeline-depth instead of per tCCD. It is now "
                        "AP-GATED -- !(f_ap(b) && w_col_inflight_bank[b]) -- so a non-AP column is "
                        "gated only by the DRAM timers above, as this table asks. Narrowed rather "
                        "than removed on purpose: an AP column closes the row behind it, and a "
                        "second same-bank column picked against the stale open-row image would be "
                        "issued to a closing row. Remaining gap: AP columns are still one-per-bank "
                        "in flight. (pumice_cmd_arbiter.sv:589,605)").font = KM_NOTE

    # --- Sheet 2: auto-precharge (AP) bit / page policy ------------------
    ws = wb.create_sheet("AP_DECISION")
    r = _km_title(ws, "column auto-precharge (RD->RDA / WR->WRA) -- page policy",
               "Decides the A10 auto-precharge bit on a column command. Sets "
               "whether the row stays open (streaming) or self-closes.")
    cols = ["page_policy", "last_col_to_page", "page_timeout_fired", "=> AP bit",
            "=> emitted op", "effect"]
    _km_hdr_row(ws, r, cols, widths=[13,16,17,9,13,40]); r += 1
    for x in [
        ["OPEN","N","N","0","RD / WR","row stays open -> next hit streams at tCCD"],
        ["OPEN","-","Y","1","RDA / WRA","idle/timeout close (fixed_open)"],
        ["CLOSE","-","-","1","RDA / WRA","every access self-precharges; next access re-ACTs"],
        ["OPEN","Y","N","0","RD / WR","open policy never AP on last col; explicit PRE closes"],
    ]:
        _km_row(ws, r, x, cmd_col=5); r += 1

    # --- Sheet 3: timing-gate legend ------------------------------------
    ws = wb.create_sheet("TIMING_GATES")
    r = _km_title(ws, "timing gates -> DDR2-300 values (controller/aclk cycles)",
               "Each gate is a registered timer output the decision consumes. "
               "These are the ONLY things allowed to throttle issue rate.")
    cols = ["gate signal", "DDR2 param", "cyc @75MHz", "gates which command", "meaning"]
    _km_hdr_row(ws, r, cols, widths=[22,14,11,20,44]); r += 1
    for x in [
        ["bank_act_ready_i","tRC / tRP","6 / 3","ACT","row-cycle / precharge done -> may ACT"],
        ["bank_rdwr_ready_i","tRCD","3","RD / WR","ACT-to-column met -> may issue column"],
        ["bank_pre_ready_i","tRAS / tRTP","4 / 2","PRE","min row-open / read-to-precharge met"],
        ["tccd_ok_i","tCCD","2 (BL4)","RD / WR","column-to-column; THE same-bank spacing"],
        ["twtr_ok_i","tWTR","2","RD after WR","write-to-read turnaround"],
        ["trtw_ok_i","tRTW","2","WR after RD","read-to-write turnaround"],
        ["trrd_ok_i","tRRD","2","ACT","activate-to-activate (cross-bank)"],
        ["tfaw_ok_i","tFAW","6","ACT","<=4 ACTs per rolling window (cross-bank)"],
        ["(rd data)","CL + t_rddata_en","3 + 6","-","RD-to-rddata_valid latency (return path)"],
        ["(wr data)","CWL / t_phy_wrlat","2 / 0","-","WR-to-wrdata_en latency (drain path)"],
    ]:
        _km_row(ws, r, x); r += 1

    # --- Sheet 4: forward-state overlay (the real deadlock fix) ----------
    ws = wb.create_sheet("FORWARD_STATE")
    r = _km_title(ws,
        "forward-state classification -- delete !w_col_inflight_bank safely",
        "The arbiter picks against a 1-3 cyc STALE registered bank image "
        "(r_bank_row_active etc.). Instead of blocking a same-bank column while "
        "one is in the pipe, OVERLAY the in-flight op's pending effect so the "
        "next same-bank column is classified against POST-op state. Then same-"
        "bank columns pipeline at tCCD with no stale-image race.")
    cols = ["in-flight op to bank b", "registered image says", "forwarded (ideal) says",
            "2nd same-bank column decision", "note"]
    _km_hdr_row(ws, r, cols, widths=[22,20,22,24,34]); r += 1
    for x in [
        ["RD/WR (column, open row)","row_active=1 (stale ok)","row stays open",
         "issue next column @tCCD","the streaming case -- was blocked, now flows"],
        ["ACT (just opened)","row_active still 0","row_active=1, tRCD pending",
         "NOP until tRCD, then column","no false column on a not-yet-open row"],
        ["PRE / AP-close","row_active still 1","row closing -> 0",
         "do NOT issue column; re-ACT","kills the wrong/closed-row bad read"],
        ["refresh-drain PRE","row_active still 1","row closing -> 0",
         "hold column until re-ACT","same race source as PRE"],
    ]:
        _km_row(ws, r, x); r += 1
    r += 1
    ws.cell(row=r, column=1,
            value="Signals already present to build the overlay: r_bank (in-flight "
                  "bank), w_inflight_col, w_inflight_preact, w_col_inflight_guard, "
                  "r_ap_closing. Keep the per-ENTRY double-issue mask "
                  "Signals already present to build the overlay: r_bank (in-flight bank), "
                        "w_inflight_col, w_inflight_preact, w_col_inflight_guard, r_ap_closing. "
                        "Keep the per-ENTRY double-issue mask (w_rd/wr_col_inflight_ent). RTL "
                        "STATUS 2026-09-10: the per-BANK occupancy mask was NOT removed as this "
                        "line originally demanded -- it was AP-gated, which is the better answer. "
                        "It guards a real stale-image hazard (r_ap_closing bridges the window the "
                        "pipeline span alone cannot), so removing it outright would reopen that "
                        "hole. Non-AP columns now see no per-bank restriction.").font = KM_NOTE


# ---------------------------------------------------------------------------
# DATA-PATH workbook
# ---------------------------------------------------------------------------
def data_path_sheets(wb):

    # --- Sheet 1: write-data drain (dfi_wrdata presentation) -------------
    ws = wb.create_sheet("WR_DRAIN")
    r = _km_title(ws,
        "write-data drain: WR command -> dfi_wrdata -- IDEAL",
        "Cycle-relative to the WR/WRA column ISSUE. write_latency=0 "
        "(pre-pull, board tuple). One WR moves BL4 = 2 DFI words (DFI_RATE=2). "
        "Must sustain one WR every tCCD with NO drain bubble.")
    cols = ["cyc since WR", "dfi_wrdata_en", "dfi_wrdata (source)", "dfi_wrdata_mask",
            "wr_cam action", "note"]
    _km_hdr_row(ws, r, cols, widths=[13,15,26,18,20,34]); r += 1
    for x in [
        ["0 (WR issued)","1","wr_cam[slot] word0","strobe0","pop word0","concurrent w/ cmd (wrlat=0)"],
        ["1","1","wr_cam[slot] word1","strobe1","pop word1 -> free slot","BL4/RATE2 = 2 words"],
        ["2","1 (next WR)","wr_cam[slot2] word0","strobe0","next burst","tCCD=2 -> back-to-back, no gap"],
        ["...","1","...","...","stream","drain FIFO never empties while cmds flow"],
    ]:
        _km_row(ws, r, x); r += 1
    r += 1
    ws.cell(row=r, column=1,
            value="INVARIANT: dfi_wrdata_en high every cycle a WR is in flight; "
                  "wr_commit_ready_i (drain-FIFO room) must cover >= (tCCD * max "
                  "same-bank outstanding) so the arbiter never stalls the column "
                  "stream on drain-FIFO backpressure.").font = KM_NOTE

    # --- Sheet 2: B-response gating -------------------------------------
    ws = wb.create_sheet("WR_COMMIT_B")
    r = _km_title(ws, "write B-response gating (split/aggregate)",
               "One AXI AW may split into >1 DRAM WR (chopper). B returns ONCE, "
               "on the LAST sub-burst's commit. Must not assume in-order same-bank "
               "commit.")
    cols = ["sub-burst", "agg (more to come)", "last", "commit_done", "=> B_valid", "note"]
    _km_hdr_row(ws, r, cols, widths=[11,18,8,13,11,40]); r += 1
    for x in [
        ["0 of N","1","0","1","0","gate B: !(agg && !last)"],
        ["k of N","1","0","1","0","hold B until last"],
        ["N of N","0","1","1","1","emit single B for the whole AXI burst"],
        ["single","0","1","1","1","N=1 fast path"],
    ]:
        _km_row(ws, r, x, cmd_col=5); r += 1
    r += 1
    ws.cell(row=r, column=1,
            value="IDEAL: B-gate keyed on the CAM entry's own agg/last, NOT on a "
                  "IDEAL: B-gate keyed on the CAM entry's own agg/last, NOT on a per-bank "
                        "single-outstanding flag, so two same-bank writes in flight each retire "
                        "independently. RTL STATUS 2026-09-10: IMPLEMENTED. commit_done_valid_o is "
                        "strobed from the drain head's CARRIED agg/slast tag (w_cm_fire && "
                        "w_hd_blast && (!w_hd_agg || w_hd_slast)); no per-bank outstanding flag "
                        "exists in the write CAM at all. (mc_wr_data_cam.sv:624-627)").font = KM_NOTE

    # --- Sheet 3: read-data return -------------------------------------
    ws = wb.create_sheet("RD_RETURN")
    r = _km_title(ws,
        "read-data return: RD command -> dfi_rddata -> AXI R -- IDEAL",
        "Cycle-relative to RD/RDA issue. t_rddata_en=6, CL adds to first "
        "rddata_valid. Aligner captures dfi_rddata on dfi_rddata_valid and "
        "returns in AR order. Must hold MANY same-bank reads outstanding.")
    cols = ["cyc since RD", "dfi_rddata_en", "dfi_rddata_valid (PHY)", "aligner",
            "s_axi_rvalid", "note"]
    _km_hdr_row(ws, r, cols, widths=[13,15,22,22,14,34]); r += 1
    for x in [
        ["0 (RD issued)","assert @ t_rddata_en","0","arm capture","0","enable window opens later"],
        ["t_rddata_en (6)","1","0->1","capture word0","0->1","first beat; fill latency (not a bubble)"],
        ["+1","1","1","capture word1, push R","1","BL4/RATE2 = 2 words -> 2 R beats"],
        ["+tCCD (next RD)","1","1","capture next burst","1","STREAM: rvalid stays high, back-to-back"],
        ["gap (no cmd)","0","0","idle","0","only when no RD was issued tCCD ago"],
    ]:
        _km_row(ws, r, x); r += 1

    # --- Sheet 4: same-bank outstanding tracker (the deadlock fix) ------
    ws = wb.create_sheet("SAME_BANK_OUTSTANDING")
    r = _km_title(ws,
        "per-bank outstanding-column tracker -- the DEADLOCK FIX",
        "RTL STATUS 2026-09-10: the one-column-per-bank restriction now applies "
              "ONLY to auto-precharge columns (the mask is AP-gated). Non-AP columns are "
              "gated by tCCD and the per-entry double-issue mask alone, which is what "
              "this row asked for. IDEAL for the AP case is still a small per-bank "
              "counter permitting up to RETURN_DEPTH columns rather than one.")
    cols = ["outstanding", "new_col_issued", "completion", "tCCD_ok", "can_issue",
            "outstanding_next", "note"]
    _km_hdr_row(ws, r, cols, widths=[12,15,12,9,10,16,40]); r += 1
    for x in [
        ["0","-","-","Y","YES","1 (on issue)","first column to an open row"],
        ["1..D-1","N","N","Y","YES","+1 (on issue)","pipeline more same-bank cols -> streaming"],
        ["1..D","N","Y","-","-","-1 (on completion)","completion (B / R-last) frees a slot"],
        ["D (full)","-","-","Y","NO","hold","only stall: return path at capacity, NOT pipeline"],
        ["any","N","N","N","NO","hold","tCCD not met -> legal DRAM spacing"],
    ]:
        _km_row(ws, r, x, cmd_col=5); r += 1
    r += 1
    ws.cell(row=r, column=1,
            value="RETURN_DEPTH (D) must be >= ceil((t_rddata_en + CL) / tCCD) so "
                  "the pipe stays full across the read round-trip: with "
                  "t_rddata_en=6, CL=3, tCCD=2 -> D >= 5. Reads: rd issue-order "
                  "FIFO + aligner MAX_OUTSTANDING must both be >= D. Writes: "
                  "wr drain FIFO + independent per-entry B-gating.").font = KM_NOTE

    # --- Sheet 5: tag-based recoverable returns (defense in depth) -------
    ws = wb.create_sheet("RETURN_TAGGING")
    r = _km_title(ws,
        "tag-based, recoverable read return -- fail-safe not fail-wedge",
        "RTL STATUS 2026-09-10: PARTLY ADDRESSED, hazard STANDS. "
              "mc_rd_return_ring now allocates a ticket per read at admit (AR order) "
              "and drains from the ring head, which decoupled CAM occupancy from the "
              "return. But the RETURN itself is still POSITIONAL: a returning beat lands "
              "in the issue_q HEAD's slot because DRAM carries no tag back, and there is "
              "still no length check, so a short or lost burst still desyncs every later "
              "read. IDEAL unchanged: carry a read TAG end to end and length-check. "
              "(mc_rd_return_ring.sv:122-134)")
    cols = ["mechanism today", "failure it causes", "ideal (tagged)", "recovers?"]
    _km_hdr_row(ws, r, cols, widths=[30,30,30,10]); r += 1
    for x in [
        ["return fill = issue-FIFO head (positional)","wrong data -> slot mismatch",
         "match return to slot by TAG/id","YES"],
        ["AR-drain gated on oldest r_ready","one stuck read wedges all younger",
         "drain any ready slot; watchdog the stuck one","YES"],
        ["aligner fixed BL_WORDS, no id","short burst desyncs all later reads",
         "per-read length watchdog + tag","YES"],
        ["dfi_rddata_valid no backpressure","beat into full FIFO is LOST",
         "size RD_FIFO >= D*BL_WORDS; assert never-full","N/A"],
    ]:
        _km_row(ws, r, x, cmd_col=4); r += 1
    r += 1
    ws.cell(row=r, column=1,
            value="Priority: the forward-state overlay (cmd kmap) removes the "
                  "CAUSE (no bad read is issued); tagging removes the "
                  "CONSEQUENCE (a bad/short return cannot permanently wedge). "
                  "Ship the overlay first; tagging is defense in depth.").font = KM_NOTE




WP_HDR = Font(bold=True, color="FFFFFF"); WP_HDR_FILL = PatternFill("solid", fgColor="374151")
WP_TITLE = Font(bold=True, size=13); WP_NOTE = Font(italic=True, color="6B7280")
WP_CEN = Alignment(horizontal="center", vertical="center")
WP_WRAP = Alignment(horizontal="left", vertical="top", wrap_text=True)
WP_THIN = Border(*[Side(style="thin", color="D1D5DB")] * 4)
WP_OK, WP_BAD = PatternFill("solid", fgColor="BBF7D0"), PatternFill("solid", fgColor="FCA5A5")


def _wp_hdr(ws, r, cols, w):
    for c, n in enumerate(cols, 1):
        x = ws.cell(row=r, column=c, value=n); x.font = WP_HDR; x.fill = WP_HDR_FILL
        x.alignment = WP_CEN; x.border = WP_THIN
    for c, wi in enumerate(w, 1):
        ws.column_dimensions[ws.cell(row=1, column=c).column_letter].width = wi


def _wp_row(ws, r, vals, flag=None):
    for c, v in enumerate(vals, 1):
        x = ws.cell(row=r, column=c, value=v)
        x.alignment = WP_CEN if len(str(v)) < 16 else WP_WRAP; x.border = WP_THIN
        if flag and c == flag[0]:
            x.fill = WP_OK if flag[1] else WP_BAD
            x.font = Font(bold=True)


def _wp_t(ws, t, s):
    ws.cell(row=1, column=1, value=t).font = WP_TITLE
    ws.cell(row=2, column=1, value=s).font = WP_NOTE
    return 4


def write_path_sheets(wb):

    # 1) drain handshake -----------------------------------------------------
    ws = wb.create_sheet("DRAIN_HANDSHAKE")
    r = _wp_t(ws, "write drain: arbiter commit -> drain FIFO -> DFI wr_fire -- IDEAL",
           "The arbiter marks a WR slot scheduled and enqueues it in u_drain_q "
           "(DEPTH=8); the drain read-engine streams cm_rd to the DFI at its own "
           "pace. commit_ready (=drain-FIFO room) gates the arbiter's WR issue. "
           "For same-bank WR streaming the drain MUST keep pace with commit.")
    _wp_hdr(ws, r, ["commit_valid\n(arb WR)", "drain FIFO\nroom (=commit_ready)",
                 "cm_rd_valid\n(drain->DFI)", "cm_rd_ready\n(DFI accepts)",
                 "=> action", "drain FIFO next", "note"],
         [12, 16, 14, 14, 16, 14, 34]); r += 1
    for x, ok in [
        (["1", "1", "-", "-", "ENQUEUE slot", "+1", "arbiter commits a WR"], True),
        (["-", "-", "1", "1", "DRAIN 1 slot -> wr_fire", "-1", "DFI takes it @tCCD"], True),
        (["1", "1", "1", "1", "enqueue + drain (net 0)", "steady", "STREAMING: paced by tCCD"], True),
        (["1", "0", "-", "0", "STALL: FIFO full, drain blocked", "8 (full)", "commit_ready low -> arbiter WR stalls => the wedge if drain never resumes"], False),
    ]:
        _wp_row(ws, r, x, flag=(5, ok)); r += 1
    r += 1
    ws.cell(row=r, column=1,
            value="WEDGE CONDITION: drain FIFO fills (8) AND cm_rd_ready stays 0 "
                  "-> commit_ready=0 -> arbiter stops issuing WR -> gen_wr_done "
                  "never asserts. So the fix question is: WHY does cm_rd_ready "
                  "(DFI accepting writes) stall under same-bank WR concurrency? "
                  "Candidates below.").font = WP_NOTE

    # 2) why cm_rd_ready stalls (the diagnostic) ----------------------------
    ws = wb.create_sheet("CM_RD_STALL_CANDIDATES")
    r = _wp_t(ws, "why the DFI stops accepting writes (cm_rd_ready=0) -- to MEASURE",
           "The drain streams cm_rd only while the DFI cmd path fires WR "
           "commands (wr_fire). Enumerate what can hold wr_fire off under "
           "same-bank WR concurrency; the waveform measurement confirms which.")
    _wp_hdr(ws, r, ["candidate", "mechanism (file)", "same-bank trigger", "confirm by"],
         [30, 34, 30, 26]); r += 1
    for x in [
        ["DFI cmd FIFO full", "shared u_cmd_fifo, in-order (mem_cmd_scheduler)",
         "WR cmds queue faster than DFI drains", "cmd-FIFO count in waves"],
        ["tCCD/bank gate at DFI", "dfi_cmd_path w_col_ok / col pacing",
         "same-bank WR spaced by tCCD -> drain paced", "dfi wr_fire spacing"],
        ["serializer owed vs wrdata desync", "dfi_wr_serializer positional r_owed",
         "wr_fire without matching wrdata (or vice versa)", "r_owed vs wd_valid"],
        ["wrdata CDC FIFO empty/full", "mc_dfi_cdc wrdata FIFO",
         "wrdata not keeping pace with wr_fire", "cdc wrdata occupancy"],
        ["B-consolidation backpressure", "commit_done agg/slast gating",
         "a split burst's B never completes -> slot not evicted", "commit_done/agg/slast"],
    ]:
        _wp_row(ws, r, x); r += 1

    # 3) serializer owed/drive ----------------------------------------------
    ws = wb.create_sheet("SERIALIZER_OWED")
    r = _wp_t(ws, "dfi_wr_serializer: matured-burst owed accounting -- IDEAL",
           "r_owed += wr_fire (a WR cmd matured); w_drive=(owed!=0)&&wd_valid; "
           "drives 1 wrdata word/cycle; -1 on the burst's last word. POSITIONAL: "
           "the Nth wr_fire binds the Nth wrdata burst -- correct only while "
           "issue order == drain order (true today; NO tag to recover if not).")
    _wp_hdr(ws, r, ["r_owed", "wr_fire (mature)", "wd_valid", "=> w_drive",
                 "dfi_wrdata_en", "r_owed next", "note"],
         [10, 15, 10, 10, 14, 12, 34]); r += 1
    for x, ok in [
        (["0", "0", "-", "0", "0", "0", "idle -- no matured WR"], True),
        (["0", "1", "1", "1", "1", "0 or +", "matures + drives same cycle"], True),
        (["1", "0", "1", "1", "1", "-1 on last", "draining an owed burst"], True),
        (["1", "-", "0", "0", "0", "hold", "owed but wrdata not ready -> BUBBLE (wrdata CDC underrun)"], False),
        (["N", "1/cyc", "1", "1", "1", "steady", "STREAM: 1 wr_fire/tCCD, 1 word/cyc, no bubble"], True),
    ]:
        _wp_row(ws, r, x, flag=(4, ok)); r += 1

    # 4) B consolidation -----------------------------------------------------
    ws = wb.create_sheet("B_CONSOLIDATION")
    r = _wp_t(ws, "one B per host burst -- commit_done (agg/slast/blast)",
           "commit_done_valid = w_cm_fire && w_hd_blast && (!w_hd_agg || "
           "w_hd_slast): B strobes on the LAST beat of the LAST sub-burst. A "
           "split burst holds B until its final sub drains. Slot evicts on drain "
           "last -- so a never-draining sub never evicts, never frees the FIFO.")
    _wp_hdr(ws, r, ["w_cm_fire", "w_hd_blast\n(beat last)", "w_hd_agg\n(split)",
                 "w_hd_slast\n(sub last)", "=> B (commit_done)", "note"],
         [11, 12, 10, 12, 18, 36]); r += 1
    for x, ok in [
        (["1", "1", "0", "-", "1", "non-split burst -> B now"], True),
        (["1", "1", "1", "0", "0", "mid sub of a split -> hold B, evict slot"], True),
        (["1", "1", "1", "1", "1", "final sub -> single B for the host burst"], True),
        (["0", "-", "-", "-", "0", "no drain fire -> slot stuck -> FIFO fills => wedge"], False),
    ]:
        _wp_row(ws, r, x, flag=(5, ok)); r += 1


# The K-map writer, minimiser and styles are the shared bin/kmaps machinery
# (tooling TASK-006 item 5); what stays here is pumice-specific content.



def build_arbiter_sheet(wb):
    if "K-maps arbiter" in wb.sheetnames:
        del wb["K-maps arbiter"]
    ws = wb.create_sheet("K-maps arbiter")
    for col, w in zip("ABCDEFGH", (26, 9, 9, 9, 9, 9, 9, 9)):
        ws.column_dimensions[col].width = w
    km = KmapWriter(ws)
    km.sheet_intro(
        "pumice_cmd_arbiter — decision K-maps (rtl/fub/pumice_cmd_arbiter.sv)",
        ["Each grid is computed from a python mirror of the exact RTL "
         "expression. Variables are the 1-bit conditions feeding the decision "
         "(counter==0 flags etc.). Gray order 00 01 11 10; >4 vars page into "
         "multiple grids.",
         "Healthy shapes are stated per map — a regression that opens an "
         "illegal cell is visible by inspection."])

    # 1. w_ref_safe (guards collapsed to one flag: guard0|guard1 nonzero)
    km.kmap(
        "w_ref_safe", "pumice_cmd_arbiter.sv (refresh pick gate)",
        "w_ref_safe = !w_any_active && !w_inflight_preact && (r_guard0=='0) && "
        "(r_guard1=='0) && !w_rfc_busy && !r_grant   [guards collapsed: "
        "guards_nz = |r_guard0 | |r_guard1]",
        [('any_active',
          '|r_bank_row_active[RK0]',
          'pumice_cmd_arbiter.sv:1052'),
         ('inflight_preact',
          'r_pick_valid && (r_do_act || r_do_pre)',
          'pumice_cmd_arbiter.sv:302'),
         ('guards_nz',
          "(r_guard0 != '0) || (r_guard1 != '0)",
          'pumice_cmd_arbiter.sv (guard stages)'),
         ('rfc_busy',
          'w_rfc_busy -- r_rfc_cnt != 0, reloaded on each fired REF',
          'pumice_cmd_arbiter.sv'),
         ('grant',
          'r_grant -- a REF was granted this cycle',
          'pumice_cmd_arbiter.sv')],
        lambda a, i, g, r, gr: ((not a) and (not i) and (not g) and (not r)
                                and (not gr)),
        "EXACTLY ONE 1-cell, at all-zeros (on the grant=0 page; the "
        "grant=1 page is all-zero because a REF already granted this cycle "
        "must not re-arm). Any additional 1 is a hole that lets REFab "
        "collide with an open/opening row or violate tRFC (the silicon "
        "row-corruption bug class).",
        relations=[
            ("guards_nz and inflight_preact overlap in meaning but not in "
             "value: a pick in flight sets a guard only from the NEXT cycle, "
             "so all four combinations occur.",
             None,
             "pumice_cmd_arbiter.sv (r_guard0/1 are registered off the pick)"),
        ],
        depends_only_on='The refresh pick is a WHOLE-CONTROLLER decision, so the axes are the only state that can block it: nothing in flight (any_active, inflight_preact), no bank guarded (guards_nz folds r_guard0|r_guard1 across all banks), tRFC not running, and no grant already outstanding. Per-bank identity is deliberately absent -- REFab touches every bank, so there is no bank to be selective about, and that is why the guard vectors are reduced to a single OR here.',
        rtl_sop='!any_active & !inflight_preact & !guards_nz & !rfc_busy & !grant')

    # 2. refresh branch action (multi-valued)
    km.kmap(
        "refresh-branch action (given refresh_req_i||refresh_drain_i)",
        "pumice_cmd_arbiter.sv (priority 2)",
        "if (any_active) { if (rfsh_pre_found) PRE else wait } "
        "else if (ref_safe) REF else wait",
        [('any_active',
          '|r_bank_row_active[RK0]',
          'pumice_cmd_arbiter.sv:1052'),
         ('rfsh_pre_found',
          'any j with r_bank_row_active[j] && r_bank_pre_ready[j] && !w_guarded[j]',
          'pumice_cmd_arbiter.sv:1054-1058'),
         ('ref_safe',
          'w_ref_safe -- see its own map above',
          'pumice_cmd_arbiter.sv (refresh pick gate)')],
        lambda a, f, s: ("PRE" if (a and f) else
                         ("REF" if ((not a) and s) else "wait")),
        "REF appears ONLY where any_active=0 AND ref_safe=1. PRE only where "
        "any_active=1 AND pre_found=1. Everything else waits (the branch "
        "never falls through to column/ACT picks).",
        values={},
        relations=[
            ("ref_safe => !any_active. w_ref_safe is literally ANDed with "
             "!w_any_active, so the two cannot both be 1 -- half this grid "
             "cannot occur.",
             lambda a, f, sfe: (not sfe) or (not a),
             "pumice_cmd_arbiter.sv (w_ref_safe = !w_any_active && ...)"),
            ("rfsh_pre_found => any_active. The search only sets it for a bank "
             "with r_bank_row_active[j] high, so 'a bank to precharge exists' "
             "implies 'a row is open'.",
             lambda a, f, sfe: (not f) or a,
             "pumice_cmd_arbiter.sv:1054-1058"),
        ],
        depends_only_on="Given the refresh request, the branch reads only whether work is in flight, whether a precharge is needed first, and whether the whole-controller safety gate is clear. The request itself is the map's precondition, not an axis; per-bank state is folded into rfsh_pre_found (a PRE is needed somewhere) and into ref_safe (map 1), which is why neither bank index nor timer values appear.")

    # 3. column masks (6 vars -> 4 pages)
    km.kmap(
        "rd_col_m[e]  (given rd_sch_valid_i[e] && rd_issue_ready)",
        "pumice_cmd_arbiter.sv (classify + direction guard)",
        "rd_col_m[e] = rhit && r_bank_rdwr_ready[rb] && w_tccd_fwd_ok && "
        "twtr_ok_i && rd_issue_ready_i && !dbl_issue && !col_guard   "
        "[rd_issue_ready_i factored out as the enabling condition; "
        "dbl_issue = (f_ap(rb) && w_col_inflight_bank[rb]) | "
        "w_rd_col_inflight_ent[e]; "
        "col_guard = r_ap_closing[rb] | w_ref_col_block[rb] | "
        "w_rd_turn_block | w_ap_col_guard[rb] | w_pre_col_guard[rb] | "
        "w_preact_bank_guard[rb]]",
        [('rhit',
          'r_bank_row_active[RK0][rb] && (row == r_bank_open_row[RK0][rb])',
          'pumice_cmd_arbiter.sv:562-563'),
         ('rdwr_ready',
          "r_bank_rdwr_ready[RK0][rb] = safe_rd_o = r_row_valid && (r_rcd=='0) && !r_ap_pending",
          'bank_timer.sv:135'),
         ('tccd_ok',
          'w_tccd_fwd_ok -- FORWARD tCCD at classify time, not the flopped tccd_ok_i',
          'pumice_cmd_arbiter.sv:420-432'),
         ('twtr_ok',
          'twtr_ok_i -- write-to-read turnaround, from mc_global_timers',
          'mc_global_timers.sv'),
         ('dbl_issue',
          '(f_ap(rb) && w_col_inflight_bank[rb]) | w_rd_col_inflight_ent[e]',
          'pumice_cmd_arbiter.sv:361-371,383-385'),
         ('col_guard',
          'r_ap_closing[rb] | w_ref_col_block[rb] | w_rd_turn_block | w_ap_col_guard[rb] | w_pre_col_guard[rb] | w_preact_bank_guard[rb]',
          'pumice_cmd_arbiter.sv:574-580')],
        lambda h, r, c, w, f, t: h and r and c and w and (not f) and (not t),
        "1s ONLY on the page [dbl_issue=0, col_guard=0], single all-ones "
        "cell. A 1 anywhere on a col_guard=1 page would mean a RD issued "
        "through a turnaround/AP/precharge guard -- the class that produced "
        "the 471/471 concurrent-soak corruption (a RD into a write burst's "
        "DQ occupancy on a stale flopped twtr_ok).",
        relations=[
            ("rhit and rdwr_ready both require an open row but neither implies "
             "the other: a hit can be pending tRCD (rdwr_ready=0), and a ready "
             "bank can hold the WRONG row (rhit=0). All four occur.",
             None, "pumice_cmd_arbiter.sv:562-565 + bank_timer.sv:135"),
        ],
        depends_only_on="Entry validity and rd_issue_ready are the precondition, so they are not axes. Everything else the column decision reads is on an axis, with two deliberate folds named in the expression: dbl_issue collapses the two double-issue sources (same-bank AP in flight, same-entry column in flight) and col_guard collapses the six per-bank column blockers. The entry index e and bank rb do not appear because every term is already evaluated for THIS entry's bank -- the map is one entry's slice, and the fold is where the bank-specific part lives.",
        rtl_sop='rhit & rdwr_ready & tccd_ok & twtr_ok & !dbl_issue & !col_guard')
    km.kmap(
        "wr_col_m[e]  (given wr_sch_valid_i[e] && wr_commit_ready)",
        "pumice_cmd_arbiter.sv (classify + direction guard)",
        "wr_col_m[e] = whit && r_bank_rdwr_ready[wb] && w_tccd_fwd_ok && "
        "trtw_ok_i && wr_commit_ready_i && !dbl_issue && !col_guard   "
        "[wr_commit_ready_i factored out; dbl_issue = (f_ap(wb) && "
        "w_col_inflight_bank[wb]) | w_wr_col_inflight_ent[e]; "
        "col_guard = r_ap_closing[wb] | w_ref_col_block[wb] | "
        "w_wr_turn_block | w_ap_col_guard[wb] | w_pre_col_guard[wb] | "
        "w_preact_bank_guard[wb]]",
        ["whit", "rdwr_ready", "tccd_ok", "trtw_ok",
         "dbl_issue", "col_guard"],
        lambda h, r, c, t, f, b: h and r and c and t and (not f) and (not b),
        "Exact mirror of rd_col_m with the write-side turnaround (trtw) and "
        "commit-ready: 1s only on [dbl_issue=0, col_guard=0].",
        relations=[
            ("dbl_issue and col_guard are independent: the first is "
             "double-issue prevention for THIS entry/bank, the second folds "
             "turnaround, AP and precharge guards. Either can hold alone.",
             None, "pumice_cmd_arbiter.sv:581-587"),
        ],
        depends_only_on="The read map's argument, mirrored: entry validity and wr_commit_ready are the precondition; dbl_issue and col_guard fold the same two families for the write bank wb; the turnaround axis is trtw_ok rather than twtr_ok because a write following a read is the opposite crossing. Nothing outside these can block a write column, which is what makes the six axes sufficient.",
        rtl_sop='whit & rdwr_ready & tccd_ok & trtw_ok & !dbl_issue & !col_guard')
    km.kmap(
        "w_rd_turn_block / w_wr_turn_block",
        "pumice_cmd_arbiter.sv (direction-turnaround guard)",
        "w_rd_turn_block = r_wrfire0 || r_wrfire1 ; "
        "w_wr_turn_block = r_rdfire0 || r_rdfire1   (fire-shift of the "
        "OPPOSITE direction; covers the 2 cycles until the flopped "
        "twtr/trtw ok reflects the fired column)",
        ["oppfire0", "oppfire1"],
        lambda f0, f1: f0 or f1,
        "Zero ONLY at (0,0). The guard is direction-CROSSED: a fired WR "
        "blocks RD picks and vice versa; same-direction pacing stays with "
        "tCCD. If either 1-cell reads 0, the turnaround hole is back.",
        relations=[
            ("The two fire flags are consecutive pipeline stages of the same "
             "event, so all four combinations occur as a fired column walks "
             "through: 01 means 'fired last cycle', 11 'two back to back'.",
             None, "pumice_cmd_arbiter.sv (r_wrfire0/r_wrfire1)"),
        ],
        depends_only_on="A pure function of the OPPOSITE direction's two-deep fire shift and nothing else. It exists precisely because the flopped twtr/trtw ok bits lag the column they describe by two cycles, so no timer value belongs on an axis -- the shift register IS the state, and the map's point is that the block depends on nothing further.",
        rtl_sop='oppfire0 | oppfire1')

    # 4. activate masks (6 vars)
    km.kmap(
        "rd_act_m[e] / wr_act_m[e]  (given sch_valid[e])",
        "pumice_cmd_arbiter.sv (classify + tRFC gate)",
        "rd_act_m[e] = !r_bank_row_active[rb] && !w_guarded[rb] && "
        "r_bank_act_ready[rb] && w_act_classify_gate && !w_rfc_busy   "
        "[w_act_classify_gate folds tfaw_ok_i && trrd_ok_i; r_bank_act_ready "
        "samples the ADVISORY lookahead twin (bank_act_ready_la_i), the live "
        "set being enforced at the final stage -- see w_out_ready. "
        "wr_act_m[e] is the same with wb for rb]",
        ["row_active", "guarded", "act_ready", "tfaw_ok",
         "trrd_ok", "rfc_busy"],
        lambda ra, g, ar, tf, tr, rb:
            (not ra) and (not g) and ar and tf and tr and (not rb),
        "1s ONLY on the page [trrd_ok=1, rfc_busy=0], single cell "
        "(row_active=0, guarded=0, act_ready=1, tfaw_ok=1). ANY 1 on an "
        "rfc_busy=1 page = ACT during refresh recovery — the silicon "
        "row-corruption bug the tRFC counter closes. "
        "VERDICT DIFFERS IS EXPECTED AND THE TERM STAYS: the derived cover "
        "drops !row_active because the relation below proves act_ready "
        "already implies it (safe_act_o is ANDed with !r_row_valid, "
        "bank_timer.sv:133), so half the grid is unreachable and the literal "
        "is free. The arbiter re-states it rather than relying on another "
        "module's internal invariant -- if bank_timer ever reported ready "
        "with a row open, this AND is what still blocks the ACT. Redundant "
        "by derivation, deliberate by design; not a defect.",
        relations=[
            ("act_ready => !row_active. bank_act_ready is safe_act_o, which is "
             "ANDed with !r_row_valid -- a bank with a row open never reports "
             "itself ready to activate. Half the grid cannot occur.",
             lambda ra, g, ar, tf, tr, rb: (not ar) or (not ra),
             "bank_timer.sv:133 (safe_act_o = !r_row_valid && ...)"),
        ],
        depends_only_on="Entry validity is the precondition. The activation decision reads the bank's own row/guard/ready state plus the two global JEDEC windows, and w_act_classify_gate is split back onto its two axes (tfaw_ok, trrd_ok) so the fold cannot hide one of them. Note act_ready here is the ADVISORY lookahead twin: the live bank readiness is enforced later at the output register (map 9), which is why this map can be sufficient without a live timer axis.",
        rtl_sop='!row_active & !guarded & act_ready & tfaw_ok & trrd_ok & !rfc_busy')

    # 5. precharge masks (4 vars, clean single grid)
    km.kmap(
        "rd_pre_m[e] / wr_pre_m[e]  (given sch_valid[e])",
        "pumice_cmd_arbiter.sv (classify)",
        "rd_pre_m[e] = r_bank_row_active[rb] && !w_guarded[rb] && !rhit && "
        "r_bank_pre_ready[rb]   [wr_pre_m[e] is the same with wb/whit]",
        ["row_active", "guarded", "hit", "pre_ready"],
        lambda ra, g, h, p: ra and (not g) and (not h) and p,
        "Single 1-cell at (1,0,0,1): only an open bank on the WRONG row, "
        "un-guarded and tRAS/tRTP/tWR-clear, may precharge. A 1 with "
        "guarded=1 = the registered-readiness staleness hazard. "
        "VERDICT DIFFERS IS EXPECTED AND THE TERM STAYS: the derived cover "
        "drops row_active because the relations below prove BOTH hit and "
        "pre_ready already imply it (safe_pre_o is ANDed with r_row_valid), "
        "leaving the literal free. It is kept for the same reason as the "
        "activate map: the arbiter does not lean on the bank timer's "
        "internal invariant to avoid precharging a closed bank. Redundant "
        "by derivation, deliberate by design; not a defect.",
        relations=[
            ("hit => row_active. A row HIT is defined as 'this bank has a row "
             "open AND it is the requested one', so a hit with no open row is "
             "not a state the hardware can be in -- it is a contradiction in "
             "the term itself, not a case the logic happens to avoid.",
             lambda ra, g, h, p: (not h) or ra,
             "pumice_cmd_arbiter.sv:562-565 (rhit/whit = r_bank_row_active[b] && row==open_row)"),
            ("pre_ready => row_active. safe_pre_o is ANDed with r_row_valid, "
             "so tRAS/tRTP/tWR clearance is only ever reported for a bank that "
             "has a row to precharge.",
             lambda ra, g, h, p: (not p) or ra,
             "bank_timer.sv:138 (safe_pre_o = r_row_valid && (r_ras=='0) && (r_preblk=='0) && !r_ap_pending)"),
        ],
        depends_only_on="Entry validity is the precondition. A precharge is decided entirely by this bank's row state, its guard, whether the request hits the open row, and the bank's PRE readiness -- no global window applies, since tRP and tRAS are enforced inside the bank timer and surface through pre_ready.",
        rtl_sop='row_active & !guarded & !hit & pre_ready')

    # 6. per-bank guard
    km.kmap(
        "w_guarded[b]",
        "pumice_cmd_arbiter.sv (guard fold)",
        "w_guarded[b] = r_guard0[b] | r_guard1[b] | w_prepick_guard[b] | "
        "w_col_inflight_guard[b] | w_if_preact_out[b] | w_if_col_out[b]   "
        "[guards_nz = w_prepick_guard[b] | w_col_inflight_guard[b]; "
        "bank_match = w_if_preact_out[b] | w_if_col_out[b], the in-flight "
        "shadow's OUT stage -- each is (inflight_class ? 1<<r_bank : 0), so "
        "their OR is the old ((preact||col) && r_bank==b) term by construction]",
        [('guard0',
          'r_guard0[b] / r_guard1[b] -- the two registered guard stages a pick walks through',
          'pumice_cmd_arbiter.sv (guard fold)'),
         ('guard1',
          'r_guard0[b] / r_guard1[b] -- the two registered guard stages a pick walks through',
          'pumice_cmd_arbiter.sv (guard fold)'),
         ('pick_guards_nz',
          'w_prepick_guard[b] | w_col_inflight_guard[b]',
          'pumice_cmd_arbiter.sv:346-350'),
         ('inflight_rowop_or_col',
          'w_inflight_preact || w_inflight_col',
          'pumice_cmd_arbiter.sv:300-302'),
         ('bank_match',
          'r_bank == b -- the in-flight pick targets THIS bank',
          'pumice_cmd_arbiter.sv')],
        lambda g0, g1, pg, i, m: g0 or g1 or pg or (i and m),
        "Zero ONLY when both guard stages are clear AND no in-flight "
        "row-affecting/column op targets this bank. Columns are included "
        "(tRTP/tWR registration lag) — if the (0,0,1,1) cell ever reads 0, "
        "the column-guard extension was lost.",
        relations=[
            ("The guard stages are a shift register, so guard0/guard1 take all "
             "four combinations as a pick moves through; bank_match is an "
             "address compare independent of all of them.",
             None, "pumice_cmd_arbiter.sv (guard fold)"),
        ],
        depends_only_on="The guard fold for one bank is the OR of every source that can guard it, and the axes enumerate all of them: the two registered guard vectors, the pick-stage guards (pick_guards_nz folds prepick and column-inflight), and the in-flight shadow's OUT stage. bank_match is the OR of the two out-stage one-hots, each built as (inflight_class ? 1<<r_bank : 0), so their OR is the old ((preact||col) && r_bank==b) term BY CONSTRUCTION -- which is why the bank index itself need not be an axis.",
        rtl_sop='guard0 | guard1 | pick_guards_nz | inflight_rowop_or_col & bank_match')

    # 7. output stage
    km.kmap(
        "w_out_ready / w_fire_out",
        "pumice_cmd_arbiter.sv (output register)",
        "w_out_ready = !r_pick_valid || cmd_ready_i || w_out_reject ; "
        "w_fire_out = r_pick_valid && cmd_ready_i && w_out_safe   "
        "[w_out_safe = the LIVE bank readiness for the op in the output "
        "register; w_out_reject = r_pick_valid && !w_out_safe. A rejected "
        "pick is DROPPED, not held -- holding freezes w_out_ready and "
        "head-of-line blocks the pipeline. cmd_ready is folded to "
        "(cmd_ready_i && w_out_safe) for this map's axes]",
        ["pick_valid", "cmd_ready"],
        lambda p, c: ("rdy+fire" if (p and c) else
                      ("rdy" if not p else "hold")),
        "hold ONLY at (1,0) — a full cmd FIFO holds the decision; "
        "fire ONLY at (1,1). Guards/commits/grants strobe on fire alone.",
        values={},
        relations=[
            ("pick_valid is internal; cmd_ready_i belongs to the downstream "
             "FIFO. Nothing couples them, so all four occur -- which is what "
             "makes the pick pipeline latency rather than a rate limit.",
             None, "pumice_cmd_arbiter.sv (output register)"),
        ],
        depends_only_on="The output register's handshake depends only on whether a pick is held and whether the consumer can take it. The live safety re-check is folded INTO the cmd_ready axis (cmd_ready && w_out_safe) rather than given its own axis, because a rejected pick is dropped rather than held -- so safety changes which of the two outcomes occurs, not whether the slot frees. That fold is the whole subtlety of this map and is stated in the expression.")

    # 8. priority order table
    km.table(
        "pick priority (strict, first match wins)",
        "pumice_cmd_arbiter.sv (always_comb pick)",
        ["#", "condition", "action", "note"],
        [(1, "!init_done_i && init_cmd_valid_i", "forward init op",
          "MRS/PRE/REF from init_sequencer verbatim"),
         (2, "refresh_req_i || refresh_drain_i", "refresh branch",
          "see refresh-branch K-map; never falls through while pending"),
         (3, "rd_col_f", "RD/RDA row-hit", "read priority over write"),
         (4, "wr_col_f", "WR/WRA row-hit", ""),
         (5, "rd_act_f", "ACT for oldest pending read", "bank-parallel"),
         (6, "wr_act_f", "ACT for oldest pending write", ""),
         (7, "rd_pre_f", "PRE wrong-row bank (read)", ""),
         (8, "wr_pre_f", "PRE wrong-row bank (write)", "")],
        note="Strict if/else cascade — exactly one action per cycle; refresh "
             "starves columns by design while req is high (liveness relies "
             "on tREFI >> refresh service time).")

    # 9. tRFC counter rule
    km.table(
        "r_rfc_cnt next-value", "pumice_cmd_arbiter.sv (tRFC counter)",
        ["w_fire_out && r_grant (REF fired)", "r_rfc_cnt != 0", "next"],
        [("1", "x", "t_rfc_i (load)"),
         ("0", "1", "r_rfc_cnt - 1"),
         ("0", "0", "0 (idle)")],
        note="w_rfc_busy = (r_rfc_cnt != 0). Load wins over decrement; "
             "blocks ACT picks and further REFs (drain REFs are tRFC-spaced).")
    return ws


def build_bank_timer_sheet(wb):
    if "K-maps bank timer" in wb.sheetnames:
        del wb["K-maps bank timer"]
    ws = wb.create_sheet("K-maps bank timer")
    for col, w in zip("ABCDEFGH", (26, 9, 9, 9, 9, 9, 9, 9)):
        ws.column_dimensions[col].width = w
    km = KmapWriter(ws)
    km.sheet_intro(
        "bank_timer — safe-signal K-maps (rtl/fub/bank_timer.sv)",
        ["Flags: rv=r_row_valid, ap=r_ap_pending, X0=(timer X == 0). "
         "safe_* are pure combinational ANDs over these — one register stage "
         "(the counters) behind, which is why the arbiter carries the 2-cycle "
         "guard."])

    km.kmap(
        "safe_act_o", "bank_timer.sv:133",
        "safe_act = !r_row_valid && (r_rp == 0) && (r_rc == 0)",
        ["row_valid", "rp==0", "rc==0"],
        lambda rv, rp0, rc0: (not rv) and rp0 and rc0,
        "Single 1-cell at (0,1,1): closed row, tRP and tRC elapsed. Any 1 "
        "with row_valid=1 would re-ACT an open bank.",
        relations=[
            ("tRP counting => row closed. The PRE edge loads tRP and clears "
             "row_valid together, so (row_valid=1, rp!=0) cannot occur.",
             lambda rv, rp0, rc0: rp0 or (not rv),
             "bank_timer.sv:106 + :120-123"),
        ],
        depends_only_on="One bank's activate safety is exactly: no row open, tRP elapsed, tRC elapsed. No other bank and no global window appears because tFAW and tRRD are enforced by the arbiter across banks (map 6), not by the per-bank timer -- the division of labour is what makes three axes sufficient here.",
        rtl_sop='!row_valid & rp==0 & rc==0')
    km.kmap(
        "safe_rd_o / safe_wr_o", "bank_timer.sv:135-136",
        "safe_rd = safe_wr = r_row_valid && (r_rcd == 0) && !r_ap_pending",
        ["row_valid", "rcd==0", "ap_pending"],
        lambda rv, rcd0, ap: rv and rcd0 and (not ap),
        "Single 1-cell at (1,1,0). ap_pending=1 must kill columns — the row "
        "is committed to auto-close.",
        relations=[
            ("tRCD counting => row open. The ACT edge loads tRCD and sets "
             "row_valid together, so (row_valid=0, rcd!=0) cannot occur.",
             lambda rv, rcd0, ap: rcd0 or rv,
             "bank_timer.sv:96 + :116"),
        ],
        depends_only_on='A column is safe exactly when the row is open, tRCD has elapsed, and no auto-precharge is pending on the bank. Reads and writes share one expression because the direction-dependent windows (tWTR, tRTW, tCCD) are global and live in the arbiter, not in the bank timer.',
        rtl_sop='row_valid & rcd==0 & !ap_pending')
    km.kmap(
        "safe_pre_o", "bank_timer.sv:138",
        "safe_pre = r_row_valid && (r_ras == 0) && (r_preblk == 0) && "
        "!r_ap_pending",
        ["row_valid", "ras==0", "preblk==0", "ap_pending"],
        lambda rv, ras0, pb0, ap: rv and ras0 and pb0 and (not ap),
        "Single 1-cell at (1,1,1,0): tRAS AND tRTP/tWR both elapsed, no "
        "auto-PRE in flight. preblk covers the read-to-PRE / write-recovery "
        "window the arbiter cannot see per-command.",
        relations=[
            ("tRAS counting => row open. tRAS loads on the ACT edge that sets "
             "row_valid, so (row_valid=0, ras!=0) cannot occur.",
             lambda rv, ras0, pb0, ap: ras0 or rv,
             "bank_timer.sv (set_act_i -> r_ras) + :116"),
        ],
        depends_only_on='Precharge safety is the row being open, tRAS elapsed, the read-to-PRE / write-recovery window elapsed (preblk, which covers tRTP and tWR together), and no auto-precharge already committed. preblk is a single axis on purpose: the arbiter cannot see per-command which of tRTP or tWR applies, so the timer merges them and that merge is the axis.',
        rtl_sop='row_valid & ras==0 & preblk==0 & !ap_pending')
    km.kmap(
        "w_ap_fire (internal auto-precharge)", "bank_timer.sv:88",
        "w_ap_fire = r_ap_pending && (r_preblk == 0) && (r_ras == 0)",
        ["ap_pending", "preblk==0", "ras==0"],
        lambda ap, pb0, ras0: ap and pb0 and ras0,
        "Single 1-cell at (1,1,1). Fires exactly once: it clears ap_pending "
        "and row_valid and loads tRP the same edge.",
        relations=[
            ("ap_pending is set by an AP column while the two timers run from "
             "the ACT and column edges, so a pending auto-precharge can sit "
             "through any combination of them. That is the flag's purpose.",
             None, "bank_timer.sv:88 + :115-127"),
        ],
        depends_only_on="The internal auto-precharge fires on the bank's own committed flag plus the two windows that gate any precharge. row_valid is deliberately NOT an axis: ap_pending can only have been set by a column to an open row, so it implies row_valid, and adding it would introduce cells that cannot occur.",
        rtl_sop='ap_pending & preblk==0 & ras==0')
    km.kmap(
        "state_o (observability only)", "bank_timer.sv:144-147",
        "rv ? (rcd_nz ? ACTIVATING : ACTIVE) : (rp_nz ? PRECHARGING : IDLE)",
        ["row_valid", "rcd_nz", "rp_nz"],
        lambda rv, rcd, rp: ("ACTIVATING" if (rv and rcd) else
                             "ACTIVE" if rv else
                             "PRECHG" if rp else "IDLE"),
        "Pure decode of the flags; no downstream logic may depend on it.",
        values={},
        relations=[
            ("rcd_nz => row_valid. The ACT edge loads tRCD and sets row_valid "
             "together, and nothing else loads tRCD, so a bank counting tRCD "
             "always has its row marked open.",
             lambda rv, rcd, rp: (not rcd) or rv,
             "bank_timer.sv:96 (set_act_i -> r_rcd) + :116 (r_row_valid <= 1)"),
            ("rp_nz => !row_valid. The PRE edge (explicit or auto) loads tRP "
             "and clears row_valid together.",
             lambda rv, rcd, rp: (not rp) or (not rv),
             "bank_timer.sv:106 (set_pre_i||w_ap_fire -> r_rp) + :120-123 (r_row_valid <= 0)"),
            ("Therefore rcd_nz and rp_nz are MUTUALLY EXCLUSIVE -- a bank "
             "cannot be inside tRCD and tRP at once. That single relation "
             "removes a quarter of this grid; drawing 0s there would assert "
             "the decode had been checked in a state the timers forbid.",
             lambda rv, rcd, rp: not (rcd and rp),
             "bank_timer.sv:96,106,116,120-123"),
        ],
        depends_only_on='The reported state is a pure decode of the row-valid flag and whether the two transition timers are still counting. It is observability only -- nothing in the controller consumes it -- so no input that affects BEHAVIOUR belongs on an axis.')
    km.table(
        "row_valid / ap_pending next-state priority", "bank_timer.sv:115-127",
        ["set_act", "set_pre", "w_ap_fire", "set_rd||set_wr",
         "row_valid'", "ap_pending'"],
        [("1", "x", "x", "x", "1 (row=row_i)", "0"),
         ("0", "1", "x", "x", "0", "0"),
         ("0", "0", "1", "x", "0", "0"),
         ("0", "0", "0", "1", "unchanged", "set_ap_i"),
         ("0", "0", "0", "0", "unchanged", "unchanged")],
        note="Strict priority ACT > PRE > auto-PRE > column. The arbiter "
             "never issues ACT and PRE to one bank in one cycle "
             "(single-issue), so rows 1-2 cannot conflict in practice.")
    return ws


def build_refresh_sheet(wb):
    if "K-maps refresh+top" in wb.sheetnames:
        del wb["K-maps refresh+top"]
    ws = wb.create_sheet("K-maps refresh+top")
    for col, w in zip("ABCDEFGH", (26, 9, 9, 9, 9, 9, 9, 9)):
        ws.column_dimensions[col].width = w
    km = KmapWriter(ws)
    km.sheet_intro(
        "refresh_ctrl + scheduler top — K-maps (rtl/fub/refresh_ctrl.sv, "
        "rtl/macro/pumice_scheduler_plane.sv)",
        ["Flags: pend_nz=(r_pending>0), rem_nz=(r_burst_remaining>0), "
         "expired=(r_refi_cnt==0)."])

    km.kmap(
        "w_grant_accept", "refresh_ctrl.sv:79",
        "w_grant_accept = refresh_grant_i && (r_pending > 0)",
        ["grant", "pend_nz"],
        lambda g, p: g and p,
        "Single 1-cell at (1,1): a grant with nothing pending is swallowed "
        "(the accumulator never goes negative).",
        relations=[
            ("grant does NOT imply pend_nz. An EARLY grant -- the scheduler "
             "pulsing while pending is zero -- is an explicitly handled case "
             "(w_grant_early), so the (1,0) cell is reachable and must read 0, "
             "not X. Checked, and genuinely independent.",
             None, "refresh_ctrl.sv:133-134"),
        ],
        depends_only_on='Accepting a refresh grant depends only on the grant arriving and there being a refresh still owed. The burst counter does not appear because it is loaded, not tested, at this edge.',
        rtl_sop='grant & pend_nz')
    km.kmap(
        "refresh_drain_active", "refresh_ctrl.sv:126",
        "w_drain_active = (r_burst_remaining > 0) && (r_pending > 0) && "
        "refresh_req_o",
        ["rem_nz", "pend_nz", "req_o"],
        lambda r, p, q: r and p and q,
        "Single 1-cell at (1,1,1): holding the arbiter in the refresh branch "
        "requires quota AND owed refreshes AND the REGISTERED request. The "
        "req_o term is not redundant -- a postponed backlog withholds req_o "
        "while pending is non-zero, and without this term the drain window "
        "would open anyway and defeat the postpone credit.",
        relations=[
            ("req_o does NOT follow pend_nz: a postponed backlog withholds the "
             "registered request while pending is non-zero. That is exactly "
             "why the term is in the equation, so all combinations occur.",
             None, "refresh_ctrl.sv:186-192"),
        ],
        depends_only_on='Drain is active exactly while the burst has commands left, refreshes are still owed, and the request line is up. tREFI does not appear: it sets r_pending elsewhere, and this map is about draining what is already owed.',
        rtl_sop='rem_nz & pend_nz & req_o')
    km.table(
        "r_pending next-value", "refresh_ctrl.sv:98-108",
        ["enable && expired", "w_grant_accept", "next"],
        [("1", "0", "min(pending+1, 8)  (postpone cap)"),
         ("0", "1", "pending-1"),
         ("1", "1", "pending (net zero)"),
         ("0", "0", "pending")],
        note="refresh_req_o (registered) = pending>0. Saturation at 8 = a "
             "JEDEC retention violation looming — the arbiter must be "
             "serving REFs.")
    km.kmap(
        "busy_o", "pumice_scheduler_plane.sv",
        "busy = !init_done || refresh_req || w_cmd_rd_valid || "
        "(|w_bank_row_active[0])",
        ["init_done", "refresh_req", "cmd_rd_valid", "any_row_active"],
        lambda i, r, v, a: (not i) or r or v or a,
        "Zero ONLY at (1,0,0,0): init complete, no refresh owed, cmd FIFO "
        "empty, all rows closed. 15 of 16 cells are 1 — busy is the "
        "OR-reduce of everything in flight.",
        relations=[
            ("cmd_rd_valid is the command FIFO's read-valid and is not gated "
             "on init_done, and any_row_active is a registered image, so all "
             "sixteen combinations are reachable.",
             None, "pumice_scheduler_plane.sv:529,576"),
        ],
        depends_only_on='Busy is the OR of every reason the controller cannot be considered idle: init incomplete, a refresh outstanding, a command still in the read path, or any row left open. The bank index is folded into any_row_active because busy is a whole-controller output -- WHICH bank is open cannot change the answer.',
        rtl_sop='!init_done | refresh_req | cmd_rd_valid | any_row_active')
    return ws




# ===========================================================================
# pumice TASK-063: BANK_PICK on the head-record CAM store, and the per-AXI-ID
# read return ring. Common-ip RTL (mc_cmd_arb_bank, mc_rd_return_ring_id),
# cited through the live CITES registry above; every map below is a python
# mirror of the quoted RTL, checked by check_kmap_rtl_sync.py.
# ===========================================================================
from kmaps.writer import contract_sheet, new_kmap_sheet  # noqa: E402

ARB_S = "mc_cmd_arb_bank.sv"
RID_S = "mc_rd_return_ring_id.sv"

BANK_PICK_CONTRACT = [
    ("lookup lanes (CAM_LOOKUP)", "rd_lu_i / wr_lu_i [MC_LU_ROW_HIT][b]", "mc_head_rec_t",
     "in", "mc_bank_head_records (store)",
     "Per bank, the OLDEST candidate whose row is the registered open row, ranked on the held "
     "per-slot hit; vld only if still a hit against this cycle's row image (hr.vld &= hr.hit). "
     "Exact with HEAD_EXACT; one cycle lagged otherwise (the popped slot is left out, A/B select).",
     "lane.vld => the entry is a candidate of bank b and lane.hit == 1",
     "pumice TASK-063 (was HEAD_HIT_REC); tweak 1 (lagged lane excludes the pop), tweak 3"),
    ("lookup lanes (CAM_LOOKUP)", "w_cand[p] / w_cand_lu[p]", "rec / 1", "int", "mc_cmd_arb_bank stage 0",
     "The pair's candidate: head (rec1), head2 in the pop shadow (rec2), or the lane when the "
     "head is no row hit and not age-exceeded. The cycle after a lane column on a lagged store: "
     "the lane again, else the head -- never head2.",
     "see the 'K-maps CAM_LOOKUP' sheet: rec2 only under r_shadow && !r_shadow_lu",
     "tweak 1: was 'no candidate' after a lane fire -> a column every other cycle (multigen 0.83x)"),
    ("lookup lanes (CAM_LOOKUP)", "r_shadow / r_shadow_lu", "NPAIR", "int", "mc_cmd_arb_bank",
     "One-hot: the pair whose column fired last cycle (r_shadow), and whether that column came "
     "from a lane (r_shadow_lu). Both constant 0 with EXACT_REC (the records already moved on).",
     "r_shadow_lu[p] => r_shadow[p] (same fire, same one-hot)", ""),
    ("DIR_ADAPT ports", "dir_adapt_en_i", "1", "in", "CSR SCHED_DIR_ADAPT.en (reset 1)",
     "1 = the adaptive switch decides w_xdir_ok and the turn; 0 = the column-pending rule as before.",
     "w_adapt_on == dir_adapt_en_i", "mutant en=0: flip test 91 turns, FAILS"),
    ("DIR_ADAPT ports", "dir_idle_i", "8", "in", "CSR SCHED_DIR_ADAPT.idle (reset 32)",
     "Own-column drought before the owner counts as stalled; the threshold is max(idle, the "
     "turnaround the switch would cost: tWTR leaving writes, tRTW leaving reads).",
     "r_stalled <= r_cur_idle >= max(dir_idle_i, r_dir ? dir_t_wtr_i : dir_t_rtw_i)", ""),
    ("DIR_ADAPT ports", "dir_starve_i", "12", "in", "CSR SCHED_DIR_STARVE.starve (reset 128)",
     "Cycles the other side may wait with live heads and no column of its own; 0 = off.",
     "r_starved <= starve != 0 && r_oth_wait >= starve", "store age_exceed deliberately NOT a term (58 turns)"),
    ("DIR_ADAPT ports", "dir_wr_hi_i / dir_wr_lo_i", "6 / 6", "in", "CSR SCHED_DIR_ADAPT.wr_hi/wr_lo (reset 0 / 4)",
     "Write depth (valid head + head2 write records over all banks) that forces / releases the "
     "write drain; wr_hi 0 = off.", "r_drain set at depth >= hi, cleared at depth <= lo or hi == 0",
     "wr_hi 12 measured: multigen 0.85x -> reset 0"),
    ("DIR_ADAPT ports", "dir_close_i / dir_close_excl_i", "4 / 1", "in", "CSR SCHED_DIR_ADAPT.close/close_excl (reset 0 / 0)",
     "Own-column drought after which the owner may PRE a row the other side's head hits; excl = "
     "only while the owner has no column request in any bank.",
     "close 0 => r_own_blk == 1 from the second cycle out of reset", "the 64-column-run fix; excl (T2) rejected"),
    ("DIR_ADAPT internals", "w_adapt_go", "1", "int", "mc_cmd_arb_bank g_dir_adapt",
     "The other direction may take the bus: it has live heads AND the owner is dry, stalled, the "
     "other side starves, or the write-pressure / batch-cap term holds.",
     "see 'K-maps BANK_PICK': identical to its derived minimal cover", ""),
    ("DIR_ADAPT internals", "w_own_blk", "1", "int", "mc_cmd_arb_bank g_dir_adapt",
     "The owner is blocked: it may close the other direction's open row (lifts the precharge "
     "courtesy at stage 1 for pairs of the owning direction).",
     "w_own_blk => dir_adapt_en_i && w_cur_live", ""),
]

RING_ID_CONTRACT = [
    ("allocate", "alloc_valid_i / alloc_ready_o / alloc_ticket_o", "1/1/TW", "in/out/out", "mc_rd_intake / ring",
     "One ticket per admitted read, in AR order at the tail; alloc_meta_i ({agg,last,src,len,id}) "
     "is stored with it. Ready = not full and the tail is not pinned by a shadow's source.",
     "r_pnew[tail] set at the allocation, cleared the next cycle", ""),
    ("release state", "r_pend / r_pred / r_pred_vld", "DEPTH / TW / DEPTH", "int", "ring",
     "Pending = allocated, not yet chosen. Predecessor = the youngest older same-id slot still "
     "pending when the slot was allocated, recorded the cycle after; cleared by the registered "
     "broadcast when that slot is chosen.",
     "a slot is never chosen while its predecessor is pending (assert, line 426)", "round 5/6"),
    ("data", "w_rdy[i]", "1", "int", "ring",
     "Data complete: r_ready (last beat landed) OR the last beat being written THIS cycle; a "
     "shadow reads its source's r_ready.", "a ticket's last beat lands once per allocation",
     "round 7: data-complete at write (in-flight cell 0.84 -> pass)"),
    ("choice", "w_elig / w_sel_oh / w_take", "DEPTH / DEPTH / 1", "int", "ring",
     "Eligible = pending, complete, not newly allocated, predecessor released. Choice = the "
     "lowest eligible slot at or after the head, else the lowest overall (oldest in ring order). "
     "Loaded when nothing is being fetched or the current fetch finishes.",
     "w_take => w_sel_vld; fin => r_fvld", ""),
    ("drain", "drain_valid_o / drain_meta_o / drain_last_o", "1 / META_W / 1", "out", "ring skid",
     "Beats of one sub-read leave contiguously; sub-reads of different ids may interleave on R; "
     "per-id order exact. drain_meta_o carries the R framing to mc_rd_intake (RD_PER_ID).",
     "no beat of slot j between two beats of slot i", "R contract: Micro Architect ruling, round 6/7"),
    ("free", "w_head_adv", "1", "int", "ring",
     "The head advances over a slot whose last beat has drained (r_done), or in the very cycle "
     "the head's own last beat drains; occupancy head..tail gates allocation.",
     "slots free out of order; the head only moves over done slots", "round 7: same-cycle head free"),
]


def build_bank_pick_sheets(wb):
    contract_sheet(
        wb, "BANK_PICK contract",
        "mc_cmd_arb_bank (BANK_PICK) -- CAM_LOOKUP lanes and the DIR_ADAPT switch (pumice TASK-063)",
        "Interface and internal-term contracts for the two TASK-063 additions to BANK_PICK on the "
        "head-record CAM store. Decision logic: sheets 'K-maps BANK_PICK' and 'K-maps CAM_LOOKUP'. "
        "Every row is checkable against common-ip/rtl/fub/mc_cmd_arb_bank.sv.",
        BANK_PICK_CONTRACT)

    km = new_kmap_sheet(wb, "K-maps BANK_PICK")
    km.sheet_intro(
        "mc_cmd_arb_bank DIR_ADAPT -- the adaptive read/write switch (common-ip/rtl/fub/mc_cmd_arb_bank.sv)",
        ["Computed from a python mirror of the quoted RTL (g_dir_adapt and the direction "
         "next-state block); every axis is a flop or a registered compare whose equation and "
         "file:line are listed. Built only with DIR_ADAPT = 1 (pumice HEAD_REC_STORE builds).",
         "r_dir = 0 reads, 1 writes. 'own' = the direction holding the bus, 'other' = the one "
         "waiting."])

    km.kmap(
        "w_adapt_go", "mc_cmd_arb_bank.sv:2301-2304",
        "w_adapt_go = w_oth_live && (!w_cur_live || r_stalled || r_starved || "
        "(!r_dir && r_drain && !r_rd_turn) || (r_dir && !r_drain && w_dir_batch_done))   "
        "[press folds the last two terms, r_rd_turn included; its own map follows]",
        [("oth_live", "w_oth_live = r_dir ? w_rd_live : w_wr_live (any valid head record of the waiting side)",
          "mc_cmd_arb_bank.sv:2242"),
         ("cur_live", "w_cur_live = r_dir ? w_wr_live : w_rd_live (any valid head record of the owner)",
          "mc_cmd_arb_bank.sv:2241"),
         ("r_stalled", "r_stalled <= (r_cur_idle >= w_thr); w_thr = max(dir_idle_i, r_dir ? dir_t_wtr_i : dir_t_rtw_i); "
          "r_cur_idle cleared on a turn or an own-direction column",
          "mc_cmd_arb_bank.sv:2287, :2245-2246, :2264"),
         ("r_starved", "r_starved <= (dir_starve_i != 0) && (r_oth_wait >= dir_starve_i); r_oth_wait cleared "
          "on a turn, when the other side is dry, or on its own column", "mc_cmd_arb_bank.sv:2289, :2267"),
         ("press", "(!r_dir && r_drain && !r_rd_turn) || (r_dir && !r_drain && w_dir_batch_done)", "mc_cmd_arb_bank.sv:2303-2304"),
         ("oth_age_exc", "OMITTED TERM: any head record of the waiting side with age_exceed set "
          "(the store's per-bank reorder bound). NOT read by w_adapt_go.", "mc_cmd_arb_bank.sv:307")],
        lambda o, c, st, sv, pr, ag: o and ((not c) or st or sv or pr),
        "Every 1-cell has oth_live = 1 (the bus never turns toward an empty side). On the "
        "oth_live = 1 half the only 0-cells are cur_live = 1 with stalled = starved = press = 0: "
        "a productive owner keeps the bus. The two oth_age_exc pages are IDENTICAL -- that is the "
        "finding the omitted axis exists to show: the age flag is deliberately not a switch term "
        "(as one it turned the bus 58 times on concurrent col_major_interleaved, proxy 2026-12-06). "
        "A future edit that makes the pages differ has put it back.",
        relations=[
            ("cur_live and r_stalled are independent: r_cur_idle counts while the owner has heads it "
             "cannot fire AND while it is dry, so a stalled owner may or may not be live.", None,
             "mc_cmd_arb_bank.sv:2264-2266"),
            ("oth_live and r_starved are not tied in the SAME cycle: r_oth_wait clears on !w_oth_live "
             "but r_starved is the registered compare of last cycle's count, so starved=1 with "
             "oth_live=0 occurs for one cycle after the other side runs dry.", None,
             "mc_cmd_arb_bank.sv:2267, :2289"),
        ],
        depends_only_on="Given DIR_ADAPT built, w_adapt_go is the AND of oth_live with a five-way OR; "
        "every input of the RTL expression is an axis here (the press axis folds r_dir, r_drain, "
        "r_rd_turn and w_dir_batch_done, mapped separately below). The thresholds (dir_idle_i, dir_starve_i, "
        "dir_wr_hi/lo_i, tRTW/tWTR) act only through the registered compares r_stalled, r_starved "
        "and r_drain, which is why they are not axes. oth_age_exc is carried to show independence.",
        rtl_sop="oth_live & !cur_live | oth_live & r_stalled | oth_live & r_starved | oth_live & press")

    km.kmap(
        "w_adapt_go: write-pressure / batch-cap term (press)", "mc_cmd_arb_bank.sv:2303-2304",
        "w_adapt_go = w_oth_live && (!w_cur_live || r_stalled || r_starved || "
        "(!r_dir && r_drain && !r_rd_turn) || (r_dir && !r_drain && w_dir_batch_done))   "
        "[mapped here: press = (!r_dir && r_drain && !r_rd_turn) || (r_dir && !r_drain && w_dir_batch_done)]",
        [("r_dir", "r_dir: 0 = reads own the bus, 1 = writes (r_dir <= w_dir_nxt)", "mc_cmd_arb_bank.sv:2570"),
         ("r_drain", "set when w_wr_depth >= dir_wr_hi_i (hi != 0), cleared when depth <= dir_wr_lo_i or hi == 0; "
          "w_wr_depth = sum over banks of wr_head.vld + wr_head2.vld", "mc_cmd_arb_bank.sv:2291-2292, :2239"),
         ("w_dir_batch_done", "w_dir_batch_done = r_batch_done (the write hold's batch cap reached, registered)",
          "mc_cmd_arb_bank.sv:1152"),
         ("r_rd_turn", "set on a turn writes -> reads (else if (r_dir) with w_dir_nxt = 0); cleared by a read "
          "column fire or any next direction of writes (memory-controllers ISSUE-20: the read turn stands "
          "against the write drain until a read column has fired)",
          "mc_cmd_arb_bank.sv:2262-2263")],
        lambda d, dr, bd, rt: ((not d) and dr and (not rt)) or (d and (not dr) and bd),
        "Reads owning (r_dir = 0): write pressure lets the writes in (batch cap ignored) -- but NOT "
        "while r_rd_turn is set: a turn to reads stands until a read column fires (ISSUE-20), so the "
        "r_dir = 0, r_drain = 1, r_rd_turn = 1 cells are 0. Writes owning (r_dir = 1): pressure HOLDS "
        "them (drain style) and only the batch cap, with no pressure left, lets the reads in. So the "
        "r_dir = 1, r_drain = 1 row is all 0, and r_rd_turn = 1 with r_dir = 1 is X (unreachable). At the "
        "reset values (wr_hi = 0) r_drain stays 0, so the term reduces to 'writes at their cap'.",
        relations=[
            ("r_drain does not depend on r_dir (the watermark compare runs in both directions).", None,
             "mc_cmd_arb_bank.sv:2291-2292"),
            ("r_rd_turn = 1 implies r_dir = 0: it is set only at an edge where r_dir was 1 and w_dir_nxt "
             "is 0 (r_dir <= w_dir_nxt), and every edge with w_dir_nxt = 1 clears it; both reset to 0.",
             lambda d, dr, bd, rt: not (rt and d),
             "mc_cmd_arb_bank.sv:2262-2263, :2570"),
            ("r_rd_turn does not constrain r_drain or w_dir_batch_done (the watermark and the batch cap "
             "run regardless of the turn flag).", None, "mc_cmd_arb_bank.sv:2262-2263"),
        ],
        depends_only_on="press is four named terms of the RTL expression and nothing else; the "
        "thresholds enter only through the r_drain flop and the batch cap only through r_batch_done.",
        rtl_sop="!r_dir & r_drain & !r_rd_turn | r_dir & !r_drain & w_dir_batch_done")

    km.kmap(
        "w_xdir_ok", "mc_cmd_arb_bank.sv:1057-1059",
        "w_xdir_ok = w_adapt_on ? w_adapt_go : (!((r_dir ? w_wr_col_pend : w_rd_col_pend) || "
        "w_dir_hold_idle) || w_dir_batch_done)   [cur_pend = r_dir ? w_wr_col_pend : w_rd_col_pend]",
        [("w_adapt_on", "w_adapt_on = dir_adapt_en_i", "mc_cmd_arb_bank.sv:1895"),
         ("w_adapt_go", "see the w_adapt_go map", "mc_cmd_arb_bank.sv:1901"),
         ("cur_pend", "r_dir ? w_wr_col_pend : w_rd_col_pend (the owner has a column coming)",
          "mc_cmd_arb_bank.sv:1058"),
         ("w_dir_hold_idle", "the DIR_HOLD_IDLE / knobs hold (owner fired within N idle cycles)",
          "mc_cmd_arb_bank.sv:1058"),
         ("w_dir_batch_done", "r_batch_done", "mc_cmd_arb_bank.sv:1059")],
        lambda on, go, cp, hi, bd: go if on else (((not cp) and (not hi)) or bd),
        "On the w_adapt_on = 1 half the value equals w_adapt_go in every cell and ignores the three "
        "legacy terms; on the w_adapt_on = 0 half it ignores w_adapt_go. A cell that mixes the two "
        "(e.g. a 1 with adapt_on = 1, adapt_go = 0) means the adaptive switch leaks the old rule.",
        relations=[
            ("w_adapt_go is computed whether or not dir_adapt_en_i is set (it is not ANDed with the "
             "enable), so adapt_go = 1 with adapt_on = 0 is reachable; the mux makes it inert.", None,
             "mc_cmd_arb_bank.sv:1895, :1901"),
        ],
        depends_only_on="w_xdir_ok is a 2:1 mux; both arms' inputs are axes. It gates whether the "
        "other direction's columns may be taken by the main select and the row lane.",
        rtl_sop="w_adapt_on & w_adapt_go | !w_adapt_on & !cur_pend & !w_dir_hold_idle | !w_adapt_on & w_dir_batch_done")

    km.kmap(
        "w_dir_nxt action (given w_adapt_on = 1)", "mc_cmd_arb_bank.sv:1918-1937",
        "w_dir_nxt = (xfire && r_dir_flip) ? r_dir : xfire ? w_sel_is_wr : (w_rp && !r_dir && w_wr_starved) ? 1 "
        ": (w_adapt_go && oth_col) ? ~r_dir : r_dir   [xfire = w_col_fire_now && (w_sel_is_wr != r_dir); "
        "oth_col = r_dir ? w_rd_col_any : w_wr_col_any]",
        [("xfire", "w_col_fire_now && (w_sel_is_wr != r_dir): a column of the WAITING side fires this cycle",
          "mc_cmd_arb_bank.sv:1922"),
         ("r_dir_flip", "r_dir turned last cycle (the leftover of the old direction may still fire)",
          "mc_cmd_arb_bank.sv:1920"),
         ("rp_starve", "w_rp && !r_dir && w_wr_starved (RD_PRIO: a write head waited wr_starve_i cycles); "
          "w_rp = HAS_RD_PRIO && rd_prio_en_i", "mc_cmd_arb_bank.sv:1925, :1827, :1842"),
         ("w_adapt_go", "see its map", "mc_cmd_arb_bank.sv:1901"),
         ("oth_col", "r_dir ? w_rd_col_any : w_wr_col_any: the waiting side has a column request now "
          "(w_req_col = w_req_ok && r_is_col, registered stage-1 requests)", "mc_cmd_arb_bank.sv:1933, :1006")],
        lambda xf, fl, rp, go, oc: ("leftover" if (xf and fl) else "fire" if xf
                                    else "rp" if rp else "adapt" if (go and oc) else "hold"),
        "Priority reads top-down: a leftover fire right after a turn never turns back; any other "
        "cross-direction fire turns; RD_PRIO's write starvation turns to writes; only then the "
        "adaptive permission, and only when the waiting side has a column READY (oth_col) -- "
        "w_adapt_go alone never turns the bus. 'hold' everywhere else.",
        values={"leftover": "hold (leftover)", "fire": "turn (x-fire)", "rp": "turn to WR (RD_PRIO)",
                "adapt": "turn (adapt)", "hold": "hold"},
        relations=[
            ("xfire and oth_col are not tied: the fire is last cycle's registered winner, oth_col is "
             "this cycle's request set.", None, "mc_cmd_arb_bank.sv:1006, :1922"),
            ("RD_PRIO and DIR_ADAPT coexist in pumice HEAD_REC_STORE builds (BP_RD_PRIO = BP_DIR_ADAPT "
             "= HEAD_REC_STORE): two starvation bounds, wr_starve_i (writes only, ahead of the adaptive "
             "branch) and dir_starve_i (either side, inside w_adapt_go).", None, "mc_cmd_arb_bank.sv:1925, :1890"),
        ],
        depends_only_on="Given w_adapt_on = 1, the if-chain reads exactly these five conditions; the "
        "batch counter update (w_dir_batch_nxt) does not change the direction. With w_adapt_on = 0 "
        "the legacy column-pending branches apply instead (not mapped here).")

    km.kmap(
        "w_dir_flip_nxt (a turn, given w_adapt_on = 1)", "mc_cmd_arb_bank.sv:1972",
        "w_dir_flip_nxt = (w_dir_nxt != r_dir)   [w_dir_nxt from the chain: xfire = w_col_fire_now && "
        "(w_sel_is_wr != r_dir); r_dir_flip; rp_starve = w_rp && !r_dir && w_wr_starved; w_adapt_go; "
        "oth_col = r_dir ? w_rd_col_any : w_wr_col_any]",
        [("xfire", "w_col_fire_now && (w_sel_is_wr != r_dir)", "mc_cmd_arb_bank.sv:1922"),
         ("r_dir_flip", "r_dir turned last cycle", "mc_cmd_arb_bank.sv:1920"),
         ("rp_starve", "w_rp && !r_dir && w_wr_starved", "mc_cmd_arb_bank.sv:1925"),
         ("w_adapt_go", "see its map", "mc_cmd_arb_bank.sv:1901"),
         ("oth_col", "r_dir ? w_rd_col_any : w_wr_col_any", "mc_cmd_arb_bank.sv:1933")],
        lambda xf, fl, rp, go, oc: (xf and not fl) or ((not xf) and rp) or ((not xf) and (not rp) and go and oc),
        "Boolean form of the action map above: 1 = the bus turns at this edge. The chain's "
        "'!rp_starve' guard on the adaptive term is redundant (rp_starve alone turns), so the "
        "derived cover is one literal shorter -- a priority-chain artefact, not a defect.",
        relations=[("as for the action map: all five axes are independent", None, "mc_cmd_arb_bank.sv:1918-1937")],
        depends_only_on="The same five conditions as the action map; the turn is the action map "
        "with 'leftover' and 'hold' as 0.",
        rtl_sop="xfire & !r_dir_flip | !xfire & rp_starve | !xfire & !rp_starve & w_adapt_go & oth_col")

    km.kmap(
        "w_own_blk", "mc_cmd_arb_bank.sv:1899-1900",
        "w_own_blk = dir_adapt_en_i && r_own_blk && w_cur_live && !(dir_close_excl_i && "
        "(r_dir ? w_wr_col_any : w_rd_col_any))   [own_col = r_dir ? w_wr_col_any : w_rd_col_any]",
        [("dir_adapt_en_i", "SCHED_DIR_ADAPT.en", "mc_cmd_arb_bank.sv:1899"),
         ("r_own_blk", "r_own_blk <= (r_cur_idle >= dir_close_i)", "mc_cmd_arb_bank.sv:1889"),
         ("w_cur_live", "w_cur_live = r_dir ? w_wr_live : w_rd_live", "mc_cmd_arb_bank.sv:1869"),
         ("dir_close_excl_i", "SCHED_DIR_ADAPT.close_excl (reset 0; T2, rejected)", "mc_cmd_arb_bank.sv:1900"),
         ("own_col", "r_dir ? w_wr_col_any : w_rd_col_any: the owner has a column request in some bank",
          "mc_cmd_arb_bank.sv:1900, :1022")],
        lambda en, ob, cl, ex, oc: en and ob and cl and not (ex and oc),
        "Ones only on the en = r_own_blk = cur_live = 1 page; there, a 0 only where close_excl = 1 "
        "AND the owner has a column request. At the reset values (close = 0, close_excl = 0) "
        "r_own_blk is 1 from the second cycle out of reset, so the owner may close the other side's "
        "open row whenever it has live heads -- the per-entry arbiter's ownership.",
        relations=[
            ("own_col does NOT imply cur_live: w_req_col comes from the REGISTERED stage-1 request "
             "(r_is_col), cur_live from this cycle's head records; a request made from a record that "
             "has since popped is live for a cycle with cur_live = 0.", None,
             "mc_cmd_arb_bank.sv:1006, :1869"),
        ],
        depends_only_on="Every input of the RTL expression is an axis; dir_close_i acts only through "
        "the r_own_blk compare. Where w_own_blk acts: the stage-1 PRE courtesy for pairs of the "
        "owning direction (mc_cmd_arb_bank.sv:761), not mapped here.",
        rtl_sop="dir_adapt_en_i & r_own_blk & w_cur_live & !dir_close_excl_i | dir_adapt_en_i & r_own_blk & w_cur_live & !own_col")

    # ---- CAM_LOOKUP lane select ---------------------------------------------
    km = new_kmap_sheet(wb, "K-maps CAM_LOOKUP")
    km.sheet_intro(
        "mc_cmd_arb_bank stage 0 -- the pair candidate with CAM_LOOKUP MC_LU_ROW_HIT (common-ip/rtl/fub/mc_cmd_arb_bank.sv)",
        ["One pair = one bank and one direction. rec1 = head record, rec2 = head2 record, lane = "
         "the MC_LU_ROW_HIT lookup lane of the same bank and direction. Mapped with LU_ROW_HIT = 1 "
         "(CAM_LOOKUP built); with it 0 the lane branch elaborates away.",
         "r_shadow / r_shadow_lu are constant 0 on an EXACT_REC (HEAD_EXACT) build."])
    lane_axes = [
        ("r_shadow", "r_shadow[p]: this pair's column fired last cycle (lagged store only)",
         "mc_cmd_arb_bank.sv:2079"),
        ("r_shadow_lu", "r_shadow_lu[p]: ... and that column was a lane candidate", "mc_cmd_arb_bank.sv:2081-2082"),
        ("lane_vld", "w_rech[p].vld: the bank's oldest held row hit, still a hit now", "mc_cmd_arb_bank.sv:559; mc_bank_head_records.sv:606"),
        ("h_vld", "w_rec1[p].vld: the head record is valid", "mc_cmd_arb_bank.sv:560"),
        ("h_keep", "w_rec1[p].hit || w_rec1[p].age_exceed: the head is a row hit or past the reorder bound",
         "mc_cmd_arb_bank.sv:560"),
    ]
    lane_rel = [
        ("r_shadow_lu => r_shadow: both load the same one-hot of the fired pair; r_shadow_lu adds "
         "w_cand_lu.", lambda s, sl, l, hv, hk: s or not sl, "mc_cmd_arb_bank.sv:2079, :2081-2082"),
        ("h_keep with h_vld = 0 IS reachable: a resync / streak-block change clears h.vld and keeps "
         "the other fields (mc_bank_head_records.sv:409-411), and the scheduler plane's streak mask "
         "clears c_*_head.vld only (mc_scheduler_plane.sv:1231). The RTL's w_rec1.vld guard is "
         "therefore needed, not redundant.", None, "mc_bank_head_records.sv:409, :411; mc_scheduler_plane.sv:1231"),
        ("lane_vld with h_vld = 0 is reachable in one built-or-buildable case: the plane's streak "
         "mask clears head records but passes the lookup lanes unmasked (lagged store + "
         "HAS_STREAK_CAP). No current build combines them (pumice: no streak cap; scoria: lanes "
         "only with HEAD_EXACT, where the store applies the block to both).", None,
         "mc_scheduler_plane.sv:1231; mc_bank_head_records.sv:351"),
    ]

    def _cand(s, sl, l, hv, hk):
        src = "rec2" if s else "rec1"
        if l and (not s) and not (hv and hk):
            src = "lane"
        if sl:
            src = "lane" if l else "rec1"
        return src

    km.kmap(
        "w_cand[p] source", "mc_cmd_arb_bank.sv:555-571",
        "w_cand[p] = r_shadow_lu[p] ? (w_rech[p].vld ? w_rech[p] : w_rec1[p]) : (LU_ROW_HIT && "
        "w_rech[p].vld && !r_shadow[p] && !(w_rec1[p].vld && (w_rec1[p].hit || w_rec1[p].age_exceed))) "
        "? w_rech[p] : (r_shadow[p] ? w_rec2[p] : w_rec1[p])",
        lane_axes, _cand,
        "rec2 appears ONLY with r_shadow = 1 and r_shadow_lu = 0 (the pop shadow of a head column). "
        "On the r_shadow_lu = 1 half the source is never rec2 (tweak 1: head2 may be the entry just "
        "fired). The lane wins over a valid head only where h_keep = 0.",
        values={"rec1": "rec1 (head)", "rec2": "rec2 (head2)", "lane": "lane"},
        relations=lane_rel,
        depends_only_on="Given LU_ROW_HIT = 1 the override reads only these five bits; the records' "
        "slots and the row image enter later (w_hit = w_cand.vld && w_cand.hit, the fire stage's "
        "live safe bits). The MC_LU_* kinds other than ROW_HIT do not exist yet (MC_LU_N = 1).")

    km.kmap(
        "w_cand_lu[p]", "mc_cmd_arb_bank.sv:556-571",
        "w_cand_lu = r_shadow_lu ? w_rech[p].vld : (LU_ROW_HIT && w_rech[p].vld && !r_shadow[p] && "
        "!(w_rec1[p].vld && (w_rec1[p].hit || w_rec1[p].age_exceed)))",
        lane_axes,
        lambda s, sl, l, hv, hk: (l if sl else (l and (not s) and not (hv and hk))),
        "1 only where lane_vld = 1. A lane column on a lagged store sets r_shadow_lu next cycle, so "
        "the lane is retaken while it stays valid (the fix for the every-other-cycle columns). "
        "VERDICT reads DIFFERS by one literal: the RTL's override order puts !r_shadow_lu on the "
        "second and third terms, which r_shadow_lu => r_shadow makes redundant (!r_shadow already "
        "excludes it) -- an if-override artefact, no defect. The !h_vld term is NOT redundant "
        "(see the relations).",
        relations=lane_rel,
        depends_only_on="As the source map: these five bits are every input of the RTL expression "
        "at LU_ROW_HIT = 1.",
        rtl_sop="r_shadow_lu & lane_vld | !r_shadow_lu & lane_vld & !r_shadow & !h_vld | !r_shadow_lu & lane_vld & !r_shadow & !h_keep")
    return wb


def build_rd_ring_id_sheets(wb):
    contract_sheet(
        wb, "RD_RING_ID contract",
        "mc_rd_return_ring_id -- release in order per AXI ID (pumice TASK-063 rounds 5-7)",
        "The per-AXI-ID read return ring (mc_rd_return_ring PER_ID = 1; pumice default RD_PER_ID = "
        "!HAS_SNARF). Decisions: sheet 'K-maps rd ring id'. Every row is checkable against "
        "common-ip/rtl/fub/mc_rd_return_ring_id.sv.",
        RING_ID_CONTRACT)

    km = new_kmap_sheet(wb, "K-maps rd ring id")
    km.sheet_intro(
        "mc_rd_return_ring_id -- the release / choice decisions (common-ip/rtl/fub/mc_rd_return_ring_id.sv)",
        ["Per slot i unless stated. The choice itself (oldest eligible in ring order) is a "
         "lowest-set-bit select, w_sel_oh = (|w_m) ? lsb(w_m) : lsb(w_elig), w_m = w_elig & "
         "w_at_head -- a select, not a boolean decision, so it is described in the contract sheet.",
         "Not built: RET_BYPASS / RET_FALLTHRU. Shadows exist only with read combining "
         "(RD_MERGE_EN), off in the pumice FPGA SKU."])

    km.kmap(
        "w_rdy[i]", "mc_rd_return_ring_id.sv:160-161",
        "w_rdy[i] = r_shadow[i] ? r_ready[r_src[i]] : (r_ready[i] || (w_ret_fire && dfi_ret_last_i "
        "&& (w_iq_rd_ticket == TW'(i))))   [last_wr = w_ret_fire && dfi_ret_last_i && w_iq_rd_ticket == TW'(i)]",
        [("r_shadow", "r_shadow[i]: a combined read's shadow ticket", "mc_rd_return_ring_id.sv:160"),
         ("src_ready", "r_ready[r_src[i]]: the source slot's data is complete", "mc_rd_return_ring_id.sv:160"),
         ("r_ready", "r_ready[i]: this slot's last beat has landed (set at :320, cleared at allocation :356)",
          "mc_rd_return_ring_id.sv:320, :356"),
         ("last_wr", "w_ret_fire && dfi_ret_last_i && (w_iq_rd_ticket == TW'(i)): this slot's last beat is being written now",
          "mc_rd_return_ring_id.sv:161")],
        lambda sh, sr, rd, lw: sr if sh else (rd or lw),
        "Shadow rows read src_ready only. Non-shadow rows are 1 when the data has landed or its "
        "last beat lands this cycle (round 7: chosen at the edge the data lands, fetched the cycle "
        "after). X cells: a non-shadow slot's src_ready IS its own r_ready; a last beat never "
        "lands twice; a shadow ticket is never issued. VERDICT reads DIFFERS: with the relations "
        "the function is src_ready | last_wr, but reading r_ready[r_src[i]] for every slot would "
        "put a DEPTH:1 mux on each of the DEPTH ready terms; the RTL reads the slot's own flop "
        "unless it is a shadow -- deliberate (area / timing), same function.",
        relations=[
            ("!r_shadow => src_ready == r_ready: a non-shadow slot's r_src is its own index.",
             lambda sh, sr, rd, lw: sh or (sr == rd), "mc_rd_return_ring_id.sv:404"),
            ("last_wr => !r_ready: r_ready is cleared at allocation and set BY the last beat, once.",
             lambda sh, sr, rd, lw: not (lw and rd), "mc_rd_return_ring_id.sv:320, :356"),
            ("last_wr => !r_shadow: only a source ticket is issued; its shadows take its data.",
             lambda sh, sr, rd, lw: not (lw and sh), "mc_rd_return_ring_id.sv:25"),
        ],
        depends_only_on="The RTL expression has exactly these inputs per slot; the issue-queue head "
        "ticket and the beat handshake are folded into last_wr as written.",
        rtl_sop="r_shadow & src_ready | !r_shadow & r_ready | !r_shadow & last_wr")

    km.kmap(
        "w_elig[i]", "mc_rd_return_ring_id.sv:162-163",
        "w_elig[i] = r_pend[i] && w_rdy[i] && !r_pnew[i] && !(r_pred_vld[i] && !(r_tk_vld && "
        "(r_pred[i] == r_tk)))   [pred_rel = r_tk_vld && (r_pred[i] == r_tk)]",
        [("r_pend", "allocated, not yet chosen (set :358, cleared by the choice :331)", "mc_rd_return_ring_id.sv:358, :331"),
         ("w_rdy", "see its map", "mc_rd_return_ring_id.sv:160"),
         ("r_pnew", "allocated last cycle: its predecessor is being found (set :360, cleared :346)",
          "mc_rd_return_ring_id.sv:360, :346"),
         ("r_pred_vld", "an older same-id read was pending at allocation and has not been released",
          "mc_rd_return_ring_id.sv:345, :340"),
         ("pred_rel", "r_tk_vld && (r_pred[i] == r_tk): the predecessor was chosen last cycle "
          "(the registered broadcast clears r_pred_vld at this edge)", "mc_rd_return_ring_id.sv:163")],
        lambda pe, ry, pn, pv, pr: pe and ry and (not pn) and not (pv and not pr),
        "Ones only where pend = rdy = 1 and pnew = 0; there, 0 only where the predecessor is "
        "pending and was not chosen last cycle. That one 0-cell is the per-ID ORDER guarantee; the "
        "same condition is asserted at the choice (line 426). Different-ID reads never block each "
        "other: no axis here names another id.",
        relations=[
            ("r_pnew => r_pend: both set at the allocation, and a pnew slot is not eligible, so it "
             "cannot be chosen (cleared from pend) before pnew clears.",
             lambda pe, ry, pn, pv, pr: pe or not pn, "mc_rd_return_ring_id.sv:358, :360, :162"),
            ("pred_rel with r_pred_vld = 0 is reachable: r_pred holds a stale slot index once "
             "released, and r_tk may equal it.", None, "mc_rd_return_ring_id.sv:340"),
        ],
        depends_only_on="Every input of the RTL expression is an axis. The id compare is not here: "
        "it was done once, the cycle after allocation, to record r_pred (one-hot youngest-pending "
        "search), which is why the release costs no per-cycle id compare.",
        rtl_sop="r_pend & w_rdy & !r_pnew & !r_pred_vld | r_pend & w_rdy & !r_pnew & pred_rel")

    km.kmap(
        "w_take", "mc_rd_return_ring_id.sv:272",
        "w_take = w_sel_vld && (!r_fvld || w_fin)",
        [("w_sel_vld", "w_sel_vld = |w_elig", "mc_rd_return_ring_id.sv:176"),
         ("r_fvld", "a chosen slot is being fetched", "mc_rd_return_ring_id.sv:269"),
         ("w_fin", "w_fin = w_fetch && (r_fbeat == last beat); w_fetch = r_fvld && w_room",
          "mc_rd_return_ring_id.sv:269-270")],
        lambda sv, fv, fi: sv and ((not fv) or fi),
        "A new choice loads only when the fetcher is idle or finishing its last beat: back-to-back "
        "slots fetch with no gap. X: w_fin = 1 with r_fvld = 0.",
        relations=[("w_fin => r_fvld (w_fin is ANDed from w_fetch = r_fvld && w_room).",
                    lambda sv, fv, fi: fv or not fi, "mc_rd_return_ring_id.sv:269-270")],
        depends_only_on="The three inputs of the RTL expression.",
        rtl_sop="w_sel_vld & !r_fvld | w_sel_vld & w_fin")

    km.kmap(
        "w_head_adv", "mc_rd_return_ring_id.sv:288",
        "w_head_adv = !w_empty && (r_done[r_head] || (w_free_slot_vld && (w_free_slot == r_head)))   "
        "[free_head = w_free_slot_vld && (w_free_slot == r_head)]",
        [("w_empty", "r_occ == 0", "mc_rd_return_ring_id.sv:288"),
         ("done_head", "r_done[r_head]: the head slot's last beat drained earlier (out-of-order free)",
          "mc_rd_return_ring_id.sv:392, :394"),
         ("free_head", "w_free_slot_vld && (w_free_slot == r_head): the head's last beat drains THIS cycle "
          "(w_free_slot_vld = w_dr_fire && drain_last_o)", "mc_rd_return_ring_id.sv:282, :288")],
        lambda em, dh, fh: (not em) and (dh or fh),
        "The head advances on a done head or in the cycle the head's own last beat drains (round "
        "7). With the invariants every reachable 1 is already non-empty, so the !w_empty term "
        "does no work: the derived cover drops it.",
        relations=[
            ("w_empty => !free_head: a slot drains only while allocated, i.e. between head and tail.",
             lambda em, dh, fh: not (em and fh), "mc_rd_return_ring_id.sv:282"),
            ("w_empty => !done_head: r_done is cleared when the head passes the slot (:394) and at "
             "allocation (:359); an empty ring has passed every slot.",
             lambda em, dh, fh: not (em and dh), "mc_rd_return_ring_id.sv:359, :394"),
            ("free_head => !done_head: a slot's last beat drains once per allocation, and that "
             "drain is what sets r_done.", lambda em, dh, fh: not (fh and dh), "mc_rd_return_ring_id.sv:392"),
        ],
        depends_only_on="The three inputs of the RTL expression.",
        rtl_sop="!w_empty & done_head | !w_empty & free_head")
    return wb


RETIRED_SHEETS = ("K-maps arbiter", "K-maps bank timer", "K-maps refresh+top")


def stamp_retired(wb):
    """Two banner rows on top of each legacy computed page: its RTL is gone."""
    for name in RETIRED_SHEETS:
        if name not in wb.sheetnames:
            continue
        ws = wb[name]
        ws.insert_rows(1, 2)
        c = ws.cell(1, 1, "RETIRED RTL -- NOT EVIDENCE OF THE CURRENT DESIGN (2026-12-08)")
        c.font = Font(bold=True, color="9C0006")
        c = ws.cell(2, 1, "These maps were computed from pumice_cmd_arbiter.sv (deleted 67ef589b3), "
                    "refresh_ctrl.sv / pumice_scheduler_plane.sv (moved to common-ip as "
                    "mc_xddr2_refresh_ctrl / mc_scheduler_plane) and an older bank timer. None of "
                    "their 28 citations resolves (RETIRED_CITES in the generator); they are kept as "
                    "history until re-mirrored against the common-ip RTL.")
        c.alignment = IX_WRAP


def main():
    # Refuse to emit a workbook whose grids are computed from a stale mirror.
    # The grids' whole claim is that cells come from the RTL expression; a
    # mirror that has drifted produces cells with all of that authority and
    # none of the truth, which is worse than shipping no map. Checked here so
    # it cannot be forgotten rather than in a separate step someone skips.
    if os.environ.get("SKIP_KMAP_RTL_CHECK") != "1":
        sys.path.insert(0, HERE)
        import check_kmap_rtl_sync
        if check_kmap_rtl_sync.main() != 0:
            print("\nREFUSING to regenerate: fix the mirrors above first "
                  "(SKIP_KMAP_RTL_CHECK=1 overrides, and you should not).")
            return 1

    verify_citations(CITES, REPO)
    print(f"citations verified: {len(CITES)}   retired (not verifiable, pages "
          f"stamped RETIRED): {len(RETIRED_CITES)}")
    wb = Workbook()
    wb.remove(wb.active)
    build_index(wb)
    build_contract_sheets(wb)
    build_read_path_sheet(wb)
    cmd_path_sheets(wb)
    data_path_sheets(wb)
    write_path_sheets(wb)
    build_arbiter_sheet(wb)
    build_bank_timer_sheet(wb)
    build_refresh_sheet(wb)
    stamp_retired(wb)
    build_bank_pick_sheets(wb)
    build_rd_ring_id_sheets(wb)
    wb.save(XLSX)
    print(f"wrote {XLSX}")
    for name in wb.sheetnames:
        print("  ", name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
