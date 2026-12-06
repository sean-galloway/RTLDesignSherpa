#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: gen_gyrfalcon_contracts_kmaps
# Purpose: Build gyrfalcon_signal_contracts.xlsx: interface contracts and the
#          decision tables of the built RTL (riscv-ip/gyrfalcon-rv32ima
#          TASK-002).  Method: vault/handbook/design/signal-contracts-and-kmaps.md.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/docs/gyrfalcon_mas/
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-29
"""gyrfalcon signal contracts and decision tables.

Every decision is a Python mirror of the verbatim RTL expression, quoted
with its file:line and registered in CITES; verify_citations() fails the run
if the RTL moved under a quote.  Decision tables are the three-part form:
the term list, the invariants (each checked to exclude at least one and not
every combination), and the table, ILLEGAL rows naming the invariant that
removes them.  Small dense decisions also get a K-map with the derived
minimal cover compared against the RTL's sum of products.

Covers gyrfalcon-owned logic only; the shared blocks (decode, ALU, CSR file)
are common-rv32i's workbook.

Run:  source env_python; python3 projects/components/riscv-ip/gyrfalcon-rv32ima/docs/gen_gyrfalcon_contracts_kmaps.py
"""

import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
XLSX = os.path.join(HERE, "gyrfalcon_signal_contracts.xlsx")
REPO = os.path.abspath(os.path.join(HERE, *([".."] * 5)))
sys.path.insert(0, os.path.join(REPO, "bin"))

import openpyxl                                                  # noqa: E402

from kmaps.citations import verify_citations                     # noqa: E402
from kmaps.writer import contract_sheet, new_kmap_sheet          # noqa: E402

A = "projects/components/riscv-ip/gyrfalcon-rv32ima/rtl"
CORE = f"{A}/top/gyrfalcon_core.sv"
LSU = f"{A}/fub/gyrfalcon_lsu.sv"
REN = f"{A}/fub/gyrfalcon_rename.sv"
RS = f"{A}/fub/gyrfalcon_rs.sv"
ROB = f"{A}/fub/gyrfalcon_rob.sv"
TOP = f"{A}/top/gyrfalcon_top.sv"

# (path, line, snippet): each quoted expression, checked on every run.
CITES = [
    (CORE, 388, "assign w_fb_rem   = w_fb_cnt - (2'(w_fire[0]) + 2'(w_fire[1]));"),
    (CORE, 376, "assign w_f_stall = CACHE_EN && imem_stall;"),
    (CORE, 377, "assign w_f_flt   = CACHE_EN && imem_fault;"),
    (CORE, 378, "assign w_fp0_t   = !w_f_flt && (r_pc[2] ? bp_taken[1] : bp_taken[0]);"),
    (CORE, 391, "assign w_f_avail  = w_f_stall ? 2'd0 : (r_pc[2] || w_fp0_t || w_f_flt) ? 2'd1 : 2'd2;"),
    (CORE, 392, "assign w_fb_take  = (w_fb_rem == 2'd2) ? 2'd0 :"),
    (CORE, 393, "(w_fb_rem == 2'd1) ? ((w_f_avail != 2'd0) ? 2'd1 : 2'd0) : w_f_avail;"),
    (CORE, 398, "assign w_last_t   = (w_fb_take == 2'd2) ? w_fp1_t : w_fp0_t;"),
    (CORE, 400, "assign w_pc_seq   = (w_fb_take != 2'd0 && w_last_t) ? w_last_tgt"),
    (CORE, 405, "assign w_pc_d = w_flush        ? w_redirect_pc :"),
    (CORE, 406, "w_rs_v         ? w_rs_tgt      :"),
    (CORE, 407, "w_dec_redirect ? w_dec_target  : w_pc_seq;"),
    (CORE, 408, "assign imem_addr_next = w_pc_d;"),
    (CORE, 416, "if (w_flush || w_rs_v || w_dec_redirect) begin"),
    (CORE, 479, "assign d_halt[s] = r_fb_flt[s] ? EXC_IFAULT : w_halt_dec;"),
    (CORE, 1358, "assign lsu_dready   = CACHE_EN ? dmem_ready : 1'b1;"),
    (CORE, 1359, "assign lsu_drsp_v   = CACHE_EN ? dmem_rvalid : r_dacc;"),
    (CORE, 1365, "assign dmem_req     = (lsu_dreq_v || am_req_v) && adv;"),
    (CORE, 1937, "cmp_exc[1]        = cb_exc;"),
    (CORE, 523, "assign d_serial[s] = (d_ser[s] != SER_NONE) || d_ecall_brk[s];"),
    (CORE, 529, "assign d_has_rd[s] = d_rd_wen[s] && (d_rd[s] != 5'd0) && !d_exc[s];"),
    (CORE, 530, "assign d_to_alu[s] = !d_exc[s] && !d_serial[s] && !d_mem[s] && !d_fence[s] && !d_a[s];"),
    (CORE, 532, "assign d_jal_ok[s]     = d_jump[s] && !d_exc[s] && (d_jal_target[s][1:0] == 2'b00);"),
    (CORE, 533, "assign d_ctl[s]        = d_branch[s] || d_jump[s] || d_jalr[s];"),
    (CORE, 536, "assign d_ckpt[s]       = CKPT && (d_branch[s] || d_jalr[s]) && !d_exc[s];"),
    (CORE, 540, "assign d_pnpc[s]       = d_jal_ok[s] ? d_jal_target[s] :"),
    (CORE, 541, "(d_branch[s] || d_jalr[s]) ? r_fb_npc[s] : r_fb_pc[s] + 32'd4;"),
    (CORE, 544, "assign d_redir[s]      = d_jal_ok[s] ? (r_fb_npc[s] != d_jal_target[s])"),
    (CORE, 545, ": (r_fb_pt[s] && !d_ctl[s]);"),
    (CORE, 675, "assign w_s0_alu0 = d_to_alu[0] && !d_m[0] && !alu0_full &&"),
    (CORE, 676, "(alu1_full || (alu0_free >= alu1_free));"),
    (CORE, 677, "assign w_s0_alu1 = d_to_alu[0] && !w_s0_alu0 && !alu1_full;"),
    (CORE, 678, "assign w_f0 = alu0_free - (AEW+1)'(w_s0_alu0);"),
    (CORE, 679, "assign w_f1 = alu1_free - (AEW+1)'(w_s0_alu1);"),
    (CORE, 680, "assign w_s1_alu0 = d_to_alu[1] && !d_m[1] && (w_f0 != '0) &&"),
    (CORE, 681, "((w_f1 == '0) || (w_f0 >= w_f1));"),
    (CORE, 682, "assign w_s1_alu1 = d_to_alu[1] && !w_s1_alu0 && (w_f1 != '0);"),
    (CORE, 687, "assign w_stall0   = (rob_free == '0) ||"),
    (CORE, 688, "(d_has_rd[0] && (rn_free_cnt == '0)) ||"),
    (CORE, 689, "(d_to_alu[0] && !w_s0_alu0 && !w_s0_alu1) ||"),
    (CORE, 690, "(d_mem[0] && ls_full) ||"),
    (CORE, 691, "(d_mem[0] && d_we[0] && sq_full) ||"),
    (CORE, 692, "(d_serial[0] && !rob_empty) ||"),
    (CORE, 693, "(d_ckpt[0] && ck_full) ||"),
    (CORE, 695, "r_ser_busy;"),
    (CORE, 696, "assign w_stall1   = (rob_free < (RW+1)'(2)) ||"),
    (CORE, 697, "(d_has_rd[1] &&"),
    (CORE, 698, "(rn_free_cnt < (RW+1)'(1) + (RW+1)'(d_has_rd[0]))) ||"),
    (CORE, 699, "(d_to_alu[1] && !w_s1_alu0 && !w_s1_alu1) ||"),
    (CORE, 700, "(d_mem[1] && (d_mem[0] || ls_full)) ||"),
    (CORE, 701, "(d_mem[1] && d_we[1] && sq_full) ||"),
    (CORE, 702, "(d_ckpt[1] && (d_ckpt[0] || ck_full)) ||"),
    (CORE, 704, "d_serial[1] || d_serial[0] || d_redir[0] ||"),
    (CORE, 705, "(d_jump[0] && !d_jal_ok[0]);"),
    (CORE, 706, "assign w_fire0 = r_fb_v[0] && !w_stall0 && !w_flush && !w_rs_v;"),
    (CORE, 707, "assign w_fire1 = (DISPATCH_W == 2) && w_fire0 && r_fb_v[1] && !w_stall1;"),
    (CORE, 714, "assign w_dec_redirect = (w_fire0 && d_redir[0]) || (w_fire1 && d_redir[1]);"),
    (CORE, 743, "assign w_ls_slot  = !d_mem[0];"),
    (CORE, 774, "assign ck_full      = CKPT && ((r_ck_tail - r_ck_head) == (CKW+1)'(NUM_CKPT));"),
    (CORE, 800, "assign cm_alloc = {c1_commit && (hx_rd[1] != 5'd0), c_commit && (hx_rd[0] != 5'd0)};"),
    (CORE, 975, "return w_rs_v && ((r - rob_head_idx) > (w_rs_rob - rob_head_idx));"),
    (CORE, 1026, ".sel_en        (!w_hold),"),
    (CORE, 1050, "assign w_mdu_free = mdu_idle &&"),
    (CORE, 1051, "!(r_x_valid && r_x_pay.m_op && (!MUL_DSP || r_x_pay.funct3[2]));"),
    (CORE, 1056, "if (u == 0)                         w_elig[e] = 1'b1;"),
    (CORE, 1057, "else if (!p.m_op)                   w_elig[e] = !lsu_cdb1_claim && !am_cdb1_claim;"),
    (CORE, 1058, "else if (MUL_DSP && !p.funct3[2])   w_elig[e] = 1'b1;"),
    (CORE, 1059, "else                                w_elig[e] = w_mdu_free;"),
    (CORE, 1062, "assign w_hold = (u == 0) && r_x_valid && m_out_v;"),
    (CORE, 1117, "assign w_taken    = (r_x_pay.branch && w_cond) || r_x_pay.jump || r_x_pay.jalr;"),
    (CORE, 1121, "assign w_misalign = w_taken && w_target[1];"),
    (CORE, 1134, "assign o_mispredict = !r_x_pay.jump && (w_next_pc != r_x_pay.pnpc);"),
    (CORE, 1139, "assign o_resolve    = CKPT && r_x_valid && !w_hold && !r_x_pay.m_op &&"),
    (CORE, 1140, "(r_x_pay.branch || r_x_pay.jalr) && o_mispredict && !w_misalign;"),
    (CORE, 1202, "assign mdu_take = mdu_done && !r_m2_valid;"),
    (CORE, 1235, "assign m_out_v  = r_m2_valid || mdu_done;"),
    (CORE, 1396, ".sq_commit        ({1'b0, c_commit && h_is_store} + {1'b0, c1_commit && hx_is_store[1]}),"),
    (CORE, 1467, "assign hc_wen    = (hc_f3[1:0] == CSR_RW) || (h_insn[19:15] != 5'd0);"),
    (CORE, 1475, "assign hc_ill = hc_is_csr && (!hc_exists || (hc_wen && (hc_addr[11:10] == 2'b11)));"),
    (CORE, 1487, "assign w_fi_req   = CACHE_EN && h_valid && (h_ser == SER_FENCEI) && sq_drained && lsu_port_idle;"),
    (CORE, 1493, "assign c_irq      = h_valid && csr_irq_pending && !lsu_uc_busy && !w_fi_req && !am_busy;"),
    (CORE, 1495, "assign c_exc      = h_valid && !c_irq &&"),
    (CORE, 1496, "((h_done && (h_exc != EXC_NONE)) || hc_ill || am_exc_v);"),
    (CORE, 1497, "assign c_ser_go   = h_valid && !c_irq && !c_exc && (h_ser != SER_NONE) &&"),
    (CORE, 1498, "((h_ser != SER_FENCEI) || (sq_drained && (!CACHE_EN || fencei_done)));"),
    (CORE, 1499, "assign c_fence_go = h_valid && !c_irq && !c_exc && h_done && h_fence && sq_drained;"),
    (CORE, 1500, "assign c_normal   = h_valid && !c_irq && !c_exc && h_done && !h_fence &&"),
    (CORE, 1501, "(h_ser == SER_NONE);"),
    (CORE, 1506, "assign c_trap   = c_irq || c_exc;"),
    (CORE, 1507, "assign c_commit = c_ser_go || c_fence_go || c_normal || c_amo_go;"),
    (CORE, 1508, "assign c_retire = c_trap || c_commit;"),
    (CORE, 1524, "assign c1_commit = (COMMIT_W == 2) && c_normal && !(h_mispredict && (!CKPT || RESTORE_REG)) &&"),
    (CORE, 1525, "hx_valid[1] && hx_done[1] && (hx_exc[1] == EXC_NONE) &&"),
    (CORE, 1521, "assign c_trains[k] = (hx_insn[k][6:0] == OPC_BRANCH) || (hx_insn[k][6:0] == OPC_JALR) ||"),
    (CORE, 1522, "(hx_insn[k][6:0] == OPC_JAL) || hx_ptaken[k];"),
    (CORE, 1526, "!hx_fence[1] && (hx_ser[1] == SER_NONE) &&"),
    (CORE, 1527, "(CKPT || !hx_mispredict[1]) && !(BP_EN && c_trains[0] && c_trains[1]);"),
    (CORE, 1528, "assign c_mret   = c_ser_go && (h_ser == SER_MRET);"),
    (CORE, 1529, "assign c_fencei = c_ser_go && (h_ser == SER_FENCEI);"),
    (CORE, 1532, "assign w_flush = c_trap || c_mret || c_fencei || (!CKPT && c_normal && h_mispredict);"),
    (CORE, 1560, "assign w_res_pick1 = g_alu[1].o_resolve &&"),
    (CORE, 1561, "(!g_alu[0].o_resolve ||"),
    (CORE, 1562, "((g_alu[1].r_x_rob - rob_head_idx) < (g_alu[0].r_x_rob - rob_head_idx)));"),
    (CORE, 1563, "assign w_res_v   = g_alu[0].o_resolve || g_alu[1].o_resolve;"),
    (CORE, 1578, "assign w_take = w_res_v && !rs_kill(w_res_rob);"),
    (CORE, 1581, "else if (adv)                 r_mp_v <= w_take && !w_flush;"),
    (CORE, 1590, "assign w_rs_v   = r_mp_v && !w_flush;"),
    (CORE, 1596, "assign w_rs_v   = w_res_v && !w_flush;"),
    (CORE, 1662, "assign w_irq_block = c_mret || (r_mret_shadow && !c_retire);"),
    (CORE, 1901, "assign cdb_v[0]    = c_csr_wb || (m_out_v ? m_has_rd : g_alu[0].o_wen);"),
    (CORE, 1906, "assign cdb_v[1]    = c_amo_wb || g_alu[1].o_wen || cb_wen;"),
    (LSU, 184, "assign sq_drained = (r_sq_cmt == r_sq_head);"),
    (LSU, 212, "if ((ds < sq_dist(ls_ent_sq[e], r_sq_head)) && !r_sq_addr_v[s]) ok = 1'b0;"),
    (LSU, 214, "ls_elig[e] = ls_ent_valid[e] && !w_a_hold &&"),
    (LSU, 215, "(ls_ent_store[e] || (ok && !r_wait[e] &&"),
    (LSU, 216, "(!r_ucw[e] || ((r_ucw_rob[e] == rob_head) && sq_drained))));"),
    (LSU, 280, "assign w_uc    = CACHE_EN && ((w_addr & UC_MASK) == UC_BASE) && (w_addr[31:16] != 16'h0200);"),
    (LSU, 281, "assign w_uc_ok = (r_a_rob == rob_head) && sq_drained;"),
    (LSU, 286, "assign w_uc_wait   = w_a_load & ~w_mis & w_uc & ~w_uc_ok;"),
    (LSU, 268, "(r_sq_addr[s] == w_addr[31:2]) && |(r_sq_strb[s] & w_strb) &&"),
    (LSU, 284, "assign w_a_load    = r_a_valid & ~r_a_store;"),
    (LSU, 285, "assign w_ld_fault  = w_a_load & w_mis;"),
    (LSU, 287, "assign w_ld_fwd    = w_a_load & ~w_mis & ~w_uc_wait & w_hit &"),
    (LSU, 288, "((r_sq_strb[w_hit_slot] & w_strb) == w_strb);"),
    (LSU, 289, "assign w_ld_replay = w_a_load & ~w_mis & ~w_uc_wait & w_hit & ~w_ld_fwd;"),
    (LSU, 290, "assign w_ld_mem    = w_a_load & ~w_mis & ~w_uc_wait & ~w_hit;"),
    (LSU, 299, "assign w_can_issue = ~r_req_v & (~r_out | drsp_valid);"),
    (LSU, 311, "assign w_b_rdy  = r_b_have | (r_b_mine & drsp_valid);"),
    (LSU, 312, "assign w_b_wb   = r_b_valid & r_b_claim & w_b_rdy;"),
    (LSU, 313, "assign w_b_free = ~r_b_valid | w_b_wb;"),
    (LSU, 317, "assign w_issue_ld = w_ld_mem & w_b_free & w_can_issue;"),
    (LSU, 318, "assign w_a_mv     = w_b_free & (w_ld_fwd | w_issue_ld);"),
    (LSU, 319, "assign w_a_hold   = (w_ld_fwd | w_ld_mem) & ~w_a_mv;"),
    (LSU, 325, "assign w_claim_a  = w_a_load & ~w_a_hold;"),
    (LSU, 326, "assign w_claim_b  = r_b_valid & ~w_b_wb & w_b_rdy;"),
    (LSU, 327, "assign cdb1_claim = w_claim_a | w_claim_b;"),
    (LSU, 329, "assign uc_busy   = (w_a_load & ~w_mis & w_uc & w_uc_ok) | (r_b_valid & r_b_uc) | r_uc_wb;"),
    (LSU, 330, "assign port_idle = ~r_out & ~r_req_v;"),
    (LSU, 369, "assign cb_wen   = w_b_wb & r_b_has_rd & ~w_b_err;"),
    (LSU, 370, "assign cb_exc   = w_b_err ? EXC_LFAULT : EXC_NONE;"),
    (LSU, 395, "assign dreq_valid = r_req_v | w_issue_ld | w_drain;"),
    (LSU, 421, "if (dreq_valid && dreq_ready) r_out <= 1'b1;"),
    (LSU, 423, "if (!r_req_v && dreq_valid && !dreq_ready) r_req_v <= 1'b1;"),
    (LSU, 439, "if (!w_b_wb && r_b_mine && drsp_valid) begin"),
    (TOP, 406, "assign w_fi_clean_want = w_fencei_req & ~r_fi_clean_done;"),
    (TOP, 407, "assign w_ic_inv_req    = w_fencei_req & r_fi_clean_done & ~r_fi_done;"),
    (TOP, 408, "assign w_fencei_done   = w_fencei_req & r_fi_done;"),
    (TOP, 433, "assign w_cl_want = w_fi_clean_want | w_ext_busy;"),
    (TOP, 434, "assign w_dready  = w_tgt_ready & ~w_cl_want;"),
    (TOP, 437, "assign w_drsp_valid = w_rsp_valid & r_outstanding;"),
    (TOP, 467, "assign w_dvalid       = w_dreq & ~w_cl_want;"),
    (TOP, 539, "assign w_cl_valid = w_cl_want & ~r_cl_wait & ~r_outstanding;"),
    (TOP, 688, "assign w_se_set   = w_drsp_valid & r_out_we & w_rsp_err;"),
    (TOP, 689, "assign w_be_valid = w_wb_err_valid | r_se_valid;"),
    (LSU, 333, "assign ca_valid = r_a_valid & (r_a_store | w_mis) & ~flush;"),
    (LSU, 340, "assign rs_dealloc_valid = r_a_valid & ~w_ld_replay & ~w_uc_wait & ~w_a_hold;"),
    (LSU, 380, "assign w_drain = ~w_a_load & (r_sq_head != r_sq_cmt) & w_can_issue;"),
    (LSU, 427, "r_sq_cmt <= r_sq_cmt + (SW+1)'(sq_commit);"),
    (LSU, 462, "r_sq_tail <= kill_sq_tail;"),
    (REN, 172, "return (v[0] && (t[0] == p)) || (v[1] && (t[1] == p));"),
    (REN, 176, "assign w_head1   = r_head + (FW+1)'(has_rd[0]);"),
    (REN, 179, "assign free_cnt  = r_tail - r_head;"),
    (REN, 183, "assign w_byp1 = {has_rd[0] && (rd[0] == rs1[1]), 1'b0};"),
    (REN, 185, "assign w_bypd = {has_rd[0] && (rd[0] == rd[1]),  1'b0};"),
    (REN, 194, "rdy1[s]   = !w_byp1[s] && (~r_busy[m1] | on_cdb(m1, cdb_valid, cdb_tag));"),
    (REN, 196, "pd_old[s] = w_bypd[s] ? pd_new[0] : r_spec_map[rd[s]];"),
    (RS, 156, "w_younger[e] = age > w_kill_age;"),
    (RS, 116, "w_hit1[e][c] = cdb_valid[c] && (cdb_tag[c] == r_ps1[e]) && !r_rdy1[e];"),
    (RS, 119, "w_ready[e] = r_valid[e] && !r_issued[e] && elig[e] &&"),
    (RS, 120, "(r_rdy1[e] || (|w_hit1[e])) &&"),
    (RS, 121, "(r_rdy2[e] || (|w_hit2[e]));"),
    (RS, 138, "sel_valid = sel_valid && sel_en;"),
    (RS, 182, "assign w_ins_idx[1] = ins_valid[0] ? w_free1 : w_free0;"),
    (ROB, 190, "else if (restore_valid) r_tail <= r_head + {1'b0, w_rs_dist} + 1'b1;"),
    (ROB, 175, "assign free_cnt     = (RW+1)'(ROB_ENTRIES) - w_count;"),
    (ROB, 258, "assign head_valid[0] = (w_count != '0);"),
    (ROB, 259, "assign head_valid[1] = (w_count > (RW+1)'(1));"),
]

STATUS = ("Stage-6 RTL (riscv-ip/gyrfalcon-rv32ima TASK-001 stage 6: gyrfalcon-A, the head A unit; "
          "stage 5 added the caches, fabric and CLINT, gyrfalcon_top, per-port stalls). "
          "Later stages add rows; a planned structure has no sheet until it is RTL.")


# ---------------------------------------------------------------------------
# The three-part decision table
# ---------------------------------------------------------------------------
def cite(path, snippet):
    """path:line of the one RTL line holding snippet, registered in CITES
    (stage 6 on): the quote must exist exactly once, or the run fails."""
    lines = open(os.path.join(REPO, path)).read().splitlines()
    hits = [i + 1 for i, line in enumerate(lines) if snippet in line]
    if len(hits) != 1:
        raise SystemExit(f"cite: {snippet!r} in {path} matches lines {hits}")
    CITES.append((path, hits[0], snippet))
    return f"{path}:{hits[0]}"


def decision_table(km, name, source, terms, invariants, outputs, note=""):
    """terms: [(name, verbatim RTL, cite)].  invariants: [(id, text, cite,
    pred(env) -> True when the combination is possible)].  outputs:
    [(name, fn(env) -> value)].  Every combination of the terms is a row; a
    row an invariant forbids is ILLEGAL(id).  Each invariant must remove at
    least one row and not all of them, or the run fails."""
    names = [t[0] for t in terms]
    km.table(f"{name}: terms", source, ["term", "definition (verbatim RTL)", "cite"],
             [list(t) for t in terms])
    rows, legal = [], 0
    removed = {inv[0]: 0 for inv in invariants}
    for bits in itertools.product((0, 1), repeat=len(names)):
        env = dict(zip(names, bits))
        bad = [inv[0] for inv in invariants if not inv[3](env)]
        for b in bad:
            removed[b] += 1
        if bad:
            rows.append(list(bits) + ["ILLEGAL " + ",".join(bad)] + ["-"] * len(outputs))
        else:
            legal += 1
            rows.append(list(bits) + ["legal"] + [int(f(env)) if isinstance(f(env), bool) else f(env)
                                                  for _, f in outputs])
    total = 2 ** len(names)
    for iid, n in removed.items():
        if n == 0 or n == total:
            raise SystemExit(f"{name}: invariant {iid} removes {n} of {total} rows "
                             f"(vacuous or inverted)")
    if invariants:
        km.table(f"{name}: invariants", source, ["#", "invariant", "cite", "rows removed"],
                 [[i[0], i[1], i[2], removed[i[0]]] for i in invariants])
    km.table(f"{name}: decision table ({legal} legal of {total})", source,
             names + ["legal"] + [o[0] for o in outputs], rows, note)


# ---------------------------------------------------------------------------
# Contract sheets
# ---------------------------------------------------------------------------
def build_core_contract(wb):
    rows = [
        ("Fetch", "imem_addr", "32", "out", "r_pc",
         "The PC register; changes only on a cycle with mem_wait = 0. Word aligned except after a "
         "misaligned target (which traps at the ROB head before anything fetched there commits).",
         "imem_addr is stable while mem_wait = 1", ""),
        ("Fetch", "imem_addr_next", "32", "out", "w_pc_d",
         "r_pc after this edge: the I$'s read address (rv32_icache PC_FREE = 1).",
         "imem_addr == last cycle's imem_addr_next whenever mem_wait was 0", "Stage 5"),
        ("Fetch", "imem_rdata", "64", "in", "memory | rv32_icache",
         "The 8-byte-aligned pair holding imem_addr in the same cycle (combinational read, the cacheless "
         "contract; the I$'s registered read of imem_addr_next, cached): [31:0] offset 0, [63:32] "
         "offset 4. From offset 4 the core takes one instruction.",
         "-", ""),
        ("Fetch", "imem_stall / imem_fault", "1 / 1", "in", "rv32_icache",
         "CACHE_EN: stall, the pair is not there (fetch takes nothing, the rest of the machine runs); "
         "fault, the pair's refill failed (one word taken, completed at dispatch as EXC_IFAULT).",
         "fault only with stall low", "Stage 5; 0 in the cacheless build"),
        ("Data", "dmem_req / dmem_ready", "1 / 1", "out / in", "gyrfalcon_lsu",
         "A request presented: the load in stage A that misses the store buffer, else the drain of the "
         "oldest committed store, else the one in the LSU's skid. Cacheless it is taken at once "
         "(dmem_ready not read); cached, valid / ready, and a request not taken stays presented, "
         "unchanged, until it is. Gated by mem_wait.",
         "presented and not taken -> the same request next cycle (GyrfalconSysTB's monitor); one "
         "access in flight", "Stage 5: the handshake"),
        ("Data", "dmem_wstrb", "4", "out", "gyrfalcon_lsu",
         "Nonzero only on a drain. A drained entry is a committed store; a wrong-path or trapped "
         "store never drains.",
         "writes + committed-in-buffer == retired stores at the stop (checked by GyrfalconTB on every run)",
         "The out-of-order replacement for peregrine's 'every request retires': a load may read on a wrong path"),
        ("Data", "dmem_addr / dmem_wdata", "32 / 32", "out", "gyrfalcon_lsu",
         "Word address; lane-aligned data with the strobes.", "-", ""),
        ("Data", "dmem_rdata / dmem_rvalid / dmem_rerr", "32 / 1 / 1", "in", "memory | gyrfalcon_top",
         "Cacheless: the word for the previous cycle's request (registered read). Cached: one response "
         "per accepted request, any number of cycles later (a D$ miss); rerr is its bus error (a load "
         "completes with EXC_LFAULT; a store's is the wrapper's, imprecise).",
         "rvalid only with an access in flight", "Stage 5: the response"),
        ("fence.i", "fencei_req / fencei_done", "1 / 1", "out / in", "commit / gyrfalcon_top",
         "CACHE_EN: fence.i at the ROB head with every committed store in memory asks the wrapper to "
         "clean the D$ and invalidate the I$; it commits on done.",
         "fencei_req holds until fence.i commits; no interrupt while it is up", "Stage 5"),
        ("Bus error", "irq_buserr / buserr_info / buserr_clear", "1 / 32 / 1", "in / in / out",
         "gyrfalcon_top", "CACHE_EN (rv32_csr BUSERR_EN): platform interrupt 16 and mbuserr "
         "{addr[31:2], overflow, valid}; a write to mbuserr pulses clear. Amber's failed write-back "
         "or a store's failed drain.", "-", "Stage 5"),
        ("Hold", "mem_wait", "1", "in", "memory",
         "1: every register in the core holds this cycle (adv = 0), and no request or retire happens.",
         "rvfi_valid && mem_wait never", ""),
        ("Interrupts", "irq_software / irq_timer / irq_external", "1 each", "in", "platform",
         "Levels. Sampled by rv32_csr into a registered decision; taken on the ROB head instruction.",
         "an interrupt never retires an empty ROB; never taken on an uncached load in flight or a "
         "fence.i in its sequence", "Stage 5: the CLINT and the interrupt suite (test_gyrfalcon_sys)"),
        ("RVFI", "rvfi_valid", "COMMIT_W", "out", "commit",
         "Per slot (slot 0 the older): an instruction leaves (commit or trap) this cycle, mem_wait = 0. "
         "Slot 1 retires only with slot 0, and only a plain commit (no trap, fence, serializing kind or "
         "mispredict).",
         "rvfi_valid[1] implies rvfi_valid[0]; rvfi_order[1] == rvfi_order[0] + 1", ""),
        ("RVFI", "rvfi_trap / rvfi_trap_cause", "per slot", "out", "commit",
         "The head trapped (exception, or interrupted); the mcause written. Slot 0 only.",
         "trap beat: rvfi_rd_addr == 0, no memory mask, next beat at rvfi_pc_wdata", ""),
        ("RVFI", "rvfi_rd_addr / rvfi_rd_wdata", "5 / 32", "out", "commit",
         "rd and its value (PRF read at commit; the CSR's old value for a CSR op); 0 for none or a trap.",
         "rd_addr == 0 implies rd_wdata == 0", ""),
        ("RVFI", "rvfi_mem_*", "-", "out", "commit",
         "Committed load / store: word address, byte mask, the word read, lane-aligned store data.",
         "-", ""),
        ("RVFI", "rvfi_rob_idx / rvfi_iss_seq / rvfi_dsp_lat", "per slot RW / 16 / 16", "out", "commit",
         "ROB index; issue sequence number (station selects in order, ALU0 / ALU1 / LS within a cycle); "
         "dispatch-to-commit cycles (G19).", "rvfi_rob_idx[1] == rvfi_rob_idx[0] + 1", ""),
        ("RVFI", "rvfi_bp_*", "-", "out", "commit",
         "Predictor observation: the guess fetch followed for this instruction (taken, target); "
         "rvfi_bp_mispredict marks a branch / JALR whose next PC was not the one followed (repaired by "
         "the flush at commit, FLUSH_RESTART, or the restore at resolution, CKPT_RESTORE).",
         "bp_pred_target == 0 unless bp_pred_taken; a JAL or a trap never flags", ""),
    ]
    contract_sheet(wb, "C_core_ports", "gyrfalcon_core ports",
                   "Contracts at the core boundary. " + STATUS, rows)


def build_internal_contract(wb):
    rows = [
        ("CDB", "cdb_v[0] / cdb_tag[0] / cdb_data[0]", "1 / PW / 32", "-", "head CSR unit | M unit | ALU0",
         "A result: writes the PRF and clears the busy bit at the edge; wakes station entries and the "
         "dispatching instructions this cycle. Priority CSR, multiplier, divider, ALU0 (which holds).",
         "c_csr_wb never with an M result or ALU0 (a serializing instruction runs alone)", ""),
        ("CDB", "cdb_v[1] / cdb_tag[1] / cdb_data[1]", "1 / PW / 32", "-", "ALU1 | LSU stage B",
         "As CDB0.", "ALU1 valid and cb_wen never together: ALU1's select is off in the cycle a load "
         "claims CDB1 (cdb1_claim: A moving a load to B, or B re-claiming after a late response)",
         "The LSU first (G11); the M unit is on CDB0 (stage 2)"),
        ("CDB", "tags vs data", "-", "-", "-",
         "cdb_v and cdb_tag come from registers (execute register, B register); cdb_data is late "
         "(ALU output, aligned load word) and goes only to the PRF and the operand muxes.",
         "select never depends on cdb_data", "The wakeup/select timing argument"),
        ("Completion", "cmp_valid[0..2] / cmp_idx", "3 / 3 x RW", "-", "ALU0; ALU1 or LSU B; LSU A",
         "Marks a ROB entry done with its exception, next PC (ALU ports), memory fields and operand "
         "values.", "the three indices differ in a cycle", ""),
        ("Station", "ins_valid[1:0] / ins_rdy1 / ins_rdy2", "-", "in", "dispatch",
         "Two insert ports with the sources' readiness (not busy, or on a CDB this cycle). Port 0 takes "
         "the lowest free entry, port 1 the next.",
         "an unused source is p0 and ready; inserts <= free_count; LS port 1 is 0", ""),
        ("Station", "sel_valid / sel_byp1 / sel_byp2", "-", "out", "station",
         "Oldest ready entry; bypass one-hot names the CDB carrying a source woken this cycle.",
         "sel_byp is one-hot or zero", ""),
        ("Station (LS)", "dealloc / replay", "-", "in", "gyrfalcon_lsu",
         "A's verdict on the entry it holds: done (dealloc), back to waiting (replay: a partial "
         "overlap, or an uncached load before it is the drained head), or neither while A holds it.",
         "at most one of dealloc / replay a cycle; while A holds, the LS station does not select", ""),
        ("Rename", "alloc[1:0] / pd_new[1:0]", "2 / 2 x PW", "in / out", "dispatch",
         "Pops the free list per slot for an rd other than x0; slot 1 takes the entry after slot 0's. "
         "Slot 1's sources and old mapping see slot 0's rd (intra-pair bypass).",
         "alloc[1] implies the slot-0 dispatch; allocations <= free_cnt (dispatch stalls)", ""),
        ("Rename", "commit_alloc[1:0] / commit_pd_old", "2 / 2 x PW", "in", "commit",
         "Pushes the old mappings in order, advances the committed head, writes the committed map "
         "(slot 1 last).",
         "free-list conservation: [chead, tail) always holds ROB_ENTRIES registers", "Targeted formal, planned"),
        ("Store buffer", "sq_alloc / sq_commit / drain", "1 / 2 / -", "-", "dispatch / commit / LSU",
         "Program-order allocation (one a cycle: one memory op per dispatch pair); commit pointer, "
         "advanced by 0..2; in-order drain of committed entries, one a cycle.",
         "head <= cmt <= tail (with wrap)", ""),
        ("Checkpoint", "ckpt_save / ckpt_slot / ckpt_id", "1 / 1 / CKW", "in", "dispatch",
         "gyrfalcon_rename snapshots the speculative map and free-list head into checkpoint ckpt_id, "
         "including slot 0's allocation and, when the checkpointed instruction is slot 1 "
         "(ckpt_slot), slot 1's. One checkpoint a cycle; ckpt_id is the ring tail.",
         "ckpt_save only with a dispatching branch / JALR and the ring not full", "CKPT_RESTORE only"),
        ("Checkpoint", "restore / restore_id", "1 / CKW", "in", "w_rs_v",
         "The speculative map and free-list head take checkpoint restore_id; busy-bit allocation is "
         "blocked that cycle. ROB: tail = branch + 1. LSU: store-buffer tail = the branch's snapshot. "
         "Stations: entries younger than kill_rob are cleared.",
         "restore never with a flush; never with a dispatch (w_fire0 requires !w_rs_v)",
         "In the ALU's resolution cycle (RESTORE_REG = 0, the default); a cycle later in the registered variant"),
        ("Kill", "kill_valid / kill_rob", "1 / RW", "in", "w_rs_v / w_rs_rob",
         "Age by ROB distance from the head: an entry with (rob - head) > (kill_rob - head) is "
         "younger and dies, in the stations, the LSU's A and B stages, the execute registers and the "
         "M unit.", "the branch itself and everything older survive", ""),
    ]
    contract_sheet(wb, "C_internal", "gyrfalcon internal interfaces",
                   "Contracts between the core's blocks. " + STATUS, rows)


# ---------------------------------------------------------------------------
# Decision sheets
# ---------------------------------------------------------------------------
def build_dispatch(wb):
    km = new_kmap_sheet(wb, "D_dispatch", widths=(34, 12, 12, 12, 12, 12, 12, 12))
    km.sheet_intro("Dispatch: fetch buffer, stall, fire, steering (two slots)", [STATUS])
    decision_table(
        km, "Fetch take (w_fb_take)", f"{CORE}:363-393",
        [("rem2", "w_fb_rem == 2: both buffer slots stay", f"{CORE}:392"),
         ("rem1", "w_fb_rem == 1: one stays (moved to slot 0)", f"{CORE}:393"),
         ("stall", "w_f_stall = CACHE_EN && imem_stall: the I$ has not delivered the pair", f"{CORE}:376"),
         ("flt", "w_f_flt = CACHE_EN && imem_fault: the pair's refill failed", f"{CORE}:377"),
         ("off4", "r_pc[2]: the PC is at offset 4 of its pair", f"{CORE}:391"),
         ("fp0_t", "w_fp0_t: the predictor guesses the first fetched word taken (never on a fault)",
          f"{CORE}:378")],
        [("I1", "the buffer keeps two or one or none, not two and one", f"{CORE}:388",
          lambda e: not (e["rem2"] and e["rem1"])),
         ("I2", "a faulted fetch is not followed by a guess: w_fp0_t = !w_f_flt && ...", f"{CORE}:378",
          lambda e: not (e["flt"] and e["fp0_t"])),
         ("I3", "the I$ presents a fault only with its stall low (rv32_icache: fetch_fault = "
          "w_fault_line & ~w_inv_take, stall = ~(w_hit | w_fault_line) | w_inv_take)", f"{CORE}:376",
          lambda e: not (e["stall"] and e["flt"]))],
        [("w_f_avail", lambda e: 0 if e["stall"] else 1 if (e["off4"] or e["fp0_t"] or e["flt"]) else 2),
         ("w_fb_take", lambda e: 0 if e["rem2"] else
          (0 if e["stall"] else 1) if e["rem1"] else
          (0 if e["stall"] else 1 if (e["off4"] or e["fp0_t"] or e["flt"]) else 2))],
        "Fetch fills what the buffer does not keep, from the pair: a pair that dispatched only its "
        "first slot keeps the second (no refetch). A word guessed taken ends the take: the word "
        "behind it is off the guessed path. Stage 5: an I$ stall delivers nothing (the take is 0 "
        "with one slot free too -- the stage-4 rem1 row took one unconditionally, which on the cached "
        "build buffered a word the I$ had not delivered); a faulted fetch delivers one word, zero, "
        "marked r_fb_flt, which dispatch completes as EXC_IFAULT. The next PC is the last taken "
        "word's guessed target when it is guessed taken, else r_pc + 4 x take (w_pc_seq).")
    decision_table(
        km, "Fetch PC priority (r_pc, and the I$ read address imem_addr_next)", f"{CORE}:405-420",
        [("w_flush", "commit flushes (trap, mret, fence.i; a mispredict under FLUSH_RESTART)", f"{CORE}:1532"),
         ("w_rs_v", "a checkpoint restore this cycle (CKPT_RESTORE)", f"{CORE}:1596"),
         ("w_dec_redirect", "a dispatching slot redirects at decode", f"{CORE}:714")],
        [("I1", "a restore never shares a cycle with a flush: w_rs_v = w_res_v && !w_flush "
          "(likewise r_mp_v && !w_flush in the registered variant)", f"{CORE}:1596",
          lambda e: not (e["w_flush"] and e["w_rs_v"])),
         ("I2", "a decode redirect needs a dispatch, and w_fire0 requires !w_flush && !w_rs_v",
          f"{CORE}:706", lambda e: not (e["w_dec_redirect"] and (e["w_flush"] or e["w_rs_v"])))],
        [("w_pc_d (r_pc <=)", lambda e: "w_redirect_pc" if e["w_flush"] else "w_rs_tgt" if e["w_rs_v"] else
          "w_dec_target" if e["w_dec_redirect"] else "w_pc_seq"),
         ("buffer emptied", lambda e: bool(e["w_flush"] or e["w_rs_v"] or e["w_dec_redirect"]))],
        "The oldest repair wins: a flush (the head), then a restore (an executed branch), then a "
        "decode redirect (the youngest). The invariants make the priority moot in hardware; the RTL "
        "order is still the age order. Stage 5: the same mux is imem_addr_next, the I$'s read "
        "address (PC_FREE = 1: the PC moves on a redirect while the I$ stalls, and the I$ reads "
        "where it goes).")
    decision_table(
        km, "Decode redirect (d_redir[s]) and the followed next PC (d_pnpc[s])", f"{CORE}:532-546",
        [("jal_ok", "d_jal_ok[s]: a JAL with an aligned target", f"{CORE}:532"),
         ("followed", "r_fb_npc[s] == d_jal_target[s]: fetch followed the JAL to its target", f"{CORE}:544"),
         ("br_jalr", "d_branch[s] || d_jalr[s]", f"{CORE}:541"),
         ("pt", "r_fb_pt[s]: fetch guessed this slot taken", f"{CORE}:545")],
        [("I1", "a JAL is neither a branch nor a JALR: jal_ok excludes br_jalr", f"{CORE}:533",
          lambda e: not (e["jal_ok"] and e["br_jalr"])),
         ("I2", "followed is a JAL comparison: drawn as 0 unless jal_ok", f"{CORE}:544",
          lambda e: e["jal_ok"] or not e["followed"])],
        [("d_redir", lambda e: (not e["followed"]) if e["jal_ok"] else (e["pt"] and not e["br_jalr"])),
         ("d_redir_tgt", lambda e: ("jal target" if e["jal_ok"] else "pc+4")
          if ((not e["followed"]) if e["jal_ok"] else (e["pt"] and not e["br_jalr"])) else "-"),
         ("d_pnpc", lambda e: "jal target" if e["jal_ok"] else "r_fb_npc" if e["br_jalr"] else "pc+4")],
        "Decode repairs what it can know: a JAL's target, and a guess on a non-control word (a stale "
        "BTB entry; d_ctl excludes a misaligned-target JAL only through jal_ok, which traps instead). A "
        "branch or JALR keeps fetch's next PC as d_pnpc, which the ALU checks (o_mispredict).")
    decision_table(
        km, "w_stall0 (slot 0)", f"{CORE}:687-695",
        [("rob_none", "rob_free == 0", f"{ROB}:175"),
         ("need_preg", "d_has_rd[0] && rn_free_cnt == 0", f"{CORE}:688"),
         ("no_station", "d_to_alu[0] && !w_s0_alu0 && !w_s0_alu1", f"{CORE}:689"),
         ("ls_blocked", "(d_mem[0] && ls_full) || (d_mem[0] && d_we[0] && sq_full)", f"{CORE}:690-691"),
         ("ckpt_full", "d_ckpt[0] && ck_full: a branch / JALR with every checkpoint taken", f"{CORE}:693"),
         ("ser_wait", "(d_serial[0] && !rob_empty) || r_ser_busy", f"{CORE}:692-695")],
        [("I1", "no free register only with the ROB full (sizing invariant, NUM_PREGS = 32 + "
          "ROB_ENTRIES): need_preg implies rob_none", f"{REN}:179",
          lambda e: not (e["need_preg"] and not e["rob_none"])),
         ("I2", "an instruction is at most one of: an ALU op, a memory op, a serializing instruction "
          "(d_to_alu excludes d_mem and d_serial): no_station and ls_blocked never together",
          f"{CORE}:530", lambda e: not (e["no_station"] and e["ls_blocked"])),
         ("I3", "a checkpointed instruction is a branch or JALR, an ALU op: ckpt_full and ls_blocked "
          "never together", f"{CORE}:536", lambda e: not (e["ckpt_full"] and e["ls_blocked"]))],
        [("w_stall0", lambda e: any(e.values()))],
        "Any legal 1 stalls slot 0 (and so slot 1). Rows with need_preg = 1 and rob_none = 0 are "
        "ILLEGAL(I1); the rename suite counts both together. ckpt_full is 0 under FLUSH_RESTART.")
    km.kmap("w_fire0", f"{CORE}:706",
            "w_fire0 = r_fb_v[0] && !w_stall0 && !w_flush && !w_rs_v",
            [("fb_v0", "the buffer's slot 0 holds an instruction", f"{CORE}:706"),
             ("w_stall0", "the OR above", f"{CORE}:687"),
             ("w_flush", "commit flushes this cycle", f"{CORE}:1532"),
             ("w_rs_v", "a checkpoint restore this cycle", f"{CORE}:1596")],
            lambda v, st, f, r: None if (f and r) else int(v and not st and not f and not r),
            "EXACTLY ONE 1-cell (valid, no stall, no flush, no restore). A 1 under w_flush or w_rs_v "
            "would dispatch an instruction the repair is discarding (the buffer empties that cycle).",
            depends_only_on="these four; every structural limit is folded into w_stall0.",
            rtl_sop="fb_v0 & !w_stall0 & !w_flush & !w_rs_v",
            relations=[("a restore is never with a flush (w_rs_v = w_res_v && !w_flush)",
                        lambda v, st, f, r: not (f and r), f"{CORE}:1596")])
    decision_table(
        km, "w_fire1 (slot 1 beside slot 0)", f"{CORE}:696-707",
        [("fire0", "w_fire0", f"{CORE}:706"),
         ("fb_v1", "r_fb_v[1]: the buffer holds a second instruction", f"{CORE}:707"),
         ("pair_rule", "d_serial[1] || d_serial[0] || d_redir[0] || (d_jump[0] && !d_jal_ok[0])",
          f"{CORE}:704-705"),
         ("ckpt_pair", "d_ckpt[1] && (d_ckpt[0] || ck_full): one checkpoint a cycle", f"{CORE}:702"),
         ("mem_pair", "d_mem[1] && d_mem[0] (one LS insert a cycle)", f"{CORE}:700"),
         ("res1", "the other w_stall1 terms: ROB < 2 free, registers for both, slot-1 station room, "
          "LS / store buffer full", f"{CORE}:696-701")],
        [],
        [("w_fire1", lambda e: e["fire0"] and e["fb_v1"] and not e["pair_rule"]
          and not e["ckpt_pair"] and not e["mem_pair"] and not e["res1"])],
        "One legal 1 row. DISPATCH_W = 1 ties w_fire1 to 0. Slot 1 never dispatches alone: the "
        "buffer keeps it, and it becomes slot 0 next cycle. A JAL the predictor followed to its "
        "target does not redirect, so its target word dispatches beside it.")
    decision_table(
        km, "Slot-0 steering (w_s0_alu0 / w_s0_alu1)", f"{CORE}:675-677",
        [("d_to_alu", "!d_exc && !d_serial && !d_mem && !d_fence", f"{CORE}:530"),
         ("d_m", "rv32i_decode.m_op (an M op: ALU1's station only)", f"{CORE}:675"),
         ("alu0_full", "g_alu[0].w_full", f"{CORE}:675"),
         ("alu1_full", "g_alu[1].w_full", f"{CORE}:676"),
         ("ge", "alu0_free >= alu1_free", f"{CORE}:676")],
        [("I1", "a full station has 0 free entries: alu0_full and not alu1_full implies !ge", f"{CORE}:676",
          lambda e: not (e["alu0_full"] and not e["alu1_full"] and e["ge"])),
         ("I2", "alu1_full and not alu0_full implies ge", f"{CORE}:676",
          lambda e: not (e["alu1_full"] and not e["alu0_full"] and not e["ge"])),
         ("I3", "an M op is an ALU-class instruction (not exception, serializing, memory or fence): "
          "d_m implies d_to_alu", f"{CORE}:530",
          lambda e: not (e["d_m"] and not e["d_to_alu"]))],
        [("w_s0_alu0", lambda e: e["d_to_alu"] and not e["d_m"] and not e["alu0_full"]
          and (e["alu1_full"] or e["ge"])),
         ("w_s0_alu1", lambda e: (e["d_to_alu"]
                                  and not (e["d_to_alu"] and not e["d_m"] and not e["alu0_full"]
                                           and (e["alu1_full"] or e["ge"]))
                                  and not e["alu1_full"]))],
        "Never both 1. An M op goes to ALU1 or nowhere (then slot 0 stalls). Both 0 with an ALU op "
        "only when both stations are full.")
    decision_table(
        km, "Slot-1 steering (w_s1_alu0 / w_s1_alu1)", f"{CORE}:678-682",
        [("d_to_alu1", "d_to_alu[1]", f"{CORE}:530"),
         ("d_m1", "d_m[1]", f"{CORE}:680"),
         ("f0z", "w_f0 == 0: ALU0 has no entry left after slot 0's choice", f"{CORE}:678"),
         ("f1z", "w_f1 == 0: ALU1 likewise", f"{CORE}:679"),
         ("ge1", "w_f0 >= w_f1", f"{CORE}:681")],
        [("I1", "f0z and not f1z implies !ge1 (0 < w_f1)", f"{CORE}:681",
          lambda e: not (e["f0z"] and not e["f1z"] and e["ge1"])),
         ("I2", "f1z implies ge1 (w_f0 >= 0)", f"{CORE}:681",
          lambda e: not (e["f1z"] and not e["ge1"])),
         ("I3", "d_m1 implies d_to_alu1", f"{CORE}:530",
          lambda e: not (e["d_m1"] and not e["d_to_alu1"]))],
        [("w_s1_alu0", lambda e: e["d_to_alu1"] and not e["d_m1"] and not e["f0z"]
          and (e["f1z"] or e["ge1"])),
         ("w_s1_alu1", lambda e: e["d_to_alu1"]
          and not (e["d_to_alu1"] and not e["d_m1"] and not e["f0z"] and (e["f1z"] or e["ge1"]))
          and not e["f1z"])],
        "The slot-0 rule on the counts slot 0 leaves. Both slots in one station uses its second "
        "insert port (gyrfalcon_rs port 1 takes the next free entry). Both 0 with an ALU op: no room "
        "left for slot 1, which waits in the buffer.")


def build_commit(wb):
    km = new_kmap_sheet(wb, "D_commit", widths=(30, 10, 10, 10, 10, 10, 10, 10, 12, 10, 10))
    km.sheet_intro("Commit at the ROB head", [STATUS,
                   "One instruction a cycle. Priority: interrupt > exception > the head's own commit."])
    decision_table(
        km, "Commit outcome", f"{CORE}:1487-1532",
        [("h_valid", "ROB not empty", f"{ROB}:258"),
         ("irq", "csr_irq_pending (registered) && !lsu_uc_busy && !w_fi_req && !am_busy: not while an "
          "uncached load is in flight (it is the head, and its read cannot be undone), nor once fence.i's "
          "cache sequence has started, nor once the head A unit has started (stage 6)", f"{CORE}:1493"),
         ("exc", "(h_done && (h_exc != EXC_NONE)) || hc_ill || am_exc_v (the head A unit's fault, stage 6)", f"{CORE}:1496"),
         ("ser", "h_ser != SER_NONE", f"{CORE}:1497"),
         ("fence", "h_fence", f"{CORE}:1499"),
         ("done", "h_done", f"{CORE}:1500"),
         ("drained", "sq_drained (committed stores all in memory) and, cached, fencei_done (the D$ "
          "clean and the I$ invalidate are done); for a serializing head only fence.i reads it, "
          "mapped here as 'fence.i waits'", f"{CORE}:1418"),
         ("amo", "am_done && !am_exc_v: the head A unit has finished an A op without a fault and "
          "holds CDB1 this cycle (stage 6)", cite(CORE, "assign c_amo_go = am_done && !am_exc_v && !c_irq;"))],
        [("I1", "ser and fence are different instructions: never both", f"{CORE}:1499",
          lambda e: not (e["ser"] and e["fence"])),
         ("I2", "a fence completes at dispatch: fence implies done", f"{CORE}:1499",
          lambda e: not (e["fence"] and not e["done"])),
         ("I3", "a serializing head (CSR op, mret, fence.i; ecall / ebreak carry SER_NONE) is never done: "
          "it executes at the head (alloc_done = d_exc || d_fence); its exc can only be hc_ill",
          f"{CORE}:1496", lambda e: not (e["ser"] and e["done"])),
         ("I4", "an empty ROB has no head state: !h_valid forces the rest to 0 in this table",
          f"{ROB}:258", lambda e: e["h_valid"] or not any(v for k, v in e.items() if k != "h_valid")),
         ("I5", "an A op at the head is never done, serializing or a fence, and a finished one has no "
          "fault (amo excludes am_exc_v; nothing else can raise exc for a not-done, non-CSR head)",
          cite(CORE, "assign h_amo = A_EXT && h_valid && !h_done && (h_insn[6:0] == OPC_AMO);"),
          lambda e: not (e["amo"] and (e["done"] or e["ser"] or e["fence"] or e["exc"]))),
         ("I6", "no interrupt is taken while the head A unit is busy, so never with amo",
          cite(CORE, "assign c_irq      = h_valid && csr_irq_pending && !lsu_uc_busy && !w_fi_req && !am_busy;"),
          lambda e: not (e["amo"] and e["irq"]))],
        [("c_irq", lambda e: e["h_valid"] and e["irq"]),
         ("c_exc", lambda e: e["h_valid"] and not e["irq"] and e["exc"]),
         ("c_ser_go(fence.i)", lambda e: e["h_valid"] and not e["irq"] and not e["exc"] and e["ser"]
          and e["drained"]),
         ("c_fence_go", lambda e: e["h_valid"] and not e["irq"] and not e["exc"] and e["done"]
          and e["fence"] and e["drained"]),
         ("c_normal", lambda e: e["h_valid"] and not e["irq"] and not e["exc"] and e["done"]
          and not e["fence"] and not e["ser"]),
         ("c_amo_go", lambda e: e["h_valid"] and not e["irq"] and not e["exc"] and e["amo"])],
        "At most one output is 1 on every legal row. The serializing column is drawn for fence.i (the "
        "only one that reads drained); a CSR op or mret goes whenever ser = 1 and no irq / exc.")
    km.kmap("w_flush", f"{CORE}:1532",
            "w_flush = c_trap || c_mret || c_fencei || (!CKPT && c_normal && h_mispredict)",
            [("c_trap", "c_irq || c_exc", f"{CORE}:1506"),
             ("c_redir_ser", "c_mret || c_fencei (a serializing commit that redirects)", f"{CORE}:1528-1529"),
             ("c_normal", "the head's normal commit", f"{CORE}:1500"),
             ("h_mispredict", "the head's mispredict bit", f"{CORE}:1532"),
             ("CKPT", "RECOVERY_MODE == CKPT_RESTORE (a parameter)", f"{CORE}:1532")],
            lambda t, s, n, m, c: (None if (t and (s or n)) or (s and n)
                                   else int(t or s or (n and m and not c))),
            "c_trap, c_redir_ser and c_normal are mutually exclusive (X where two are 1). The flush is "
            "every trap, every mret / fence.i, and under FLUSH_RESTART a normal commit with the "
            "mispredict bit. Under CKPT_RESTORE a mispredict was repaired by its restore at "
            "resolution and commits like any instruction.",
            depends_only_on="these five; the redirect target is a separate mux (w_redirect_pc).",
            rtl_sop="c_trap | c_redir_ser | c_normal & h_mispredict & !CKPT",
            relations=[("c_trap excludes the head's commit (c_ser_go and c_normal require !c_irq && !c_exc)",
                        lambda t, s, n, m, c: not (t and (s or n)), f"{CORE}:1497-1500"),
                       ("a head is serializing or normal, never both",
                        lambda t, s, n, m, c: not (s and n), f"{CORE}:1500-1501")])
    km.kmap("c1_commit (the second commit slot)", f"{CORE}:1524-1527",
            "c1_commit = (COMMIT_W == 2) && c_normal && !(h_mispredict && (!CKPT || RESTORE_REG)) && hx_valid[1] && hx_done[1] && "
            "(hx_exc[1] == EXC_NONE) && !hx_fence[1] && (hx_ser[1] == SER_NONE) && "
            "(CKPT || !hx_mispredict[1]) && !(BP_EN && c_trains[0] && c_trains[1])",
            [("c_normal", "slot 0 commits normally", f"{CORE}:1500"),
             ("h_mis", "h_mispredict && (!CKPT || RESTORE_REG): slot 0 is a mispredict whose wrong path may "
              "not be removed yet (FLUSH_RESTART or the registered restore)", f"{CORE}:1524"),
             ("ready1", "hx_valid[1] && hx_done[1]: the entry behind the head is complete", f"{CORE}:1525"),
             ("plain1", "no exception, fence or serializing kind in slot 1, and no mispredict under "
              "FLUSH_RESTART", f"{CORE}:1525-1527"),
             ("train2", "BP_EN && c_trains[0] && c_trains[1]: both would train the predictor "
              "(one update a cycle)", f"{CORE}:1521-1527")],
            lambda n, m, r, p, t: int(n and not m and r and p and not t),
            "EXACTLY ONE 1-cell. Slot 1 never commits with a slot-0 trap, serializing commit or fence, "
            "nor behind a slot-0 mispredict under FLUSH_RESTART or the registered restore (the "
            "same-cycle default has already removed the wrong path), so recovery and rv32_csr stay single-slot (Micro Architect decision 2026-11-29), and "
            "never as a second predictor update in the cycle.",
            depends_only_on="these five (and COMMIT_W = 2).",
            rtl_sop="c_normal & !h_mis & ready1 & plain1 & !train2")
    km.kmap("w_irq_block (mret progress rule)", f"{CORE}:1662",
            "w_irq_block = c_mret || (r_mret_shadow && !c_retire)",
            [("c_mret", "an mret commits", f"{CORE}:1528"),
             ("r_mret_shadow", "w_irq_block last cycle", f"{CORE}:1665"),
             ("c_retire", "the head leaves", f"{CORE}:1508")],
            lambda m, s, r: None if (m and not r) else int(m or (s and not r)),
            "Holds the interrupt decision low from an mret until the next instruction leaves the head. "
            "X where c_mret without c_retire (an mret commit is a retire).",
            rtl_sop="c_mret | r_mret_shadow & !c_retire",
            relations=[("c_mret implies c_retire", lambda m, s, r: not (m and not r), f"{CORE}:1507-1528")])
    km.kmap("hc_ill (head CSR unit)", f"{CORE}:1475",
            "hc_ill = hc_is_csr && (!hc_exists || (hc_wen && (hc_addr[11:10] == 2'b11)))",
            [("hc_is_csr", "h_valid && h_ser == SER_CSR", f"{CORE}:1475"),
             ("hc_exists", "rv32_csr.r_exists", f"{CORE}:1475"),
             ("hc_wen", "(hc_f3[1:0] == CSR_RW) || (h_insn[19:15] != 5'd0)", f"{CORE}:1467"),
             ("ro", "hc_addr[11:10] == 2'b11 (read-only range)", f"{CORE}:1475")],
            lambda c, x, w, r: int(c and (not x or (w and r))),
            "Illegal when the CSR is missing, or when the op writes a read-only CSR. A read of a "
            "read-only CSR (csrrs with rs1 = x0) is legal.",
            rtl_sop="hc_is_csr & !hc_exists | hc_is_csr & hc_wen & ro")


def build_lsu(wb):
    km = new_kmap_sheet(wb, "D_lsu", widths=(30, 10, 10, 10, 10, 12, 12, 12, 12, 12))
    km.sheet_intro("LSU: load outcome in stage A, eligibility, the data port", [STATUS])
    decision_table(
        km, "Load outcome in stage A", f"{LSU}:280-290",
        [("a_load", "r_a_valid & ~r_a_store", f"{LSU}:284"),
         ("mis", "w_mis (half: offset bit 0; word: offset != 0)", f"{LSU}:285"),
         ("uc", "w_uc: CACHE_EN, the uncached window, not the CLINT", f"{LSU}:280"),
         ("uc_ok", "w_uc_ok: the load is the ROB head and every committed store drained", f"{LSU}:281"),
         ("hit", "w_hit: an older entry with its address overlaps the load's bytes", f"{LSU}:268"),
         ("cover", "(r_sq_strb[w_hit_slot] & w_strb) == w_strb", f"{LSU}:288")],
        [("I1", "cover is defined only for a hit: !hit rows are drawn with cover = 0", f"{LSU}:288",
          lambda e: e["hit"] or not e["cover"]),
         ("I2", "an uncached load at the head with the buffer drained has no older store to hit "
          "(the head has no older instruction, and drained means no committed entry is left)",
          f"{LSU}:281", lambda e: not (e["uc"] and e["uc_ok"] and e["hit"]))],
        [("w_ld_fault", lambda e: e["a_load"] and e["mis"]),
         ("w_uc_wait", lambda e: e["a_load"] and not e["mis"] and e["uc"] and not e["uc_ok"]),
         ("w_ld_fwd", lambda e: e["a_load"] and not e["mis"] and not (e["uc"] and not e["uc_ok"])
          and e["hit"] and e["cover"]),
         ("w_ld_replay", lambda e: e["a_load"] and not e["mis"] and not (e["uc"] and not e["uc_ok"])
          and e["hit"] and not e["cover"]),
         ("w_ld_mem", lambda e: e["a_load"] and not e["mis"] and not (e["uc"] and not e["uc_ok"])
          and not e["hit"])],
        "With a_load = 1 exactly one of fault / uc_wait / fwd / replay / mem is 1 on every legal row. "
        "An uncached load (G15) goes to the port only as the drained head; before that it replays "
        "and waits (r_ucw). It never forwards (I2).")
    decision_table(
        km, "Stage A: move to B, hold, and the CDB1 claim", f"{LSU}:317-327",
        [("a_load", "r_a_valid & ~r_a_store", f"{LSU}:284"),
         ("fwd", "w_ld_fwd", f"{LSU}:287"),
         ("mem", "w_ld_mem", f"{LSU}:290"),
         ("b_free", "w_b_free = ~r_b_valid | w_b_wb: B is empty next cycle", f"{LSU}:313"),
         ("can_issue", "w_can_issue: the port can take a request now", f"{LSU}:299")],
        [("I1", "fwd and mem are outcomes of a load in A, and exclusive", f"{LSU}:287-290",
          lambda e: not (e["fwd"] and e["mem"]) and (e["a_load"] or not (e["fwd"] or e["mem"])))],
        [("w_issue_ld", lambda e: e["mem"] and e["b_free"] and e["can_issue"]),
         ("w_a_mv", lambda e: e["b_free"] and (e["fwd"] or (e["mem"] and e["can_issue"]))),
         ("w_a_hold", lambda e: (e["fwd"] or e["mem"]) and
          not (e["b_free"] and (e["fwd"] or (e["mem"] and e["can_issue"])))),
         ("w_claim_a", lambda e: e["a_load"] and not ((e["fwd"] or e["mem"]) and
          not (e["b_free"] and (e["fwd"] or (e["mem"] and e["can_issue"])))))],
        "A held load (w_a_hold) stays in A and blocks the LS station's select; it claims no CDB1 slot, "
        "so ALU1 keeps selecting while a load waits on a miss. Cacheless, b_free and can_issue are "
        "always 1 here and the claim is stage 4's (any load in A). cdb1_claim = w_claim_a | w_claim_b.")
    decision_table(
        km, "Stage B: writeback and the re-claim", f"{LSU}:311-326",
        [("b_valid", "r_b_valid", f"{LSU}:312"),
         ("claim", "r_b_claim: CDB1 is B's this cycle (cdb1_claim last cycle)", f"{LSU}:312"),
         ("have", "r_b_have: B's word is held (forwarded, or a response captured)", f"{LSU}:311"),
         ("mine", "r_b_mine: B's word is still to come from the port", f"{LSU}:311"),
         ("rsp", "drsp_valid: the response to the access in flight", f"{LSU}:311")],
        [("I1", "B's word is held or still coming, never both", f"{LSU}:439",
          lambda e: not (e["have"] and e["mine"])),
         ("I2", "an empty B holds no word (have and mine clear with it)", f"{LSU}:439",
          lambda e: e["b_valid"] or not (e["have"] or e["mine"]))],
        [("w_b_rdy", lambda e: e["have"] or (e["mine"] and e["rsp"])),
         ("w_b_wb", lambda e: e["b_valid"] and e["claim"] and (e["have"] or (e["mine"] and e["rsp"]))),
         ("w_b_free", lambda e: not e["b_valid"] or (e["claim"] and (e["have"] or (e["mine"] and e["rsp"])))),
         ("w_claim_b", lambda e: e["b_valid"] and not (e["claim"] and (e["have"] or (e["mine"] and e["rsp"])))
          and (e["have"] or (e["mine"] and e["rsp"])))],
        "A hit writes back in its first B cycle on the claim A made. A late response (a miss) is "
        "captured if B cannot write it now, and B claims CDB1 for the next cycle (w_claim_b) and "
        "writes then. An error response completes the load with EXC_LFAULT and no register write "
        "(cb_wen = w_b_wb & has_rd & ~w_b_err).")
    km.kmap("w_can_issue (the LSU data port)", f"{LSU}:299",
            "w_can_issue = ~r_req_v & (~r_out | drsp_valid)",
            [("r_req_v", "a presented request not yet accepted (the skid)", f"{LSU}:423"),
             ("r_out", "an accepted access awaits its response", f"{LSU}:421"),
             ("drsp_valid", "its response, this cycle", f"{LSU}:299")],
            lambda q, o, r: None if (r and not o) else int(not q and (not o or r)),
            "One access in flight, and a request once presented is never withdrawn: a new one goes "
            "only when nothing waits in the skid and the port is free or freeing. X where a response "
            "arrives with nothing in flight (the wrapper forwards a response only while one is).",
            rtl_sop="!r_req_v & !r_out | !r_req_v & drsp_valid")
    km.kmap("ls_elig[e] (disambiguation, the uncached wait, the A hold)", f"{LSU}:214-216",
            "ls_elig[e] = ls_ent_valid[e] && !w_a_hold && (ls_ent_store[e] || (ok && !r_wait[e] && "
            "(!r_ucw[e] || ((r_ucw_rob[e] == rob_head) && sq_drained))))",
            [("valid", "ls_ent_valid[e]", f"{LSU}:214"),
             ("hold", "w_a_hold: A keeps a load that cannot move (no new op into A)", f"{LSU}:214"),
             ("store", "ls_ent_store[e]", f"{LSU}:215"),
             ("ok", "every buffer entry older than the load's tail snapshot has its address", f"{LSU}:212"),
             ("wait", "r_wait[e]: replayed, waiting for a drain", f"{LSU}:215"),
             ("ucw_rdy", "!r_ucw[e] || (its ROB index is the head && sq_drained): not an uncached "
              "load waiting to become the drained head", f"{LSU}:216")],
            lambda v, h, s, o, w, u: int(v and not h and (s or (o and not w and u))),
            "A store is always eligible unless A holds (its operands are the station's business). A "
            "load needs every older store address known, no pending replay wait, and, if it is an "
            "uncached load that replayed, to be the drained head.",
            depends_only_on="these six; r_ucw_rob and sq_drained enter only through ucw_rdy.",
            rtl_sop="valid & !hold & store | valid & !hold & ok & !wait & ucw_rdy")
    km.kmap("w_drain", f"{LSU}:380",
            "w_drain = ~w_a_load & (r_sq_head != r_sq_cmt) & w_can_issue",
            [("w_a_load", "a load holds stage A (registered fact)", f"{LSU}:284"),
             ("committed", "r_sq_head != r_sq_cmt: a committed entry waits", f"{LSU}:380"),
             ("can_issue", "w_can_issue: the port can take a request", f"{LSU}:299")],
            lambda a, c, i: int(not a and c and i),
            "The drain takes the port only when stage A holds no load (decided off the A register so it "
            "is early) and the port can take it; the entry leaves the buffer as it issues. One 1-cell.",
            rtl_sop="!w_a_load & committed & can_issue")


def build_stations(wb):
    km = new_kmap_sheet(wb, "D_stations", widths=(30, 10, 10, 10, 10, 10, 10, 10))
    km.sheet_intro("Reservation stations and rename readiness", [STATUS])
    km.kmap("w_ready[e]", f"{RS}:119-121",
            "w_ready[e] = r_valid[e] && !r_issued[e] && elig[e] && (r_rdy1[e] || (|w_hit1[e])) && "
            "(r_rdy2[e] || (|w_hit2[e]))",
            [("valid", "r_valid[e]", f"{RS}:119"),
             ("issued", "r_issued[e] (KEEP stations only)", f"{RS}:119"),
             ("elig", "elig[e] (all 1 on the ALU stations)", f"{RS}:119"),
             ("src1", "r_rdy1[e] || |w_hit1[e]: ready, or on a CDB now", f"{RS}:120"),
             ("src2", "r_rdy2[e] || |w_hit2[e]", f"{RS}:121")],
            lambda v, i, el, a, b: int(v and not i and el and a and b),
            "One 1-cell. sel_valid is the OR over entries, then ANDed with sel_en.",
            rtl_sop="valid & !issued & elig & src1 & src2")
    km.kmap("ALU1 entry eligibility w_elig[e]", f"{CORE}:1057-1059",
            "!p.m_op ? !lsu_cdb1_claim : (MUL_DSP && !p.funct3[2]) ? 1 : w_mdu_free",
            [("m_op", "p.m_op: the entry is an M op", f"{CORE}:1057"),
             ("pipe", "MUL_DSP && !p.funct3[2]: a multiply for the pipelined multiplier", f"{CORE}:1058"),
             ("claim", "lsu_cdb1_claim: a load drives CDB1 next cycle", f"{LSU}:327"),
             ("mdu_free", "w_mdu_free: rv32_mdu idle and not about to start", f"{CORE}:1050-1051")],
            lambda m, pp, c, f: int((not c) if not m else (1 if pp else f)),
            "An ALU op yields to a load (LSU first, G11); an M op ignores CDB1 (its result is on CDB0); "
            "a multiply is always eligible; a divider op waits for the free divider. No X cells: "
            "pipe is 1 for many ALU ops too (funct3[2] = 0), it is simply not read for them.",
            rtl_sop="!m_op & !claim | m_op & pipe | m_op & mdu_free")
    km.kmap("rdy1[s] at dispatch (gyrfalcon_rename)", f"{REN}:194",
            "rdy1[s] = !w_byp1[s] && (~r_busy[m1] | on_cdb(m1, cdb_valid, cdb_tag))",
            [("byp", "w_byp1[s]: slot 1's rs1 is slot 0's rd (intra-pair)", f"{REN}:183"),
             ("busy", "r_busy[m1] (m1 = the map's register for rs1)", f"{REN}:194"),
             ("on_cdb", "m1 is on CDB0 or CDB1 this cycle", f"{REN}:172")],
            lambda y, b, c: None if (c and not b) else int(not y and (not b or c)),
            "Ready unless the source comes from slot 0 of the same pair (not even dispatched), or is "
            "busy and not being written now. X where on_cdb with not busy: a register is broadcast "
            "only by its producer, while busy. byp is 0 for slot 0.",
            rtl_sop="!byp & !busy | !byp & on_cdb",
            relations=[("a CDB writes only a busy register", lambda y, b, c: not (c and not b), f"{REN}:194")])
    decision_table(
        km, "Intra-pair rename (slot 1)", f"{REN}:176-196",
        [("has_rd0", "has_rd[0]: slot 0 allocates", f"{REN}:176"),
         ("rs_eq", "rd[0] == rs1[1] (or rs2[1])", f"{REN}:183"),
         ("rd_eq", "rd[0] == rd[1]", f"{REN}:185")],
        [],
        [("ps from slot 0", lambda e: bool(e["has_rd0"] and e["rs_eq"])),
         ("pd_old from slot 0", lambda e: bool(e["has_rd0"] and e["rd_eq"])),
         ("pd_new[1] = fl[head+1]", lambda e: bool(e["has_rd0"]))],
        "Slot 1 sees slot 0's rename without waiting for the map write. With has_rd0 = 0 (rd = x0, "
        "or an exception) slot 0 neither pops nor bypasses, and slot 1 pops fl[head].")


def build_munit(wb):
    km = new_kmap_sheet(wb, "D_munit", widths=(30, 10, 10, 10, 10, 10, 10, 12, 12))
    km.sheet_intro("The M unit on CDB0 (stage 2)", [STATUS])
    km.kmap("w_hold (ALU0 yields CDB0)", f"{CORE}:1062",
            "w_hold = (u == 0) && r_x_valid && m_out_v",
            [("u0", "the instance is ALU0", f"{CORE}:1062"),
             ("x_valid", "r_x_valid: the execute register holds an op", f"{CORE}:1062"),
             ("m_out_v", "r_m2_valid || mdu_done", f"{CORE}:1235")],
            lambda u, v, m: int(u and v and m),
            "One 1-cell: ALU0 with an op while an M result has CDB0. It keeps its register and its "
            "station selects nothing (sel_en = !w_hold). ALU1 never holds.",
            rtl_sop="u0 & x_valid & m_out_v")
    km.kmap("mdu_take (the divider's result leaves)", f"{CORE}:1202",
            "mdu_take = mdu_done && !r_m2_valid",
            [("done", "mdu_done: the divider holds a result", f"{CORE}:1202"),
             ("m2", "r_m2_valid: a product this cycle", f"{CORE}:1202")],
            lambda d, m: int(d and not m),
            "The multiplier has CDB0 first (it cannot hold: one product a cycle); the divider's "
            "result waits in done. m_basic.s test 3 sweeps the two into the same cycle.",
            rtl_sop="done & !m2")
    decision_table(
        km, "CDB0 source", f"{CORE}:1901-1903",
        [("csr_wb", "c_csr_wb: the head CSR op writes rd", f"{CORE}:1901"),
         ("m2", "r_m2_valid", f"{CORE}:1235"),
         ("done", "mdu_done", f"{CORE}:1235"),
         ("alu0", "g_alu[0].r_x_valid", f"{CORE}:1062")],
        [("I1", "a CSR op runs alone in the ROB (G17): when it writes back no M op is in flight",
          f"{CORE}:1901", lambda e: not (e["csr_wb"] and (e["m2"] or e["done"]))),
         ("I2", "and no ALU0 op either", f"{CORE}:1901",
          lambda e: not (e["csr_wb"] and e["alu0"]))],
        [("source", lambda e: "csr" if e["csr_wb"] else "mul" if e["m2"] else
          "div" if e["done"] else "alu0" if e["alu0"] else "-"),
         ("alu0_holds", lambda e: bool(e["alu0"] and (e["m2"] or e["done"]))),
         ("div_waits", lambda e: bool(e["done"] and e["m2"]))],
        "Priority csr > mul > div > alu0. A loser keeps its result: the divider in done, ALU0 in its "
        "execute register (w_hold). Loads never appear here: they are CDB1's.")


def build_alu(wb):
    km = new_kmap_sheet(wb, "D_alu", widths=(30, 10, 10, 10, 10, 10, 10, 10, 12))
    km.sheet_intro("ALU execute: misalignment, mispredict and resolution", [STATUS])
    decision_table(
        km, "o_mispredict", f"{CORE}:1117-1134",
        [("jump", "r_x_pay.jump: a JAL (decode saw to its next PC)", f"{CORE}:1134"),
         ("taken", "w_taken: branch condition, JAL or JALR", f"{CORE}:1117"),
         ("ptaken", "fetch followed a taken guess: r_x_pay.pnpc is the guessed target", f"{CORE}:540-541"),
         ("g_eq_t", "guessed target == w_target", f"{CORE}:1134"),
         ("t_eq_4", "w_target == PC + 4", f"{CORE}:1134"),
         ("g_eq_4", "guessed target == PC + 4", f"{CORE}:1134")],
        [("I1", "equality is transitive: two of g_eq_t, t_eq_4, g_eq_4 imply the third", f"{CORE}:1134",
          lambda e: (e["g_eq_t"] + e["t_eq_4"] + e["g_eq_4"]) != 2),
         ("I2", "a JAL is always taken", f"{CORE}:1117", lambda e: not (e["jump"] and not e["taken"])),
         ("I3", "the guess columns are defined only when ptaken: drawn as 0 otherwise", f"{CORE}:541",
          lambda e: e["ptaken"] or not (e["g_eq_t"] or e["g_eq_4"]))],
        [("o_mispredict", lambda e: (not e["jump"]) and (
            (not e["g_eq_t"]) if (e["taken"] and e["ptaken"]) else
            (not e["t_eq_4"]) if e["taken"] else
            (not e["g_eq_4"]) if e["ptaken"] else False))],
        "o_mispredict = !jump && (w_next_pc != r_x_pay.pnpc): the next PC against the one fetch "
        "followed. Taken and guessed taken mispredicts on a wrong target; taken and not guessed, "
        "unless the target is the fall-through; not taken and guessed taken, unless the guess was "
        "the fall-through. A plain ALU op has pnpc = PC + 4 and is never taken, so it never flags.")
    km.kmap("o_resolve (a restore candidate, CKPT_RESTORE)", f"{CORE}:1139-1140",
            "o_resolve = CKPT && r_x_valid && !w_hold && !r_x_pay.m_op && (r_x_pay.branch || "
            "r_x_pay.jalr) && o_mispredict && !w_misalign",
            [("CKPT", "RECOVERY_MODE == CKPT_RESTORE (a parameter)", f"{CORE}:1139"),
             ("completes", "r_x_valid && !w_hold && !r_x_pay.m_op: an ALU op leaves execute", f"{CORE}:1139"),
             ("br_jalr", "r_x_pay.branch || r_x_pay.jalr", f"{CORE}:1140"),
             ("mis", "o_mispredict", f"{CORE}:1134"),
             ("misal", "w_misalign: the taken target is misaligned (traps at the head)", f"{CORE}:1121")],
            lambda c, x, b, m, a: None if (m and not b) else int(c and x and b and m and not a),
            "EXACTLY ONE 1-cell among the reachable. X where mis without br_jalr: a JAL never flags "
            "and a non-control op's pnpc is PC + 4. RECONCILED: the derived cover drops br_jalr, "
            "which the relation makes redundant. The RTL keeps it on purpose: it names the restore's "
            "scope (a checkpointed instruction) where the restore is decided, so a later change to "
            "d_pnpc cannot let a non-checkpointed instruction restore a checkpoint it never took. "
            "Cost: one LUT input on the resolve path; it was not on the G22 worst path.",
            rtl_sop="CKPT & completes & br_jalr & mis & !misal",
            relations=[("o_mispredict implies a branch or JALR", lambda c, x, b, m, a: not (m and not b),
                        f"{CORE}:540-541")])
    km.kmap("w_misalign", f"{CORE}:1121",
            "w_misalign = w_taken && w_target[1]",
            [("taken", "w_taken", f"{CORE}:1117"), ("tgt1", "w_target[1]", f"{CORE}:1121")],
            lambda t, b: int(t and b),
            "IALIGN only on a taken transfer: a not-taken branch to a misaligned target is legal.",
            rtl_sop="taken & tgt1")


def build_recovery(wb):
    km = new_kmap_sheet(wb, "D_recovery", widths=(30, 10, 10, 10, 10, 10, 12, 12))
    km.sheet_intro("CKPT_RESTORE: the restore select and the registered-restore variant", [STATUS,
                   "Two ALUs can resolve a mispredict in one cycle; the older restores. The restore "
                   "kills everything younger than its branch (rs_kill)."])
    decision_table(
        km, "Restore select (w_res_v / w_res_pick1)", f"{CORE}:1560-1566",
        [("r0", "g_alu[0].o_resolve", f"{CORE}:1563"),
         ("r1", "g_alu[1].o_resolve", f"{CORE}:1560"),
         ("older1", "ALU1's ROB age (from the head) < ALU0's", f"{CORE}:1562")],
        [("I1", "older1 is a comparison of two resolving branches: drawn as 0 unless both resolve",
          f"{CORE}:1561", lambda e: (e["r0"] and e["r1"]) or not e["older1"])],
        [("w_res_v", lambda e: bool(e["r0"] or e["r1"])),
         ("w_res_pick1", lambda e: bool(e["r1"] and (not e["r0"] or e["older1"])))],
        "The older of two simultaneous mispredicts is the one on the right path; the younger is on "
        "its wrong path and dies with the restore. The two ROB indices always differ.")
    km.kmap("r_mp_v next (RESTORE_REG = 1, the variant)", f"{CORE}:1578-1581",
            "r_mp_v <= w_take && !w_flush, w_take = w_res_v && !rs_kill(w_res_rob)",
            [("res_v", "w_res_v: an ALU resolves a mispredict", f"{CORE}:1563"),
             ("killed", "rs_kill(w_res_rob): it is younger than the branch restoring this cycle",
              f"{CORE}:975"),
             ("w_flush", "commit flushes this cycle", f"{CORE}:1532")],
            lambda v, k, f: None if (k and f) else int(v and not k and not f),
            "The registered-restore variant (the review's first choice; the same-cycle restore won the "
            "G22 A/B and is the default): a mispredict that resolves while an older "
            "one restores is on that branch's wrong path and is dropped; a flush drops everything. X "
            "where killed with a flush: rs_kill needs w_rs_v, which a flush forces to 0.",
            rtl_sop="res_v & !killed & !w_flush",
            relations=[("rs_kill needs w_rs_v = r_mp_v && !w_flush", lambda v, k, f: not (k and f),
                        f"{CORE}:975")])


def build_amo(wb):
    km = new_kmap_sheet(wb, "D_amo", widths=(34, 10, 10, 10, 10, 10, 12, 12, 12))
    km.sheet_intro("gyrfalcon-A: the head A unit (A_EXT = 1, g_amo)", [STATUS,
                   "An A op dispatches into the ROB only, one in flight; a load behind it waits; at "
                   "the head it reads, computes, writes, claims CDB1 and commits (MAS 2.1, 4.11)."])
    c_start = cite(CORE, "assign w_start = h_amo && (r_st == AM_IDLE) && sq_drained && lsu_port_idle && !c_irq;")
    decision_table(
        km, "Start (w_start)", c_start,
        [("h_amo", "the head is an A op, not done", cite(CORE, "assign h_amo = A_EXT && h_valid")),
         ("idle", "r_st == AM_IDLE", c_start),
         ("drained", "sq_drained: every committed store is in memory", c_start),
         ("port_idle", "lsu_port_idle: nothing in flight on the data port", c_start),
         ("irq", "c_irq: an interrupt is taken this cycle", c_start)],
        [("I1", "c_irq is low while the unit is busy (am_busy = !idle)",
          cite(CORE, "&& !w_fi_req && !am_busy;"), lambda e: e["idle"] or not e["irq"])],
        [("w_start", lambda e: e["h_amo"] and e["idle"] and e["drained"] and e["port_idle"]
          and not e["irq"]),
         ("am_busy", lambda e: not e["idle"])],
        "The unit starts only with the drain done and the port idle (the LSU then has nothing to "
        "present: older work committed, a younger load held), and never in a cycle an interrupt "
        "is taken; once started no interrupt is taken (am_busy in c_irq).")

    def start_next(e):
        if e["mis"]:
            return "DONE (fault)"
        if e["sc"]:
            return "WR" if e["sc_ok"] else "DONE (rd = 1)"
        return "RD"

    c_mis = cite(CORE, "assign w_mis   = (w_a[1:0] != 2'b00);")
    decision_table(
        km, "Start outcome (r_st after w_start)", cite(CORE, "if (w_mis)                r_st <= AM_DONE;"),
        [("mis", "w_mis: rs1 not word-aligned", c_mis),
         ("sc", "funct5 == 00011", cite(CORE, "assign w_sc    = (w_f5 == 5'b00011);")),
         ("lr", "funct5 == 00010", cite(CORE, "assign w_lr    = (w_f5 == 5'b00010);")),
         ("sc_ok", "w_sc_ok: the reservation holds rs1's word",
          cite(CORE, "assign w_sc_ok = r_resv_v && (r_resv == w_a[31:2]);"))],
        [("I1", "one funct5: never both sc and lr", c_mis, lambda e: not (e["sc"] and e["lr"]))],
        [("next", start_next),
         ("r_exc", lambda e: ("LALIGN" if e["lr"] else "SALIGN") if e["mis"] else "NONE"),
         ("clears resv", lambda e: bool(e["sc"]))],
        "A misaligned A op touches nothing (an LR is a load for trap purposes, an SC or AMO a "
        "store). An SC without the reservation is done with rd = 1 and no access. Any SC clears the "
        "reservation at its start, whether it succeeds or not.")
    c_rsp = cite(CORE, "r_st  <= ((r_st == AM_RD) && !w_err && !w_lr) ? AM_WR : AM_DONE;")
    decision_table(
        km, "Read response (r_st == AM_RD, w_rsp)", c_rsp,
        [("err", "w_err: the response is a bus error (cached build)", cite(CORE, "assign w_err   = CACHE_EN && dmem_rerr;")),
         ("lr", "the op is an LR", cite(CORE, "assign w_lr    = (w_f5 == 5'b00010);"))],
        [],
        [("next", lambda e: "DONE" if (e["err"] or e["lr"]) else "WR"),
         ("r_exc", lambda e: ("LFAULT" if e["lr"] else "SFAULT") if e["err"] else "NONE"),
         ("sets resv", lambda e: bool(e["lr"] and not e["err"]))],
        "An AMO goes on to its write with the new value registered; an LR is done and takes the "
        "reservation. A failed read is a load access fault for an LR, a store/AMO access fault for "
        "an AMO (as spike reports it). A write's error is the wrapper's (interrupt 16).")
    c_rv = cite(CORE, "if (c_trap || c_mret) r_resv_v <= 1'b0;")
    km.kmap("r_resv_v next (the reservation)", c_rv,
            "if (w_start && w_sc) <= 0; if (w_rsp && RD && w_lr && !w_err) <= 1; if (c_trap || c_mret) <= 0",
            [("sc_start", "w_start && w_sc", cite(CORE, "if (w_start && w_sc) r_resv_v <= 1'b0;")),
             ("lr_ok", "w_rsp && (r_st == AM_RD) && w_lr && !w_err",
              cite(CORE, "if (w_rsp && (r_st == AM_RD) && w_lr && !w_err) r_resv_v <= 1'b1;")),
             ("trap_mret", "c_trap || c_mret", c_rv),
             ("cur", "r_resv_v", c_rv)],
            lambda sc, lr, tm, cur: None if (sc and lr) else int(not tm and (lr or (cur and not sc))),
            "Set by a successful LR; cleared by any SC, any trap (interrupts included) and mret; "
            "nothing else touches it (one hart, G20). X where an SC starts and an LR's read answers "
            "in one cycle: one A op is in flight.",
            rtl_sop="!trap_mret & lr_ok | !trap_mret & !sc_start & cur",
            relations=[("one A op: an SC start and an LR response never coincide",
                        lambda sc, lr, tm, cur: not (sc and lr), c_rv)])
    c_blk = cite(CORE, "ls_a_blk[e]     = A_EXT && p.a_blk && !p.store && am_inflight && (p.a_gen == am_gen);")
    km.kmap("ls_a_blk[e] (a load held behind an A op)", c_blk,
            "ls_a_blk[e] = A_EXT && p.a_blk && !p.store && am_inflight && (p.a_gen == am_gen)",
            [("a_blk", "the entry was dispatched behind an A op", c_blk),
             ("store", "the entry is a store (never held: it only writes its buffer entry)", c_blk),
             ("inflight", "am_inflight: an A op is in flight", c_blk),
             ("gen_eq", "the entry's generation is the current one", c_blk)],
            lambda b, st, i, g: int(b and not st and i and g),
            "EXACTLY ONE 1-cell. The generation counts the A ops that survive dispatch (toggled at a "
            "dispatch, back when a restore kills the A op in flight), so a load is never held by an A "
            "op younger than itself.",
            rtl_sop="a_blk & !store & inflight & gen_eq")
    c_gen = cite(CORE, "if (w_a_fire || (w_rs_v && r_inflight && rs_kill(r_arob))) r_gen <= !r_gen;")
    c_inf = cite(CORE, "if (w_flush || c_amo_go || (w_rs_v && rs_kill(r_arob))) r_inflight <= 1'b0;")
    km.kmap("r_inflight next", c_inf,
            "if (w_flush || c_amo_go || (w_rs_v && rs_kill(r_arob))) <= 0; else if (w_a_fire) <= 1",
            [("leave", "w_flush || c_amo_go: a flush, or the A op commits", c_inf),
             ("killed", "w_rs_v && rs_kill(r_arob): a restore removes it", c_inf),
             ("a_fire", "an A op dispatches", cite(CORE, "assign w_a_fire = (w_fire0 && d_a[0]) || (w_fire1 && d_a[1]);")),
             ("cur", "r_inflight", c_inf)],
            lambda lv, k, f, cur: None if (f and (lv or k or cur)) else int(not lv and not k and (f or cur)),
            "One A op in flight: dispatch holds a second, and no dispatch happens in a flush or restore "
            "cycle (X where a_fire meets leave, killed or cur).",
            rtl_sop="!leave & !killed & a_fire | !leave & !killed & cur",
            relations=[("a_fire only with nothing in flight and no flush / restore",
                        lambda lv, k, f, cur: not (f and (lv or k or cur)), c_inf)])
    km.kmap("r_gen toggle", c_gen,
            "r_gen <= !r_gen when w_a_fire || (w_rs_v && r_inflight && rs_kill(r_arob))",
            [("a_fire", "an A op dispatches", c_gen),
             ("kill", "a restore removes the A op in flight", c_gen)],
            lambda f, k: None if (f and k) else int(f or k),
            "Toggled per surviving dispatch: the undo on a kill is what stops a later A op from "
            "re-holding an older load (deadlock, stream seed 38697001; mutant M65).",
            rtl_sop="a_fire | kill",
            relations=[("no dispatch in a restore cycle", lambda f, k: not (f and k), c_gen)])
    c_cl = cite(CORE, "assign am_cdb1_claim = (r_st == AM_DONE) && (r_exc == EXC_NONE) && !r_wbok;")
    decision_table(
        km, "Done, the CDB1 claim and commit", c_cl,
        [("done_st", "r_st == AM_DONE (at the head)", c_cl),
         ("fault", "r_exc != EXC_NONE", c_cl),
         ("wbok", "r_wbok: the claim was made last cycle", cite(CORE, "r_wbok <= am_cdb1_claim && !w_flush;"))],
        [("I1", "r_wbok follows a claim, which needs DONE and no fault",
          c_cl, lambda e: not e["wbok"] or (e["done_st"] and not e["fault"]))],
        [("am_cdb1_claim", lambda e: e["done_st"] and not e["fault"] and not e["wbok"]),
         ("am_done", lambda e: e["done_st"] and (e["wbok"] or e["fault"])),
         ("am_exc_v", lambda e: e["done_st"] and e["fault"])],
        "A finished op claims CDB1 for the next cycle (ALU1 selects no ALU op; the LSU has no "
        "load), then commits writing rd there (c_amo_wb). A fault traps at once and writes nothing. "
        "CDB0 is not used: younger ALU0 and M results may own it (the first build's hang).")


def _fix_timestamps(path, stamp):
    """Rewrite the saved workbook with a fixed modified time and fixed zip
    entry times, so a rerun on unchanged RTL is byte-identical."""
    import re
    import zipfile
    with zipfile.ZipFile(path) as zin:
        entries = [(i, zin.read(i.filename)) for i in zin.infolist()]
    iso = stamp.strftime("%Y-%m-%dT%H:%M:%SZ").encode()
    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as zout:
        for info, data in entries:
            if info.filename == "docProps/core.xml":
                data = re.sub(rb"(<dcterms:modified[^>]*>)[^<]*(</dcterms:modified>)",
                              rb"\g<1>" + iso + rb"\g<2>", data)
            zi = zipfile.ZipInfo(info.filename, date_time=stamp.timetuple()[:6])
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = info.external_attr
            zout.writestr(zi, data)


def build_top(wb):
    rows = [
        ("Fabric", "m_axi_*", "AXI4, id AXI_IW + 2", "out / in", "rv32_axi4_arb",
         "One AXI4 master: the I$ refill (port 0), amber (port 1), the uncached port (port 2), "
         "peregrine_top's interface.", "-", ""),
        ("D side", "core request -> target", "-", "-", "decode",
         "CLINT (0x0200_xxxx) wins over the uncached window ((addr & UC_MASK) == UC_BASE); the rest is "
         "amber. One access in flight (r_outstanding, set at the accept, cleared by its response).",
         "a response reaches the core only while r_outstanding", ""),
        ("D side", "w_dready", "1", "out", "target ready",
         "The target's ready, and not while a clean is wanted (fence.i or the TB hook): the core's "
         "request waits in the LSU's skid.", "-", ""),
        ("fence.i", "fencei_req -> clean -> invalidate -> fencei_done", "-", "-", "wrapper",
         "amber clean-all (issued only with nothing in flight), then the I$ invalidate, then done "
         "until the request drops.", "done implies both steps happened since the request rose", ""),
        ("Bus error", "store error sticky", "valid / addr / ovf", "-", "wrapper",
         "A store's error response (imprecise, the review's option a): the first address, overflow on "
         "a second (or with amber's set), cleared by a write to mbuserr. Merged with amber's "
         "write-back error into irq_buserr / buserr_info (amber's address first).", "-", ""),
        ("TB", "dc_clean_req / dc_clean_done; dobs_*", "-", "in / out", "TB",
         "The clean hook (the arch-test signature is read from memory); one observation beat per "
         "accepted D access.", "-", "Tie 0 in a system"),
    ]
    contract_sheet(wb, "C_top", "gyrfalcon_top (the cached build)",
                   "Contracts at and inside the cached wrapper. " + STATUS, rows)
    km = new_kmap_sheet(wb, "D_top", widths=(34, 12, 12, 12, 12, 12, 12, 12))
    km.sheet_intro("gyrfalcon_top: the D-side accept, the clean engine, fence.i", [STATUS])
    decision_table(
        km, "D-side accept and the clean engine", f"{TOP}:433-539",
        [("dreq", "w_dreq: the core presents a request", f"{TOP}:467"),
         ("tgt_ready", "w_tgt_ready: the decoded target can take it", f"{TOP}:434"),
         ("cl_want", "w_cl_want = w_fi_clean_want | w_ext_busy", f"{TOP}:433"),
         ("cl_wait", "r_cl_wait: a clean-all is in flight", f"{TOP}:539"),
         ("out", "r_outstanding: a core access is in flight", f"{TOP}:539")],
        [("I1", "a clean is in flight only while one is wanted (its sources hold until it is done)",
          f"{TOP}:539", lambda e: e["cl_want"] or not e["cl_wait"])],
        [("w_dvalid", lambda e: e["dreq"] and not e["cl_want"]),
         ("w_dready", lambda e: e["tgt_ready"] and not e["cl_want"]),
         ("w_dhs", lambda e: e["dreq"] and e["tgt_ready"] and not e["cl_want"]),
         ("w_cl_valid", lambda e: e["cl_want"] and not e["cl_wait"] and not e["out"])],
        "A clean and a core access never meet at amber: while a clean is wanted the core's request "
        "is not presented (it waits, unchanged, in the LSU's skid), and the clean issues only with "
        "nothing in flight.")
    decision_table(
        km, "fence.i sequence", f"{TOP}:406-408",
        [("req", "w_fencei_req (the core: fence.i at the head, stores drained)", f"{TOP}:406"),
         ("clean_done", "r_fi_clean_done", f"{TOP}:407"),
         ("fi_done", "r_fi_done (the invalidate was taken)", f"{TOP}:408")],
        [("I1", "the invalidate follows the clean", f"{TOP}:407",
          lambda e: e["clean_done"] or not e["fi_done"]),
         ("I2", "both clear while no request", f"{TOP}:406",
          lambda e: e["req"] or not (e["clean_done"] or e["fi_done"]))],
        [("w_fi_clean_want", lambda e: e["req"] and not e["clean_done"]),
         ("w_ic_inv_req", lambda e: e["req"] and e["clean_done"] and not e["fi_done"]),
         ("w_fencei_done", lambda e: e["req"] and e["fi_done"])],
        "peregrine's P10 order: clean (dirty code reaches memory), then invalidate (the I$ refetches "
        "it), then done.")


def main():
    verify_citations(CITES, REPO)
    wb = openpyxl.Workbook()
    del wb[wb.sheetnames[0]]
    build_core_contract(wb)
    build_internal_contract(wb)
    build_dispatch(wb)
    build_commit(wb)
    build_lsu(wb)
    build_stations(wb)
    build_munit(wb)
    build_alu(wb)
    build_recovery(wb)
    build_top(wb)
    build_amo(wb)
    # Byte-stable output.  openpyxl stamps dcterms:modified with the time of
    # the save whatever wb.properties says, and zip entries carry the write
    # time, so both are rewritten after the save.
    import datetime
    stamp = datetime.datetime(2026, 11, 29)
    wb.properties.created = stamp
    wb.properties.modified = stamp
    wb.save(XLSX)
    _fix_timestamps(XLSX, stamp)
    print(f"wrote {XLSX} ({len(CITES)} citations)")
    for name in wb.sheetnames:
        print(" ", name)


if __name__ == "__main__":
    main()
