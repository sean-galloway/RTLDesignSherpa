#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Generate gatling_signal_contracts.xlsx for the gatling-rv32i RTL.

Builds, from scratch (rerunnable, byte-stable):
  * CONTRACT sheets -- one per top-level interface group: the barrel core's
    ports (gatling_core), the Xcell port and the Xcell unit's cell side
    (gatling_xcell), the tetrad seams (gatling_tetrad) and the board memory
    system's core side (gatling_mem_bram).
  * DECISION sheets -- the three-part contract table (term list, invariants,
    decision table) for every gatling-owned decision: context select and
    rotation, the stage liveness and context-lock halt, the PC file read and
    write, the context-state update, the W-stage writeback, Xcell issue
    (xc_ok, per-context fire, the WAIT barrier) and completion (the issue
    stager, FLUSH, KICK, stall status), and the board loader's port-B gates.
    Boolean decisions small enough for a map also go through
    KmapWriter.kmap(), so the derived minimal cover is diffed against the
    RTL as written.

Every term is quoted from the RTL with file:line, and every quote is in the
CITES registry, which verify_citations() greps before anything is written:
an RTL edit that moves or changes a cited line fails the run.  The tables
are COMPUTED from Python mirrors of those expressions; an invariant that
excludes nothing, or everything, fails the run too.

Only gatling-owned logic is mapped.  rv32i_decode, rv32i_imm_gen, rv32i_alu
and rv32i_pkg are common-rv32i's; the cell memories and alu-infer are
compute-eng-ip's.  Their outputs enter here as terms.

Method: vault/handbook/design/signal-contracts-and-kmaps.md

Run (after `source env_python`):
    python3 projects/components/riscv-ip/gatling-rv32i/docs/gen_gatling_contracts_kmaps.py
"""
import itertools
import os
import re
import sys
import zipfile
from datetime import datetime

HERE = os.path.dirname(os.path.abspath(__file__))
XLSX = os.path.join(HERE, "gatling_signal_contracts.xlsx")
REPO = os.path.abspath(os.path.join(HERE, *([".."] * 5)))
sys.path.insert(0, os.path.join(REPO, "bin"))

import openpyxl                                              # noqa: E402
from openpyxl.styles import Font                             # noqa: E402

from kmaps.citations import verify_citations                 # noqa: E402
from kmaps.styles import HDR, MONO, THIN, TITLE, WRAP        # noqa: E402
from kmaps.writer import contract_sheet, new_kmap_sheet      # noqa: E402

# ---------------------------------------------------------------------------
# RTL paths and the citation registry
# ---------------------------------------------------------------------------
G = "projects/components/riscv-ip/gatling-rv32i/rtl"
CORE = f"{G}/top/gatling_core.sv"
XC = f"{G}/fub/gatling_xcell.sv"
TET = f"{G}/top/gatling_tetrad.sv"
MEM = f"{G}/fub/gatling_mem_bram.sv"
RF = f"{G}/fub/gatling_regfile.sv"

TRK = "vault/tracking/projects/components/riscv-ip/gatling-rv32i"

CITES = [
    # gatling_core: rotation and F
    (CORE, 151, "if (NUM_HARTS < PIPELINE_DEPTH)"),
    (CORE, 222, "if (`RST_ASSERTED(w_aresetn))           sel_q <= '0;"),
    (CORE, 223, "else if (sel_q == HART_W'(NUM_HARTS-1)) sel_q <= '0;"),
    (CORE, 224, "else                                    sel_q <= sel_q + 1'b1;"),
    (CORE, 232, "assign f_valid   = w_aresetn & hart_run[sel_q] & ~halted_q[sel_q];"),
    (CORE, 233, "assign f_pc      = pc_fresh[sel_q] ? RESET_ADDR : pc_mem[sel_q];"),
    (CORE, 234, "assign imem_ctx  = sel_q;"),
    (CORE, 244, "else                          d_valid <= f_valid;"),
    # D
    (CORE, 259, "assign d_live = d_valid & hart_run[d_ctx];"),
    (CORE, 296, "assign d_is_xc = XCELL_EN && (d_insn[6:0] == OPCODE_XCELL) && (d_insn[14:12] != XC_RSVD);"),
    (CORE, 310, ".rs1_addr (d_is_xc ? d_insn[11:7] : d_insn[19:15]),"),
    (CORE, 333, "else                          x_valid <= d_live;"),
    (CORE, 346, "x_rd_wen    <= d_is_xc ? ((d_insn[14:12] == XC_POP) || (d_insn[14:12] == XC_CFG))"),
    (CORE, 347, ": dec_rd_wen;"),
    (CORE, 348, "x_dmem_req  <= dec_dmem_req & ~d_is_xc;"),
    (CORE, 355, "x_dec_cause <= d_is_xc ? HALT_NONE : dec_halt_cause;"),
    # X
    (CORE, 366, "assign x_live   = x_valid & hart_run[x_ctx];"),
    (CORE, 406, "assign branch_taken = x_branch & branch_cond;"),
    (CORE, 411, "if (x_jalr)                       next_pc = (x_rs1 + x_imm) & JALR_ALIGN_MASK;"),
    (CORE, 412, "else if (x_jump || branch_taken)  next_pc = x_pc_imm;"),
    (CORE, 413, "else                              next_pc = x_pc4;"),
    (CORE, 423, "assign ls_active = x_live & x_dmem_req;"),
    (CORE, 455, "assign misalign_target = ((x_jump | branch_taken) & (x_pc_imm[1:0] != 2'b00))"),
    (CORE, 456, "| (x_jalr & (tgt_lo_jalr != 2'b00));"),
    (CORE, 457, "assign halt_cause_eff  = x_dec_cause"),
    (CORE, 461, "assign halt_now        = x_live & (|halt_cause_eff);"),
    (CORE, 468, "assign xc_req    = x_live & x_is_xc;"),
    (CORE, 471, "assign xc_reg0   = (x_rd == 5'd0);"),
    (CORE, 472, "assign xc_rs1    = x_rs1;"),
    (CORE, 473, "assign xc_imm    = x_insn[31:20];"),
    (CORE, 474, "assign x_stall   = xc_req & ~xc_ok;"),
    (CORE, 475, "assign x_ectx    = xc_req &  xc_ok & (x_funct3 == XC_ECTX);"),
    (CORE, 482, "assign x_rd_wb = x_rd_wen & (x_rd != 5'd0) & ~halt_now;"),
    (CORE, 493, "assign pc_we = x_live & ~halt_now & ~x_stall & ~x_ectx;"),
    (CORE, 496, "if (pc_we) pc_mem[x_ctx] <= next_pc;"),
    (CORE, 508, "if (!hart_run[c]) begin"),
    (CORE, 512, "end else if (x_live && (x_ctx == HART_W'(c))) begin"),
    (CORE, 513, "if (halt_now) begin"),
    (CORE, 516, "end else if (x_ectx) begin"),
    (CORE, 519, "cause_q[c]  <= HALT_DONE;"),
    (CORE, 520, "end else if (!x_stall) begin"),
    (CORE, 521, "pc_fresh[c] <= 1'b0;"),
    (CORE, 532, "done[c] = halted_q[c] & (cause_q[c] == HALT_DONE);"),
    # W
    (CORE, 549, "else                          w_valid <= x_live & ~x_stall;"),
    (CORE, 561, "w_load      <= ls_load & ~ls_misalign;"),
    (CORE, 562, "w_xc_rd     <= x_is_xc;"),
    (CORE, 566, "w_rs1_addr  <= (x_is_xc && !x_rd_wen) ? x_insn[11:7] : x_insn[19:15];"),
    (CORE, 583, "assign w_live     = w_valid & hart_run[w_ctx];"),
    (CORE, 596, "assign w_rd_wdata = w_xc_rd ? xc_rdata :"),
    (CORE, 597, "w_load  ? ld_data  : w_wb;"),
    (CORE, 599, "assign rf_wen   = w_live & w_rd_wb;"),
    (CORE, 610, "if (!hart_run[c])                            order_q[c] <= '0;"),
    (CORE, 611, "else if (w_live && (w_ctx == HART_W'(c)))    order_q[c] <= order_q[c] + 64'd1;"),
    (CORE, 619, "assign rvfi_valid     = w_live;"),
    (CORE, 630, "assign rvfi_rd_addr   = w_rd_wb ? w_rd       : 5'd0;"),
    # gatling_regfile
    (RF, 83, "assign rs1_data = rs1_zero_q ? 32'd0 : q1;"),
    # gatling_xcell
    (XC, 151, "if (NUM_HARTS < 4 || NUM_HARTS > 32)"),
    (XC, 197, "assign k_stg_idle = ~stg_cap_a_q[xc_ctx] & ~stg_cap_b_q[xc_ctx] & ~op_v_q[xc_ctx];"),
    (XC, 198, "assign k_need_two = (cfg_op_lines[xc_ctx] == 2'd2);"),
    (XC, 199, "assign k_lines_ok = (min_occupancy[xc_ctx] >= (k_need_two ? IN_OCC_W'(2) : IN_OCC_W'(1)));"),
    (XC, 200, "assign wait_mask  = xc_rs1[NUM_HARTS-1:0];"),
    (XC, 201, "assign k_wait_ok  = &((event_q | done) | ~wait_mask);"),
    (XC, 205, "XC_POP:   xc_ok = xc_reg0 ? (k_stg_idle & k_lines_ok)"),
    (XC, 206, ": (min_occupancy[xc_ctx] != '0);"),
    (XC, 207, "XC_PUSH:  xc_ok = ~mout_full[xc_ctx] & (~xc_reg0 | alu_result_valid[xc_ctx]);"),
    (XC, 208, "XC_FLUSH: xc_ok = ~flush_pend_q[xc_ctx];"),
    (XC, 209, "XC_WAIT:  xc_ok = k_wait_ok;"),
    (XC, 210, "default:  xc_ok = 1'b1;                   // ECTX, KICK, CFG"),
    (XC, 214, "assign fire = xc_req & xc_ok;"),
    (XC, 221, "in_x[c]       = xc_req & (xc_ctx == HART_W'(c));"),
    (XC, 222, "f_pop_alu[c]  = fire & in_x[c] & (xc_funct3 == XC_POP) &  xc_reg0;"),
    (XC, 223, "f_pop_reg[c]  = fire & in_x[c] & (xc_funct3 == XC_POP) & ~xc_reg0;"),
    (XC, 224, "f_push[c]     = fire & in_x[c] & (xc_funct3 == XC_PUSH);"),
    (XC, 225, "f_push_alu[c] = f_push[c] & xc_reg0;"),
    (XC, 226, "f_flush[c]    = fire & in_x[c] & (xc_funct3 == XC_FLUSH);"),
    (XC, 227, "f_kick[c]     = fire & in_x[c] & (xc_funct3 == XC_KICK);"),
    (XC, 237, "min_rd_valid[c]  = f_pop_alu[c] | f_pop_reg[c] | (stg_cap_a_q[c] & stg_two_q[c]);"),
    (XC, 239, "line_consumed[c] = min_rd_valid[c];"),
    (XC, 241, "mout_wr_valid[c] = f_push[c];"),
    (XC, 243, "mout_wr_data[c]  = xc_reg0 ? (alu_result_line[c] | alu_result_flags[c]) : xc_rs1;"),
    (XC, 244, "alu_result_ready[c] = f_push_alu[c];"),
    (XC, 246, "alu_valid[c]     = op_v_q[c];"),
    (XC, 253, "flush_valid[c]   = flush_pend_q[c];"),
    (XC, 257, "kick_valid[c]    = kvalid_q[c];"),
    (XC, 286, "ip_q[c] <= (ip_q[c] == IN_AW'(IN_DEPTH - 1)) ? '0 : ip_q[c] + 1'b1;"),
    (XC, 288, "op_q[c] <= (op_q[c] == OUT_AW'(OUT_DEPTH - 1)) ? '0 : op_q[c] + 1'b1;"),
    (XC, 293, "stg_cap_a_q[c] <= f_pop_alu[c];"),
    (XC, 294, "if (f_pop_alu[c]) stg_two_q[c] <= k_need_two;"),
    (XC, 295, "stg_cap_b_q[c] <= stg_cap_a_q[c] & stg_two_q[c];"),
    (XC, 296, "if (alu_valid[c] && alu_ready[c])"),
    (XC, 297, "op_v_q[c] <= 1'b0;"),
    (XC, 298, "else if ((stg_cap_a_q[c] && !stg_two_q[c]) || stg_cap_b_q[c])"),
    (XC, 301, "if (flush_valid[c] && flush_ready[c]) flush_pend_q[c] <= 1'b0;"),
    (XC, 302, "else if (f_flush[c])                  flush_pend_q[c] <= 1'b1;"),
    (XC, 304, "kvalid_q[c] <= f_kick[c];"),
    (XC, 306, "if (!hart_run[c])  event_q[c] <= 1'b0;"),
    (XC, 307, "else if (f_kick[c]) event_q[c] <= 1'b1;"),
    (XC, 309, "if (!hart_run[c])                  stall_q[c] <= 1'b0;"),
    (XC, 310, "else if (in_x[c] && !xc_ok)        stall_q[c] <= 1'b1;"),
    (XC, 311, "else if (in_x[c])                  stall_q[c] <= 1'b0;"),
    (XC, 321, "acc_q[c]  <= xc_imm[1:0];"),
    (XC, 324, "if (stg_cap_a_q[c]) begin"),
    (XC, 328, "if (stg_cap_b_q[c]) op_b_q[c] <= min_rd_data[c];"),
    (XC, 330, "fdest_q[c] <= xc_rs1[14:0];"),
    (XC, 331, "ftag_q[c]  <= xc_rs1[18:15];"),
    (XC, 347, "w_from_mem <= (xc_funct3 == XC_POP);"),
    (XC, 350, "CFG_ELEM_MODE:    cfg_q <= {30'd0, cfg_func_sel[xc_ctx][8:7]};"),
    (XC, 351, "CFG_CREDIT_BATCH: cfg_q <= cfg_credit_batch[xc_ctx];"),
    (XC, 352, "default:          cfg_q <= 32'd0;"),
    (XC, 356, "assign xc_rdata = w_from_mem ? min_rd_data[w_k] : cfg_q;"),
    # gatling_tetrad
    (TET, 149, ".sync_rst_n (w_aresetn)"),
    (TET, 164, ".XCELL_EN   (1'b1)"),
    (TET, 235, ".aresetn          (w_aresetn),"),
    (TET, 301, ".rd_ready     (min_rd_ready_unused),"),
    (TET, 343, ".wr_ready    (mout_wr_ready_unused),"),
    (TET, 351, ".o_full      (mout_full[c]),"),
    # gatling_mem_bram
    (MEM, 181, "assign hart_run = run_q;"),
    (MEM, 193, "assign core_b     = dmem_req;"),
    (MEM, 252, "assign fub_wready  = wr_pend_q && !b_pend_q && !core_b;"),
    (MEM, 258, "assign ld_wr   = w_fire && !wr_addr_q[REG_BIT] && !run_q[wr_bank];"),
    (MEM, 259, "assign ctrl_wr = w_fire &&  wr_addr_q[REG_BIT] && !wr_addr_q[HREG_BIT]"),
    (MEM, 260, "&& (wr_addr_q[3:2] == 2'd0) && fub_wstrb[0];"),
    (MEM, 288, "assign fub_arready = !rd_wait_q && !rd_full_q && !ld_wr && !core_b;"),
    (MEM, 368, "if (ctrl_wr && fub_wdata[c] && !run_q[c]) begin"),
    (MEM, 374, "end else if (run_q[c] && !halted_q[c]) begin"),
]


def C(path, line):
    """A short file:line cite for a registered quote."""
    return f"{os.path.basename(path)}:{line}"


# ---------------------------------------------------------------------------
# The three-part decision table (term list -> invariants -> table)
# ---------------------------------------------------------------------------
def decision_table(km, name, source, terms, invariants, outputs, fn, check,
                   depends_only_on):
    """Emit one decision in the required three-part form.

    terms:      [(name, verbatim RTL definition, cite)] -- boolean terms, the
                table's columns in order (first term = the dominant one; rows
                are ordered by it, so ILLEGAL rows sit beside their neighbours).
    invariants: [(id, text, cite, reachable(v) -> bool, consequence)].  Each
                must exclude at least one combination and not all of them --
                a claim that excludes nothing is doing no work, and one that
                excludes everything is inverted.  Both fail the run.
    outputs:    output column names; fn(v) -> tuple of values for a legal row,
                where v is {term name: 0/1}.
    """
    ws = km.ws
    ws.cell(km.row, 1, name).font = TITLE
    ws.cell(km.row, 4, source).font = MONO
    km.row += 1
    c = ws.cell(km.row, 1, f"CHECK BY INSPECTION: {check}")
    c.alignment = WRAP
    c.font = Font(italic=True)
    km.row += 1
    c = ws.cell(km.row, 1, f"DEPENDS ONLY ON: {depends_only_on}")
    c.alignment = WRAP
    km.row += 2

    names = [t[0] for t in terms]
    space = [dict(zip(names, bits))
             for bits in itertools.product((0, 1), repeat=len(names))]

    # 1. term list
    ws.cell(km.row, 1, "1. TERMS").font = HDR
    km.row += 1
    for j, h in enumerate(("term", "definition (verbatim RTL)", "", "cite")):
        if h:
            cc = ws.cell(km.row, 1 + j, h)
            cc.font = HDR
            cc.border = THIN
    km.row += 1
    for nm, ex, cite in terms:
        ws.cell(km.row, 1, nm).font = MONO
        cc = ws.cell(km.row, 2, ex)
        cc.font = MONO
        cc.alignment = WRAP
        ws.cell(km.row, 4, cite).font = MONO
        km.row += 1
    km.row += 1

    # 2. invariants, each checked to bite
    ws.cell(km.row, 1, "2. INVARIANTS (strict relationships between terms)").font = HDR
    km.row += 1
    for j, h in enumerate(("id", "invariant", "", "cite", "consequence")):
        if h:
            cc = ws.cell(km.row, 1 + j, h)
            cc.font = HDR
            cc.border = THIN
    km.row += 1
    if not invariants:
        ws.cell(km.row, 1, "(none: every combination of the terms is reachable)")
        km.row += 1
    for iid, text, cite, pred, cons in invariants:
        excl = [v for v in space if not pred(v)]
        if not excl:
            raise SystemExit(f"INVARIANT EXCLUDES NOTHING in {name!r}: {iid} {text!r}")
        if len(excl) == len(space):
            raise SystemExit(f"INVARIANT EXCLUDES EVERYTHING in {name!r}: {iid} {text!r}")
        ws.cell(km.row, 1, iid).font = MONO
        cc = ws.cell(km.row, 2, text)
        cc.alignment = WRAP
        ws.cell(km.row, 4, cite).font = MONO
        cc = ws.cell(km.row, 5, f"{cons} ({len(excl)} rows excluded)")
        cc.alignment = WRAP
        km.row += 1
    km.row += 1

    # 3. the table
    ws.cell(km.row, 1, f"3. DECISION TABLE: {name}  (rows in binary order "
            f"of the terms, {names[0]} most significant)").font = HDR
    km.row += 1
    hdrs = ["#"] + names + ["legal"] + list(outputs)
    for j, h in enumerate(hdrs):
        cc = ws.cell(km.row, 1 + j, h)
        cc.font = HDR
        cc.border = THIN
    km.row += 1
    n_legal = 0
    for i, v in enumerate(space):
        bad = [iid for iid, _t, _c, pred, _q in invariants if not pred(v)]
        row = [i] + [v[n] for n in names]
        if bad:
            row += [f"ILLEGAL {','.join(bad)}"] + ["-"] * len(outputs)
        else:
            n_legal += 1
            row += ["legal"] + [str(o) for o in fn(v)]
        for j, val in enumerate(row):
            cc = ws.cell(km.row, 1 + j, val)
            cc.border = THIN
            if bad:
                cc.font = Font(color="808080")
        km.row += 1
    ws.cell(km.row, 1, f"{n_legal} legal rows of {len(space)}").font = Font(italic=True, size=9)
    km.row += 3


# ---------------------------------------------------------------------------
# Contract sheets
# ---------------------------------------------------------------------------
def build_core_contract(wb):
    rows = [
        ("Clock / reset", "clk", "1", "in", "integrator",
         "Single clock for the whole barrel.", "-", ""),
        ("Clock / reset", "rst_n", "1", "in", "integrator",
         "Asynchronous active-low; synchronized inside (reset_sync N = 3, "
         "w_aresetn). F issues nothing until w_aresetn is high "
         f"({C(CORE, 232)}).",
         "f_valid = 0 while w_aresetn = 0", ""),
        ("Run", "hart_run[NUM_HARTS-1:0]", "NUM_HARTS", "in",
         "gatling_mem_bram (run_q) or integrator",
         "Per context: 1 run, 0 hold. Low sets pc_fresh (F reads RESET_ADDR), "
         "clears halted_q / cause_q and order_q, and kills the context's "
         "instruction in whichever stage holds it: every stage valid is "
         "re-qualified by hart_run of its own context "
         f"({C(CORE, 232)}, {C(CORE, 259)}, {C(CORE, 366)}, {C(CORE, 583)}).",
         "hart_run[c] = 0 -> no fetch, no PC write, no register write, no "
         "RVFI beat for c",
         "DV mutant: W ignoring hart_run leaked one beat; caught only by the "
         "stop in the W phase (MAS 4)."),
        ("Fetch", "imem_ctx", "$clog2(NUM_HARTS)", "out", "gatling_core",
         f"= sel_q, the context in F ({C(CORE, 234)}). Driven every cycle, "
         "valid or not.", "imem_ctx walks 0..NUM_HARTS-1 and wraps", ""),
        ("Fetch", "imem_addr", "32", "out", "gatling_core",
         f"f_pc = pc_fresh[sel_q] ? RESET_ADDR : pc_mem[sel_q] ({C(CORE, 233)}). "
         "The memory must return the word at {imem_ctx, imem_addr} on the "
         "NEXT clock (registered read); there is no wait.",
         "word consumed in D exactly one cycle later",
         f"PC file in distributed RAM since TASK-004 ({TRK}/task/closed/TASK-004.md)."),
        ("Fetch", "imem_rdata", "32", "in", "memory",
         "The instruction for the context now in D (d_insn).", "-", ""),
        ("Data", "dmem_req", "1", "out", "gatling_core",
         f"= ls_active = x_live & x_dmem_req ({C(CORE, 423)}); 0 for Xcell "
         f"instructions ({C(CORE, 348)}). High for a misaligned access too, "
         "with wstrb = 0.",
         "at most one request per cycle, from the context in X", ""),
        ("Data", "dmem_ctx / dmem_addr", "ctx / 32", "out", "gatling_core",
         "x_ctx and {alu_y[31:2], 2'b00}: word-aligned.", "addr[1:0] = 0", ""),
        ("Data", "dmem_wstrb / dmem_wdata", "4 / 32", "out", "gatling_core",
         "Byte strobes (size << offset) only for an aligned store; data "
         "rotated onto its lanes (rs2 << 8*offset).",
         "wstrb = 0 for loads and misaligned stores", ""),
        ("Data", "dmem_rdata", "32", "in", "memory",
         "The word for the request made one cycle earlier, consumed in W.", "-", ""),
        ("Status", "halted / halt_cause", "NUM_HARTS / NUM_HARTS x 4", "out",
         "gatling_core (halted_q, cause_q flops)",
         "Per context. Set at the end of X by a halting instruction (causes "
         "1-5, F) or by ECTX (8); cleared only by hart_run low.",
         "halted[c] -> f_valid = 0 for c (context-lock)", ""),
        ("Status", "done", "NUM_HARTS", "out", "gatling_core",
         f"halted_q[c] & (cause_q[c] == HALT_DONE) ({C(CORE, 532)}).",
         "done -> halted", ""),
        ("Xcell", "xc_req .. xc_imm, xc_ok, xc_rdata", "-", "out/in",
         "gatling_core / gatling_xcell", "See the 'Xcell port' sheet.", "-", ""),
        ("Retire", "rvfi_valid", "1", "out", "gatling_core",
         f"= w_live ({C(CORE, 619)}): one beat per cycle at most, tagged with "
         "rvfi_ctx; includes trap beats and ECTX; a stalled Xcell instruction "
         "produces none.", "beats of one context are NUM_HARTS x k cycles apart", ""),
        ("Retire", "rvfi_order", "64", "out", "gatling_core",
         "order_q[w_ctx]: per-context count, cleared while the context is held "
         f"({C(CORE, 610)}).", "monotonic per context between holds", ""),
        ("Retire", "rvfi_rd_addr / rvfi_rd_wdata", "5 / 32", "out", "gatling_core",
         f"Zero unless w_rd_wb ({C(CORE, 630)}).", "rd_addr = 0 -> rd_wdata = 0", ""),
        ("Retire", "rvfi_rs1_addr", "5", "out", "gatling_core",
         f"Xcell PUSH/ECTX/FLUSH/KICK/WAIT report insn[11:7]; POP and CFG report "
         f"insn[19:15] ({C(CORE, 566)}), while rvfi_rs1_rdata is still the value "
         "of insn[11:7] (the D-stage read address for every Xcell instruction, "
         f"{C(CORE, 310)}).",
         "-", "Observation: for POP/CFG rs1_addr (0 by encoding) and rs1_rdata "
         "disagree. Custom-0 is outside riscv-formal's checks; reported, not filed."),
    ]
    contract_sheet(
        wb, "Core ports", "gatling_core port contract",
        f"gatling_core ({CORE}): the barrel. Registered-read memories on both "
        "ports with exactly one stage of latency and no wait; per-context run, "
        "halt and retire.", rows)


def build_xcell_contract(wb):
    rows = [
        ("Core -> Xcell", "xc_req", "1", "out (core)", "gatling_core",
         f"x_live & x_is_xc ({C(CORE, 468)}): a live Xcell instruction in X. "
         "Never high with XCELL_EN = 0.", "xc_req -> !halt_now", ""),
        ("Core -> Xcell", "xc_ctx / xc_funct3", "ctx / 3", "out (core)", "gatling_core",
         "x_ctx and x_insn[14:12]; funct3 111 never reaches the port "
         f"(d_is_xc excludes it, {C(CORE, 296)}).", "xc_req -> xc_funct3 != 3'b111", ""),
        ("Core -> Xcell", "xc_reg0", "1", "out (core)", "gatling_core",
         f"(x_rd == 5'd0) ({C(CORE, 471)}): the register field insn[11:7] is "
         "x0, which selects the ALU port for POP and PUSH.", "-", ""),
        ("Core -> Xcell", "xc_rs1", "32", "out (core)", "gatling_core",
         f"Value of register insn[11:7] ({C(CORE, 472)}, read address "
         f"{C(CORE, 310)}).", "-", ""),
        ("Core -> Xcell", "xc_imm", "12", "out (core)", "gatling_core",
         f"insn[31:20] ({C(CORE, 473)}): CFG index, POP x0 acc_ctrl in [1:0].",
         "-", ""),
        ("Xcell -> core", "xc_ok", "1", "in (core)", "gatling_xcell",
         f"Combinational answer in the same cycle ({C(XC, 205)}-{C(XC, 210)}). "
         "0 = interlock stall: the core writes no PC, register or halt and "
         "retires nothing; the context refetches the same instruction "
         f"NUM_HARTS cycles later ({C(CORE, 474)}, {C(CORE, 549)}).",
         "xc_ok is only meaningful with xc_req",
         "Combinational loop-free: xc_ok depends on registered state and the "
         "X-stage fields only. Worst tetrad path result_valid -> xc_ok -> "
         "result-memory write enable (MAS Table 2.7)."),
        ("Xcell -> core", "xc_rdata", "32", "in (core)", "gatling_xcell",
         f"One cycle after X: min_rd_data[w_k] for POP, else cfg_q ({C(XC, 356)}). "
         f"The core selects it ahead of the load path in W ({C(CORE, 596)}).",
         "valid in W of a POP rd / CFG rd only", ""),
        ("Context state", "hart_run / done", "NUM_HARTS", "in (xcell)", "core / memory system",
         "hart_run low clears event_q and stall_q; done satisfies WAIT.", "-", ""),
        ("Input memory", "min_rd_valid / min_rd_addr", "1 / IN_AW", "out", "gatling_xcell",
         f"A read at the head ip_q, on POP (either form) or the stager's second "
         f"line ({C(XC, 237)}); the head advances on every read ({C(XC, 286)}).",
         "never asserted unless min_occupancy covered the read at its POP",
         "Mutant 'POP x0 ignoring occupancy' was missed until the ALU cases "
         "held input back (MAS 5)."),
        ("Input memory", "min_rd_data / min_occupancy", "LINE_W / IN_OCC_W", "in",
         "cell_mem_in", "Registered read (data the next cycle); occupancy counts "
         "every write and read.", "-", ""),
        ("Input memory", "line_consumed", "1", "out", "gatling_xcell",
         f"= min_rd_valid ({C(XC, 239)}): one pulse per line read.",
         "count(line_consumed) = count(reads)", ""),
        ("Result memory", "mout_wr_valid / addr / data", "1 / OUT_AW / LINE_W", "out",
         "gatling_xcell", f"On PUSH ({C(XC, 241)}) at the tail op_q; data is "
         f"result_line | result_flags for PUSH x0, else rs1 ({C(XC, 243)}). "
         "wr_ready is not consulted: xc_ok already required ~mout_full.",
         "mout_wr_valid -> !mout_full",
         f"cell_mem_out wr_ready left unconnected in the tetrad ({C(TET, 343)})."),
        ("ALU issue", "alu_valid / alu_ready", "1 / 1", "out / in", "gatling_xcell / alu_infer_top",
         f"alu_valid = op_v_q ({C(XC, 246)}), held with the operands until "
         "alu_ready (valid/ready).", "valid never retracts before ready", ""),
        ("ALU issue", "alu_op_line_a/b, func_sel, acc_ctrl, threshold", "-", "out",
         "gatling_xcell", "Latched: function, acc_ctrl (xc_imm[1:0]) and "
         f"threshold at the POP ({C(XC, 321)}); lines at the captures "
         f"({C(XC, 324)}, {C(XC, 328)}); B = 0 for a one-line function.",
         "stable while alu_valid",
         "Mutants: B captured from line A; acc_ctrl from the wrong bits (MAS 5)."),
        ("ALU retire", "alu_result_valid / ready", "1 / 1", "in / out",
         "alu_infer_top / gatling_xcell",
         f"ready = f_push_alu ({C(XC, 244)}): a one-cycle pulse when PUSH x0 "
         "completes.", "ready -> valid",
         "TASK-005: the formal model ALU first dropped valid before ready; a "
         "valid/ready source must hold valid (handbook dv/formal)."),
        ("FLUSH", "flush_valid / ready / dest / tag", "1 / 1 / 15 / 4", "out / in / out / out",
         "gatling_xcell", f"flush_valid = flush_pend_q ({C(XC, 253)}); dest = "
         f"rs1[14:0], tag = rs1[18:15] ({C(XC, 330)}, {C(XC, 331)}).",
         "a FLUSH completes only while no command is pending",
         "Mutant: FLUSH overwriting an unaccepted command (MAS 5); formal "
         "mutant: a pending bit that never clears fails prove_live at step 82."),
        ("Status", "kick_valid / kick_value", "1 / 32", "out", "gatling_xcell",
         f"One-cycle pulse the cycle after a KICK completes ({C(XC, 304)}).", "-", ""),
        ("Status", "event_flags / ctx_stalled / ctx_stall_op", "-", "out", "gatling_xcell",
         "event_q, stall_q, stall_op_q. stall_q follows the context's last X "
         f"slot ({C(XC, 309)}-{C(XC, 311)}).", "-", ""),
    ]
    contract_sheet(
        wb, "Xcell port", "gatling_core <-> gatling_xcell, and the unit's cell side",
        f"The xc_* port between {CORE} and {XC}, then the Xcell unit's per-cell "
        "ports. Every per-cell port is an unpacked array [NUM_HARTS].", rows)


def build_tetrad_contract(wb):
    rows = [
        ("Reset", "rst_n", "1", "in", "integrator",
         f"The core synchronizes its own; a reset_sync N = 3 ({C(TET, 149)}) "
         f"gives w_aresetn to the Xcell unit and the cells ({C(TET, 235)}).", "-", ""),
        ("Program memory", "imem_* / dmem_*", "as core", "out/in", "gatling_core",
         "Passed straight through: the program memory is outside the tetrad.",
         "registered read, one stage", ""),
        ("Configuration", "cfg_func_sel / cfg_op_lines / cfg_threshold / cfg_credit_batch",
         "9 / 2 / 16 / 32 per cell", "in", "the cell's cfg registers (not built)",
         "Sampled at POP x0 (function, threshold) and at CFG (element mode = "
         "func_sel[8:7], credit batch). cfg_op_lines == 2 means two lines; any "
         f"other value one ({C(XC, 198)}).",
         "stable while a program uses them", ""),
        ("Input fill", "min_wr_valid / ready / addr / data, min_occupancy",
         "per cell", "in / out", "rx demux (not built) / cell_mem_in",
         "The filler owns the tail and the address; Xcell owns the head.",
         "write only while min_wr_ready", ""),
        ("Consumed", "line_consumed", "1 per cell", "out", "gatling_xcell",
         "One pulse per line read, for the credit block.", "-", ""),
        ("Result drain", "mout_rd_valid / addr / data, mout_occupancy", "per cell",
         "in / out", "packetizer (not built) / cell_mem_out",
         "The drainer owns the head; registered read.", "-", ""),
        ("FLUSH", "flush_valid / ready / dest / tag", "per cell", "out / in",
         "gatling_xcell", "Held until taken.", "-", ""),
        ("Status", "kick_*, event_flags, ctx_stalled, ctx_stall_op, done, "
         "alu_err_opcode", "-", "out", "gatling_xcell / core / alu_infer_top",
         "For the tetrad MonBus.", "-", ""),
        ("Core", "XCELL_EN", "param", "-", "gatling_tetrad",
         f"Tied 1 ({C(TET, 164)}).", "-", ""),
        ("Unused", "cell_mem_in rd_ready, cell_mem_out wr_ready", "-", "-", "-",
         f"Left unconnected ({C(TET, 301)}, {C(TET, 343)}): both are constant or "
         "implied (rd_ready = 1; wr_ready = !o_full, and PUSH already waits on "
         f"mout_full, {C(TET, 351)}).",
         "-", "Unconnected-port audit (handbook): both checked, neither hides a "
         "dropped handshake."),
    ]
    contract_sheet(
        wb, "Tetrad seams", "gatling_tetrad seam contract",
        f"{TET}: the ports that stand in for the parts of the cell not built yet "
        "(compute-eng-ip cell TASK-001/002). One set per cell.", rows)


def build_mem_contract(wb):
    rows = [
        ("Core side", "imem_ctx / imem_addr -> imem_rdata", "-", "in / out", "gatling_mem_bram",
         "Port A, read every cycle at {ctx, addr[IDX_W+1:2]}; registered.",
         "one-stage latency", ""),
        ("Core side", "dmem_* -> dmem_rdata", "-", "in / out", "gatling_mem_bram",
         f"Port B; the core always wins it ({C(MEM, 193)}); byte-lane writes.",
         "no wait: the loader yields", ""),
        ("Core side", "hart_run", "NUM_HARTS", "out", "gatling_mem_bram",
         f"= run_q, written by CTRL ({C(MEM, 181)}).", "-", ""),
        ("Loader", "ld_wr", "-", "internal", "gatling_mem_bram",
         f"A memory write lands only in a held context's bank ({C(MEM, 258)}); "
         "otherwise it is acknowledged (B OKAY) and dropped.", "-", ""),
        ("Loader", "ctrl_wr", "-", "internal", "gatling_mem_bram",
         f"CTRL write needs wstrb[0] ({C(MEM, 260)}) and then takes every run "
         "bit from wdata[NUM_HARTS-1:0].", "-",
         "Observation: with NUM_HARTS > 8 a write that strobes only byte 1 is "
         "ignored for bits 8..15. Default build (4) unaffected."),
    ]
    contract_sheet(
        wb, "Mem system", "gatling_mem_bram core-side contract (board build)",
        f"{MEM}: the board's memory system. Full register map in HAS ch3/ch4.",
        rows)


# ---------------------------------------------------------------------------
# Decision sheets
# ---------------------------------------------------------------------------
def build_rotation(wb):
    km = new_kmap_sheet(wb, "D rotation + fetch",
                        widths=(26, 40, 10, 22, 30, 12, 12, 12))
    km.sheet_intro(
        "Context select, rotation and the F-stage decisions (gatling_core)",
        ["sel_q names the context in F; D, X and W hold the three before it. "
         "Every map here is computed from the mirrored RTL below.",
         f"NUM_HARTS >= 4 is checked at elaboration ({C(CORE, 151)}): fewer "
         "contexts than stages would put two instructions of one context in "
         "flight."])

    km.table(
        "sel_q next (NUM_HARTS = 4 and 5 shown)", f"{C(CORE, 222)}-{C(CORE, 224)}",
        ["w_aresetn", "sel_q", "next (NUM_HARTS=4)", "next (NUM_HARTS=5)"],
        [(0, "x", 0, 0)] + [(1, s, (0 if s == 3 else s + 1) if s < 4 else "unreachable",
                             0 if s == 4 else s + 1) for s in range(5)],
        note="Explicit wrap at NUM_HARTS-1: a non-power-of-two count never "
             "visits the unused codes (sel_q = 4 is unreachable at NUM_HARTS = 4 "
             "only because the counter is 2 bits wide there).")

    km.kmap(
        "f_valid", C(CORE, 232),
        "assign f_valid   = w_aresetn & hart_run[sel_q] & ~halted_q[sel_q];",
        [("w_aresetn", "synchronized reset, 1 = out of reset", C(TET, 149)),
         ("run", "hart_run[sel_q]", C(CORE, 232)),
         ("halted", "halted_q[sel_q]", C(CORE, 232))],
        lambda r, u, h: r and u and not h,
        "One 1-cell, at (1,1,0). halted = 1 with run = 1 is the context-lock: "
        "the halted context's slot stays empty and is NOT given to another "
        "context (the rotation never skips).",
        depends_only_on="these three. sel_q only selects WHICH context's bits "
        "are read; nothing else gates a fetch. All 8 cells are reachable "
        "(halted_q is cleared by hart_run low one edge later, so run=0, "
        "halted=1 exists for one cycle).",
        rtl_sop="w_aresetn & run & !halted")

    decision_table(
        km, "f_pc (PC file read in F)", C(CORE, 233),
        [("pc_fresh", "pc_fresh[sel_q]", C(CORE, 233)),
         ("written", "pc_mem[sel_q] written since the last hold "
          f"(pc_we at {C(CORE, 493)} with x_ctx = sel_q)", C(CORE, 496))],
        [("I1", "pc_fresh = 0 implies the entry was written: pc_fresh clears "
          f"only in the same branch as a PC write ({C(CORE, 520)}-{C(CORE, 521)} "
          f"vs {C(CORE, 493)})", C(CORE, 521),
          lambda v: v["pc_fresh"] or v["written"],
          "pc_fresh=0, written=0 cannot occur: an unwritten (unconstrained) "
          "RAM entry is never read")],
        ["imem_addr"],
        lambda v: ("RESET_ADDR" if v["pc_fresh"] else "pc_mem[sel_q]",),
        "Row 1 (fresh, written) reads RESET_ADDR: pc_fresh wins even over a "
        "written entry, which is the state after a hold of a context that ran.",
        "pc_fresh and whether the entry holds a value; sel_q is the address.")


def build_halt_and_pc(wb):
    km = new_kmap_sheet(wb, "D X-stage commit",
                        widths=(26, 40, 10, 22, 30, 14, 14, 14))
    km.sheet_intro(
        "X-stage commit: halt, Xcell stall, ECTX, PC write and the context "
        "update (gatling_core)",
        ["The decisions made at the end of X for the context it holds. "
         "halt_now, x_stall and x_ectx are terms; their own definitions are "
         "cited in the term list.",
         "Invariant I1 (xc_req -> !halt_now) is the one that matters: an "
         "Xcell instruction can neither halt nor be killed by decode, because "
         f"its decode cause is dropped ({C(CORE, 355)}), its data request "
         f"masked ({C(CORE, 348)}) and rv32i_decode drives branch/jump/jalr "
         "low for the illegal default it otherwise falls into."])

    terms = [
        ("x_live", "x_valid & hart_run[x_ctx]", C(CORE, 366)),
        ("halt_now", "x_live & (|halt_cause_eff)", C(CORE, 461)),
        ("x_stall", "xc_req & ~xc_ok", C(CORE, 474)),
        ("x_ectx", "xc_req &  xc_ok & (x_funct3 == XC_ECTX)", C(CORE, 475)),
    ]
    rels = [
        ("I1: halt_now, x_stall, x_ectx all imply x_live (each ANDs xc_req "
         "or x_live, and xc_req = x_live & x_is_xc)",
         lambda l, h, s, e: l or not (h or s or e), C(CORE, 468)),
        ("I2: x_stall / x_ectx imply xc_req, which excludes halt_now "
         "(decode cause dropped, no data request, no branch)",
         lambda l, h, s, e: not (h and (s or e)), C(CORE, 355)),
        ("I3: x_stall and x_ectx are exclusive (~xc_ok vs xc_ok)",
         lambda l, h, s, e: not (s and e), C(CORE, 475)),
    ]
    km.kmap(
        "pc_we", C(CORE, 493),
        "assign pc_we = x_live & ~halt_now & ~x_stall & ~x_ectx;",
        terms, lambda l, h, s, e: l and not h and not s and not e,
        "One 1-cell among the reachable ones: (1,0,0,0). Every other reachable "
        "cell is 0 -- a halt, a stall and ECTX all leave the PC alone. Even "
        "with I1-I3 as don't-cares every literal survives: dropping any one "
        "exclusion would write the PC on a halt, a stall or an ECTX.",
        depends_only_on="these four. x_ctx is the write address, not a gate; "
        "next_pc is the data.",
        relations=rels,
        rtl_sop="x_live & !halt_now & !x_stall & !x_ectx")

    km.kmap(
        "w_valid next (retire)", C(CORE, 549),
        "w_valid <= x_live & ~x_stall;",
        terms[:1] + terms[2:3],
        lambda l, s: l and not s,
        "1 only at (1,0). A halting instruction and ECTX DO retire (a trap "
        "beat and a done beat); only a stall retires nothing.",
        depends_only_on="x_live and x_stall: halt_now and x_ectx are not "
        "terms of the expression and both retire.",
        relations=[("x_stall implies x_live", lambda l, s: l or not s, C(CORE, 468))],
        rtl_sop="x_live & !x_stall")

    def ctx_update(v):
        if not v["run_c"]:
            return ("set", "clear", "HALT_NONE")
        if not v["x_here"]:
            return ("hold", "hold", "hold")
        if v["halt_now"]:
            return ("hold", "set", "halt_cause_eff")
        if v["x_ectx"]:
            return ("hold", "set", "HALT_DONE (8)")
        if v["x_stall"]:
            return ("hold", "hold", "hold")
        return ("clear", "hold", "hold")

    decision_table(
        km, "Context-state update for context c (pc_fresh, halted_q, cause_q)",
        f"{C(CORE, 508)}-{C(CORE, 522)}",
        [("run_c", "hart_run[c]", C(CORE, 508)),
         ("x_here", "x_live && (x_ctx == HART_W'(c))", C(CORE, 512)),
         ("halt_now", "x_live & (|halt_cause_eff)", C(CORE, 461)),
         ("x_ectx", "xc_req & xc_ok & (x_funct3 == XC_ECTX)", C(CORE, 475)),
         ("x_stall", "xc_req & ~xc_ok", C(CORE, 474))],
        [("I1", "x_here implies run_c (x_live carries hart_run[x_ctx])",
          C(CORE, 366), lambda v: v["run_c"] or not v["x_here"],
          "run_c=0 with x_here=1 is impossible"),
         ("I2", "halt_now, x_ectx and x_stall are about the context in X; the "
          "branch reads them only under x_here, so rows with x_here = 0 "
          "collapse: taken as 0 there", C(CORE, 512),
          lambda v: v["x_here"] or not (v["halt_now"] or v["x_ectx"] or v["x_stall"]),
          "x_here=0 rows with any X term set are folded into the x_here=0, "
          "all-0 row (outcome identical: hold)"),
         ("I3", "at most one of halt_now, x_ectx, x_stall", C(CORE, 475),
          lambda v: (v["halt_now"] + v["x_ectx"] + v["x_stall"]) <= 1,
          "rows with two of them are unreachable (pc_we sheet I2, I3)")],
        ["pc_fresh", "halted_q", "cause_q"],
        ctx_update,
        "run_c = 0 rows all show set / clear / HALT_NONE: hold wins over "
        "everything. Among x_here rows exactly one clears pc_fresh: no halt, "
        "no ECTX, no stall. A halt or ECTX never touches pc_fresh, so a "
        "context that halts on its first instruction still reads RESET_ADDR "
        "as that instruction's PC (TASK-004).",
        "these five. The per-context index c is a generate replication; "
        "halt_cause_eff is the data written, not a gate.")


def build_writeback(wb):
    km = new_kmap_sheet(wb, "D W-stage writeback",
                        widths=(26, 40, 10, 22, 30, 14, 14, 14))
    km.sheet_intro(
        "W-stage writeback select and register-file write enable (gatling_core)",
        ["Load data and the Xcell return both arrive in W, one stage after "
         "their request in X."])

    decision_table(
        km, "w_rd_wdata select", f"{C(CORE, 596)}-{C(CORE, 597)}",
        [("w_xc_rd", "w_xc_rd <= x_is_xc", C(CORE, 562)),
         ("w_load", "w_load <= ls_load & ~ls_misalign", C(CORE, 561))],
        [("I1", "an Xcell instruction never loads: x_dmem_req <= dec_dmem_req "
          "& ~d_is_xc", C(CORE, 348), lambda v: not (v["w_xc_rd"] and v["w_load"]),
          "w_xc_rd = w_load = 1 is unreachable, so the priority order between "
          "them never matters")],
        ["w_rd_wdata"],
        lambda v: ("xc_rdata" if v["w_xc_rd"] else ("ld_data" if v["w_load"] else "w_wb"),),
        "Three legal rows, three sources. The Xcell arm takes every Xcell "
        "instruction, but only POP and CFG write (rf_wen needs w_rd_wb, and "
        f"x_rd_wen is set only for POP / CFG, {C(CORE, 346)}).",
        "these two; w_wb already folds LUI / link / CSR stub / ALU.")

    km.kmap(
        "rf_wen", C(CORE, 599),
        "assign rf_wen   = w_live & w_rd_wb;   "
        "[w_rd_wb <= x_rd_wen & (x_rd != 5'd0) & ~halt_now]",
        [("w_live", "w_valid & hart_run[w_ctx]", C(CORE, 583)),
         ("w_rd_wb", "x_rd_wen & (x_rd != 5'd0) & ~halt_now, registered", C(CORE, 482))],
        lambda l, w: l and w,
        "One 1-cell at (1,1). A trap beat has w_rd_wb = 0 (halt_now folded in "
        "X), so a halting instruction writes no register.",
        depends_only_on="these two.",
        rtl_sop="w_live & w_rd_wb")


def build_xcell_issue(wb):
    km = new_kmap_sheet(wb, "D Xcell issue",
                        widths=(26, 40, 10, 22, 30, 14, 14, 14))
    km.sheet_intro(
        "Xcell issue: xc_ok per instruction, the WAIT barrier and the "
        "per-context fire decode (gatling_xcell)",
        ["xc_ok is a funct3 case; each arm is mapped on its own terms "
         f"({C(XC, 205)}-{C(XC, 210)}). Terms are the values for the context "
         "in X (xc_ctx).",
         "k_lines_ok = occupancy >= (two ? 2 : 1); occ_nz = occupancy != 0. "
         "k_lines_ok implies occ_nz, which is the relation below."])

    km.kmap(
        "xc_ok, funct3 = POP (000)", f"{C(XC, 205)}-{C(XC, 206)}",
        "XC_POP: xc_ok = xc_reg0 ? (k_stg_idle & k_lines_ok) : (min_occupancy[xc_ctx] != '0);",
        [("reg0", "xc_reg0 = (x_rd == 5'd0)", C(CORE, 471)),
         ("stg_idle", "~stg_cap_a_q & ~stg_cap_b_q & ~op_v_q (of xc_ctx)", C(XC, 197)),
         ("lines_ok", "min_occupancy >= (k_need_two ? 2 : 1)", C(XC, 199)),
         ("occ_nz", "min_occupancy[xc_ctx] != '0", C(XC, 206))],
        lambda r, i, l, o: (i and l) if r else o,
        "POP x0 (reg0=1) completes only with the stager empty AND enough lines; "
        "POP rd ignores the stager (its read never meets the stager's: the "
        "stager finishes two cycles after its POP, the context's next "
        "instruction is NUM_HARTS >= 4 cycles later). VERDICT DIFFERS BY AN "
        "INVARIANT DOING WORK: since lines_ok implies occ_nz, the cover may "
        "drop reg0 from the POP x0 product (a POP rd that sees stg_idle & "
        "lines_ok completes anyway, on occ_nz). The RTL keeps the reg0 mux, "
        "which is the per-instruction contract; same function, one literal.",
        depends_only_on="these four; cfg_op_lines enters only through "
        "lines_ok, and the context index is the select.",
        relations=[("lines_ok implies occ_nz (threshold is at least 1)",
                    lambda r, i, l, o: o or not l, C(XC, 199))],
        rtl_sop="reg0 & stg_idle & lines_ok | !reg0 & occ_nz")

    km.kmap(
        "xc_ok, funct3 = PUSH (001)", C(XC, 207),
        "XC_PUSH: xc_ok = ~mout_full[xc_ctx] & (~xc_reg0 | alu_result_valid[xc_ctx]);",
        [("reg0", "xc_reg0", C(CORE, 471)),
         ("full", "mout_full[xc_ctx] (cell_mem_out o_full)", C(TET, 351)),
         ("res_v", "alu_result_valid[xc_ctx]", C(XC, 207))],
        lambda r, f, v: (not f) and ((not r) or v),
        "PUSH rs1 waits only on full; PUSH x0 also needs a result. No "
        "don't-cares: all 8 are reachable (the ALU and the drainer are "
        "independent of the program).",
        depends_only_on="these three.",
        rtl_sop="!full & !reg0 | !full & res_v")

    km.kmap(
        "k_wait_ok, one bit k' of the mask", C(XC, 201),
        "assign k_wait_ok  = &((event_q | done) | ~wait_mask);   [AND over k']",
        [("mask", "wait_mask[k'] = xc_rs1[k']", C(XC, 200)),
         ("event", "event_q[k']", C(XC, 307)),
         ("done", "done[k'] (core)", C(CORE, 532))],
        lambda m, e, d: (not m) or e or d,
        "Every cell is 1 except (mask=1, event=0, done=0): a context in the "
        "mask that has neither kicked nor finished. A context halted for any "
        "other cause (done = 0) holds the WAIT forever -- a locked context is "
        "a bug to surface.",
        depends_only_on="these three per bit; k_wait_ok is the AND of the "
        "bits over k' = 0..NUM_HARTS-1.",
        rtl_sop="!mask | event | done")

    def okfn(v):
        return ("1",)
    km.table(
        "xc_ok, the remaining funct3", f"{C(XC, 208)}-{C(XC, 210)}",
        ["funct3", "instruction", "xc_ok", "cite"],
        [("010", "ECTX", "1", C(XC, 210)),
         ("011", "FLUSH rs1", "~flush_pend_q[xc_ctx]", C(XC, 208)),
         ("100", "KICK rs1", "1", C(XC, 210)),
         ("101", "WAIT rs1", "k_wait_ok", C(XC, 209)),
         ("110", "CFG rd, idx", "1", C(XC, 210)),
         ("111", "reserved", "never presented (xc_req = 0: d_is_xc excludes it)",
          C(CORE, 296))],
        note="ECTX, KICK and CFG never stall; the core halts an ECTX context.")

    def fire(v):
        if not (v["xc_req"] and v["xc_ok"] and v["in_x"]):
            return ("0", "0", "0", "0")
        return ("1" if v["pop"] and v["reg0"] else "0",
                "1" if v["pop"] and not v["reg0"] else "0",
                "1" if v["push"] else "0",
                "1" if v["push"] and v["reg0"] else "0")

    decision_table(
        km, "Per-context fire decode, POP / PUSH (context c)",
        f"{C(XC, 222)}-{C(XC, 225)}",
        [("xc_req", "xc_req (core)", C(CORE, 468)),
         ("xc_ok", "xc_ok", C(XC, 205)),
         ("in_x", "xc_req & (xc_ctx == HART_W'(c))", C(XC, 221)),
         ("pop", "xc_funct3 == XC_POP", C(XC, 222)),
         ("push", "xc_funct3 == XC_PUSH", C(XC, 224)),
         ("reg0", "xc_reg0", C(CORE, 471))],
        [("I1", "in_x implies xc_req", C(XC, 221),
          lambda v: v["xc_req"] or not v["in_x"], "in_x=1, xc_req=0 unreachable"),
         ("I2", "pop and push are exclusive (one funct3)", C(XC, 222),
          lambda v: not (v["pop"] and v["push"]), "pop=push=1 unreachable"),
         ("I3", "with xc_req = 0 the remaining terms are not consulted (every "
          "fire term ANDs fire = xc_req & xc_ok); those rows are folded into "
          "xc_req = 0 with all others 0", C(XC, 214),
          lambda v: v["xc_req"] or not (v["xc_ok"] or v["pop"] or v["push"] or v["reg0"]),
          "folded rows")],
        ["f_pop_alu", "f_pop_reg", "f_push", "f_push_alu"],
        fire,
        "Each fire output is 1 in exactly one family of rows: xc_req & xc_ok "
        "& in_x & the funct3 & the reg0 polarity. No fire ever without "
        "xc_ok: a stalled instruction has no side effect in the unit.",
        "these six. FLUSH and KICK decode the same way on their own funct3 "
        f"({C(XC, 226)}, {C(XC, 227)}).")


def build_xcell_complete(wb):
    km = new_kmap_sheet(wb, "D Xcell completion",
                        widths=(26, 40, 10, 22, 30, 14, 14, 14))
    km.sheet_intro(
        "Xcell completion: the issue stager, the input-memory read, FLUSH, "
        "KICK and the stall status (gatling_xcell, per context c)",
        ["The stager is the only multi-cycle sequence in the unit: read A in X "
         "(cycle 0), capture A and read B if two (cycle 1), capture B (cycle "
         "2), offer the operands (op_v_q) until the ALU takes them. It is "
         "three flags, not an FSM."])

    decision_table(
        km, "op_v_q next (operands offered to the ALU)", f"{C(XC, 296)}-{C(XC, 298)}",
        [("op_v", "op_v_q[c] (= alu_valid[c])", C(XC, 246)),
         ("alu_ready", "alu_ready[c]", C(XC, 296)),
         ("cap_a", "stg_cap_a_q[c] <= f_pop_alu[c]", C(XC, 293)),
         ("two", "stg_two_q[c] <= k_need_two at the POP", C(XC, 294)),
         ("cap_b", "stg_cap_b_q[c] <= stg_cap_a_q[c] & stg_two_q[c]", C(XC, 295))],
        [("I1", "cap_a and cap_b are exclusive: cap_a(t) needs a POP x0 at t-1, "
          "which needs the stager idle at t-1 (cap_a = 0), but cap_b(t) needs "
          "cap_a(t-1) = 1", C(XC, 197), lambda v: not (v["cap_a"] and v["cap_b"]),
          "cap_a=cap_b=1 unreachable"),
         ("I2", "op_v excludes cap_a and cap_b: op_v is set only from a "
          "capture, and the POP that starts a capture needs op_v = 0 "
          "(k_stg_idle)", C(XC, 197),
          lambda v: not (v["op_v"] and (v["cap_a"] or v["cap_b"])),
          "op_v with a capture in progress is unreachable"),
         ("I3", "cap_b implies two (cap_b = cap_a & two, and two changes only "
          "at a POP, which needs idle)", C(XC, 295),
          lambda v: v["two"] or not v["cap_b"], "cap_b=1, two=0 unreachable"),
         ("I4", "alu_ready is only meaningful with op_v; with op_v = 0 the "
          "first arm cannot fire, so alu_ready is folded to 0 there",
          C(XC, 296), lambda v: v["op_v"] or not v["alu_ready"],
          "folded rows (outcome identical)")],
        ["op_v_q next"],
        lambda v: (("clear" if v["alu_ready"] else "hold(1)") if v["op_v"]
                   else ("set" if (v["cap_a"] and not v["two"]) or v["cap_b"]
                         else ("hold(0) -- B read now" if v["cap_a"] else "hold(0)")),),
        "With op_v = 1 the only outcomes are clear (ALU took it) or hold. "
        "set appears exactly at (cap_a, !two) and at cap_b: a one-line function "
        "is offered a cycle earlier than a two-line one. A set with op_v = 1 "
        "would overwrite operands the ALU has not taken -- I2 is what rules it "
        "out.",
        "these five per context; the operand data is captured separately "
        f"({C(XC, 324)}, {C(XC, 328)}).")

    km.kmap(
        "min_rd_valid (input-memory read, head advance, line_consumed)", C(XC, 237),
        "min_rd_valid[c] = f_pop_alu[c] | f_pop_reg[c] | (stg_cap_a_q[c] & stg_two_q[c]);",
        [("f_pop_alu", "fire & in_x[c] & POP & xc_reg0", C(XC, 222)),
         ("f_pop_reg", "fire & in_x[c] & POP & ~xc_reg0", C(XC, 223)),
         ("cap_a", "stg_cap_a_q[c]", C(XC, 293)),
         ("two", "stg_two_q[c]", C(XC, 294))],
        lambda a, r, c, t: a or r or (c and t),
        "1 for either POP and for the stager's B read. The read port is never "
        "asked twice in one cycle: a POP of context c and its own stager "
        "cannot coincide (relation 2).",
        depends_only_on="these four.",
        relations=[("f_pop_alu and f_pop_reg are exclusive (reg0 polarity)",
                    lambda a, r, c, t: not (a and r), C(XC, 223)),
                   ("a POP of context c never meets c's stager: cap_a(c) means "
                    "c's POP x0 was in X last cycle, and c's next instruction "
                    "is NUM_HARTS >= 4 cycles behind it",
                    lambda a, r, c, t: not (c and (a or r)), C(CORE, 151))],
        rtl_sop="f_pop_alu | f_pop_reg | cap_a & two")

    decision_table(
        km, "flush_pend_q next", f"{C(XC, 301)}-{C(XC, 302)}",
        [("pend", "flush_pend_q[c] (= flush_valid[c])", C(XC, 253)),
         ("ready", "flush_ready[c]", C(XC, 301)),
         ("f_flush", "fire & in_x[c] & (xc_funct3 == XC_FLUSH)", C(XC, 226))],
        [("I1", "f_flush implies !pend: FLUSH's xc_ok is ~flush_pend_q",
          C(XC, 208), lambda v: not (v["f_flush"] and v["pend"]),
          "a new command never meets a pending one, so the clear-first "
          "priority never drops a command"),
         ("I2", "ready is only consulted with pend (flush_valid && "
          "flush_ready); folded to 0 when pend = 0", C(XC, 301),
          lambda v: v["pend"] or not v["ready"], "folded rows")],
        ["flush_pend_q next", "fdest/ftag"],
        lambda v: (("clear" if v["ready"] else "hold(1)") if v["pend"]
                   else ("set" if v["f_flush"] else "hold(0)"),
                   "latched" if v["f_flush"] else "hold"),
        "A FLUSH never overwrites a pending command (I1, which xc_ok "
        "enforces). The mutant that let it do so failed DV (MAS 5).",
        "these three.")

    decision_table(
        km, "event_q / stall_q next", f"{C(XC, 306)}-{C(XC, 311)}",
        [("run", "hart_run[c]", C(XC, 306)),
         ("in_x", "xc_req & (xc_ctx == c)", C(XC, 221)),
         ("xc_ok", "xc_ok", C(XC, 310)),
         ("f_kick", "fire & in_x[c] & (xc_funct3 == XC_KICK)", C(XC, 227))],
        [("I1", "f_kick implies in_x and xc_ok", C(XC, 227),
          lambda v: (v["in_x"] and v["xc_ok"]) or not v["f_kick"],
          "f_kick without in_x & xc_ok unreachable"),
         ("I2", "in_x implies run (xc_req carries x_live, which carries "
          "hart_run[x_ctx])", C(CORE, 468),
          lambda v: v["run"] or not v["in_x"], "run=0, in_x=1 unreachable"),
         ("I3", "xc_ok is only consulted under in_x; folded to 0 otherwise",
          C(XC, 310), lambda v: v["in_x"] or not v["xc_ok"], "folded rows")],
        ["event_q next", "stall_q next"],
        lambda v: (("clear" if not v["run"] else ("set" if v["f_kick"] else "hold")),
                   ("clear" if not v["run"] else
                    ("set" if v["in_x"] and not v["xc_ok"] else
                     ("clear" if v["in_x"] else "hold")))),
        "event_q clears only on hold: a one-shot barrier per run. stall_q "
        "reflects the context's last X slot and holds through the slots of "
        "the other contexts.",
        "these four.")


def build_mem(wb):
    km = new_kmap_sheet(wb, "D board loader")
    km.sheet_intro(
        "gatling_mem_bram: port-B sharing and the loader write gates",
        ["The core owns port B whenever it has a data access (core_b = "
         f"dmem_req, {C(MEM, 193)}); the loader's W and AR wait for it."])
    km.kmap(
        "ld_wr (loader memory write)", C(MEM, 258),
        "assign ld_wr   = w_fire && !wr_addr_q[REG_BIT] && !run_q[wr_bank];",
        [("w_fire", "fub_wvalid && fub_wready", C(MEM, 252)),
         ("reg", "wr_addr_q[REG_BIT] (register space)", C(MEM, 258)),
         ("run", "run_q[wr_bank] (bank = addr[BANK_LSB +: HART_W])", C(MEM, 258))],
        lambda w, r, u: w and not r and not u,
        "One 1-cell at (1,0,0): a write to a running context's bank is "
        "acknowledged and dropped.",
        depends_only_on="these three.",
        rtl_sop="w_fire & !reg & !run")
    km.kmap(
        "fub_arready (AXIL read accepted)", C(MEM, 288),
        "assign fub_arready = !rd_wait_q && !rd_full_q && !ld_wr && !core_b;",
        [("rd_wait", "rd_wait_q", C(MEM, 288)),
         ("rd_full", "rd_full_q", C(MEM, 288)),
         ("ld_wr", "loader write this cycle", C(MEM, 258)),
         ("core_b", "dmem_req", C(MEM, 193))],
        lambda a, b, c, d: not (a or b or c or d),
        "One 1-cell at all-zero: port B takes one access per cycle and the "
        "core always wins.",
        depends_only_on="these four.",
        relations=[("ld_wr and core_b are exclusive: W is held off while the "
                    "core owns port B (fub_wready has !core_b)",
                    lambda a, b, c, d: not (c and d), C(MEM, 252)),
                   ("rd_wait and rd_full are exclusive (the read stage moves "
                    "wait -> full)", lambda a, b, c, d: not (a and b), C(MEM, 288))],
        rtl_sop="!rd_wait & !rd_full & !ld_wr & !core_b")


# ---------------------------------------------------------------------------
# Byte-stable output
# ---------------------------------------------------------------------------
_FIXED_ZIP_DATE = (2026, 11, 29, 0, 0, 0)
_FIXED_STAMP = datetime(2026, 11, 29)
_FIXED_CORE_MODIFIED = "2026-11-29T00:00:00Z"


def _normalize_xlsx(path):
    """openpyxl stamps wall-clock time into the zip entries and core.xml."""
    core_re = re.compile(r"(<dcterms:modified[^>]*>)[^<]*(</dcterms:modified>)")
    tmp = path + ".tmp"
    with zipfile.ZipFile(path, "r") as zin, \
            zipfile.ZipFile(tmp, "w", compression=zipfile.ZIP_DEFLATED) as zout:
        for info in zin.infolist():
            data = zin.read(info.filename)
            if info.filename == "docProps/core.xml":
                data = core_re.sub(r"\g<1>" + _FIXED_CORE_MODIFIED + r"\g<2>",
                                   data.decode("utf-8")).encode("utf-8")
            info.date_time = _FIXED_ZIP_DATE
            zout.writestr(info, data)
    os.replace(tmp, path)


def main():
    verify_citations(CITES, REPO)
    wb = openpyxl.Workbook()
    del wb[wb.sheetnames[0]]
    wb.properties.creator = "RTL Design Sherpa"
    wb.properties.lastModifiedBy = "RTL Design Sherpa"
    wb.properties.created = _FIXED_STAMP
    wb.properties.modified = _FIXED_STAMP

    build_core_contract(wb)
    build_xcell_contract(wb)
    build_tetrad_contract(wb)
    build_mem_contract(wb)

    build_rotation(wb)
    build_halt_and_pc(wb)
    build_writeback(wb)
    build_xcell_issue(wb)
    build_xcell_complete(wb)
    build_mem(wb)

    wb.save(XLSX)
    _normalize_xlsx(XLSX)
    print(f"wrote {XLSX} ({len(CITES)} citations verified)")
    for name in wb.sheetnames:
        print(" ", name)


if __name__ == "__main__":
    main()
