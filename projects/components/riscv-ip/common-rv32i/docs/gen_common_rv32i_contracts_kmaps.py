#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: gen_common_rv32i_contracts_kmaps
# Purpose: Generate common_rv32i_signal_contracts.xlsx -- the signal contracts
#          and decision tables of the shared RV32 blocks (common-rv32i
#          TASK-005).
#
# Method: vault/handbook/design/signal-contracts-and-kmaps.md
#
# Usage (repo root, after `source env_python`):
#     python3 projects/components/riscv-ip/common-rv32i/docs/gen_common_rv32i_contracts_kmaps.py
"""Generate common_rv32i_signal_contracts.xlsx for the common-rv32i RTL.

Builds, from scratch (rerunnable, byte-stable):
  * CONTRACT sheets -- one per block interface: Signal / Width / Dir / Driver /
    legal behavior / invariant / history, every row checkable against the RTL
    in projects/components/riscv-ip/common-rv32i/rtl/ as it is today.
  * DECISION sheets -- one per block, each decision in the three-part form
    (TERMS with the verbatim RTL expression and file:line, INVARIANTS with the
    rows they exclude, the DECISION TABLE). Every table is COMPUTED from a
    Python mirror of the cited RTL expression by enumerating the terms; rows
    the invariants forbid are ILLEGAL and name the invariant; an `x` is a
    term the mirror proved the row independent of (the collapse is
    mechanical, never by hand). Boolean decisions small enough also get a
    computed K-map through kmaps.writer, with relations= and rtl_sop= so the
    Quine-McCluskey cover is diffed against the RTL as written.

Gates (both fail the run):
  * the CITES registry is grepped by kmaps.citations.verify_citations before
    anything is written;
  * every invariant must exclude at least one and not every combination
    (here for the decision tables, in kmaps.writer for the K-maps).

The xlsx is a build artifact: never hand-edit it. The archive is written with
fixed zip timestamps and fixed document properties, so a rerun on unchanged
RTL is byte-identical.
"""
import datetime
import io
import itertools
import os
import re
import sys
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
XLSX = os.path.join(HERE, "common_rv32i_signal_contracts.xlsx")
REPO = os.path.abspath(os.path.join(HERE, *([".."] * 5)))
sys.path.insert(0, os.path.join(REPO, "bin"))

import openpyxl                                              # noqa: E402

from kmaps.citations import verify_citations                 # noqa: E402
from kmaps.writer import contract_sheet, new_kmap_sheet      # noqa: E402

# ---------------------------------------------------------------------------
# RTL paths (repo-relative)
# ---------------------------------------------------------------------------
RTL = "projects/components/riscv-ip/common-rv32i/rtl"
PKG = f"{RTL}/includes/rv32i_pkg.sv"
CPKG = f"{RTL}/includes/rv32_csr_pkg.sv"
DEC = f"{RTL}/fub/rv32i_decode.sv"
IMM = f"{RTL}/fub/rv32i_imm_gen.sv"
ALU = f"{RTL}/fub/rv32i_alu.sv"
CSR = f"{RTL}/fub/rv32_csr.sv"
MDU = f"{RTL}/fub/rv32_mdu.sv"
BP = f"{RTL}/fub/rv32_bpred.sv"
IC = f"{RTL}/fub/rv32_icache.sv"
CL = f"{RTL}/fub/rv32_clint.sv"
UC = f"{RTL}/fub/rv32_uc_axi.sv"
ARB = f"{RTL}/fub/rv32_axi4_arb.sv"
RR = "rtl/common/arbiter_round_robin.sv"
PCORE = "projects/components/riscv-ip/peregrine-rv32im/rtl/top/peregrine_core.sv"

# ---------------------------------------------------------------------------
# Citation registry: (repo-relative path, 1-based line, snippet on that line).
# Every expression a sheet quotes is here; a wrapped expression is cited by
# its lines separately.
# ---------------------------------------------------------------------------
CITES = [
    # rv32i_pkg
    (PKG, 51, "localparam logic [3:0] HALT_NONE   = 4'h0;"),
    (PKG, 52, "localparam logic [3:0] HALT_ECALL  = 4'h1;"),
    (PKG, 53, "localparam logic [3:0] HALT_EBREAK = 4'h2;"),
    (PKG, 54, "localparam logic [3:0] HALT_IALIGN = 4'h3;"),
    (PKG, 55, "localparam logic [3:0] HALT_LALIGN = 4'h4;"),
    (PKG, 56, "localparam logic [3:0] HALT_SALIGN = 4'h5;"),
    (PKG, 57, "localparam logic [3:0] HALT_ILL    = 4'hF;"),
    # rv32_csr_pkg
    (CPKG, 41, "localparam logic [30:0] MCAUSE_BUSERR  = 31'd16;"),
    (CPKG, 58, "localparam logic [11:0] CSR_MBUSERR    = 12'h7C0;"),
    # rv32i_decode
    (DEC, 151, "unique casez ({opcode, funct3, funct7})"),
    (DEC, 166, "{OPCODE_OP, F3_DC,   F7_MULDIV}: begin"),
    (DEC, 167, "if (M_EXT) begin m_op = 1'b1; rd_wen = 1'b1; end"),
    (DEC, 168, "else       halt_cause = HALT_ILL;"),
    (DEC, 42, "parameter bit A_EXT = 1'b0"),
    (DEC, 256, "{OPCODE_AMO, F3_SLT, F7_DC}: begin"),
    (DEC, 257, "if (A_EXT && ((insn[31:27] == 5'b00010) ? (insn[24:20] == 5'd0)"),
    (DEC, 261, "a_op   = 1'b1;"),
    (DEC, 215, "{OPCODE_SYSTEM, F3_PRIV, F7_DC}: begin"),
    (DEC, 216, "if (ZICSR && (insn[19:7] != 13'd0)) begin"),
    (DEC, 217, "halt_cause = HALT_ILL;"),
    (DEC, 219, "unique case (insn[31:20])"),
    (DEC, 220, "SYS_ECALL:  halt_cause = HALT_ECALL;"),
    (DEC, 221, "SYS_EBREAK: halt_cause = HALT_EBREAK;"),
    (DEC, 222, "SYS_MRET:   mret = ZICSR;"),
    (DEC, 223, "SYS_WFI:    if (!ZICSR) halt_cause = HALT_ILL;"),
    (DEC, 224, "default:    halt_cause = HALT_ILL;"),
    (DEC, 241, "csr_stub = ~ZICSR;"),
    (DEC, 242, "csr_op   = ZICSR;"),
    (DEC, 243, "rd_wen   = 1'b1;"),
    (DEC, 270, "halt_cause = HALT_ILL;"),
    # rv32i_imm_gen
    (IMM, 58, "unique case (insn[6:2])"),
    (IMM, 59, "OPC_STORE:          imm = imm_s;"),
    (IMM, 60, "OPC_BRANCH:         imm = imm_b;"),
    (IMM, 61, "OPC_LUI, OPC_AUIPC: imm = imm_u;"),
    (IMM, 62, "OPC_JAL:            imm = imm_j;"),
    (IMM, 63, "default:            imm = imm_i;"),
    # rv32i_alu
    (ALU, 45, "assign eq  = (a == b);"),
    (ALU, 63, "assign is_slt     = (op == SLT) || (op == SLTU);"),
    (ALU, 64, "assign is_sub     = (op == SUB) || is_slt;"),
    (ALU, 65, "assign slt_signed = (op == SLT);"),
    (ALU, 68, "assign w_sum      = a_ext + (b_ext ^ {33{is_sub}}) + {32'd0, is_sub};"),
    (ALU, 81, "assign is_sll  = (op == SLL);"),
    (ALU, 82, "assign sh_fill = (op == SRA) & a[31];"),
    (ALU, 98, "assign sel_addsub = (op == ADD) || (op == SUB);"),
    (ALU, 102, "assign sel_sr     = (op == SRL) || (op == SRA);"),
    (ALU, 104, "assign y = ({32{sel_addsub}} & w_sum[31:0])"),
    (ALU, 110, "| ({32{is_slt}}     & {{PAD_WIDTH{1'b0}}, w_sum[32]});"),
    # rv32_csr
    (CSR, 105, "localparam logic [31:0] MISA_VALUE = 32'h4000_0000"),
    (CSR, 111, "localparam logic [31:0] MIE_MASK   = (32'h1 << IRQ_MSI) | (32'h1 << IRQ_MTI)"),
    (CSR, 113, "| (BUSERR_EN ? (32'h1 << IRQ_BUSERR) : 32'h0);"),
    (CSR, 133, "| (32'(BUSERR_EN & irq_buserr) << IRQ_BUSERR);"),
    (CSR, 160, "r_exists = BUSERR_EN;"),
    (CSR, 163, "default:        r_exists = (raddr >= CSR_PMPCFG0) && (raddr <= CSR_PMPADDR63);"),
    (CSR, 179, "assign w_irq_en    = r_mie & w_mip & {32{r_mie_bit}};"),
    (CSR, 187, "r_irq_pending <= (|w_irq_en) & ~wen & ~trap_take & ~mret_take & ~irq_block;"),
    (CSR, 188, "r_irq_cause   <= w_irq_en[IRQ_BUSERR] ? {1'b1, MCAUSE_BUSERR} :"),
    (CSR, 189, "w_irq_en[IRQ_MEI]    ? {1'b1, MCAUSE_MEI}    :"),
    (CSR, 190, "w_irq_en[IRQ_MSI]    ? {1'b1, MCAUSE_MSI}    :"),
    (CSR, 191, "{1'b1, MCAUSE_MTI};"),
    (CSR, 195, "// State.  Trap entry, mret and a CSR write never coincide: each is the"),
    (CSR, 207, "end else if (trap_take) begin"),
    (CSR, 213, "end else if (mret_take) begin"),
    (CSR, 216, "end else if (wen) begin"),
    (CSR, 222, "CSR_MIE:      r_mie      <= wdata & MIE_MASK;"),
    (CSR, 239, "assign buserr_clear = BUSERR_EN & wen & (waddr == CSR_MBUSERR);"),
    # rv32_mdu
    (MDU, 100, "assign w_is_div   = funct3[2];"),
    (MDU, 102, "assign w_signed_a = w_is_div ? ~funct3[0] : (funct3[1:0] == 2'b01) | (funct3[1:0] == 2'b10);"),
    (MDU, 103, "assign w_signed_b = w_is_div ? ~funct3[0] : (funct3[1:0] == 2'b01);"),
    (MDU, 109, "assign w_sel_hi   = w_is_div ? funct3[1] : (funct3[1:0] != 2'b00);"),
    (MDU, 112, "assign w_neg      = (w_is_div & funct3[1]) ? w_sa : (w_sa ^ w_sb);"),
    (MDU, 113, "assign w_div0     = w_is_div & (b == 32'd0);"),
    (MDU, 114, "assign w_ovf      = w_is_div & ~funct3[0] & (a == INT_MIN) & (b == ALL_ONES);"),
    (MDU, 127, "assign w_start   = start & ~r_busy & ~r_done & ~cancel;"),
    (MDU, 128, "assign w_early   = w_div0 | w_ovf;"),
    (MDU, 138, "assign w_dsp_mul = MUL_DSP & ~r_is_div;"),
    (MDU, 139, "assign w_last    = w_dsp_mul | (r_count == LAST_STEP);"),
    (MDU, 146, "end else if (cancel) begin"),
    (MDU, 150, "end else if (w_start) begin"),
    (MDU, 151, "r_busy  <= ~w_early;"),
    (MDU, 152, "r_done  <= w_early;"),
    (MDU, 154, "end else if (r_busy) begin"),
    (MDU, 155, "r_busy  <= ~w_last;"),
    (MDU, 156, "r_done  <= w_last;"),
    (MDU, 158, "end else if (r_done & consume) begin"),
    (MDU, 207, "r_neg    <= w_early ? 1'b0 : w_neg;"),
    (MDU, 273, "assign idle = ~r_busy & ~r_done;"),
    # rv32_bpred
    (BP, 158, "assign w_lk_hit       = r_btb_valid[w_lk_btb_idx] &"),
    (BP, 159, "(w_lk_entry.tag == w_slot_pc[i][31:BTB_IW+2]);"),
    (BP, 160, "assign pred_taken[i]  = w_lk_hit & (w_lk_entry.uncond | r_bht[w_lk_bht_idx][1]);"),
    (BP, 183, "assign w_up_cond_hit   = r_btb_valid[w_up_btb_idx] & ~w_up_old_uncond &"),
    (BP, 187, "assign w_up_ctr_next = (upd_taken & ~w_up_cond_hit) ? 2'b01 :"),
    (BP, 188, "upd_taken ? ((w_up_ctr == 2'b11) ? 2'b11 : w_up_ctr + 2'd1)"),
    (BP, 189, ": ((w_up_ctr == 2'b00) ? 2'b00 : w_up_ctr - 2'd1);"),
    (BP, 190, "assign w_up_bht_we   = upd_valid & upd_cond;"),
    (BP, 191, "assign w_up_btb_we   = upd_valid & upd_taken & (upd_cond | upd_uncond);"),
    (BP, 192, "assign w_up_btb_kill = upd_valid & ~upd_cond & ~upd_uncond & upd_pred_taken;"),
    (BP, 211, "end else if (w_up_btb_we) begin"),
    (BP, 213, "end else if (w_up_btb_kill) begin"),
    (PCORE, 721, "assign ex_taken  = id_ex_q.valid & (id_ex_q.jump | id_ex_q.jalr | branch_taken);"),
    # rv32_icache
    (IC, 206, "assign w_hit      = (r_state == S_IDLE) & r_valid[w_idx] & (r_tag_q == w_tag);"),
    (IC, 216, "assign w_fault_line = (r_state == S_FAULT) &"),
    (IC, 218, "assign w_inv_take   = ((r_state == S_IDLE) | (r_state == S_FAULT)) & inv_req;"),
    (IC, 219, "assign w_miss_start = (r_state == S_IDLE) & ~inv_req & ~w_hit;"),
    (IC, 221, "assign stall       = ~(w_hit | w_fault_line) | w_inv_take;"),
    (IC, 222, "assign fetch_fault = w_fault_line & ~w_inv_take;"),
    (IC, 223, "assign inv_ack     = w_inv_take;"),
    (IC, 233, "assign w_beat     = (r_state == S_FILL) & m_axi_rvalid;"),
    (IC, 234, "assign w_fill_bad = r_fill_err | m_axi_rresp[1];"),
    (IC, 241, "S_FILL:   if (w_beat && m_axi_rlast)        w_state_d = w_fill_bad ? S_FAULT"),
    (IC, 245, "S_FAULT:  if (inv_req || !w_fault_line)     w_state_d = S_IDLE;"),
    (IC, 265, "r_valid[r_fill_idx] <= ~w_fill_bad;"),
    (IC, 284, "assign w_rd_pc = hold ? fetch_addr : fetch_addr_next_nw;"),
    (IC, 285, "assign w_rd_en = 1'b1;"),
    (IC, 289, "assign w_rd_pc = w_replay ? fetch_addr : fetch_addr_next_nw;"),
    (IC, 290, "assign w_rd_en = ~hold | w_replay;"),
    (IC, 353, "assign m_axi_arvalid = (r_state == S_AR);"),
    (IC, 354, "assign m_axi_rready  = (r_state == S_FILL);"),
    # rv32_clint
    (CL, 88, "assign w_off = {req_addr[15:2], 2'b00};"),
    (CL, 89, "assign w_wr  = req_valid & req_we;"),
    (CL, 92, "assign w_tick = (r_div == DIV_W'(MTIME_DIV - 1));"),
    (CL, 119, "// mtime: a write wins over the tick for the half it writes"),
    (CL, 120, "if (w_wr && w_off == OFF_TIME_LO) begin"),
    (CL, 122, "end else if (w_wr && w_off == OFF_TIME_HI) begin"),
    (CL, 124, "end else if (w_tick) begin"),
    (CL, 125, "r_mtime <= r_mtime + 64'd1;"),
    (CL, 128, "if (w_wr && w_off == OFF_MSIP && req_wstrb[0]) r_msip <= req_wdata[0];"),
    (CL, 134, "irq_timer <= (r_mtime >= r_mtimecmp);"),
    (CL, 136, "rsp_valid <= req_valid;"),
    # rv32_uc_axi
    (UC, 125, "assign req_ready = (r_state == S_IDLE);"),
    (UC, 126, "assign w_req_hs  = req_valid & req_ready;"),
    (UC, 159, "r_state   <= req_we ? S_WR : S_RD;"),
    (UC, 167, "rsp_err   <= m_axi_rresp[1];"),
    (UC, 177, "rsp_err   <= m_axi_bresp[1];"),
    (UC, 191, "assign m_axi_arvalid = (r_state == S_RD) & ~r_ar_done;"),
    (UC, 192, "assign m_axi_rready  = (r_state == S_RD);"),
    (UC, 199, "assign m_axi_awvalid = (r_state == S_WR) & ~r_aw_done;"),
    (UC, 200, "assign m_axi_wvalid  = (r_state == S_WR) & ~r_w_done;"),
    (UC, 202, "assign m_axi_bready  = (r_state == S_WR);"),
    # rv32_axi4_arb
    (ARB, 171, "assign m_axi_arvalid  = w_ar_gvalid & s_axi_arvalid[w_ar_gid];"),
    (ARB, 172, "assign m_axi_arid     = {w_ar_gid, s_axi_arid[w_ar_gid * AXI_IW +: AXI_IW]};"),
    (ARB, 182, "assign s_axi_arready  = (w_ar_gvalid & m_axi_arready) ? w_ar_grant : '0;"),
    (ARB, 187, "assign w_r_mi = m_axi_rid[FIW-1 -: MI_W];"),
    (ARB, 195, "s_axi_rvalid[i] = m_axi_rvalid & (w_r_mi == MI_W'(i));"),
    (ARB, 198, "assign m_axi_rready = s_axi_rready[w_r_mi];"),
    (ARB, 223, ".block_arb   (1'b0),"),
    (ARB, 232, "assign m_axi_awvalid  = w_aw_gvalid & ~r_aw_done & s_axi_awvalid[w_aw_gid];"),
    (ARB, 243, "assign w_aw_hs        = m_axi_awvalid & m_axi_awready;"),
    (ARB, 244, "assign s_axi_awready  = w_aw_hs ? w_aw_grant : '0;"),
    (ARB, 246, "assign w_w_last_hs = m_axi_wvalid & m_axi_wready & m_axi_wlast;"),
    (ARB, 250, "assign w_wr_done = w_aw_gvalid & (r_aw_done | w_aw_hs) & (r_w_done | w_w_last_hs);"),
    (ARB, 251, "assign w_aw_ack  = w_wr_done ? w_aw_grant : '0;"),
    (ARB, 257, "end else if (w_wr_done) begin"),
    (ARB, 261, "if (w_aw_hs)     r_aw_done <= 1'b1;"),
    (ARB, 262, "if (w_w_last_hs) r_w_done  <= 1'b1;"),
    (ARB, 267, "assign m_axi_wvalid = w_aw_gvalid & ~r_w_done & s_axi_wvalid[w_aw_gid];"),
    (ARB, 273, "s_axi_wready[i] = w_aw_gvalid & ~r_w_done & m_axi_wready & (w_aw_gid == MI_W'(i));"),
    (ARB, 285, "s_axi_bvalid[i] = m_axi_bvalid & (w_b_mi == MI_W'(i));"),
    # port lines quoted by the decision sheets
    (DEC, 40, "parameter bit M_EXT = 1'b0,"),
    (DEC, 41, "parameter bit ZICSR = 1'b0"),
    (DEC, 195, "{OPCODE_BRANCH, F3_ADD,  F7_DC}: begin"),
    (DEC, 203, "{OPCODE_JAL,  F3_DC, F7_DC}: begin"),
    (CSR, 59, "parameter bit BUSERR_EN = 1'b0"),
    (CSR, 68, "input  logic        wen,"),
    (CSR, 72, "input  logic        trap_take,"),
    (CSR, 76, "input  logic        mret_take,"),
    (CSR, 79, "input  logic        irq_block,"),
    (MDU, 70, "input  logic        start,"),
    (MDU, 71, "input  logic        cancel,"),
]


def c(path, line):
    """A file:line cite string with the path shortened to the file name."""
    return f"{os.path.basename(path)}:{line}"


# ---------------------------------------------------------------------------
# The three-part decision table, computed.
#
# terms:      [(name, domain, defining_expression, cite)], domain a tuple of
#             values (0/1 or symbolic), MSB-first in table order.
# invariants: [(id, text, reachable_pred(*vals), cite, consequence)].
# fn(*vals):  the Python mirror of the RTL; returns (outputs_tuple, note).
#
# The table is a partition of the whole term space, built by splitting on the
# terms in order: a sub-space whose every completion has the same verdict
# (the same ILLEGAL invariants, or the same mirrored outputs and note) is one
# row, its remaining terms shown `x`. So an `x` is computed independence, and
# an ILLEGAL row names every invariant that excludes it.
# ---------------------------------------------------------------------------
def decision(km, name, source, terms, invariants, outputs, fn, note,
             ordering, check):
    names = [t[0] for t in terms]
    doms = [t[1] for t in terms]
    space = list(itertools.product(*doms))

    for iid, text, pred, cite, _cons in invariants:
        excl = [v for v in space if not pred(*v)]
        if not excl:
            raise SystemExit(
                f"INVARIANT EXCLUDES NOTHING in table {name!r}: {iid} "
                f"{text!r} ({cite}). It is not constraining the table -- "
                f"drop it or fix the predicate.")
        if len(excl) == len(space):
            raise SystemExit(
                f"INVARIANT EXCLUDES EVERYTHING in table {name!r}: {iid} "
                f"{text!r} ({cite}). The predicate is inverted.")

    def verdict(v):
        bad = tuple(i[0] for i in invariants if not i[2](*v))
        if bad:
            return ("ILLEGAL", bad)
        outs, nt = fn(*v)
        if len(outs) != len(outputs):
            raise SystemExit(f"{name}: mirror returned {len(outs)} outputs, "
                             f"expected {len(outputs)}")
        return ("legal", tuple(outs), nt)

    rows = []
    cache = {}

    def vd(v):
        if v not in cache:
            cache[v] = verdict(v)
        return cache[v]

    # fixed: {term index: value or "x"}. A free term the verdict does not
    # depend on anywhere in the sub-space becomes `x`; otherwise the first
    # dependent free term (in table order) is split on.
    def split(fixed):
        free = [k for k in range(len(terms)) if k not in fixed]

        def comps(fx):
            pools = [(fx[k],) if k in fx and fx[k] != "x" else doms[k]
                     for k in range(len(terms))]
            return list(itertools.product(*pools))

        vs = {vd(v) for v in comps(fixed)}
        if len(vs) == 1:
            (one,) = vs
            vals = [fixed.get(k, "x") for k in range(len(terms))]
            if one[0] == "ILLEGAL":
                rows.append(vals + ["ILLEGAL " + ", ".join(one[1])]
                            + ["-"] * len(outputs) + [""])
            else:
                rows.append(vals + ["legal"] + list(one[1]) + [one[2]])
            return
        fx = dict(fixed)
        for k in free:
            if all(vd(v) == vd(v[:k] + (d,) + v[k + 1:])
                   for v in comps(fx) for d in doms[k]):
                fx[k] = "x"
        k = next(k for k in free if fx.get(k) != "x")
        for val in doms[k]:
            split({**fx, k: val})

    split({})

    km.table(f"{name}: TERMS", source,
             ["term", "domain", "defining expression (verbatim RTL)", "cite"],
             [(t[0], "/".join(str(d) for d in t[1]), t[2], t[3])
              for t in terms])
    if invariants:
        km.table(f"{name}: INVARIANTS", source,
                 ["#", "invariant (strict relationship)", "cite",
                  "consequence for the table"],
                 [(i[0], i[1], i[3], i[4]) for i in invariants])
    else:
        km.table(f"{name}: INVARIANTS", source,
                 ["#", "invariant", "cite", "consequence"],
                 [("-", "none: every combination of the terms is reachable",
                   "-", "no row is ILLEGAL")])
    n_ill = sum(1 for r in rows if str(r[len(terms)]).startswith("ILLEGAL"))
    km.table(f"{name}: DECISION TABLE", source,
             names + ["legal"] + outputs + ["note"],
             rows,
             note=(f"ORDERING: {ordering}  ROWS: {len(rows)} ({n_ill} "
                   f"ILLEGAL) covering all {len(space)} combinations; `x` = "
                   f"the mirror's verdict is the same for every value of that "
                   f"term in this row. CHECK BY INSPECTION: {check}  {note}"))
    return rows


def b(x):
    return 1 if x else 0


# ---------------------------------------------------------------------------
# Contract sheets
# ---------------------------------------------------------------------------
def build_pkg_contract(wb):
    rows = [
        ("rv32i_pkg", "XLEN", "int", "-", "rv32i_pkg",
         "32. The register and datapath width every consumer assumes.",
         "XLEN == 32", c(PKG, 23)),
        ("rv32i_pkg", "alu_op_e", "4", "-", "rv32i_pkg",
         "ADD, SUB, AND, OR, XOR, SLL, SRL, SRA, SLT, SLTU = 0..9 in declaration "
         "order; codes 10-15 are unnamed and give y = 0 in rv32i_alu (no row "
         "selected).", "decode drives only the ten named codes",
         c(PKG, 25) + ".." + c(PKG, 36)),
        ("rv32i_pkg", "imm_sel_e", "3", "-", "rv32i_pkg",
         "I, S, B, U, J = 0..4. Decode still drives it; rv32i_imm_gen does not "
         "read it (it selects by insn[6:2]), and every core leaves "
         "rv32i_decode.imm_sel unconnected.",
         "-", c(PKG, 38)),
        ("rv32i_pkg", "HALT_*", "4", "-", "rv32i_pkg",
         "NONE 0, ECALL 1, EBREAK 2, IALIGN 3, LALIGN 4, SALIGN 5, ILL F. Decode "
         "raises 0/1/2/F only; 3-5 are raised by a core (resolved next PC or "
         "access address).", "decode.halt_cause in {0,1,2,F}",
         c(PKG, 51) + ".." + c(PKG, 57)),
        ("rv32_csr_pkg", "MCAUSE_*", "31", "-", "rv32_csr_pkg",
         "Exception codes IALIGN 0, IFAULT 1, ILL 2, EBREAK 3, LALIGN 4, LFAULT "
         "5, SALIGN 6, SFAULT 7, ECALL_M 11; interrupt codes MSI 3, MTI 7, MEI "
         "11, BUSERR 16 (mcause[31]=1 is added by rv32_csr).",
         "irq_cause[31] == 1 always", c(CPKG, 41)),
        ("rv32_csr_pkg", "CSR_*", "12", "-", "rv32_csr_pkg",
         "Addresses rv32_csr implements: 300 301 304 305 310 340 341 342 343 344, "
         "7C0 (mbuserr), F11-F15. PMP 3A0-3EF is local to rv32_csr.",
         "-", c(CPKG, 58)),
    ]
    contract_sheet(wb, "C pkgs", "rv32i_pkg and rv32_csr_pkg: shared constants",
                   "Packages carry no logic. Rows record the encodings every "
                   "block and core depend on.", rows)


def build_decode_contract(wb):
    rows = [
        ("in", "insn", "32", "in", "core (ID)",
         "Instruction word. Decoded by {opcode, funct3, funct7} "
         "(unique casez); the output is a pure function of insn and the two "
         "parameters.", "combinational: no clock, no state", c(DEC, 151)),
        ("ctrl", "alu_op", "alu_op_e", "out", "rv32i_decode",
         "ALU operation; ADD for every non-ALU class (address, PC+imm, LUI as "
         "0+imm).", "one of the ten named codes", "-"),
        ("ctrl", "imm_sel", "imm_sel_e", "out", "rv32i_decode",
         "Immediate format of the class. Informational: rv32i_imm_gen selects "
         "by opcode itself.", "-", "-"),
        ("ctrl", "alu_src_a_pc / alu_src_b_imm", "1/1", "out", "rv32i_decode",
         "A = PC for branch, JAL, AUIPC; B = imm for every class but R-type.",
         "-", "-"),
        ("ctrl", "rd_wen", "1", "out", "rv32i_decode",
         "Write rd: R/I ALU, loads, JAL/JALR, LUI/AUIPC, the CSR class, and an "
         "M op when M_EXT. Never set together with a nonzero halt_cause.",
         "rd_wen -> halt_cause == HALT_NONE", c(DEC, 167)),
        ("mem", "dmem_req / dmem_we / dmem_size", "1/1/2", "out", "rv32i_decode",
         "Load (req) or store (req & we); size 00 byte, 01 half, 10 word from "
         "funct3. Unsigned loads (LBU/LHU) are size 00/01; the core reads "
         "funct3[2] for the sign.", "dmem_we -> dmem_req", "-"),
        ("flow", "branch / jump / jalr", "1/1/1", "out", "rv32i_decode",
         "Conditional branch (six funct3 values), JAL, JALR (funct3 000 only).",
         "at most one of the three", "-"),
        ("trap", "halt_cause", "4", "out", "rv32i_decode",
         "ECALL/EBREAK/ILL from decode; HALT_NONE otherwise. With ZICSR=1 it is "
         "the core's exception cause. See the decode decision sheet.",
         "value in {0,1,2,F}", c(DEC, 215)),
        ("csr", "csr_stub", "1", "out", "rv32i_decode",
         "ZICSR=0: the CSR class retires through a zero write-back.",
         "csr_stub == ~ZICSR & csr class", c(DEC, 241)),
        ("csr", "csr_op", "1", "out", "rv32i_decode",
         "ZICSR=1: a real CSR operation; the address check is the core's CSR "
         "file (r_exists).", "csr_op == ZICSR & csr class", c(DEC, 242)),
        ("ext", "m_op", "1", "out", "rv32i_decode",
         "M_EXT=1: OP with funct7 0000001, any funct3; funct3 selects the op.",
         "m_op -> M_EXT", c(DEC, 167)),
        ("trap", "mret", "1", "out", "rv32i_decode",
         "ZICSR=1 and the exact mret encoding (imm12 302, rd=rs1=0).",
         "mret -> ZICSR", c(DEC, 222)),
        ("ext", "a_op", "1", "out", "rv32i_decode",
         "A_EXT=1 (gyrfalcon-A): the AMO opcode, funct3 010, funct5 LR (rs2 = 0), "
         "SC or one of the nine word AMOs, any aq / rl; insn[31:27] selects the op "
         "and rd_wen is set. Every other AMO-opcode word is ILL.",
         "a_op -> A_EXT", c(DEC, 261)),
    ]
    contract_sheet(wb, "C decode", "rv32i_decode: control bundle contract",
                   f"{DEC}. Parameters M_EXT, ZICSR and A_EXT (default 0 each). "
                   "With all three 0 the outputs m_op, csr_op, mret and a_op are constant 0.",
                   rows)


def build_imm_alu_contract(wb):
    rows = [
        ("imm_gen", "insn", "32", "in", "core (ID)",
         "Instruction word.", "combinational", "-"),
        ("imm_gen", "imm", "32", "out", "rv32i_imm_gen",
         "S for STORE, B for BRANCH, U for LUI/AUIPC, J for JAL, I otherwise "
         "(OP-IMM, LOAD, JALR and every encoding decode rejects). Selected by "
         "insn[6:2] alone, so it does not wait on decode.",
         "imm[0]==0 for B and J; imm[11:0]==0 for U",
         c(IMM, 58) + ".." + c(IMM, 63)),
        ("alu", "op", "alu_op_e", "in", "core (EX)", "Operation.", "-", "-"),
        ("alu", "a / b", "32/32", "in", "core (EX)",
         "Operands. Shift amount is b[4:0].", "-", "-"),
        ("alu", "y", "32", "out", "rv32i_alu",
         "OR of zero-gated rows: one 33-bit adder (ADD/SUB/SLT/SLTU), one right "
         "shifter (SLL by bit reversal, SRL, SRA), AND/OR/XOR. SLT/SLTU result "
         "is w_sum[32]. An unnamed op gives 0.",
         "exactly one row selected for a named op", c(ALU, 104)),
        ("alu", "eq / lt / ltu", "1/1/1", "out", "rv32i_alu",
         "Independent compares of a and b. Every current core leaves all "
         "three unconnected (kestrel, merlin, gatling, peregrine, gyrfalcon).",
         "-", c(ALU, 45)),
    ]
    contract_sheet(wb, "C imm_gen alu", "rv32i_imm_gen and rv32i_alu: contracts",
                   f"{IMM}, {ALU}. Both purely combinational, no parameters.",
                   rows)


def build_csr_contract(wb):
    rows = [
        ("clk/rst", "clk / rst_n", "1/1", "in", "core",
         "Async active-low reset (ALWAYS_FF_RST). All state resets to 0; mstatus "
         "then reads 0x1800 (MPP=11 constant).", "-", "-"),
        ("read (EX)", "raddr", "12", "in", "core",
         "CSR address of the instruction in EX.", "-", "-"),
        ("read (EX)", "rdata / r_exists", "32/1", "out", "rv32_csr",
         "Combinational. r_exists=0 for an unimplemented address (illegal "
         "instruction in the core); PMP 3A0-3EF exists and reads 0; mbuserr "
         "exists only with BUSERR_EN. No write-to-read-only check here: the "
         "core owns it.", "r_exists==0 -> rdata==0",
         c(CSR, 160) + ", " + c(CSR, 163)),
        ("commit (MEM)", "wen / waddr / wdata", "1/12/32", "in", "core",
         "CSR write. mstatus keeps MIE/MPIE; mie masked to MIE_MASK; mtvec and "
         "mepc keep [31:2]; misa, mstatush, mip, PMP and ID writes are ignored.",
         "never with trap_take or mret_take", c(CSR, 216) + ", " + c(CSR, 222)),
        ("commit (MEM)", "trap_take / trap_cause / trap_epc / trap_tval",
         "1/32/32/32", "in", "core",
         "Trap entry: MPIE<=MIE, MIE<=0, mepc<=epc[31:2], mcause, mtval. "
         "Highest priority of the three updates.", "one-hot with wen, mret_take",
         c(CSR, 207)),
        ("commit (MEM)", "mret_take", "1", "in", "core",
         "MIE<=MPIE, MPIE<=1.", "one-hot with wen, trap_take", c(CSR, 213)),
        ("irq", "irq_block", "1", "in", "core",
         "Holds the registered decision low (from an mret until the next "
         "instruction commits, peregrine TASK-007).", "-", c(CSR, 187)),
        ("irq", "irq_software / irq_timer / irq_external", "1/1/1", "in",
         "CLINT / platform", "Levels; read through mip each cycle.",
         "-", "-"),
        ("buserr", "irq_buserr / buserr_info", "1/32", "in", "amber",
         "BUSERR_EN=1: mip.16 and the mbuserr read value. Ignored at 0.",
         "BUSERR_EN=0 -> mip.16 == 0", c(CSR, 133)),
        ("buserr", "buserr_clear", "1", "out", "rv32_csr",
         "Pulse: a committed write to mbuserr (0x7C0).",
         "buserr_clear -> BUSERR_EN & wen", c(CSR, 239)),
        ("out", "mtvec / mepc", "32/32", "out", "rv32_csr",
         "Direct-mode vector and return PC; bits [1:0] always 0.",
         "[1:0] == 0", "-"),
        ("out", "irq_pending / irq_cause", "1/32", "out", "rv32_csr",
         "REGISTERED: the previous cycle's |(mie & mip) & MIE, cleared for the "
         "cycle after any wen, trap_take, mret_take or irq_block. Cause "
         "priority BUSERR > MEI > MSI > MTI.",
         "irq_pending one cycle behind the pins and enables",
         c(CSR, 187) + ".." + c(CSR, 191)),
    ]
    contract_sheet(wb, "C csr", "rv32_csr: machine-mode CSR file contract",
                   f"{CSR}. Parameters M_EXT (misa.M), A_EXT (misa.A), BUSERR_EN.",
                   rows)


def build_mdu_contract(wb):
    rows = [
        ("ctrl", "start", "1", "in", "core (EX)",
         "An M instruction in EX. Taken only when idle and not cancelled.",
         "w_start = start & idle & ~cancel", c(MDU, 127)),
        ("ctrl", "cancel", "1", "in", "core (MEM redirect)",
         "Kills the M instruction in EX; wins over everything, unit to idle.",
         "-", c(MDU, 146)),
        ("ctrl", "consume", "1", "in", "core",
         "EX advanced (peregrine passes ~mem_wait): clears done.",
         "done held until consume", c(MDU, 158)),
        ("op", "funct3 / a / b", "3/32/32", "in", "core",
         "Operation and forwarded operands; latched on every idle cycle "
         "(payload, no reset).", "read only at the start cycle", "-"),
        ("status", "idle", "1", "out", "rv32_mdu", "~busy & ~done.",
         "-", c(MDU, 273)),
        ("status", "done / result", "1/32", "out", "rv32_mdu",
         "Result valid under done: 33 cycles iterative (start + 32 steps), 1 "
         "for a divide early-out (div0 or -2^31/-1), 2 for a MUL_DSP multiply.",
         "busy and done never both 1", c(MDU, 150) + ".." + c(MDU, 156)),
    ]
    contract_sheet(wb, "C mdu", "rv32_mdu: M unit contract",
                   f"{MDU}. Parameter MUL_DSP. Under RISCV_FORMAL_ALTOPS the "
                   "result is riscv-formal's stand-in; control is unchanged.",
                   rows)


def build_bpred_contract(wb):
    rows = [
        ("lookup (IF)", "lookup_pc", "32", "in", "core",
         "Fetch PC. FETCH_W=2: slots at {pc[31:3],000} and {pc[31:3],100}.",
         "-", "-"),
        ("lookup (IF)", "pred_taken / pred_target", "FETCH_W / FETCH_W x 32",
         "out", "rv32_bpred",
         "Combinational. Taken = BTB hit & (uncond | BHT[1]); target "
         "{entry.target, 00}. BP_EN=0: constant 0.",
         "pred_taken -> BTB entry valid and tag equal", c(BP, 160)),
        ("update (EX)", "upd_valid", "1", "in", "core",
         "One resolved instruction this cycle.", "-", "-"),
        ("update (EX)", "upd_pc / upd_target", "32/32", "in", "core",
         "Index/tag source and the resolved target; bits [1:0] unused.",
         "-", "-"),
        ("update (EX)", "upd_cond / upd_uncond", "1/1", "in", "core",
         "Conditional branch / JAL or JALR.", "never both 1", "-"),
        ("update (EX)", "upd_taken", "1", "in", "core",
         "Resolved direction. peregrine: always 1 for JAL/JALR.",
         "upd_uncond -> upd_taken (core)", c(PCORE, 721)),
        ("update (EX)", "upd_pred_taken", "1", "in", "core",
         "What the lookup predicted: a non-branch predicted taken clears the "
         "BTB entry.", "-", c(BP, 192)),
    ]
    contract_sheet(wb, "C bpred", "rv32_bpred: lookup and update contract",
                   f"{BP}. Parameters FETCH_W (1/2), BP_EN, BTB_ENTRIES, "
                   "BHT_ENTRIES. Install writes counter 01 (fixed value, so no "
                   "lookup reads an unwritten counter).", rows)


def build_icache_contract(wb):
    rows = [
        ("fetch", "fetch_addr / fetch_addr_next_nw / hold", "32/32/1", "in",
         "core", "PC, next PC if not held, the core's mem_wait. RAM reads use "
         "next_nw with ~hold as enable; replay reads fetch_addr. PC_FREE = 1 (gyrfalcon): the "
         "consumer's PC moves while the cache stalls, so the read is at next_nw every unheld cycle, "
         "the replay included.",
         "hold reaches the RAM only as an enable (PC_FREE = 0)",
         c(IC, 289) + ", " + c(IC, 290) + "; PC_FREE: " + c(IC, 284) + ", " + c(IC, 285)),
        ("fetch", "fetch_rdata", "FETCH_W x 32", "out", "rv32_icache",
         "The word (or 8-byte pair) at fetch_addr, valid when stall is low and "
         "fetch_fault is low.", "-", "-"),
        ("fetch", "stall", "1", "out", "rv32_icache",
         "~(hit | fault_line) | inv_take: high on miss, refill, replay, "
         "invalidate, the first fetch outside a failed line.", "-", c(IC, 221)),
        ("fetch", "fetch_fault", "1", "out", "rv32_icache",
         "S_FAULT and the PC in the failed line, unless an invalidate is taken.",
         "fetch_fault -> ~stall", c(IC, 222)),
        ("inv", "inv_req / inv_ack", "1/1", "in/out", "core / rv32_icache",
         "Level request; taken in S_IDLE or S_FAULT; ack pulses the cycle every "
         "valid bit clears.", "inv_ack -> stall", c(IC, 218)),
        ("AXI AR", "m_axi_ar*", "-", "out", "rv32_icache",
         "One INCR burst per miss: line address, arlen=BEATS-1, arsize=beat, "
         "id 0; arvalid = S_AR.", "arvalid held until arready", c(IC, 353)),
        ("AXI R", "m_axi_r*", "-", "in/out", "fabric / rv32_icache",
         "rready = S_FILL. Every beat written to the data RAM; rresp[1] on any "
         "beat fails the refill (set invalid, S_FAULT). rid and rresp[0] unread.",
         "-", c(IC, 234) + ", " + c(IC, 265)),
    ]
    contract_sheet(wb, "C icache", "rv32_icache: fetch, invalidate and AXI contract",
                   f"{IC}. Parameters FETCH_W, SIZE_BYTES, LINE_BYTES, AXI_DW, "
                   "AXI_IW. Direct-mapped, blocking, read-only.", rows)


def build_clint_contract(wb):
    rows = [
        ("req", "req_valid / req_addr / req_we / req_wstrb / req_wdata",
         "1/16/1/4/32", "in", "core wrapper",
         "One access per cycle, always accepted. Offset decoded on "
         "{addr[15:2],00}.", "-", c(CL, 88)),
        ("rsp", "rsp_valid / rsp_rdata", "1/32", "out", "rv32_clint",
         "Registered: the cycle after every request, reads and writes alike; "
         "rdata 0 for writes and unmapped offsets.", "rsp_valid == req_valid delayed 1",
         c(CL, 136)),
        ("irq", "irq_software", "1", "out", "rv32_clint",
         "msip bit 0; written only with wstrb[0].", "-", c(CL, 128)),
        ("irq", "irq_timer", "1", "out", "rv32_clint",
         "Registered mtime >= mtimecmp (64-bit unsigned). mtimecmp resets to "
         "all ones.", "one cycle behind both registers", c(CL, 134)),
    ]
    contract_sheet(wb, "C clint", "rv32_clint: register port and interrupts",
                   f"{CL}. Parameter MTIME_DIV >= 1.", rows)


def build_uc_contract(wb):
    rows = [
        ("req", "req_valid / req_ready", "1/1", "in/out", "core / rv32_uc_axi",
         "ready only in S_IDLE: one transaction at a time.", "-", c(UC, 125)),
        ("req", "req_addr / req_we / req_wstrb / req_wdata", "32/1/4/32", "in",
         "core", "Latched on the handshake; addr word-aligned.", "-", c(UC, 159)),
        ("rsp", "rsp_valid / rsp_rdata / rsp_err", "1/32/1", "out", "rv32_uc_axi",
         "One-cycle pulse the cycle after R (load) or B (store: not posted). "
         "rdata 0 outside the pulse. err = rresp[1] / bresp[1].",
         "rsp_rdata==0 when ~rsp_valid", c(UC, 167) + ", " + c(UC, 177)),
        ("AXI AR/R", "m_axi_ar* / m_axi_r*", "-", "out/in", "rv32_uc_axi",
         "Single beat, arsize 2, id 0; arvalid until accepted; rready through S_RD.",
         "-", c(UC, 191) + ", " + c(UC, 192)),
        ("AXI AW/W/B", "m_axi_aw* / m_axi_w* / m_axi_b*", "-", "out/in",
         "rv32_uc_axi",
         "AW and W raised together, each dropped on its own handshake (either "
         "order); strobes on the word's lane; bready through S_WR.",
         "WVALID does not wait for AWREADY", c(UC, 199) + ", " + c(UC, 200)),
    ]
    contract_sheet(wb, "C uc_axi", "rv32_uc_axi: uncached port contract",
                   f"{UC}. Parameters AXI_DW (32/64), AXI_IW.", rows)


def build_arb_contract(wb):
    rows = [
        ("master AR", "s_axi_ar* / s_axi_arready", "NM x", "in/out",
         "masters / rv32_axi4_arb",
         "Round-robin, ACK mode: the grant is registered and held until the "
         "granted AR handshake; arready only to the granted master.",
         "grant stable while waiting", c(ARB, 182)),
        ("master R", "s_axi_r*", "NM x", "out/in", "rv32_axi4_arb",
         "Broadcast data; rvalid to the master named by rid[FIW-1 -: MI_W]; "
         "rready from that master.", "-", c(ARB, 195) + ", " + c(ARB, 198)),
        ("master AW", "s_axi_aw* / s_axi_awready", "NM x", "in/out",
         "masters / rv32_axi4_arb",
         "Same arbiter; one grant per write, held (ack withheld) until both "
         "its AW handshake and its last W beat are done, in either order.",
         "-", c(ARB, 250) + ", " + c(ARB, 251)),
        ("master W", "s_axi_w* / s_axi_wready", "NM x", "in/out",
         "masters / rv32_axi4_arb",
         "Only the granted master's beats pass, from the grant on (before, "
         "with or after its AW), until its last beat.",
         "wready -> grant & ~r_w_done & owner", c(ARB, 267) + ", " + c(ARB, 273)),
        ("master B", "s_axi_b*", "NM x", "out/in", "rv32_axi4_arb",
         "Routed by bid's master field.", "-", c(ARB, 285)),
        ("fabric", "m_axi_*", "-", "out/in", "rv32_axi4_arb",
         "id = {master index, master id}; AxLOCK/CACHE/PROT/QOS/REGION driven 0.",
         "WVALID does not wait for AWREADY (A3.3.1): see the arbiter decision sheet",
         c(ARB, 172)),
    ]
    contract_sheet(wb, "C axi4_arb", "rv32_axi4_arb: master and fabric contract",
                   f"{ARB}. Parameters NM (>=2), AXI_DW, AXI_IW; FIW = AXI_IW + "
                   "clog2(NM). Built on arbiter_round_robin (WAIT_GNT_ACK=1).",
                   rows)


# ---------------------------------------------------------------------------
# Decision sheets
# ---------------------------------------------------------------------------
HALT = {0x0: "NONE", 0x1: "ECALL", 0x2: "EBREAK", 0xF: "ILL"}


def build_decode_decisions(wb):
    km = new_kmap_sheet(wb, "D decode")
    km.sheet_intro(f"rv32i_decode: parameterized rows ({DEC})", [
        "The truth table is mostly fixed encodings; these are the rows whose "
        "outcome depends on a parameter or on a field check, so they are where "
        "a core configuration can change behavior."])

    # --- SYSTEM / PRIV (funct3 000) ---------------------------------------
    def priv(zicsr, nz, imm):
        cause, mret = 0x0, 0
        if zicsr and nz:                                   # :207-208
            cause = 0xF
        else:                                              # :210-216
            if imm == "ECALL":
                cause = 0x1
            elif imm == "EBREAK":
                cause = 0x2
            elif imm == "MRET":
                mret = zicsr
            elif imm == "WFI":
                if not zicsr:
                    cause = 0xF
            else:
                cause = 0xF
        note = {(0x0, 0): "retires as a no-op", (0x0, 1): "trap return"}.get(
            (cause, mret), "")
        if not zicsr and nz and imm in ("ECALL", "EBREAK"):
            note = "rd/rs1 not checked without ZICSR (pre-2026-11-23 decode kept)"
        return (HALT[cause], mret), note

    decision(
        km, "SYSTEM funct3=000 cause selection", f"{DEC}:215-227",
        [("ZICSR", (0, 1), "parameter bit ZICSR", c(DEC, 41)),
         ("rd_rs1_nz", (0, 1), "insn[19:7] != 13'd0", c(DEC, 216)),
         ("imm12", ("ECALL", "EBREAK", "MRET", "WFI", "other"),
          "insn[31:20]: 000 / 001 / 302 / 105 / anything else", c(DEC, 219))],
        [], ["halt_cause", "mret"], priv,
        note="ZICSR=0 is kestrel/merlin/gatling (mret a no-op, wfi illegal); "
             "ZICSR=1 is peregrine/gyrfalcon.",
        ordering="ZICSR, then the rd/rs1 field check, then imm12.",
        check="with ZICSR=1 every rd_rs1_nz=1 row is ILL; mret=1 only on "
              "(ZICSR=1, rd_rs1_nz=0, MRET).")

    # --- M extension and CSR class ----------------------------------------
    def mrow(m_ext, cls):
        if cls == "MULDIV":                                # :157-160
            return ((1, 1, "NONE", 0, 0) if m_ext else
                    (0, 0, "ILL", 0, 0)), ""
        return (0, 1, "NONE", 1, 0), "csr_stub=~ZICSR, csr_op=ZICSR"

    decision(
        km, "M-ext and CSR-class rows", f"{DEC}:164-169, :226-235",
        [("M_EXT", (0, 1), "parameter bit M_EXT", c(DEC, 40)),
         ("class", ("MULDIV", "CSR"),
          "{OPCODE_OP, F3_DC, F7_MULDIV} / SYSTEM funct3 in {1,2,3,5,6,7}",
          c(DEC, 166))],
        [], ["m_op", "rd_wen", "halt_cause", "csr (stub|op)", "mret"], mrow,
        note="The CSR class does not read M_EXT, hence `x`.",
        ordering="M_EXT, then the class.",
        check="m_op=1 only with M_EXT=1; an M encoding without M_EXT is ILL "
              "and does not write rd.")

    # computed K-map: m_op over the two inputs that decide it
    km.kmap("m_op", c(DEC, 167),
            "{OPCODE_OP, F3_DC, F7_MULDIV}: if (M_EXT) begin m_op = 1'b1; ...",
            [("M_EXT", "parameter bit M_EXT", c(DEC, 40)),
             ("is_muldiv", "{opcode, funct7} == {OPCODE_OP, F7_MULDIV}", c(DEC, 166))],
            lambda m, d: b(m and d),
            "one 1-cell at M_EXT=1, is_muldiv=1.",
            depends_only_on="M_EXT and the MULDIV key; funct3 is a don't-care "
                            "in that row (F3_DC) and every other row sets m_op=0.",
            rtl_sop="M_EXT & is_muldiv")

    # --- A extension (gyrfalcon-A) -----------------------------------------
    def arow(a_ext, f3w, f5, rs2z):
        legal = a_ext and f3w and (rs2z if f5 == "LR" else f5 in ("SC", "AMO9"))
        if legal:
            return (1, 1, "NONE"), ""
        return (0, 0, "ILL"), ""

    decision(
        km, "A-ext row (the AMO opcode)", f"{DEC}:256-266",
        [("A_EXT", (0, 1), "parameter bit A_EXT", c(DEC, 42)),
         ("f3_word", (0, 1), "funct3 == 010 (the casez key F3_SLT)", c(DEC, 256)),
         ("funct5", ("LR", "SC", "AMO9", "other"),
          "insn[31:27]: 00010 / 00011 / one of the nine AMOs / any other "
          "(Zacas 00101 among them)", c(DEC, 257)),
         ("rs2_zero", (0, 1), "insn[24:20] == 5'd0 (read for LR only)", c(DEC, 257))],
        [], ["a_op", "rd_wen", "halt_cause"], arow,
        note="Only an LR reads rs2_zero (`x` elsewhere); aq / rl (insn[26:25]) are "
             "read by nothing. A_EXT=0 makes the whole opcode ILL.",
        ordering="A_EXT, the width, funct5, then rs2 for an LR.",
        check="a_op=1 exactly on A_EXT=1, word width, and (SC, one of the nine AMOs, "
              "or an LR with rs2 = 0); every other row is ILL with rd_wen=0.")

    km.kmap("a_op", c(DEC, 261),
            "{OPCODE_AMO, F3_SLT, F7_DC}: if (A_EXT && (lr ? rs2 == 0 : f5_ok)) a_op = 1",
            [("A_EXT", "parameter bit A_EXT", c(DEC, 42)),
             ("is_amo_w", "{opcode, funct3} == {OPCODE_AMO, 010}", c(DEC, 256)),
             ("is_lr", "insn[31:27] == 5'b00010", c(DEC, 257)),
             ("rs2_zero", "insn[24:20] == 5'd0", c(DEC, 257)),
             ("f5_ok", "insn[31:27] is SC or one of the nine AMOs", c(DEC, 257))],
            lambda a, w, l, z, f: None if (l and f) else b(a and w and (z if l else f)),
            "X where is_lr and f5_ok are both 1 (one funct5 cannot be both). "
            "1-cells: A_EXT, word width, and an LR with rs2 = 0 or a listed funct5.",
            depends_only_on="these five; aq / rl and rd / rs1 are read by nothing.",
            rtl_sop="A_EXT & is_amo_w & is_lr & rs2_zero | A_EXT & is_amo_w & f5_ok",
            relations=[("is_lr and f5_ok are exclusive (f5_ok excludes 00010)",
                        lambda a, w, l, z, f: not (l and f), c(DEC, 257))])


def build_csr_decisions(wb):
    km = new_kmap_sheet(wb, "D csr")
    km.sheet_intro(f"rv32_csr: interrupt decision and update priority ({CSR})", [
        "The interrupt decision is registered (peregrine TASK-006): the commit "
        "point sees the previous cycle's decision, so every commit that can "
        "change enables clears it for one cycle."])

    one_hot = ("I1", "wen, trap_take and mret_take are never two at once: "
               "each is the commit of the one instruction in MEM",
               c(CSR, 195), "rows with two or more of them are ILLEGAL")

    def pend(en, wen, trap, mret, blk):
        v = b(en and not wen and not trap and not mret and not blk)   # :187
        return (v,), ""

    decision(
        km, "r_irq_pending next value", c(CSR, 187),
        [("any_en", (0, 1), "|w_irq_en, w_irq_en = r_mie & w_mip & {32{r_mie_bit}}",
          c(CSR, 179)),
         ("wen", (0, 1), "port wen", "rv32_csr.sv:68"),
         ("trap_take", (0, 1), "port trap_take", "rv32_csr.sv:72"),
         ("mret_take", (0, 1), "port mret_take", "rv32_csr.sv:76"),
         ("irq_block", (0, 1), "port irq_block", "rv32_csr.sv:79")],
        [(one_hot[0], one_hot[1],
          lambda e, w, t, m, k: (w + t + m) <= 1, one_hot[2], one_hot[3])],
        ["r_irq_pending'"], pend,
        note="irq_block is independent of I1 (it is high from an mret's "
             "commit to the next commit, so it can coincide with any of them).",
        ordering="any_en first (the only term that can make it 1).",
        check="exactly one legal 1-row: any_en=1 with every clear term 0.")

    km.kmap("r_irq_pending'", c(CSR, 187),
            "r_irq_pending <= (|w_irq_en) & ~wen & ~trap_take & ~mret_take & ~irq_block;",
            [("any_en", "|w_irq_en", c(CSR, 179)),
             ("wen", "port", "rv32_csr.sv:68"),
             ("trap_take", "port", "rv32_csr.sv:72"),
             ("mret_take", "port", "rv32_csr.sv:76"),
             ("irq_block", "port", "rv32_csr.sv:79")],
            lambda e, w, t, m, k: b(e and not w and not t and not m and not k),
            "one 1-cell; the two-hot commit cells are X.",
            depends_only_on="these five; the cause is a separate register and "
                            "does not gate pending.",
            relations=[(one_hot[1], lambda e, w, t, m, k: (w + t + m) <= 1,
                        one_hot[2])],
            rtl_sop="any_en & !wen & !trap_take & !mret_take & !irq_block")

    codes = {"BUSERR": "8000_0010", "MEI": "8000_000B", "MSI": "8000_0003",
             "MTI": "8000_0007"}

    def cause(be, en16, mei, msi, mti):
        if en16:
            r = "BUSERR"
        elif mei:
            r = "MEI"
        elif msi:
            r = "MSI"
        else:
            r = "MTI"
        nt = "" if (en16 or mei or msi or mti) else \
            "nothing enabled: cause is MTI but r_irq_pending is 0 (unread)"
        return (codes[r],), nt

    decision(
        km, "r_irq_cause priority", f"{CSR}:188-191",
        [("BUSERR_EN", (0, 1), "parameter bit BUSERR_EN", "rv32_csr.sv:59"),
         ("en16", (0, 1), "w_irq_en[IRQ_BUSERR]", c(CSR, 188)),
         ("en_mei", (0, 1), "w_irq_en[IRQ_MEI]", c(CSR, 189)),
         ("en_msi", (0, 1), "w_irq_en[IRQ_MSI]", c(CSR, 190)),
         ("en_mti", (0, 1), "w_irq_en[IRQ_MTI] (the default arm)", c(CSR, 191))],
        [("I1", "BUSERR_EN=0 forces mie.16 and mip.16 to 0, so en16=0",
          lambda be, e16, a, s, t: be or not e16,
          c(CSR, 113) + ", " + c(CSR, 133), "BUSERR_EN=0, en16=1 is ILLEGAL")],
        ["irq_cause'"], cause,
        note="Priority BUSERR > MEI > MSI > MTI (privileged spec 3.1.9 orders "
             "the standard three; 16 is platform-placed above them).",
        ordering="BUSERR_EN, then the enables in priority order.",
        check="a lower enable is x in every row where a higher one is 1.")

    def upd(trap, mret, wen):
        if trap:
            return ("trap entry",), "MPIE<=MIE, MIE<=0, mepc, mcause, mtval"
        if mret:
            return ("mret",), "MIE<=MPIE, MPIE<=1"
        if wen:
            return ("CSR write",), "by waddr"
        return ("hold",), ""

    decision(
        km, "state-update priority", f"{CSR}:207-231",
        [("trap_take", (0, 1), "port", c(CSR, 207)),
         ("mret_take", (0, 1), "port", c(CSR, 213)),
         ("wen", (0, 1), "port", c(CSR, 216))],
        [(one_hot[0], one_hot[1], lambda t, m, w: (t + m + w) <= 1,
          one_hot[2], one_hot[3])],
        ["update"], upd,
        note="The if/else-if order would resolve a coincidence (trap > mret > "
             "wen) but I1 says none occurs; buserr_clear is NOT in this chain "
             f"({c(CSR, 239)}) and pulses on any wen to 0x7C0.",
        ordering="by RTL priority.",
        check="four legal rows, four ILLEGAL I1 rows.")


def build_mdu_decisions(wb):
    km = new_kmap_sheet(wb, "D mdu")
    km.sheet_intro(f"rv32_mdu: start, sequencing and operand decode ({MDU})", [
        "Control is three registers (busy, done, count), no state encoding."])

    excl = ("I1", "r_busy and r_done are never both 1: start sets one of "
            "them, the last step swaps busy for done, consume clears done",
            f"{c(MDU, 151)}..{c(MDU, 156)}", "r_busy=1, r_done=1 rows ILLEGAL")

    km.kmap("w_start", c(MDU, 127),
            "assign w_start   = start & ~r_busy & ~r_done & ~cancel;",
            [("start", "port", "rv32_mdu.sv:70"),
             ("cancel", "port", "rv32_mdu.sv:71"),
             ("r_busy", "control flop", c(MDU, 154)),
             ("r_done", "control flop", c(MDU, 158))],
            lambda s, k, bz, d: b(s and not bz and not d and not k),
            "one 1-cell (start=1, cancel=0, busy=0, done=0); busy&done is X.",
            depends_only_on="these four.",
            relations=[(excl[1], lambda s, k, bz, d: not (bz and d), excl[2])],
            rtl_sop="start & !cancel & !r_busy & !r_done")

    def nxt(cancel, wst, early, busy, done, last, consume):
        if cancel:
            return ("0", "0", "0"), "cancel wins"
        if wst:
            return (str(b(not early)), str(b(early)), "0"), \
                "early-out" if early else "start"
        if busy:
            return (str(b(not last)), str(b(last)), "+1"), \
                "last step" if last else "step"
        if done and consume:
            return ("0", "0", "hold"), "consumed"
        return (str(busy), str(done), "hold"), "hold"

    decision(
        km, "control next state", f"{MDU}:141-161",
        [("cancel", (0, 1), "port cancel", c(MDU, 146)),
         ("w_start", (0, 1), "start & ~r_busy & ~r_done & ~cancel", c(MDU, 127)),
         ("w_early", (0, 1), "w_div0 | w_ovf", c(MDU, 128)),
         ("r_busy", (0, 1), "flop", c(MDU, 154)),
         ("r_done", (0, 1), "flop", c(MDU, 158)),
         ("w_last", (0, 1), "w_dsp_mul | (r_count == LAST_STEP)", c(MDU, 139)),
         ("consume", (0, 1), "port consume", c(MDU, 158))],
        [excl[:2] + (lambda k, s, e, bz, d, l, cn: not (bz and d),) + excl[2:],
         ("I2", "w_start implies ~r_busy, ~r_done and ~cancel (its definition)",
          lambda k, s, e, bz, d, l, cn: not s or (not bz and not d and not k),
          c(MDU, 127), "w_start=1 with busy, done or cancel is ILLEGAL")],
        ["r_busy'", "r_done'", "r_count'"], nxt,
        note="w_early is read only under w_start; w_last only under r_busy; "
             "consume only under r_done -- the x's show it.",
        ordering="by RTL priority: cancel, w_start, r_busy, done&consume.",
        check="r_busy'=r_done'=1 appears on no legal row.")

    def op(f2, f1, f0):
        f3 = (f2 << 2) | (f1 << 1) | f0
        name = ["mul", "mulh", "mulhsu", "mulhu", "div", "divu", "rem",
                "remu"][f3]
        is_div = f2                                                  # :100
        sa = (not f0) if is_div else (((f1, f0) == (0, 1)) or ((f1, f0) == (1, 0)))
        sb = (not f0) if is_div else ((f1, f0) == (0, 1))            # :103
        hi = f1 if is_div else ((f1, f0) != (0, 0))                  # :109
        neg = "sa" if (is_div and f1) else "sa ^ sb"                  # :112
        return (name, b(is_div), b(sa), b(sb), b(hi), neg), ""

    decision(
        km, "operand decode per funct3", f"{MDU}:100-112",
        [("funct3[2]", (0, 1), "w_is_div = funct3[2]", c(MDU, 100)),
         ("funct3[1]", (0, 1), "funct3[1]", c(MDU, 102)),
         ("funct3[0]", (0, 1), "funct3[0]", c(MDU, 102))],
        [], ["op", "is_div", "signed_a", "signed_b", "sel_hi", "w_neg"], op,
        note="Early-outs override: div0 gives {a, ALL_ONES}, ovf {0, INT_MIN}, "
             f"and r_neg <= 0 ({c(MDU, 207)}). mul never negates (sa=sb=0).",
        ordering="funct3 ascending.",
        check="mulhsu is the only row with signed_a != signed_b; the remainder "
              "rows take the dividend's sign.")


def build_bpred_decisions(wb):
    km = new_kmap_sheet(wb, "D bpred")
    km.sheet_intro(f"rv32_bpred: lookup and update ({BP})", [
        "Lookup per slot is combinational; the update is one per cycle."])

    km.kmap("pred_taken[i]", c(BP, 160),
            "assign pred_taken[i]  = w_lk_hit & (w_lk_entry.uncond | r_bht[w_lk_bht_idx][1]);",
            [("hit", "r_btb_valid[idx] & (tag == pc[31:BTB_IW+2])", c(BP, 158)),
             ("uncond", "w_lk_entry.uncond", c(BP, 160)),
             ("ctr1", "r_bht[w_lk_bht_idx][1]", c(BP, 160))],
            lambda h, u, k: b(h and (u or k)),
            "1-cells only in the hit=1 half.",
            depends_only_on="these three; with BP_EN=0 the output is constant "
                            "0 (g_no_bp) and the map does not apply.",
            rtl_sop="hit & uncond  |  hit & ctr1")

    def ctr(taken, chit, c1, c0):
        old = (c1 << 1) | c0
        if taken and not chit:                                       # :187
            new, nt = 1, "install: weakly not taken"
        elif taken:
            new, nt = (3 if old == 3 else old + 1), "step up"
        else:
            new, nt = (0 if old == 0 else old - 1), "step down"
        return (f"{new:02b}",), nt

    decision(
        km, "w_up_ctr_next", f"{BP}:187-189",
        [("upd_taken", (0, 1), "port", c(BP, 187)),
         ("cond_hit", (0, 1),
          "r_btb_valid[idx] & ~old_uncond & (old_tag == upd_pc[31:BTB_IW+2])",
          c(BP, 183)),
         ("ctr[1]", (0, 1), "r_bht[w_up_bht_idx][1]", c(BP, 188)),
         ("ctr[0]", (0, 1), "r_bht[w_up_bht_idx][0]", c(BP, 188))],
        [], ["ctr'"], ctr,
        note="Written only when upd_valid & upd_cond "
             f"({c(BP, 190)}). OMITTED-AXIS CHECK: a not-taken miss "
             "(upd_taken=0, cond_hit=0) steps a counter no install wrote, so "
             "its value can be X / stale; that is harmless because a lookup "
             "reads the BHT only on a conditional hit, and reaching a hit "
             "requires a taken install that writes 01 first. Established by "
             "the RTL structure; test_rv32_bpred randomizes the unreset "
             "memories to exercise it.",
        ordering="upd_taken, cond_hit, then the old counter.",
        check="every (upd_taken=1, cond_hit=0) row is 01 regardless of the "
              "old counter (x).")

    def btb(valid, cond, unc, taken, pt):
        we = b(valid and taken and (cond or unc))                    # :191
        kill = b(valid and not cond and not unc and pt)              # :192
        nt = ""
        if we:
            nt = "write entry, set valid (wins over kill)"
        elif kill:
            nt = "clear stale entry"
        return (we, kill), nt

    decision(
        km, "BTB write / kill", f"{BP}:191-192, :208-216",
        [("upd_valid", (0, 1), "port", c(BP, 191)),
         ("upd_cond", (0, 1), "port", c(BP, 191)),
         ("upd_uncond", (0, 1), "port", c(BP, 191)),
         ("upd_taken", (0, 1), "port", c(BP, 191)),
         ("upd_pred_taken", (0, 1), "port", c(BP, 192))],
        [("I1", "upd_cond and upd_uncond are never both 1 (a branch is not a "
                "jump; decode sets one class per encoding)",
          lambda v, cd, u, t, p: not (cd and u), "rv32i_decode.sv:186-195",
          "cond=uncond=1 rows ILLEGAL"),
         ("I2", "an unconditional update is always taken (peregrine ex_taken "
                "includes jump | jalr); a core-side invariant",
          lambda v, cd, u, t, p: not (v and u and not t), c(PCORE, 721),
          "valid, uncond, not taken is ILLEGAL")],
        ["btb_we", "btb_kill"], btb,
        note="btb_we and btb_kill are exclusive by construction (kill needs "
             "~cond & ~uncond, we needs one of them). I2 is a property of the "
             "consuming core, not of this block.",
        ordering="upd_valid first, then the class.",
        check="btb_kill=1 only on a non-branch that was predicted taken.")


def build_icache_decisions(wb):
    km = new_kmap_sheet(wb, "D icache")
    km.sheet_intro(f"rv32_icache: fetch outputs and refill exit ({IC})", [
        "w_hit and w_fault_line are both compares of flops; w_inv_take is "
        "state-qualified inv_req."])

    def fetch(st, hit, fl, inv):
        w_inv = (st in ("IDLE", "FAULT")) and inv                    # :204
        stall = b((not (hit or fl)) or w_inv)                        # :207
        ff = b(fl and not w_inv)                                     # :208
        miss = b(st == "IDLE" and not inv and not hit)               # :205
        nt = {(0, 0): "", }.get((stall, ff), "")
        if w_inv:
            nt = "invalidate taken: all valid bits clear"
        elif ff:
            nt = "faulted fetch delivered"
        elif miss:
            nt = "miss: refill starts (S_AR)"
        elif not stall:
            nt = "hit"
        return (stall, ff, b(w_inv), miss), nt

    decision(
        km, "stall / fetch_fault / inv_ack / miss_start", f"{IC}:206-223",
        [("r_state", ("IDLE", "FAULT", "AR|FILL|REPLAY"), "r_state",
          c(IC, 206)),
         ("w_hit", (0, 1), "(r_state == S_IDLE) & r_valid[w_idx] & (r_tag_q == w_tag)",
          c(IC, 206)),
         ("w_fault_line", (0, 1),
          "(r_state == S_FAULT) & (fetch_addr[31:OFF_W] == {r_fill_tag, r_fill_idx})",
          c(IC, 216)),
         ("inv_req", (0, 1), "port", c(IC, 218))],
        [("I1", "w_hit implies r_state == S_IDLE (its first factor)",
          lambda s, h, f, i: not h or s == "IDLE", c(IC, 206),
          "w_hit=1 outside IDLE is ILLEGAL"),
         ("I2", "w_fault_line implies r_state == S_FAULT (its first factor)",
          lambda s, h, f, i: not f or s == "FAULT", c(IC, 216),
          "w_fault_line=1 outside FAULT is ILLEGAL")],
        ["stall", "fetch_fault", "inv_ack", "w_miss_start"], fetch,
        note="In AR/FILL/REPLAY the outputs are stall=1 regardless of "
             "inv_req: an invalidate waits for the refill.",
        ordering="by state, then hit, fault line, inv_req.",
        check="fetch_fault=1 rows all have stall=0; inv_ack=1 rows all have "
              "stall=1.")

    def fill(beat, last, err, rresp1):
        if not (beat and last):
            return ("S_FILL",), "beat written" if beat else "wait"
        bad = err or rresp1                                          # :220
        return (("S_FAULT" if bad else "S_REPLAY"),), \
            "set invalid" if bad else "tag written, valid set"

    decision(
        km, "S_FILL exit", f"{IC}:233-241, :251",
        [("w_beat", (0, 1), "(r_state == S_FILL) & m_axi_rvalid", c(IC, 233)),
         ("rlast", (0, 1), "m_axi_rlast", c(IC, 241)),
         ("r_fill_err", (0, 1), "sticky rresp[1] of earlier beats", c(IC, 234)),
         ("rresp[1]", (0, 1), "m_axi_rresp[1] of this beat", c(IC, 234))],
        [], ["w_state_d"], fill,
        note="The last beat's own rresp[1] counts (w_fill_bad = r_fill_err | "
             "m_axi_rresp[1]), so a single bad last beat faults.",
        ordering="w_beat, rlast, then the error terms.",
        check="S_FAULT on exactly the last-beat rows with either error term.")


def build_arb_decisions(wb):
    km = new_kmap_sheet(wb, "D axi4_arb")
    km.sheet_intro(f"rv32_axi4_arb: AW / W gating ({ARB})", [
        "Carries the axis slave_waits_w: a fabric slave that holds AWREADY "
        "low until it sees WVALID (permitted, AXI4 A3.3.1 dependency rules: "
        "the slave may wait for AWVALID and WVALID before AWREADY). Before "
        "common-rv32i BUG-001 was fixed WVALID waited for the AW handshake "
        "and every such row deadlocked; now WVALID depends only on the grant "
        "and r_w_done, and no row does."])

    def aw(gv, awd, wd, s_aw, s_w, swait):
        awv = b(gv and not awd and s_aw)                             # :232
        wv = b(gv and not wd and s_w)                                # :267
        if awv:
            if swait and not wv:
                prog = "AW waits for the master's WVALID" if not wd else "AW handshake possible"
            else:
                prog = "AW handshake possible"
            if wv:
                prog += "; W beat possible"
        elif wv:
            prog = "W beat possible"
        else:
            prog = "idle" if not gv else "waiting on the granted master"
        return (awv, wv, prog), ""

    inv_d = ("I1", "r_aw_done or r_w_done implies w_aw_gvalid (set only under a "
             "grant, cleared by the ack that releases it)",
             lambda gv, awd, wd, *_: gv or not (awd or wd), c(ARB, 257),
             "gvalid=0 with a done flag is ILLEGAL")
    inv_b = ("I2", "r_aw_done and r_w_done are never both 1 (the cycle the "
             "second lands is w_wr_done, which clears both)",
             lambda gv, awd, wd, *_: not (awd and wd), c(ARB, 250),
             "both done flags 1 is ILLEGAL")
    decision(
        km, "m_axi_awvalid / m_axi_wvalid", f"{ARB}:232, :267",
        [("w_aw_gvalid", (0, 1), "u_aw_arb.grant_valid (registered, ACK mode)",
          c(ARB, 232)),
         ("r_aw_done", (0, 1), "this grant's AW handshake happened", c(ARB, 261)),
         ("r_w_done", (0, 1), "this grant's last W beat passed", c(ARB, 262)),
         ("s_awvalid[g]", (0, 1), "s_axi_awvalid[w_aw_gid]", c(ARB, 232)),
         ("s_wvalid[g]", (0, 1), "s_axi_wvalid[w_aw_gid]", c(ARB, 267)),
         ("slave_waits_w", (0, 1),
          "fabric AWREADY depends on WVALID", "AXI4 A3.3.1")],
        [inv_d, inv_b],
        ["m_axi_awvalid", "m_axi_wvalid", "progress"], aw,
        note="A3.3.1: 'the master must not wait for the slave to assert AWREADY "
             "or WREADY before asserting AWVALID or WVALID'. m_axi_wvalid has "
             "no AW term, so a slave that waits for WVALID is served once the "
             "granted master raises it. Tested: test_rv32_axi4_arb w_first "
             "cells (an AXI4 slave BFM whose AW ready policy stalls until "
             "WVALID; it deadlocked the pre-fix RTL).",
        ordering="grant, the two done flags, the master's valids, then the slave axis.",
        check="no row is DEADLOCK: whenever m_axi_awvalid=1 and slave_waits_w=1, "
              "m_axi_wvalid follows the granted master's WVALID.")

    def done(awd, wd, awhs, wlhs):
        fin = (awd or awhs) and (wd or wlhs)                         # :250
        if fin:
            return (0, 0, 1), "write done: ack, grant released"
        return (b(awd or awhs), b(wd or wlhs), 0), "hold / set"

    inv3 = ("I3", "w_aw_hs implies r_aw_done=0 (m_axi_awvalid has ~r_aw_done)",
            lambda awd, wd, a, w: not (a and awd), c(ARB, 232),
            "r_aw_done=1, aw_hs=1 is ILLEGAL")
    inv4 = ("I4", "w_w_last_hs implies r_w_done=0 (m_axi_wvalid has ~r_w_done)",
            lambda awd, wd, a, w: not (w and wd), c(ARB, 267),
            "r_w_done=1, wlast_hs=1 is ILLEGAL")
    inv5 = ("I2", "r_aw_done and r_w_done are never both 1",
            lambda awd, wd, a, w: not (awd and wd), c(ARB, 250),
            "both done flags 1 is ILLEGAL")
    decision(
        km, "done flags and the ack (under a grant)", f"{ARB}:250-264",
        [("r_aw_done", (0, 1), "flop", c(ARB, 261)),
         ("r_w_done", (0, 1), "flop", c(ARB, 262)),
         ("w_aw_hs", (0, 1), "m_axi_awvalid & m_axi_awready", c(ARB, 243)),
         ("w_w_last_hs", (0, 1), "m_axi_wvalid & m_axi_wready & m_axi_wlast",
          c(ARB, 246))],
        [inv3, inv4, inv5], ["r_aw_done'", "r_w_done'", "w_wr_done"], done,
        note="AW and the last W beat may land in either order or in the same "
             "cycle; the ack (w_wr_done) fires in the cycle the later one lands "
             "and clears both flags. One write is in flight.",
        ordering="the two flags, then the two handshakes.",
        check="w_wr_done exactly when both halves are done (flag or handshake).")

    km.kmap("w_wr_done", f"{ARB}:250",
            "w_aw_gvalid & (r_aw_done | w_aw_hs) & (r_w_done | w_w_last_hs)",
            [("r_aw_done", "flop", c(ARB, 261)),
             ("r_w_done", "flop", c(ARB, 262)),
             ("w_aw_hs", "m_axi_awvalid & m_axi_awready", c(ARB, 243)),
             ("w_w_last_hs", "m_axi_wvalid & m_axi_wready & m_axi_wlast", c(ARB, 246))],
            lambda awd, wd, a, w: b((awd or a) and (wd or w)),
            "under a grant: 1 when both halves are done; illegal cells X. "
            "DIFFERS is reconciled: the RTL's extra product "
            "r_aw_done & r_w_done covers only I2-illegal cells (both flags "
            "set never survives a cycle); the factored form is kept because it "
            "reads as 'AW half done AND W half done'.",
            depends_only_on="these four (w_aw_gvalid=1 assumed).",
            relations=[(inv3[1], inv3[2], inv3[3]), (inv4[1], inv4[2], inv4[3]),
                       (inv5[1], inv5[2], inv5[3])],
            rtl_sop="r_aw_done & r_w_done  |  r_aw_done & w_w_last_hs  |  "
                    "w_aw_hs & r_w_done  |  w_aw_hs & w_w_last_hs")


def build_clint_uc_decisions(wb):
    km = new_kmap_sheet(wb, "D clint uc_axi")
    km.sheet_intro(f"rv32_clint mtime update and rv32_uc_axi sequencing", [
        f"{CL}, {UC}."])

    def mt(wlo, whi, tick):
        if wlo:
            return ("lo <= merge", "hold"), "tick lost" if tick else ""
        if whi:
            return ("hold", "hi <= merge"), "tick lost" if tick else ""
        if tick:
            return ("+1", "+carry"), "64-bit increment"
        return ("hold", "hold"), ""

    decision(
        km, "mtime write vs tick", f"{CL}:119-126",
        [("wr_lo", (0, 1), "w_wr && w_off == OFF_TIME_LO", c(CL, 120)),
         ("wr_hi", (0, 1), "w_wr && w_off == OFF_TIME_HI", c(CL, 122)),
         ("w_tick", (0, 1), "r_div == DIV_W'(MTIME_DIV - 1) (1 when MTIME_DIV=1)",
          c(CL, 92))],
        [("I1", "wr_lo and wr_hi are exclusive (one w_off per request)",
          lambda lo, hi, t: not (lo and hi), c(CL, 88), "wr_lo=wr_hi=1 ILLEGAL")],
        ["mtime[31:0]'", "mtime[63:32]'"], mt,
        note=f"FINDING (comment vs RTL): the comment at {c(CL, 119)} says a "
             "write wins over the tick 'for the half it writes', but the "
             "else-if drops the WHOLE increment: on a write to one half, the "
             "other half does not advance either, so mtime loses one tick per "
             "write that coincides with w_tick (every write when MTIME_DIV=1). "
             "Benign for the privileged spec's RV32 write sequence; the "
             "comment overstates.",
        ordering="by RTL priority.",
        check="no legal row increments while a write is taken.")

    km.kmap("msip write enable", c(CL, 128),
            "if (w_wr && w_off == OFF_MSIP && req_wstrb[0]) r_msip <= req_wdata[0];",
            [("w_wr", "req_valid & req_we", c(CL, 89)),
             ("off_msip", "w_off == OFF_MSIP", c(CL, 128)),
             ("wstrb0", "req_wstrb[0]", c(CL, 128))],
            lambda w, o, s: b(w and o and s),
            "one 1-cell.", depends_only_on="these three.",
            rtl_sop="w_wr & off_msip & wstrb0")

    def uc(st, hs, we, rv, bv):
        if st == "IDLE":
            if hs:
                return ("S_WR" if we else "S_RD", 0), "request latched"
            return ("S_IDLE", 0), ""
        if st == "RD":
            return (("S_IDLE", 1) if rv else ("S_RD", 0)), \
                "rsp next cycle, rdata from lane, err=rresp[1]" if rv else ""
        return (("S_IDLE", 1) if bv else ("S_WR", 0)), \
            "rsp next cycle, err=bresp[1]" if bv else ""

    decision(
        km, "rv32_uc_axi next state", f"{UC}:150-182",
        [("r_state", ("IDLE", "RD", "WR"), "r_state", c(UC, 125)),
         ("w_req_hs", (0, 1), "req_valid & req_ready", c(UC, 126)),
         ("req_we", (0, 1), "port", c(UC, 159)),
         ("m_axi_rvalid", (0, 1), "port (rready = S_RD)", c(UC, 192)),
         ("m_axi_bvalid", (0, 1), "port (bready = S_WR)", c(UC, 202))],
        [("I1", "w_req_hs implies r_state == S_IDLE (req_ready)",
          lambda s, h, w, r, bb: not h or s == "IDLE", c(UC, 125),
          "handshake outside IDLE ILLEGAL")],
        ["r_state'", "rsp_valid'"], uc,
        note="rvalid/bvalid outside their state are ignored (x); the slave may "
             "not send them without an accepted address.",
        ordering="by state.",
        check="rsp_valid'=1 only on the R or B acceptance rows.")


def build_readme(wb):
    ws = wb.create_sheet("README", 0)
    ws.column_dimensions["A"].width = 120
    lines = [
        "common-rv32i signal contracts and decision tables",
        "",
        "Generated by projects/components/riscv-ip/common-rv32i/docs/"
        "gen_common_rv32i_contracts_kmaps.py -- a build artifact, never hand-edit.",
        "Method: vault/handbook/design/signal-contracts-and-kmaps.md.",
        "",
        "C <block> sheets: one contract table per block interface.",
        "D <block> sheets: decisions in the three-part form -- TERMS (verbatim "
        "RTL, file:line), INVARIANTS (with the rows they exclude), DECISION "
        "TABLE computed from a Python mirror of the RTL. ILLEGAL rows name the "
        "invariant; `x` is computed independence. Small boolean decisions also "
        "carry a K-map with the derived minimal cover and a VERDICT against the "
        "RTL as written.",
        "",
        f"Citations: {len(CITES)} (file, line, snippet) entries, verified "
        "before the workbook is written; a nonzero exit means the RTL moved "
        "under a quote.",
        "",
        "Findings carried in the sheets:",
        "  D axi4_arb: WVALID no longer waits for the AW handshake "
        "(common-rv32i BUG-001, fixed 2026-12-02): a slave that waits for "
        "WVALID before AWREADY is served; tested by the w_first cells.",
        "  D clint uc_axi: a write to either half of mtime drops the whole "
        "tick, not only the written half's (comment at rv32_clint.sv:119 "
        "overstates).",
    ]
    for i, ln in enumerate(lines, 1):
        ws.cell(i, 1, ln)


def save_stable(wb, path):
    """Write the xlsx byte-stably: fixed document properties and fixed zip
    member timestamps (openpyxl stamps both with the wall clock)."""
    fixed = datetime.datetime(2026, 1, 1, 0, 0, 0)
    wb.properties.created = fixed
    wb.properties.modified = fixed
    wb.properties.creator = "gen_common_rv32i_contracts_kmaps.py"
    wb.properties.lastModifiedBy = "gen_common_rv32i_contracts_kmaps.py"
    buf = io.BytesIO()
    wb.save(buf)
    src = zipfile.ZipFile(io.BytesIO(buf.getvalue()))
    out = io.BytesIO()
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as dst:
        for info in src.infolist():
            data = src.read(info.filename)
            if info.filename == "docProps/core.xml":
                # openpyxl re-stamps dcterms:modified with the wall clock at
                # save time, whatever wb.properties says
                data = re.sub(rb"(<dcterms:modified[^>]*>)[^<]*",
                              rb"\g<1>2026-01-01T00:00:00Z", data)
            zi = zipfile.ZipInfo(info.filename, date_time=(1980, 1, 1, 0, 0, 0))
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = 0o644 << 16
            dst.writestr(zi, data)
    with open(path, "wb") as f:
        f.write(out.getvalue())


def main():
    verify_citations(CITES, REPO)
    wb = openpyxl.Workbook()
    del wb[wb.sheetnames[0]]

    build_pkg_contract(wb)
    build_decode_contract(wb)
    build_imm_alu_contract(wb)
    build_csr_contract(wb)
    build_mdu_contract(wb)
    build_bpred_contract(wb)
    build_icache_contract(wb)
    build_clint_contract(wb)
    build_uc_contract(wb)
    build_arb_contract(wb)

    build_decode_decisions(wb)
    build_csr_decisions(wb)
    build_mdu_decisions(wb)
    build_bpred_decisions(wb)
    build_icache_decisions(wb)
    build_arb_decisions(wb)
    build_clint_uc_decisions(wb)
    build_readme(wb)

    save_stable(wb, XLSX)
    print(f"wrote {XLSX}")
    for name in wb.sheetnames:
        print(" ", name)
    print(f"citations verified: {len(CITES)}")


if __name__ == "__main__":
    main()
