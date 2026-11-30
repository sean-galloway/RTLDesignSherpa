#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: gen_merlin_contracts_kmaps
# Purpose: Emit merlin_signal_contracts.xlsx -- the signal contracts of
#          merlin_core's top-level interfaces and the decision tables of the
#          merlin-owned combinational decisions (forwarding selects, the two
#          interlocks, the flushes, the PC mux, halt, the writeback select and
#          write enable, the store strobes and the load/store misalign test).
#
# Method (three-part contract table: terms -> invariants -> decision table,
# computed from a Python mirror of the verbatim RTL, file:line cited, the
# citation gate run before anything is written):
#     vault/handbook/design/signal-contracts-and-kmaps.md
#
# Usage:
#     source env_python
#     python3 projects/components/riscv-ip/merlin-rv32i/docs/gen_merlin_contracts_kmaps.py
#
# A nonzero exit is citation drift (the RTL moved under a quote) or an
# invariant that excludes nothing / everything. Fix the mirror AND the quote
# together and diff the table: a changed row is a changed behaviour.
"""merlin signal-contract and decision-table workbook generator."""

from __future__ import annotations

import os
import sys
from typing import Callable, Sequence

HERE = os.path.dirname(os.path.abspath(__file__))
XLSX = os.path.join(HERE, "merlin_signal_contracts.xlsx")
REPO = os.path.abspath(os.path.join(HERE, *([".."] * 5)))
sys.path.insert(0, os.path.join(REPO, "bin"))

import openpyxl  # noqa: E402

from kmaps.citations import verify_citations  # noqa: E402
from kmaps.minimize import norm_sop, qm_minimize, sop_str  # noqa: E402
from kmaps.writer import contract_sheet, new_kmap_sheet  # noqa: E402

# ---------------------------------------------------------------------------
# RTL paths (repo-relative)
# ---------------------------------------------------------------------------
M = "projects/components/riscv-ip/merlin-rv32i/rtl"
MC = f"{M}/top/merlin_core.sv"
HZ = f"{M}/fub/merlin_hazard.sv"
PKG = f"{M}/includes/merlin_pkg.sv"
IFID = f"{M}/fub/merlin_if_id.sv"
IDEX = f"{M}/fub/merlin_id_ex.sv"
EXMEM = f"{M}/fub/merlin_ex_mem.sv"
MEMWB = f"{M}/fub/merlin_mem_wb.sv"
DEC = "projects/components/riscv-ip/common-rv32i/rtl/fub/rv32i_decode.sv"
TBT = "projects/components/riscv-ip/merlin-rv32i/dv/tb/merlin_tb_top.sv"

# ---------------------------------------------------------------------------
# Citation registry: (path, 1-based line, snippet that must be ON that line).
# Every expression quoted in a sheet is registered here.
# ---------------------------------------------------------------------------
CITES = [
    # ports and parameter
    (MC, 49, "parameter logic [31:0] RESET_ADDR = 32'h0000_0000"),
    (MC, 53, "input  logic        mem_wait"),
    (MC, 55, "output logic [31:0] imem_addr_next"),
    (MC, 60, "output logic [3:0]  dmem_wstrb"),
    (MC, 63, "output logic [3:0]  halt_cause"),
    # IF
    (MC, 158, "assign imem_addr      = pc;"),
    (MC, 159, "assign imem_addr_next = w_aresetn ? pc_d : RESET_ADDR;"),
    (MC, 162, "if (halt) begin"),
    (MC, 164, "end else if (mem_wait) begin"),
    (MC, 166, "end else if (ex_flush) begin"),
    (MC, 167, "pc_d = ex_target;"),
    (MC, 168, "end else if (stall_ifid) begin"),
    (MC, 171, "pc_d = pc + PC_INCR;"),
    (MC, 189, "assign if_id_d.insn  = imem_rdata;"),
    (MC, 190, "assign if_id_d.valid = 1'b1;"),
    (MC, 195, ".stall (stall_ifid | mem_wait),"),
    # ID
    (MC, 265, "assign id_rs1_data_eff = ((wb_rd_addr == id_insn[19:15]) && (id_insn[19:15] != 5'd0) && wb_rd_wen_eff)"),
    (MC, 296, "assign id_ex_d.wb_sel        = (id_opcode == OPCODE_LOAD) ? WB_LOAD :"),
    (MC, 307, "assign id_ex_d.valid         = if_id_q.valid & ~halt;"),
    (MC, 315, ".stall (mem_wait),"),
    (MC, 330, "assign idex_is_load = id_ex_q.dmem_req & ~id_ex_q.dmem_we & id_ex_q.valid;"),
    (MC, 352, "assign id_rs1_used = f_reads_rs1(id_opcode);"),
    (MC, 353, "assign id_rs2_used = f_reads_rs2(id_opcode);"),
    (MC, 360, ".fwd_rs1_addr (id_ex_d.rs1_addr),"),
    (MC, 362, ".idex_rd_addr (id_ex_q.rd_addr),"),
    (MC, 364, ".exmem_rd_addr(id_ex_q.rd_addr),"),
    (MC, 365, ".exmem_rd_wen (id_ex_q.rd_wen & id_ex_q.valid),"),
    (MC, 366, ".memwb_rd_addr(ex_mem_q.rd_addr),"),
    (MC, 367, ".memwb_rd_wen (ex_mem_q.rd_wen & ex_mem_q.valid),"),
    (MC, 371, ".stall_ifid   (stall_lu),"),
    (MC, 386, "assign exmem_is_load = ex_mem_q.dmem_req & ~ex_mem_q.dmem_we & ex_mem_q.valid;"),
    (MC, 387, "assign stall_ldbr    = if_id_q.valid & exmem_is_load &"),
    (MC, 388, "(((id_branch | id_jalr) & (id_fwd_a == FWD_MEMWB)) |"),
    (MC, 389, "(id_branch & (id_fwd_b == FWD_MEMWB)));"),
    (MC, 390, "assign stall_ifid    = stall_lu | stall_ldbr;"),
    (MC, 397, "end else if (id_ex_flush_eff) begin"),
    (MC, 400, "end else if (!mem_wait) begin"),
    (MC, 414, "assign if_id_flush_eff  = ((flush_ifid | halt_now) & ~mem_wait);"),
    (MC, 417, "assign id_ex_flush_eff  = ((flush_idex | stall_ifid | halt_now) & ~mem_wait);"),
    (MC, 418, "assign ex_mem_flush_eff = halt_now & ~mem_wait;"),
    # EX
    (MC, 427, "assign ex_rs1_fwd = (ex_fwd_a == FWD_EXMEM) ? ex_mem_q.alu_y :"),
    (MC, 428, "(ex_fwd_a == FWD_MEMWB) ? wb_rd_wdata     :"),
    (MC, 445, "(id_ex_q.insn[6:0] == OPCODE_LUI) ? 32'd0 :"),
    (MC, 463, "assign alu_y = id_ex_q.csr_stub ? 32'd0 : alu_y_raw;"),
    (MC, 474, "(ex_fwd_a == FWD_MEMWB) ? mem_wb_q.alu_y :"),
    (MC, 507, "assign ex_target = id_ex_q.jalr ? ((br_rs1 + id_ex_q.imm) & JALR_ALIGN_MASK) : alu_y;"),
    (MC, 508, "assign ex_taken  = id_ex_q.valid & (id_ex_q.jump | id_ex_q.jalr | branch_taken);"),
    (MC, 509, "assign ex_flush  = ex_taken;"),
    (MC, 534, "assign ls_active  = id_ex_q.dmem_req & id_ex_q.valid;"),
    (MC, 535, "assign ls_offset  = ex_rs1_fwd[1:0] + id_ex_q.imm[1:0];"),
    (MC, 537, "((id_ex_q.funct3[1:0] == 2'b01) ? ls_offset[0] :"),
    (MC, 538, "(id_ex_q.funct3[1:0] == 2'b10) ? (ls_offset != 2'b00) :"),
    (MC, 554, "assign ex_mem_d.alu_y       = (id_ex_q.jump | id_ex_q.jalr) ? ex_pc_incr : alu_y;"),
    (MC, 565, "(ls_misalign ? (id_ex_q.dmem_we ? HALT_SALIGN : HALT_LALIGN)"),
    # MEM
    (MC, 592, "assign mem_ls_offset = ex_mem_q.alu_y[1:0];"),
    (MC, 595, "unique case (ex_mem_q.funct3[1:0])"),
    (MC, 596, "2'b00:   mem_ls_size_mask = STRB_BYTE;"),
    (MC, 597, "2'b01:   mem_ls_size_mask = STRB_HALF;"),
    (MC, 598, "default: mem_ls_size_mask = STRB_WORD;"),
    (MC, 602, "assign mem_ls_ok        = ex_mem_q.dmem_req & ex_mem_q.valid & ~ex_mem_q.ls_misalign & ~halt;"),
    (MC, 603, "assign dmem_req         = mem_ls_ok & ~mem_wait;"),
    (MC, 604, "assign dmem_addr        = {ex_mem_q.alu_y[31:2], 2'b00};"),
    (MC, 605, "assign dmem_wdata       = ex_mem_q.store_data << {mem_ls_offset, 3'b000};"),
    (MC, 606, "assign dmem_wstrb       = (ex_mem_q.dmem_we & mem_ls_ok) ? (mem_ls_size_mask << mem_ls_offset)"),
    (MC, 635, ".flush (1'b0),"),
    # WB
    (MC, 655, "assign wb_ls_rdata_shifted = dmem_rdata >> {wb_ls_offset, 3'b000};"),
    (MC, 670, "assign wb_rd_wdata = (mem_wb_q.csr_stub || (wb_rd_addr == 5'd0)) ? 32'd0 :"),
    (MC, 671, "(mem_wb_q.wb_sel == WB_LOAD) ? wb_load_data       :"),
    (MC, 672, "mem_wb_q.alu_y;"),
    (MC, 677, "assign halt_now     = mem_wb_q.valid & (mem_wb_q.halt_cause != HALT_NONE) & ~mem_wait;"),
    (MC, 684, "if (halt_now) begin"),
    (MC, 686, "halt_cause_q <= mem_wb_q.halt_cause;"),
    (MC, 691, "assign halt       = halt_q | halt_now;"),
    (MC, 692, "assign halt_cause = halt_q ? halt_cause_q : (halt_now ? mem_wb_q.halt_cause : HALT_NONE);"),
    (MC, 696, "assign wb_rd_addr     = w_aresetn ? mem_wb_q.rd_addr : 5'd0;"),
    (MC, 697, "assign wb_rd_wen_eff  = (~w_aresetn) |"),
    (MC, 698, "(w_aresetn & mem_wb_q.rd_wen & mem_wb_q.valid &"),
    (MC, 699, "~mem_wait & ~halt);"),
    (MC, 719, "assign rd_wb          = mem_wb_q.rd_wen & (mem_wb_q.rd_addr != 5'd0) & ~halt;"),
    (MC, 720, "assign rvfi_valid     = w_aresetn & mem_wb_q.valid & ~halt_q & ~mem_wait;"),
    (MC, 721, "assign rvfi_order     = retire_count;"),
    (MC, 723, "assign rvfi_pc_wdata  = mem_wb_q.next_pc;"),
    (MC, 725, "assign rvfi_trap      = halt_now;"),
    (MC, 735, "assign rvfi_rs1_addr  = wb_rs1_used ? mem_wb_q.insn[19:15] : 5'd0;"),
    (MC, 737, "assign rvfi_rs1_rdata = wb_rs1_used ? mem_wb_q.rs1_rdata   : 32'd0;"),
    (MC, 739, "assign rvfi_rd_addr   = rd_wb ? mem_wb_q.rd_addr : 5'd0;"),
    (MC, 740, "assign rvfi_rd_wdata  = rd_wb ? wb_rd_wdata      : 32'd0;"),
    (MC, 759, "assign rvfi_mem_active = mem_wb_q.valid & (mem_wb_q.halt_cause == HALT_NONE) &"),
    (MC, 763, "assign rvfi_mem_addr  = rvfi_mem_active ? {mem_wb_q.alu_y[31:2], 2'b00} : 32'd0;"),
    (MC, 768, "assign rvfi_mem_rdata = (rvfi_mem_active & (mem_wb_q.insn[6:0] == OPCODE_LOAD))"),
    (MC, 771, "? ((mem_wb_q.rs2_rdata & rvfi_ls_data_mask) << {rvfi_ls_offset, 3'b000})"),
    # helper functions
    (MC, 103, "return (opcode == OPCODE_OP)    || (opcode == OPCODE_OP_IMM) ||"),
    (MC, 109, "return (opcode == OPCODE_OP) || (opcode == OPCODE_STORE) ||"),
    # hazard unit
    (HZ, 90, "if ((exmem_rd_addr != 5'd0) && exmem_rd_wen && (exmem_rd_addr == fwd_rs1_addr))"),
    (HZ, 92, "else if ((memwb_rd_addr != 5'd0) && memwb_rd_wen && (memwb_rd_addr == fwd_rs1_addr))"),
    (HZ, 99, "if ((exmem_rd_addr != 5'd0) && exmem_rd_wen && (exmem_rd_addr == fwd_rs2_addr))"),
    (HZ, 109, "assign stall_ifid = idex_is_load &&"),
    (HZ, 110, "(idex_rd_addr != 5'd0) &&"),
    (HZ, 111, "((id_rs1_used && (idex_rd_addr == id_rs1_addr)) ||"),
    (HZ, 112, "(id_rs2_used && (idex_rd_addr == id_rs2_addr)));"),
    (HZ, 115, "assign flush_ifid = ex_flush;"),
    (HZ, 116, "assign flush_idex = ex_flush;"),
    # package encodings
    (PKG, 30, "localparam logic [1:0] WB_LOAD = 2'b01;"),
    (PKG, 35, "localparam logic [1:0] FWD_IDEX  = 2'b00;"),
    (PKG, 36, "localparam logic [1:0] FWD_EXMEM = 2'b01;"),
    (PKG, 37, "localparam logic [1:0] FWD_MEMWB = 2'b10;"),
    # pipeline registers
    (IFID, 56, "if (!stall) r_payload <= d_i;"),
    (IFID, 65, "end else if (flush) begin"),
    (IDEX, 83, "end else if (flush) begin"),
    (EXMEM, 79, "end else if (flush) begin"),
    (MEMWB, 73, "end else if (flush) begin"),
    # decode one-hot facts used as invariants
    (DEC, 232, "csr_stub = ~ZICSR;"),
    # TB memory model (contract evidence)
    (TBT, 112, "if (dmem_req && (|dmem_wstrb)) begin"),
    (TBT, 124, "if (dmem_req) begin"),
]


def c(path: str, line: int | str) -> str:
    """Short 'file:line' citation string."""
    return f"{os.path.basename(path)}:{line}"


# ---------------------------------------------------------------------------
# Decision-table machinery (the three-part form; built on KmapWriter.table)
# ---------------------------------------------------------------------------
Term = tuple[str, str, str]                         # name, definition, cite
Invariant = tuple[str, str, str, str, Callable[..., bool]]


def _space(n: int) -> list[tuple[int, ...]]:
    return [tuple((i >> (n - 1 - k)) & 1 for k in range(n)) for i in range(1 << n)]


def _merge(rows: dict[tuple, str], n: int) -> dict[tuple, str]:
    """Collapse complementary row pairs with the same outcome into an 'x'.

    Only exact pairs of the current partition are merged, so the rows stay a
    partition of the term space and an 'x' means the outcome is provably
    independent of that term inside that row.
    """
    changed = True
    while changed:
        changed = False
        for pos in range(n - 1, -1, -1):
            keys = sorted(rows, key=lambda t: tuple(str(v) for v in t))
            for k in keys:
                if k not in rows or k[pos] != 0:
                    continue
                mate = k[:pos] + (1,) + k[pos + 1:]
                if mate in rows and rows[mate] == rows[k]:
                    out = rows.pop(k)
                    rows.pop(mate)
                    rows[k[:pos] + ("x",) + k[pos + 1:]] = out
                    changed = True
    return rows


def _row_order(cube: tuple) -> tuple:
    return tuple({0: 0, 1: 2, "x": 1}[v] for v in cube)


def decision(wb, sheet: str, title: str, source: str, intro: Sequence[str],
             terms: Sequence[Term], invariants: Sequence[Invariant],
             outputs: Sequence[str], fn: Callable[..., tuple],
             check: str, rtl_sops: dict[str, str] | None = None,
             verdict_notes: dict[str, str] | None = None) -> None:
    """Emit TERMS, INVARIANTS and the DECISION TABLE for one decision.

    fn(*bits) returns one value per output (0/1 for a boolean output, a short
    string otherwise). Rows an invariant forbids are ILLEGAL and cite it; they
    become don't-cares for the derived minimal cover. Every invariant must
    exclude at least one row and must not exclude all of them, or the run
    fails (a claim that excludes nothing does no work; one that excludes
    everything is inverted).
    """
    km = new_kmap_sheet(wb, sheet, widths=(26, 40, 22, 30, 16, 16, 16, 30))
    km.sheet_intro(title, list(intro))
    names = [t[0] for t in terms]
    n = len(names)
    space = _space(n)

    km.table(f"{title}: TERMS", source,
             ["term", "defining expression (verbatim RTL)", "cite"],
             [(t[0], t[1], t[2]) for t in terms],
             note="Each term is a column of the decision table below.")

    for iid, text, cite, _cons, pred in invariants:
        excl = [b for b in space if not pred(*b)]
        if not excl:
            raise SystemExit(f"INVARIANT EXCLUDES NOTHING in {sheet!r}: {iid} {text!r}")
        if len(excl) == len(space):
            raise SystemExit(f"INVARIANT EXCLUDES EVERYTHING in {sheet!r}: {iid} {text!r}")
    km.table(f"{title}: INVARIANTS", source,
             ["#", "invariant", "cite", "consequence for the table"],
             [(i[0], i[1], i[2], i[3]) for i in invariants] or
             [("-", "none: every combination of the terms is reachable", "-",
               "no row is ILLEGAL")],
             note="An invariant is checked to exclude something and not "
                  "everything; the rows it excludes are ILLEGAL below.")

    rows: dict[tuple, str] = {}
    ones: dict[str, list[int]] = {o: [] for o in outputs}
    dcs: list[int] = []
    for idx, bits in enumerate(space):
        bad = [i[0] for i in invariants if not i[4](*bits)]
        if bad:
            rows[bits] = "ILLEGAL " + ",".join(bad)
            dcs.append(idx)
            continue
        vals = fn(*bits)
        for o, v in zip(outputs, vals):
            if v == 1:
                ones[o].append(idx)
        rows[bits] = " | ".join(str(v) for v in vals)
    rows = _merge(rows, n)
    table_rows = []
    for cube in sorted(rows, key=_row_order):
        out = rows[cube]
        legal = out.startswith("ILLEGAL")
        vals = (["-"] * len(outputs)) if legal else out.split(" | ")
        table_rows.append(tuple(str(v) for v in cube) +
                          ("ILLEGAL (" + out[8:] + ")" if legal else "legal",)
                          + tuple(vals))
    km.table(f"{title}: DECISION TABLE", source,
             names + ["legality"] + list(outputs), table_rows,
             note="Rows ordered 0 < x < 1 per term, first term most "
                  "significant. x = the outputs do not depend on that term "
                  "inside that row (merged mechanically from two computed "
                  "rows). CHECK BY INSPECTION: "
                  + check)

    if rtl_sops:
        vrows = []
        for o, rtl in rtl_sops.items():
            cubes = qm_minimize(n, ones[o], dcs)
            derived = sop_str(cubes, names)
            same = norm_sop(rtl) == norm_sop(derived)
            vrows.append((o, rtl, derived,
                          "IDENTICAL - the RTL is minimal" if same else
                          "DIFFERS - " + (verdict_notes or {}).get(
                              o, "UNEXPLAINED: reconcile before trusting")))
        km.table(f"{title}: DERIVED COVER vs RTL", source,
                 ["output", "RTL as written (SOP over the terms)",
                  "derived minimal SOP (QM, ILLEGAL rows as don't-care)",
                  "verdict"], vrows,
                 note="Criterion 6 of the handbook note: the minimal cover is "
                      "derived from the computed table and diffed against "
                      "the RTL.")


# ---------------------------------------------------------------------------
# Contract sheets (one per top-level interface of merlin_core)
# ---------------------------------------------------------------------------
def build_clock_reset_contract(wb) -> None:
    rows = [
        ("Clock", "clk", "1", "in", "system",
         "Single clock for every flop in the core. Every register in merlin "
         "updates on its rising edge; nothing is clocked on the falling edge.",
         "one clock domain; no generated clocks inside the core", ""),
        ("Reset", "rst_n", "1", "in", "system",
         "Active-low reset of unknown deassert quality. It drives a 3-flop "
         "reset_sync (async assert, synchronous deassert) whose output "
         "w_aresetn resets the PC, the pipeline-register control fields, "
         "the forwarding-select register, halt_q and the retire counter.",
         "the first fetch is RESET_ADDR; the first retire is no earlier than "
         "3 synchronizer cycles + 4 pipeline cycles after rst_n rises",
         "riscv-formal checks.cfg depth comments assume this 7-cycle latency"),
        ("Reset", "x0 initialisation", "-", "-", "merlin_core",
         f"While w_aresetn is low the WB write port writes 0 to x0 every "
         f"cycle ({c(MC, 696)}, {c(MC, 697)}); kestrel_regfile has no reset. "
         f"After reset x0 stays 0 because wb_rd_wdata is forced to 0 when "
         f"wb_rd_addr == 0 ({c(MC, 670)}).",
         "x0 reads 0 in every cycle after reset; x1..x31 are X until written",
         "the reset write needs at least one clk edge with rst_n low"),
        ("Parameter", "RESET_ADDR", "32", "param", "integrator",
         f"PC value out of reset and the value imem_addr_next presents while "
         f"in reset ({c(MC, 49)}, {c(MC, 159)}).",
         "imem_addr == RESET_ADDR in the first cycle after reset", ""),
    ]
    contract_sheet(wb, "Clock Reset", "merlin_core clock, reset and parameter",
                   f"Source: {MC}. One clock, one active-low reset, one "
                   "parameter.", rows)


def build_imem_contract(wb) -> None:
    rows = [
        ("Fetch", "imem_addr", "32", "out", "merlin_core (pc)",
         f"The PC register, i.e. the address of the instruction IF/ID "
         f"captures at the coming edge ({c(MC, 158)}). Always a multiple of "
         f"4 on a correct program; a taken branch or jump to a misaligned "
         f"target redirects the PC there and the fetch happens before the "
         f"IALIGN halt reaches WB.",
         "imem_addr is stable for the whole cycle (it is a flop)",
         "a memory must tolerate (ignore) the low two bits"),
        ("Fetch", "imem_addr_next", "32", "out", "merlin_core (pc_d)",
         f"The PC after the coming edge: pc_d out of reset, RESET_ADDR in "
         f"reset ({c(MC, 159)}). A registered-read memory addressed by "
         f"imem_addr_next presents the word at imem_addr in the next cycle, "
         f"which is the same thing a combinational read of imem_addr gives.",
         "imem_addr(t+1) == imem_addr_next(t)",
         "combinational path: mem_wait, halt, ex_flush and stall_ifid all "
         "reach it through the pc_d priority mux"),
        ("Fetch", "imem_rdata", "32", "in", "instruction memory",
         f"The instruction word at imem_addr, valid in the same cycle "
         f"({c(MC, 189)}). Either a combinational read of imem_addr (the "
         f"merlin_tb_top model) or a registered read addressed by "
         f"imem_addr_next.",
         "imem_rdata == mem[imem_addr] whenever IF/ID captures (no stall, no "
         "mem_wait)",
         "there is no fetch valid: when the word is not ready the system "
         "must raise mem_wait"),
    ]
    contract_sheet(wb, "Instruction Port", "merlin_core instruction port",
                   f"Source: {MC}:54-56, :158-159, :189. The fetch side has "
                   "no request or valid; it reads every cycle.", rows)


def build_dmem_contract(wb) -> None:
    rows = [
        ("Request", "dmem_req", "1", "out", "merlin_core (MEM)",
         f"A load or store is in MEM, valid, aligned, the core is not halted "
         f"and mem_wait is low ({c(MC, 602)}, {c(MC, 603)}). High for one "
         f"cycle per access in the absence of mem_wait; during mem_wait it "
         f"is low and the same access is presented again when mem_wait "
         f"falls.",
         "dmem_req -> !mem_wait && !halt",
         "the read-enable semantics of the registered read depend on "
         "dmem_req being low during mem_wait (see dmem_rdata)"),
        ("Request", "dmem_addr", "32", "out", "merlin_core (MEM)",
         f"Word address {{alu_y[31:2], 2'b00}} ({c(MC, 604)}). Driven every "
         f"cycle; meaningful only while dmem_req is high.",
         "dmem_addr[1:0] == 0", ""),
        ("Write", "dmem_wstrb", "4", "out", "merlin_core (MEM)",
         f"Byte-lane strobes of a store: size mask shifted by the byte "
         f"offset ({c(MC, 606)}). 0 for a load. NOT gated by mem_wait: during "
         f"a wait the strobes of the stalled store stay up while dmem_req is "
         f"low.",
         "a write happens only when dmem_req && |dmem_wstrb (the TB model "
         f"gates on both, {c(TBT, 112)})",
         "a memory that writes on |dmem_wstrb alone would write during "
         "mem_wait; the contract is dmem_req AND the strobes"),
        ("Write", "dmem_wdata", "32", "out", "merlin_core (MEM)",
         f"Store data shifted onto its byte lanes ({c(MC, 605)}): rs2 << "
         f"(8 * offset). Lanes outside dmem_wstrb carry don't-care bits.",
         "dmem_wdata lanes under dmem_wstrb equal the stored bytes", ""),
        ("Read", "dmem_rdata", "32", "in", "data memory",
         f"Registered read: the word at the dmem_addr presented with "
         f"dmem_req in cycle t, valid from cycle t+1 (the load is then in WB) "
         f"and HELD while dmem_req is low ({c(TBT, 124)}). WB aligns and "
         f"extends it ({c(MC, 655)}).",
         "dmem_rdata(t) == mem[dmem_addr(t')] where t' is the last cycle "
         "before t with dmem_req = 1",
         "a load parked in WB by mem_wait keeps its data only because the "
         "next access is not issued during the wait "
         "(test_merlin_core_regression mem_wait_in_wb)"),
        ("Hold", "mem_wait", "1", "in", "memory system",
         f"Global hold. While high: the PC holds ({c(MC, 164)}), all four "
         f"pipeline registers and the forwarding-select register hold "
         f"({c(MC, 195)}, {c(MC, 315)}, {c(MC, 400)}), every flush is "
         f"suppressed ({c(MC, 414)}-{c(MC, 418)}), dmem_req is low, the "
         f"register write and rvfi_valid are low, and halt_now cannot fire "
         f"({c(MC, 677)}).",
         "no architectural state changes in a cycle with mem_wait = 1",
         "combinational input: it reaches pc_d and imem_addr_next in the "
         "same cycle"),
    ]
    contract_sheet(wb, "Data Port", "merlin_core data port and mem_wait",
                   f"Source: {MC}:57-61, :602-607, :647-665. Registered-read "
                   "contract: address in MEM, data in WB.", rows)


def build_halt_contract(wb) -> None:
    rows = [
        ("Halt", "halt", "1", "out", "merlin_core (WB)",
         f"halt_q | halt_now ({c(MC, 691)}): high from the cycle the halting "
         f"instruction is in WB (combinational, halt_now) and forever after "
         f"(halt_q) until reset. While high the PC is frozen, nothing younger "
         f"writes a register or memory, and no further RVFI beat is "
         f"emitted.",
         "halt rises exactly in the cycle of the rvfi_trap beat and never "
         "falls",
         ""),
        ("Halt", "halt_cause", "4", "out", "merlin_core (WB)",
         f"HALT_* code of the halting instruction ({c(MC, 692)}): "
         f"ECALL 1, EBREAK 2, IALIGN 3, LALIGN 4, SALIGN 5, ILL 0xF. A "
         f"cause raised in EX (IALIGN, LALIGN, SALIGN) is ORed into the "
         f"decode cause ({c(MC, 565)}); one instruction carries at most one "
         f"nonzero cause in practice.",
         "halt_cause is constant while halt is high (EXPECTED; see the next "
         "column)",
         f"SUSPECTED DEFECT (found by this workbook, reproduced in "
         f"simulation 2026-11-29): MEM/WB is never flushed ({c(MC, 635)}) "
         f"and halt_now is not gated by halt_q ({c(MC, 677)}), so the "
         f"instruction that was in MEM when the halt was taken reaches WB "
         f"with valid = 1 one cycle later; if it has its own halt cause "
         f"(an ebreak, or the all-zero word that decodes illegal) halt_now "
         f"fires again and halt_cause_q is reloaded ({c(MC, 684)}, "
         f"{c(MC, 686)}). Program ecall; ebreak: halt_cause reads 1 for two "
         f"cycles, then 2. rvfi_trap also pulses with rvfi_valid = 0."),
    ]
    contract_sheet(wb, "Halt", "merlin_core halt outputs",
                   f"Source: {MC}:674-692. The halt contract is kestrel's.",
                   rows)


def build_rvfi_contract(wb) -> None:
    rows = [
        ("Retire", "rvfi_valid", "1", "out", "WB",
         f"w_aresetn & mem_wb_q.valid & ~halt_q & ~mem_wait ({c(MC, 720)}). "
         f"At most one beat per cycle, in program order. The halting "
         f"instruction's own beat is valid (halt_q is still 0 that cycle).",
         "rvfi_valid -> !mem_wait", ""),
        ("Retire", "rvfi_order", "64", "out", "retire_count",
         f"Index of the beat ({c(MC, 721)}); increments after each valid "
         f"beat.", "orders are 0,1,2,... with no gaps", ""),
        ("Retire", "rvfi_pc_rdata / rvfi_pc_wdata / rvfi_insn", "32", "out",
         "MEM/WB payload",
         f"PC, next PC (ex_next_pc: target if taken else pc + 4) and the "
         f"instruction word ({c(MC, 723)}).",
         "pc_rdata of beat n+1 == pc_wdata of beat n", ""),
        ("Retire", "rvfi_trap", "1", "out", "halt_now",
         f"halt_now ({c(MC, 725)}): the halting instruction's beat.",
         "rvfi_trap -> rvfi_valid (EXPECTED)",
         "violated for one cycle after a halt when the next instruction also "
         "carries a halt cause (see the Halt sheet)"),
        ("Sources", "rvfi_rs1/rs2_addr, _rdata", "5/32", "out", "WB",
         f"The field and the forwarded operand value if the format reads that "
         f"register, else 0 and 0 ({c(MC, 735)}, {c(MC, 737)}).",
         "an unread field reports addr 0, data 0",
         "merlin-rv32i ISSUE-001: the operand carried for an unread field "
         "can be a stale forward"),
        ("Dest", "rvfi_rd_addr / rvfi_rd_wdata", "5/32", "out", "WB",
         f"rd and the written value when rd_wen, rd != 0 and not halting, "
         f"else 0 ({c(MC, 719)}, {c(MC, 739)}).",
         "a trap beat reports rd 0", ""),
        ("Memory", "rvfi_mem_addr/rmask/wmask/rdata/wdata", "32/4/4/32/32",
         "out", "WB",
         f"RISCV_FORMAL_ALIGNED_MEM convention: word address, lane masks and "
         f"lane-positioned data, only for an aligned load or store with no "
         f"halt cause ({c(MC, 759)}, {c(MC, 763)}, {c(MC, 768)}).",
         "a misaligned access reports no memory operation", ""),
    ]
    contract_sheet(wb, "RVFI", "merlin_core RVFI retire channel",
                   f"Source: {MC}:712-772; field semantics: vendor/"
                   "riscv-formal/docs/rvfi.md.", rows)


def build_pipe_reg_contract(wb) -> None:
    rows = [
        ("Pipeline reg", "stall", "1", "in", "merlin_core",
         f"Hold: the payload and the control fields keep their value "
         f"({c(IFID, 56)}). IF/ID stalls on stall_ifid | mem_wait "
         f"({c(MC, 195)}); ID/EX, EX/MEM and MEM/WB on mem_wait only.",
         "flush wins over stall for the control fields", ""),
        ("Pipeline reg", "flush", "1", "in", "merlin_core",
         f"Clears the control fields to the bubble value (valid = 0 and the "
         f"listed control bits) ({c(IFID, 65)}, {c(IDEX, 83)}, "
         f"{c(EXMEM, 79)}, {c(MEMWB, 73)}). The payload still captures "
         f"d_i (no flush clear).",
         "a flushed record has valid = 0; every consumer gates on valid or a "
         "cleared control field",
         f"MEM/WB is wired flush = 0 ({c(MC, 635)})"),
        ("Pipeline reg", "q_o payload", "struct", "out", "pipeline reg",
         "No reset, no flush clear: a bubble carries a stale payload.",
         "payload fields are read only under valid",
         "common-rv32i ISSUE-001 row 2 (FDCE 811 -> 134)"),
    ]
    contract_sheet(wb, "Pipe Regs", "merlin pipeline-register contract",
                   f"Sources: {IFID}, {IDEX}, {EXMEM}, {MEMWB}.", rows)


# ---------------------------------------------------------------------------
# Decision tables
# ---------------------------------------------------------------------------
def build_fwd_select(wb) -> None:
    terms = [
        ("ex_wen", "exmem_rd_wen = id_ex_q.rd_wen & id_ex_q.valid (producer one ahead)", c(MC, 365)),
        ("ex_nz", "exmem_rd_addr != 5'd0", c(HZ, 90)),
        ("ex_hit", "exmem_rd_addr == fwd_rs1_addr", c(HZ, 90)),
        ("wb_wen", "memwb_rd_wen = ex_mem_q.rd_wen & ex_mem_q.valid (producer two ahead)", c(MC, 367)),
        ("wb_nz", "memwb_rd_addr != 5'd0", c(HZ, 92)),
        ("wb_hit", "memwb_rd_addr == fwd_rs1_addr", c(HZ, 92)),
    ]
    inv = [
        ("I1", "ex_hit & wb_hit -> both rd fields equal fwd_rs1_addr, so ex_nz == wb_nz",
         f"{c(HZ, 90)}, {c(HZ, 92)}", "rows with ex_hit = wb_hit = 1 and ex_nz != wb_nz",
         lambda a, b, h, d, e, g: not (h and g) or (b == e)),
    ]

    def fn(ew, en, eh, ww, wn, wh):
        if en and ew and eh:
            return ("FWD_EXMEM",)
        if wn and ww and wh:
            return ("FWD_MEMWB",)
        return ("FWD_IDEX",)
    decision(
        wb, "D fwd select", "Forwarding select fwd_a (fwd_b is the same on rs2)",
        f"{c(HZ, '88-96')}, registered at {c(MC, '393-404')}",
        ["Computed in ID against the instructions now in ID/EX and EX/MEM "
         "(the ones that will be in EX/MEM and MEM/WB when the consumer "
         "reaches EX), registered beside ID/EX as ex_fwd_a / ex_fwd_b; the "
         "register resets and flushes to FWD_IDEX and holds under mem_wait.",
         "DEPENDS ONLY ON these six terms: the priority if/else reads nothing "
         "else. Whether the consumer READS rs1 is deliberately not a term: a "
         "select on an unused operand steers a value nowhere (merlin_hazard "
         "header).",
         f"Encodings: FWD_IDEX 00, FWD_EXMEM 01, FWD_MEMWB 10 ({c(PKG, '35-37')})."],
        terms, inv, ["select"], fn,
        "FWD_EXMEM only in rows with ex_wen = ex_nz = ex_hit = 1 (newest "
        "producer wins); FWD_MEMWB needs the EX/MEM row to fail. A FWD_MEMWB "
        "row with ex_wen = ex_nz = ex_hit = 1 would mean the priority was "
        "reversed.")


def build_load_use(wb) -> None:
    terms = [
        ("id_valid", "if_id_q.valid (NOT read by the RTL; the axis the RTL omits)", c(MC, 387)),
        ("ld", "idex_is_load = id_ex_q.dmem_req & ~id_ex_q.dmem_we & id_ex_q.valid", c(MC, 330)),
        ("rd_nz", "idex_rd_addr != 5'd0", c(HZ, 110)),
        ("u1", "id_rs1_used = f_reads_rs1(id_opcode)", c(MC, 352)),
        ("h1", "idex_rd_addr == id_rs1_addr", c(HZ, 111)),
        ("u2", "id_rs2_used = f_reads_rs2(id_opcode)", c(MC, 353)),
        ("h2", "idex_rd_addr == id_rs2_addr", c(HZ, 112)),
    ]
    inv = [
        ("I1", "id_valid = 0 -> ld = 0. IF/ID only becomes a bubble through "
               "reset or a flush (flush_ifid | halt_now), and every such flush "
               "also flushes ID/EX in the same edge; under halt ID/EX takes "
               "valid = if_id_q.valid & ~halt = 0.",
         f"{c(MC, 414)}, {c(MC, 417)}, {c(MC, 307)}",
         "id_valid = 0 with ld = 1 is ILLEGAL; it licenses the RTL's omission "
         "of if_id_q.valid", lambda v, l, r, u1, h1, u2, h2: v or not l),
        ("I2", "u2 -> u1: every format that reads rs2 (OP, STORE, BRANCH) "
               "also reads rs1", f"{c(MC, 103)}, {c(MC, 109)}",
         "u2 = 1 with u1 = 0 is ILLEGAL",
         lambda v, l, r, u1, h1, u2, h2: u1 or not u2),
    ]

    def fn(v, l, r, u1, h1, u2, h2):
        return (int(l and r and ((u1 and h1) or (u2 and h2))),)
    decision(
        wb, "D load-use", "Load-use stall stall_lu",
        f"{c(HZ, '109-112')} via {c(MC, 371)}",
        ["A load in EX whose rd matches a register the ID instruction reads "
         "holds IF and ID one cycle and puts a bubble in ID/EX "
         "(id_ex_flush_eff includes stall_ifid).",
         "DEPENDS ONLY ON ld, rd_nz, u1, h1, u2, h2. id_valid is carried as "
         "the term a correct version might consult; I1 shows the RTL does "
         "not need it.",
         "merlin-rv32i ISSUE-001 (closed 2026-11-28) added u1/u2: before it, "
         "the raw fields of LUI, AUIPC, JAL and an I-type's rs2 field stalled "
         "for nothing."],
        terms, inv, ["stall_lu"], fn,
        "stall_lu = 1 only with ld = rd_nz = 1 and a (used, hit) pair; every "
        "row with id_valid = 0 and ld = 1 must be ILLEGAL (I1). A legal "
        "stall row with u1 = u2 = 0 would mean the ISSUE-001 qualifier was "
        "dropped.",
        rtl_sops={"stall_lu": "ld & rd_nz & u1 & h1 | ld & rd_nz & u2 & h2"})


def build_load_branch(wb) -> None:
    terms = [
        ("id_valid", "if_id_q.valid", c(MC, 387)),
        ("exld", "exmem_is_load = ex_mem_q.dmem_req & ~ex_mem_q.dmem_we & ex_mem_q.valid", c(MC, 386)),
        ("br", "id_branch (rv32i_decode.branch on the ID instruction)", c(MC, 388)),
        ("jr", "id_jalr (rv32i_decode.jalr)", c(MC, 388)),
        ("fa_wb", "id_fwd_a == FWD_MEMWB", c(MC, 388)),
        ("fb_wb", "id_fwd_b == FWD_MEMWB", c(MC, 389)),
    ]
    inv = [
        ("I1", "br and jr are never both 1: decode sets branch only for "
               "OPCODE_BRANCH and jalr only for OPCODE_JALR",
         "rv32i_decode.sv casez rows", "br = jr = 1 is ILLEGAL",
         lambda v, l, b, j, a, bb: not (b and j)),
        ("I2", "fa_wb or fb_wb -> exld's record is the MEM/WB producer that "
               "fwd matched, which needs memwb_rd_wen = ex_mem_q.rd_wen & "
               "ex_mem_q.valid; a valid record in EX/MEM is a prerequisite "
               "of exld too, but a non-load producer also gives fa_wb, so "
               "this is an independence note only",
         c(MC, 367), "(independent) no row excluded by I2",
         lambda v, l, b, j, a, bb: True),
    ]
    # I2 is an independence note; keep it out of the checked set.
    inv = [inv[0]]

    def fn(v, l, b, j, a, bb):
        return (int(v and l and (((b or j) and a) or (b and bb))),)
    decision(
        wb, "D load-to-branch", "Load-to-branch stall stall_ldbr",
        c(MC, "387-389"),
        ["The branch compare and the JALR target read br_rs1 / br_rs2, whose "
         "MEM/WB arm is mem_wb_q.alu_y, never load data (merlin-rv32i "
         "TASK-004). A branch (rs1 or rs2) or JALR (rs1) whose source would "
         "come from MEM/WB while the producer in EX/MEM is a load waits one "
         "cycle and then reads the load value through the WB-to-ID bypass.",
         "DEPENDS ONLY ON these six terms. JALR's rs2 field is immediate "
         "bits, which is why fb_wb pairs with br only."],
        terms, inv, ["stall_ldbr"], fn,
        "stall_ldbr = 1 needs id_valid = exld = 1. A stall row with jr = 1 "
        "and fa_wb = 0 would mean JALR was wrongly made to wait on rs2.",
        rtl_sops={"stall_ldbr":
                  "id_valid & exld & br & fa_wb | id_valid & exld & jr & fa_wb"
                  " | id_valid & exld & br & fb_wb"})


def build_flush(wb) -> None:
    terms = [
        ("ex_flush", "ex_taken = id_ex_q.valid & (jump | jalr | branch_taken); flush_ifid = flush_idex = ex_flush", f"{c(MC, 508)}, {c(HZ, 115)}"),
        ("stall_ifid", "stall_lu | stall_ldbr", c(MC, 390)),
        ("halt_now", "mem_wb_q.valid & (halt_cause != HALT_NONE) & ~mem_wait", c(MC, 677)),
        ("mem_wait", "port", c(MC, 53)),
    ]
    inv = [
        ("I1", "halt_now -> !mem_wait (halt_now carries ~mem_wait)",
         c(MC, 677), "halt_now = mem_wait = 1 is ILLEGAL",
         lambda f, s, h, w: not (h and w)),
    ]

    def fn(f, s, h, w):
        ifid = int((f or h) and not w)
        idex = int((f or s or h) and not w)
        exm = int(h and not w)
        return (ifid, idex, exm)
    decision(
        wb, "D flush", "Effective flushes of IF/ID, ID/EX and EX/MEM",
        c(MC, "414-418"),
        ["MEM/WB is never flushed (flush = 1'b0, merlin_core.sv:635). Flush "
         "wins over stall inside each register.",
         "DEPENDS ONLY ON these four terms."],
        terms, inv, ["if_id_flush_eff", "id_ex_flush_eff", "ex_mem_flush_eff"],
        fn,
        "every output is 0 in every mem_wait = 1 row; stall_ifid flushes only "
        "ID/EX (it is the load-use / load-to-branch bubble).",
        rtl_sops={
            "if_id_flush_eff": "ex_flush & !mem_wait | halt_now & !mem_wait",
            "id_ex_flush_eff": "ex_flush & !mem_wait | stall_ifid & !mem_wait | halt_now & !mem_wait",
            "ex_mem_flush_eff": "halt_now & !mem_wait",
        },
        verdict_notes={o: "RTL is bigger: the ~mem_wait on the halt_now "
                          "term is redundant, halt_now already carries "
                          "~mem_wait (I1). Harmless; it keeps every flush "
                          "line visibly gated by mem_wait."
                       for o in ("if_id_flush_eff", "id_ex_flush_eff",
                                 "ex_mem_flush_eff")})


def build_pc_mux(wb) -> None:
    terms = [
        ("halt", "halt_q | halt_now", c(MC, 691)),
        ("mem_wait", "port", c(MC, 164)),
        ("ex_flush", "ex_taken", c(MC, 509)),
        ("stall_ifid", "stall_lu | stall_ldbr", c(MC, 390)),
    ]

    def fn(h, w, f, s):
        if h:
            return ("pc (halt)",)
        if w:
            return ("pc (mem_wait)",)
        if f:
            return ("ex_target",)
        if s:
            return ("pc (interlock)",)
        return ("pc + 4",)
    decision(
        wb, "D pc mux", "Next PC pc_d (priority mux)", c(MC, "161-173"),
        ["imem_addr_next = w_aresetn ? pc_d : RESET_ADDR (merlin_core.sv:159). "
         "Predict-not-taken: the only redirect is EX's.",
         "DEPENDS ONLY ON these four terms."],
        terms, [], ["pc_d"], fn,
        "halt beats everything; a redirect beats an interlock (the stalled "
         "instruction in ID is on the wrong path and is flushed the same "
         "edge).")


def build_halt(wb) -> None:
    terms = [
        ("halt_q", "the holding bit (set by halt_now, cleared only by reset)", c(MC, 684)),
        ("mw_valid", "mem_wb_q.valid", c(MC, 677)),
        ("mw_cause", "mem_wb_q.halt_cause != HALT_NONE", c(MC, 677)),
        ("mem_wait", "port", c(MC, 677)),
    ]

    def fn(q, v, cz, w):
        hn = int(v and cz and not w)
        reload = "reload from MEM/WB" if hn else ("hold" if q else "-")
        cause = ("halt_cause_q" if q else ("mem_wb_q.halt_cause" if hn else "HALT_NONE"))
        valid = int(v and not q and not w)
        verdict = "DEFECT" if (q and hn) else "ok"
        return (hn, int(q or hn), cause, reload, valid, verdict)
    decision(
        wb, "D halt", "Halt detection, cause register and retire gate",
        c(MC, "677-692, 720, 725"),
        ["halt_now = mem_wb_q.valid & (halt_cause != NONE) & ~mem_wait; "
         "halt = halt_q | halt_now; rvfi_trap = halt_now; rvfi_valid = "
         "w_aresetn & mem_wb_q.valid & ~halt_q & ~mem_wait.",
         "halt_q is the axis a correct halt_now would consult. Rows with "
         "halt_q = 1, mw_valid = 1 ARE reachable: MEM/WB is never flushed "
         "(merlin_core.sv:635), so the instruction that was in MEM when the "
         "halt was taken arrives in WB valid one cycle later.",
         "No invariant excludes any row: all sixteen combinations occur."],
        terms, [], ["halt_now", "halt", "halt_cause src", "halt_cause_q",
                    "rvfi_valid", "verdict"], fn,
        "rows marked DEFECT (halt_q = 1, mw_valid = 1, mw_cause = 1, "
        "mem_wait = 0) reload halt_cause_q from a younger instruction and "
        "raise rvfi_trap with rvfi_valid = 0. Reproduced: ecall; ebreak "
        "reads halt_cause 1, then 2. Expected fix: gate halt_now (or the "
        "halt_cause_q load) with ~halt_q, or flush MEM/WB on halt_now.",
        rtl_sops={"halt_now": "mw_valid & mw_cause & !mem_wait"})


def build_wb_select(wb) -> None:
    terms = [
        ("csr_stub", "mem_wb_q.csr_stub", c(MC, 670)),
        ("rd_zero", "wb_rd_addr == 5'd0", c(MC, 670)),
        ("is_load", "mem_wb_q.wb_sel == WB_LOAD", c(MC, 671)),
    ]
    inv = [
        ("I1", "csr_stub -> wb_sel != WB_LOAD: csr_stub is set only for the "
               "SYSTEM CSR class, WB_LOAD only for OPCODE_LOAD",
         f"{c(DEC, 232)}, {c(MC, 296)}", "csr_stub = is_load = 1 is ILLEGAL",
         lambda s, z, ld: not (s and ld)),
    ]

    def fn(s, z, ld):
        if s or z:
            return ("32'd0",)
        return ("wb_load_data" if ld else "mem_wb_q.alu_y",)
    decision(
        wb, "D wb select", "Writeback value wb_rd_wdata", c(MC, "670-672"),
        ["The WB select is load-or-not: EX already put a jump's link "
         "(pc + 4) and LUI's immediate into alu_y (merlin_core.sv:554, "
         ":445), and the CSR stub's alu_y is 0 (:463). wb_sel's WB_LINK and "
         "WB_LUI codes are still assigned in ID (:296-299) but no longer "
         "read in WB.",
         "DEPENDS ONLY ON these three terms. wb_rd_wdata also feeds the "
         "EX operand forward (FWD_MEMWB) and the WB-to-ID bypass."],
        terms, inv, ["wb_rd_wdata"], fn,
        "every row with csr_stub = 1 or rd_zero = 1 is 32'd0; wb_load_data "
        "appears only with is_load = 1.")


def build_rd_wen(wb) -> None:
    terms = [
        ("rst", "~w_aresetn (in reset)", c(MC, 697)),
        ("rd_wen", "mem_wb_q.rd_wen", c(MC, 698)),
        ("valid", "mem_wb_q.valid", c(MC, 698)),
        ("mem_wait", "port", c(MC, 699)),
        ("halt", "halt_q | halt_now", c(MC, 699)),
    ]
    inv = [
        ("I1", "in reset the MEM/WB control fields are 0 (async reset "
               "through the same w_aresetn)", c(MEMWB, 73),
         "rst = 1 with rd_wen or valid = 1 is ILLEGAL",
         lambda r, w, v, m, h: not (r and (w or v))),
    ]

    def fn(r, w, v, m, h):
        return (int(r or (w and v and not m and not h)),)
    decision(
        wb, "D rd write", "Register-file write enable wb_rd_wen_eff",
        c(MC, "696-699"),
        ["In reset the write port writes 0 to x0 every cycle (the regfile "
         "has no reset). Out of reset a valid record with rd_wen writes "
         "unless held or halted; the halting instruction itself does not "
         "write (halt includes halt_now).",
         "DEPENDS ONLY ON these five terms."],
        terms, inv, ["wb_rd_wen_eff"], fn,
        "no write with mem_wait = 1 or halt = 1 out of reset.",
        rtl_sops={"wb_rd_wen_eff":
                  "rst | rd_wen & valid & !mem_wait & !halt"})


def build_store_strobe(wb) -> None:
    terms = [
        ("ok_we", "ex_mem_q.dmem_we & mem_ls_ok", c(MC, 606)),
        ("f1", "ex_mem_q.funct3[1]", c(MC, 595)),
        ("f0", "ex_mem_q.funct3[0]", c(MC, 595)),
        ("o1", "mem_ls_offset[1] = ex_mem_q.alu_y[1]", c(MC, 592)),
        ("o0", "mem_ls_offset[0] = ex_mem_q.alu_y[0]", c(MC, 592)),
    ]
    inv = [
        ("I1", "ok_we -> funct3[1:0] != 2'b11: decode issues no store with "
               "funct3 011 (illegal, dmem_req = 0)",
         "rv32i_decode.sv store rows", "ok_we = 1 with f1 = f0 = 1 is ILLEGAL",
         lambda w, f1, f0, o1, o0: not (w and f1 and f0)),
        ("I2", "ok_we -> aligned: mem_ls_ok carries ~ls_misalign, computed "
               "in EX from the same low address bits (half: o0 = 0, word: "
               "o1 = o0 = 0)", f"{c(MC, 602)}, {c(MC, 537)}",
         "misaligned half / word rows with ok_we = 1 are ILLEGAL",
         lambda w, f1, f0, o1, o0: not w or (
             (not f1 and not f0) or (not f1 and f0 and not o0) or
             (f1 and not f0 and not o1 and not o0) or (f1 and f0))),
    ]

    def fn(w, f1, f0, o1, o0):
        if not w:
            return ("4'b0000",)
        size = 0b0001 if (f1, f0) == (0, 0) else (0b0011 if (f1, f0) == (0, 1) else 0b1111)
        off = o1 * 2 + o0
        return (f"4'b{(size << off) & 0xF:04b}",)
    decision(
        wb, "D store strobes", "Store byte strobes dmem_wstrb",
        c(MC, "594-607"),
        ["Size mask by funct3[1:0] (byte 0001, half 0011, else 1111), "
         "shifted left by the byte offset. dmem_wdata is shifted by "
         "8 * offset to match (merlin_core.sv:605).",
         "DEPENDS ONLY ON these five terms (funct3[2] is the load sign "
         "bit and does not reach the strobe)."],
        terms, inv, ["dmem_wstrb"], fn,
        "every legal ok_we = 1 row has a contiguous, naturally aligned lane "
        "group: byte 0001/0010/0100/1000, half 0011/1100, word 1111.")


def build_ls_misalign(wb) -> None:
    terms = [
        ("active", "ls_active = id_ex_q.dmem_req & id_ex_q.valid", c(MC, 534)),
        ("f1", "id_ex_q.funct3[1]", c(MC, 538)),
        ("f0", "id_ex_q.funct3[0]", c(MC, 537)),
        ("o1", "ls_offset[1] = (ex_rs1_fwd[1:0] + imm[1:0])[1]", c(MC, 535)),
        ("o0", "ls_offset[0]", c(MC, 535)),
    ]
    inv = [
        ("I1", "active -> funct3[1:0] != 2'b11 (no RV32I load or store "
               "has it; decode sets dmem_req only on legal rows)",
         "rv32i_decode.sv load/store rows", "active = 1, f1 = f0 = 1 is ILLEGAL",
         lambda a, f1, f0, o1, o0: not (a and f1 and f0)),
    ]

    def fn(a, f1, f0, o1, o0):
        if not a:
            return (0,)
        if (f1, f0) == (0, 1):
            return (int(o0),)
        if (f1, f0) == (1, 0):
            return (int(o1 or o0),)
        return (0,)
    decision(
        wb, "D ls misalign", "Load/store misalign ls_misalign",
        c(MC, "534-539"),
        ["Computed off a 2-bit adder on the low operand bits, not the 32-bit "
         "ALU sum, so it does not wait for the carry chain. A misaligned "
         "access raises HALT_LALIGN or HALT_SALIGN (merlin_core.sv:565) and "
         "never reaches the memory (mem_ls_ok carries ~ls_misalign).",
         "DEPENDS ONLY ON these five terms."],
        terms, inv, ["ls_misalign"], fn,
        "byte rows are never misaligned; half rows follow o0; word rows "
        "follow o1 | o0.",
        rtl_sops={"ls_misalign":
                  "active & !f1 & f0 & o0 | active & f1 & !f0 & o1 | "
                  "active & f1 & !f0 & o0"},
        verdict_notes={"ls_misalign": "RTL is bigger: the !f1 / !f0 "
                       "literals are redundant under I1 (funct3[1:0] = 11 "
                       "never reaches an active access). They come from the "
                       "RTL's priority-mux form; harmless."})


FIXED_TIME = (2026, 1, 1, 0, 0, 0)


def save_stable(wb, path: str) -> None:
    """Save so that an unchanged workbook is byte-identical on every run.

    openpyxl stamps the wall clock into docProps/core.xml and into every zip
    entry's header; both are pinned here (the handbook's idempotence gate).
    """
    import datetime
    import io
    import re
    import zipfile

    fixed = datetime.datetime(*FIXED_TIME)
    wb.properties.created = fixed
    wb.properties.modified = fixed
    wb.properties.creator = "gen_merlin_contracts_kmaps.py"
    buf = io.BytesIO()
    wb.save(buf)
    src = zipfile.ZipFile(io.BytesIO(buf.getvalue()))
    out = io.BytesIO()
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as dst:
        for info in src.infolist():
            data = src.read(info.filename)
            if info.filename == "docProps/core.xml":
                data = re.sub(rb"(<dcterms:(?:created|modified)[^>]*>)[^<]*",
                              rb"\g<1>2026-01-01T00:00:00Z", data)
            zi = zipfile.ZipInfo(info.filename, date_time=FIXED_TIME)
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = 0o600 << 16
            dst.writestr(zi, data)
    with open(path, "wb") as f:
        f.write(out.getvalue())


def main() -> None:
    verify_citations(CITES, REPO)
    wb = openpyxl.Workbook()
    del wb[wb.sheetnames[0]]

    build_clock_reset_contract(wb)
    build_imem_contract(wb)
    build_dmem_contract(wb)
    build_halt_contract(wb)
    build_rvfi_contract(wb)
    build_pipe_reg_contract(wb)

    build_fwd_select(wb)
    build_load_use(wb)
    build_load_branch(wb)
    build_flush(wb)
    build_pc_mux(wb)
    build_halt(wb)
    build_wb_select(wb)
    build_rd_wen(wb)
    build_store_strobe(wb)
    build_ls_misalign(wb)

    save_stable(wb, XLSX)
    print(f"wrote {XLSX}")
    for name in wb.sheetnames:
        print(" ", name)


if __name__ == "__main__":
    main()
