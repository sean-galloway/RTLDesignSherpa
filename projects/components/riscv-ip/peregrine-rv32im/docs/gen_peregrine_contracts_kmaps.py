#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: gen_peregrine_contracts_kmaps
# Purpose: Generate peregrine_signal_contracts.xlsx: contract sheets for the
#          peregrine_core / peregrine_top interfaces and three-part decision
#          tables (terms, invariants, table) for peregrine's own control logic.
#
# Method: vault/handbook/design/signal-contracts-and-kmaps.md.
# Scope: peregrine-owned logic only (peregrine_core, peregrine_top,
#        peregrine_hazard).  The common-rv32i rv32_* blocks get their own
#        workbook in common-rv32i.
#
# Every decision table is COMPUTED from a Python mirror of the RTL expression
# quoted beside it, and every quote is registered in CITES (file, line,
# verbatim snippet) and checked by kmaps.citations.verify_citations before
# anything is written: a moved or edited line fails the run.  Rows an
# invariant forbids are ILLEGAL and name the invariant; every invariant must
# exclude something and not everything, or the run fails.  Rows are merged
# only where the outcome is computed identical for both values of a term
# (an 'x' is a checked don't-care, never an assumption).  For every boolean
# output the minimal SOP is derived by Quine-McCluskey (ILLEGAL rows as
# don't-cares) and compared with the RTL as written.
#
# The xlsx is a build artifact: two runs write byte-identical files (fixed
# document properties and zip timestamps).  Never hand-edit it.
#
# Usage (after `source env_python`):
#     python3 projects/components/riscv-ip/peregrine-rv32im/docs/gen_peregrine_contracts_kmaps.py

import datetime
import io
import itertools
import os
import re
import sys
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
XLSX = os.path.join(HERE, "peregrine_signal_contracts.xlsx")
REPO = os.path.abspath(os.path.join(HERE, *([".."] * 5)))
sys.path.insert(0, os.path.join(REPO, "bin"))

import openpyxl  # noqa: E402
from openpyxl.styles import Font  # noqa: E402

from kmaps.citations import verify_citations  # noqa: E402
from kmaps.minimize import norm_sop, qm_minimize, sop_str  # noqa: E402
from kmaps.writer import contract_sheet, new_kmap_sheet  # noqa: E402

PER = "projects/components/riscv-ip/peregrine-rv32im"
CORE = f"{PER}/rtl/top/peregrine_core.sv"
TOP = f"{PER}/rtl/top/peregrine_top.sv"
HAZ = f"{PER}/rtl/fub/peregrine_hazard.sv"
MDU = "projects/components/riscv-ip/common-rv32i/rtl/fub/rv32_mdu.sv"
DEC = "projects/components/riscv-ip/common-rv32i/rtl/fub/rv32i_decode.sv"
TRK = "vault/tracking/projects/components/riscv-ip/peregrine-rv32im/task/closed"

FIXED_TIME = datetime.datetime(2026, 1, 1, 0, 0, 0)

# ---------------------------------------------------------------------------
# Citation registry.  C() records (path, line, verbatim snippet) and returns
# the "file:line" text the sheets print, so a sheet cannot cite a line the
# gate does not check.
# ---------------------------------------------------------------------------
CITES = []


def C(path, line, snippet):
    CITES.append((path, line, snippet))
    return f"{os.path.basename(path)}:{line}"


# ---------------------------------------------------------------------------
# The three-part decision table
# ---------------------------------------------------------------------------
def _merge(rows, n):
    """Merge rows that differ in one concrete term and have the same status."""
    rows = set(rows)
    changed = True
    while changed:
        changed = False
        for i in reversed(range(n)):
            groups = {}
            for bits, status in rows:
                key = (bits[:i] + bits[i + 1:], status)
                groups.setdefault(key, set()).add(bits[i])
            new = set()
            for (rest, status), vals in groups.items():
                if 0 in vals and 1 in vals:
                    new.add((rest[:i] + ("x",) + rest[i:], status))
                    vals = vals - {0, 1}
                    changed = True
                for v in vals:
                    new.add((rest[:i] + (v,) + rest[i:], status))
            rows = new
    order = {0: 0, 1: 1, "x": 2}
    return sorted(rows, key=lambda r: tuple(order[b] for b in r[0]))


def decision(km, title, src, terms, invariants, outputs, fn, check,
             rtl=None, note=""):
    """terms: [(name, verbatim definition, cite)];
    invariants: [(id, text, cite, reachable(*bits) or None, consequence)];
    outputs: [name]; fn(*bits) -> tuple of outputs (0/1 or a short string);
    rtl: {output: RTL written as an SOP over the term names}."""
    n = len(terms)
    names = [t[0] for t in terms]
    km.table(f"{title}: TERMS", src, ["term", "definition (verbatim RTL)", "cite"],
             [list(t) for t in terms],
             note="Rows of the decision table are ordered by these terms, left "
                  "to right, 0 then 1 then x.")
    space = list(itertools.product((0, 1), repeat=n))
    inv_rows = []
    for iid, text, cite, pred, conseq in invariants:
        if pred is None:
            inv_rows.append((iid, text, cite, "none (independence note)", conseq))
            continue
        excl = [b for b in space if not pred(*b)]
        if not excl:
            raise SystemExit(f"INVARIANT EXCLUDES NOTHING: {title} {iid}")
        if len(excl) == len(space):
            raise SystemExit(f"INVARIANT EXCLUDES EVERYTHING: {title} {iid}")
        inv_rows.append((iid, text, cite, f"excludes {len(excl)} of {len(space)}", conseq))
    if inv_rows:
        km.table(f"{title}: INVARIANTS", src,
                 ["#", "invariant", "cite", "checked", "consequence for the table"],
                 inv_rows)
    else:
        km.table(f"{title}: INVARIANTS", src, ["#", "invariant"],
                 [("-", "none: every combination of the terms is reachable, so "
                        "no row is ILLEGAL")])
    rows, ones, dcs = [], {o: [] for o in outputs}, []
    for idx, bits in enumerate(space):
        bad = [iv[0] for iv in invariants if iv[3] is not None and not iv[3](*bits)]
        if bad:
            rows.append((bits, ("ILLEGAL " + ",".join(bad),)))
            dcs.append(idx)
            continue
        out = fn(*bits)
        if len(out) != len(outputs):
            raise SystemExit(f"{title}: fn returned {len(out)} outputs")
        rows.append((bits, ("legal",) + tuple(str(v) for v in out)))
        for o, v in zip(outputs, out):
            if v in (1, True):
                ones[o].append(idx)
    merged = _merge(rows, n)
    trows = []
    for k, (bits, status) in enumerate(merged):
        legal = status[0] == "legal"
        outs = list(status[1:]) if legal else ["-"] * len(outputs)
        trows.append([k] + [str(b) for b in bits] + [status[0]] + outs)
    km.table(f"{title}: DECISION TABLE", src, ["#"] + names + ["verdict"] + outputs,
             trows, note=f"CHECK BY INSPECTION: {check}" + (f"  {note}" if note else ""))
    # Derived minimal cover per boolean output, against the RTL as written.
    ws = km.ws
    for o in outputs:
        vals = {str(v) for _b, st in rows if st[0] == "legal"
                for v in [st[1 + outputs.index(o)]]}
        if not vals <= {"0", "1"}:
            continue
        derived = sop_str(qm_minimize(n, ones[o], dcs), names)
        c = ws.cell(km.row, 1, f"{o}: DERIVED MINIMAL SOP: {derived}")
        c.font = Font(name="Consolas", size=10)
        km.row += 1
        if rtl and o in rtl:
            same = norm_sop(rtl[o]) == norm_sop(derived)
            ws.cell(km.row, 1, f"{o}: RTL AS WRITTEN:      {rtl[o]}").font = Font(
                name="Consolas", size=10)
            km.row += 1
            verdict = ("IDENTICAL -- the RTL is minimal over these terms" if same else
                       "DIFFERS -- see the note above for which invariant or "
                       "redundant term accounts for it")
            ws.cell(km.row, 1, f"{o}: VERDICT: {verdict}").font = Font(
                bold=True, color=("006100" if same else "9C0006"))
            km.row += 1
    km.row += 2
    return {o: sop_str(qm_minimize(n, ones[o], dcs), names) for o in outputs}


# ---------------------------------------------------------------------------
# Contract sheets
# ---------------------------------------------------------------------------
def build_core_fetch(wb):
    rows = [
        ("Fetch", "imem_addr", "32", "out", "peregrine_core (pc flop)",
         "The PC of the instruction being fetched; changes only at an edge where "
         "mem_wait is low.",
         "imem_rdata must be the word at imem_addr in every cycle "
         "(combinational read, or a registered read at last cycle's imem_addr_next)",
         C(CORE, 153, "output logic [31:0] imem_addr,")),
        ("Fetch", "imem_addr_next", "32", "out", "peregrine_core (pc_d)",
         "The value the PC takes at the coming edge; RESET_ADDR during reset, so "
         "a registered-read memory presents the reset word on the first cycle.",
         "imem_addr_next == pc_d (mem_wait ? pc : pc_d_nw) out of reset",
         C(CORE, 278, "assign imem_addr_next    = w_aresetn ? pc_d    : RESET_ADDR;")),
        ("Fetch", "imem_addr_next_nw", "32", "out", "peregrine_core (pc_d_nw)",
         "The next PC as if mem_wait were low. A memory that takes mem_wait as its "
         "read enable addresses itself with this, keeping mem_wait off the address "
         "(the I$ does).",
         "a held core keeps its PC, so the enable-gated read holds the PC's word",
         C(CORE, 279, "assign imem_addr_next_nw = w_aresetn ? pc_d_nw : RESET_ADDR;")
         + "; TASK-001 stage 7 (mem_wait was the late signal)"),
        ("Fetch", "imem_rdata", "32", "in", "memory / rv32_icache",
         "The instruction word at imem_addr this cycle. Ignored (replaced by 0) when "
         "imem_fault is high at CACHE_EN=1.",
         "insn into IF/ID = w_ifault ? 0 : imem_rdata",
         C(CORE, 317, "assign if_id_d.insn        = w_ifault ? 32'd0 : imem_rdata;")),
        ("Fetch", "imem_fault", "1", "in", "rv32_icache (fetch_fault)",
         "CACHE_EN=1: the fetch at imem_addr faulted (its line refill was answered "
         "SLVERR / DECERR). Becomes EXC_IFAULT in ID and traps at MEM, mcause 1, "
         "mtval = PC. Tie 0 at CACHE_EN=0 (gated by CACHE_EN).",
         "w_ifault = CACHE_EN & imem_fault",
         C(CORE, 315, "assign w_ifault            = CACHE_EN & imem_fault;") + ", "
         + C(CORE, 436, "assign id_ex_d.exc_cause     = if_id_q.ifault ? EXC_IFAULT : id_exc_cause;")
         + "; TASK-005"),
        ("Hold", "mem_wait", "1", "in", "memory / peregrine_top",
         "1: memories not ready; no state element in the core updates. Every "
         "state-changing event is qualified by ~mem_wait and replays when it drops.",
         "pc_d = mem_wait ? pc : pc_d_nw; every pipeline register stalls on it",
         C(CORE, 297, "assign pc_d = mem_wait ? pc : pc_d_nw;") + ", "
         + C(CORE, 152, "input  logic        mem_wait,")
         + "; the predictor wrote on every mem_wait cycle until the write rule "
           "(mutant caught only under random mem_wait streams, TASK-001 stage 3)"),
    ]
    contract_sheet(wb, "C core fetch", "peregrine_core instruction-fetch contract",
                   "The registered-read fetch port and the global hold (merlin's "
                   f"contract, extended for the I$). Source: {CORE}.", rows)


def build_core_data(wb):
    rows = [
        ("Data", "dmem_req", "1", "out", "peregrine_core (MEM)",
         "A load or store committing in MEM this cycle, gated by ~mem_wait. Never "
         "high for an instruction that traps (an exception or a sampled interrupt "
         "suppresses it). The cacheless contract: one cycle per access.",
         "dmem_req = mem_ls_ok & ~mem_wait",
         C(CORE, 1027, "assign mem_ls_ok  = ex_mem_q.dmem_req & ex_mem_q.valid & ~mem_exc & ~mem_irq_lv;")
         + ", " + C(CORE, 1028, "assign dmem_req   = mem_ls_ok & ~mem_wait;")
         + "; TASK-001 stage 1 mutant: an interrupted access still issued (796 "
           "requests vs 773 retired)"),
        ("Data", "dmem_req_pre", "1", "out", "peregrine_core (MEM)",
         "CACHE_EN=1: the MEM access before the mem_wait gate, for a valid/ready "
         "target. Stays high with a stable address until the instruction leaves MEM. "
         "Deliberately NOT gated by wb_fault (75 MHz accept cone); the wrapper "
         "masks it with ~w_dfault.",
         "never drops before its handshake: the irq lock keeps the instruction "
         "uninterruptible in the cycle the hold drops",
         C(CORE, 1029, "assign dmem_req_pre = CACHE_EN & mem_ls_ok;")
         + "; TASK-001 stage 4 irq_lock (161 requests dropped without the lock); TASK-005"),
        ("Data", "dmem_addr", "32", "out", "peregrine_core (EX/MEM flop)",
         "Word address of the access, from the EX/MEM register (a flop, not the ALU).",
         "dmem_addr[1:0] == 0",
         C(CORE, 1030, "assign dmem_addr  = {ex_mem_q.alu_y[31:2], 2'b00};")),
        ("Data", "dmem_wstrb", "4", "out", "peregrine_core",
         "Store byte strobes (size mask shifted by the offset); 0 for a load and "
         "for a suppressed access.",
         "wstrb != 0 only with mem_ls_ok and a store",
         C(CORE, 1032, "assign dmem_wstrb = (ex_mem_q.dmem_we & mem_ls_ok) ? (mem_ls_size_mask << mem_ls_offset)")),
        ("Data", "dmem_wdata", "32", "out", "peregrine_core",
         "Store data rotated onto its byte lanes.",
         "valid only under wstrb",
         C(CORE, 1031, "assign dmem_wdata = ex_mem_q.store_data << {mem_ls_offset, 3'b000};")),
        ("Data", "dmem_rdata", "32", "in", "memory / peregrine_top",
         "The load's word in the cycle after the request (the load is then in WB), "
         "held until WB retires. Aligned and extended in WB.",
         "held while mem_wait holds the core",
         C(CORE, 159, "input  logic [31:0] dmem_rdata,")
         + "; TASK-001 stage 7: two late-read mutants survived until RSP_SCRAMBLE"),
        ("Data", "dmem_fault", "1", "in", "peregrine_top (r_have & r_have_err)",
         "CACHE_EN=1: WB's load/store response was SLVERR / DECERR. WB retires as "
         "a trap beat (mcause 5 / 7, mtval = address), MEM is killed.",
         "wb_fault = CACHE_EN & dmem_fault & WB valid & WB is_mem",
         C(CORE, 861, "assign wb_fault  = CACHE_EN & dmem_fault & mem_wb_q.valid & mem_wb_q.is_mem;")
         + ", " + C(TOP, 461, "assign w_dfault = r_have & r_have_err;") + "; TASK-005"),
        ("Maint", "fencei_req", "1", "out", "peregrine_core (MEM)",
         "CACHE_EN=1: a fence.i that will commit sits in MEM; the wrapper holds "
         "mem_wait until the D$ clean and the I$ invalidate are done.",
         "fencei_req = CACHE_EN & mem_fencei_pend",
         C(CORE, 888, "assign fencei_req      = CACHE_EN & mem_fencei_pend;")),
    ]
    contract_sheet(wb, "C core data", "peregrine_core data-port contract",
                   "The registered-read data port (load data in WB) and the cached "
                   f"build's handshake extensions. Source: {CORE}.", rows)


def build_core_irq(wb):
    rows = [
        ("Interrupts", "irq_software / irq_timer / irq_external", "1 each", "in",
         "CLINT / system",
         "Level interrupts; read through mip, decided (with mie, mstatus.MIE) and "
         "registered in rv32_csr; sampled at MEM or, for a running M instruction, in EX.",
         "software clears the source; a pin that drops is still seen one cycle",
         C(CORE, 171, "input  logic        irq_software,") + ", "
         + C(CORE, 173, "input  logic        irq_external,")
         + "; TASK-006 (decision registered); ISSUE-001 / TASK-007"),
        ("Bus error", "irq_buserr", "1", "in", "amber wb_err_valid",
         "CACHE_EN=1: amber's sticky failed-write-back status, mip.16, highest "
         "priority interrupt. Ignored at CACHE_EN=0 (BUSERR_EN=0).",
         "cleared only by a write to mbuserr",
         C(CORE, 168, "input  logic        irq_buserr,") + "; TASK-005"),
        ("Bus error", "buserr_info", "32", "in", "peregrine_top",
         "What mbuserr (0x7C0) reads: {line address[31:2], overflow, valid}.",
         "bit 0 == irq_buserr",
         C(CORE, 169, "input  logic [31:0] buserr_info,") + "; TASK-005"),
        ("Bus error", "buserr_clear", "1", "out", "rv32_csr",
         "Pulses on the commit of a CSR write to mbuserr; clears amber's status at "
         "the next edge.",
         "one pulse per committed write; never under mem_wait",
         C(CORE, 170, "output logic        buserr_clear,") + "; TASK-005"),
    ]
    contract_sheet(wb, "C core irq", "peregrine_core interrupt and bus-error contract",
                   f"Interrupt pins and the bus-error report. Source: {CORE}.", rows)


def build_rvfi(wb):
    rows = [
        ("RVFI", "rvfi_valid", "1", "out", "peregrine_core (WB)",
         "One instruction retires this cycle, in program order, trap beats included.",
         "rvfi_valid = reset done & WB valid & ~mem_wait",
         C(CORE, 1131, "assign rvfi_valid      = w_aresetn & mem_wb_q.valid & ~mem_wait;")),
        ("RVFI", "rvfi_trap", "1", "out", "peregrine_core",
         "The instruction trapped at MEM, or (CACHE_EN=1) its access faulted at WB. "
         "A trap beat writes no rd and reports no memory access.",
         "rvfi_trap -> rvfi_rd_addr == 0 and rvfi_mem_* == 0",
         C(CORE, 1136, "assign rvfi_trap       = mem_wb_q.trap | wb_fault;") + ", "
         + C(CORE, 1165, "assign rvfi_mem_active = mem_wb_q.valid & mem_wb_q.is_mem & ~wb_fault;")),
        ("RVFI", "rvfi_pc_wdata", "32", "out", "peregrine_core",
         "Next PC: mtvec after a trap (the current mtvec for a WB fault), mepc after "
         "mret, the resolved next PC otherwise.",
         "equals the next retired beat's rvfi_pc_rdata",
         C(CORE, 1134, "assign rvfi_pc_wdata   = wb_fault ? csr_mtvec : mem_wb_q.next_pc;")),
        ("RVFI", "rvfi_rs1_rdata / rvfi_rs2_rdata", "32", "out", "peregrine_core",
         "Forwarded EX operands; for an M instruction the operands the unit latched "
         "at its start (the selects go stale during the hold).",
         "equal the shadow register file at retire",
         C(CORE, 821, "assign ex_mem_d.rs1_rdata   = id_ex_q.m_op ? ex_m_rs1 : ex_rs1_fwd;")
         + "; TASK-001 stage 2 mutant (unlatched operands) caught by the shadow and insn_mul"),
        ("RVFI", "rvfi_rd_addr / rvfi_rd_wdata", "5 / 32", "out", "peregrine_core",
         "The register written and its value; both 0 when nothing is written "
         "(x0, a trap beat, a WB fault).",
         "rd_wb = rd_wen & rd != 0 & ~wb_fault",
         C(CORE, 1130, "assign rd_wb           = mem_wb_q.rd_wen & (mem_wb_q.rd_addr != 5'd0) & ~wb_fault;")),
        ("RVFI", "rvfi_mem_addr / rmask / wmask / rdata / wdata", "-", "out",
         "peregrine_core",
         "Word address and lane masks of a non-trapping load or store; 0 otherwise.",
         "nonzero only with rvfi_mem_active",
         C(CORE, 1167, "assign rvfi_mem_addr  = rvfi_mem_active ? {mem_wb_q.alu_y[31:2], 2'b00} : 32'd0;")),
        ("Observation", "rvfi_trap_cause", "32", "out", "peregrine_core",
         "The committed mcause with a trap beat (the WB fault's 5 / 7, else the "
         "cause latched beside MEM/WB); 0 otherwise.",
         "nonzero iff rvfi_trap",
         C(CORE, 1137, "assign rvfi_trap_cause = wb_fault      ? wb_fault_cause :") + ", "
         + C(CORE, 1138, "mem_wb_q.trap ? wb_trap_cause  : 32'd0;")),
        ("Observation", "rvfi_bp_pred_taken / _target / _mispredict", "1 / 32 / 1",
         "out", "peregrine_core",
         "The guess the instruction was fetched with and whether EX found it wrong.",
         "mispredict == (guess != resolved outcome); every guess one the model allows",
         C(CORE, 1139, "assign rvfi_bp_pred_taken  = mem_wb_q.bp_pred_taken;")
         + "; TASK-001 stage 3"),
    ]
    contract_sheet(wb, "C RVFI", "peregrine_core / peregrine_top RVFI contract",
                   "Retire channel at WB (riscv-formal rvfi.md semantics) plus the trap "
                   f"and predictor observation ports. peregrine_top passes them through. Source: {CORE}.",
                   rows)


def build_top(wb):
    rows = [
        ("AXI fabric", "m_axi_ar* / r*", "-", "out / in", "rv32_axi4_arb",
         "Reads from three masters: id = {master index, master id}; index 0 the I$ "
         "refill (INCR line burst), 1 amber (line fills), 2 the uncached port (single "
         "beat). R returns by the index; at most one read outstanding per master.",
         "a slave returns the id it was given; every beat of an erroring burst is returned",
         "peregrine_top.sv u_arb; HAS fabric port contract"),
        ("AXI fabric", "m_axi_aw* / w* / b*", "-", "out / in", "rv32_axi4_arb",
         "Writes from amber (write-back, WriteClean) and the uncached port; "
         "serialized: W never interleaves.",
         "W beats follow their AW; one B per AW",
         "peregrine_top.sv u_arb"),
        ("AXI fabric", "m_axi_rresp / bresp", "2", "in", "fabric",
         "Bit 1 (SLVERR / DECERR) is an error: instruction access fault (I$ refill), "
         "load / store access fault (uncached, amber fill), interrupt 16 (amber "
         "write-back). Bit 0 is not read.",
         "an error response is not a completion: it holds the core one more cycle",
         C(TOP, 447, "assign w_rsp_ok = w_rsp_valid & ~w_rsp_err;") + ", "
         + C(TOP, 458, "(r_outstanding & ~w_rsp_ok);") + "; TASK-005"),
        ("D side", "dobs_valid / addr / wstrb / wdata", "1 / 32 / 4 / 32", "out",
         "peregrine_top", "One beat per accepted load or store (the D-side handshake).",
         "count == retired loads + stores (+ access faults)",
         C(TOP, 809, "assign dobs_valid = w_dhs;")),
        ("Hooks", "dc_clean_req / dc_clean_done", "1 / 1", "in / out", "TB / peregrine_top",
         "Hold req high to clean amber (the core is held meanwhile); done is high "
         "from the clean's completion until req drops. Tie req 0 in a system.",
         "done -> req",
         C(TOP, 407, "assign w_ext_busy      = dc_clean_req & ~r_ext_done;") + ", "
         + C(TOP, 408, "assign dc_clean_done   = dc_clean_req & r_ext_done;")),
        ("Hooks", "tb_irq_software / tb_irq_timer", "1", "in", "TB",
         "ORed into the CLINT's interrupts for the TB interrupt suites; tie 0.",
         "-", "peregrine_top.sv u_core irq_software / irq_timer connections"),
        ("Decode", "(internal) w_to_clint / w_to_io", "1", "-", "peregrine_top",
         "CLINT when addr[31:16] == 0x0200 (wins); uncached when (addr & UC_MASK) == "
         "UC_BASE; everything else amber.",
         "exactly one target per access",
         C(TOP, 417, "assign w_to_clint = (w_daddr[31:16] == CLINT_HI);") + ", "
         + C(TOP, 418, "assign w_to_io    = ((w_daddr & UC_MASK) == UC_BASE);")),
        ("amber lane", "(internal) w_dc_be / w_dc_rsp_word", "-", "-", "peregrine_top",
         "The 32-bit word rides its lane of amber's AXI_DW beat: be = wstrb << 4*lane, "
         "data replicated; the response word is selected by the lane registered at accept.",
         "r_lane loads with r_tgt on every handshake",
         C(TOP, 584, "assign w_dc_be    = STRBW'(w_dwstrb) << (4 * w_lane);") + ", "
         + C(TOP, 588, "assign w_dc_rsp_word = w_dc_rsp_data[32 * r_lane +: 32];")
         + "; TASK-001 stage 7 mutant 'response lane not selected'"),
    ]
    contract_sheet(wb, "C top", "peregrine_top fabric, D-side observation and hook contract",
                   f"The cached build's external port and the TB hooks. Source: {TOP}.",
                   rows)


# ---------------------------------------------------------------------------
# Decision tables
# ---------------------------------------------------------------------------
def build_hazard(wb):
    km = new_kmap_sheet(wb, "D hazard", widths=(14, 40, 30, 16, 40, 12, 12, 12))
    km.sheet_intro("peregrine_hazard and the core's interlocks",
                   ["Forwarding select, load-use stall, the second-cycle load "
                    "interlock and CSR serialization. The core drives the hazard "
                    "unit one stage early (ID sources against the ID/EX and EX/MEM "
                    "producers) and registers fwd_a / fwd_b beside ID/EX "
                    f"({C(CORE, 480, '.fwd_rs1_addr (id_ex_d.rs1_addr),')}, "
                    f"{C(CORE, 484, '.exmem_rd_addr(id_ex_q.rd_addr),')}, "
                    f"{C(CORE, 486, '.memwb_rd_addr(ex_mem_q.rd_addr),')})."])

    decision(
        km, "fwd_a select", f"{HAZ}:79-86",
        [("ex_nz", "exmem_rd_addr != 5'd0", C(HAZ, 80, "if ((exmem_rd_addr != 5'd0) && exmem_rd_wen && (exmem_rd_addr == fwd_rs1_addr))")),
         ("ex_wen", "exmem_rd_wen", C(HAZ, 80, "exmem_rd_wen")),
         ("ex_eq", "exmem_rd_addr == fwd_rs1_addr", C(HAZ, 80, "(exmem_rd_addr == fwd_rs1_addr)")),
         ("mw_nz", "memwb_rd_addr != 5'd0", C(HAZ, 82, "else if ((memwb_rd_addr != 5'd0) && memwb_rd_wen && (memwb_rd_addr == fwd_rs1_addr))")),
         ("mw_wen", "memwb_rd_wen", C(HAZ, 82, "memwb_rd_wen")),
         ("mw_eq", "memwb_rd_addr == fwd_rs1_addr", C(HAZ, 82, "(memwb_rd_addr == fwd_rs1_addr)"))],
        [("I0", "none constrains: two producers may both write the source; "
                "EX/MEM (the newer) then wins", C(HAZ, 76, "Forwarding source priority: newest producer wins."),
          None, "no ILLEGAL rows")],
        ["is_EXMEM", "is_MEMWB", "fwd_a"],
        lambda en, ew, eq, mn, mw, me: (
            int(en and ew and eq),
            int(not (en and ew and eq) and mn and mw and me),
            "FWD_EXMEM" if (en and ew and eq) else
            "FWD_MEMWB" if (mn and mw and me) else "FWD_IDEX"),
        "is_EXMEM is a single row of three 1s; is_MEMWB needs the three MEM/WB "
        "terms and any EX/MEM term 0. fwd_b is the same table with rs2 "
        f"({C(HAZ, 89, 'if ((exmem_rd_addr != 5')}).",
        rtl={"is_EXMEM": "ex_nz & ex_wen & ex_eq",
             "is_MEMWB": "!ex_nz & mw_nz & mw_wen & mw_eq | !ex_wen & mw_nz & mw_wen & mw_eq"
                         " | !ex_eq & mw_nz & mw_wen & mw_eq"})

    decision(
        km, "stall_lu (load-use)", f"{HAZ}:99-102",
        [("is_load", "idex_is_load = id_ex_q.dmem_req & ~id_ex_q.dmem_we & id_ex_q.valid",
          C(CORE, 473, "assign idex_is_load = id_ex_q.dmem_req & ~id_ex_q.dmem_we & id_ex_q.valid;")),
         ("rd_nz", "idex_rd_addr != 5'd0", C(HAZ, 100, "(idex_rd_addr != 5'd0) &&")),
         ("eq1", "idex_rd_addr == id_rs1_addr", C(HAZ, 101, "((idex_rd_addr == id_rs1_addr) ||")),
         ("eq2", "idex_rd_addr == id_rs2_addr", C(HAZ, 102, "(idex_rd_addr == id_rs2_addr));")),
         ("uses_rs2", "AXIS THE RTL OMITS: the ID instruction reads rs2 (R-type, branch, store). "
                      "id_rs2_addr is the raw insn[24:20] field for every instruction",
          C(CORE, 479, ".id_rs2_addr  (id_ex_d.rs2_addr),"))],
        [],
        ["stall_lu"],
        lambda ld, nz, e1, e2, u2: (int(ld and nz and (e1 or e2)),),
        "stall_lu does not depend on uses_rs2: every row is identical in both halves. "
        "An I-type, LUI, AUIPC or JAL whose immediate bits [24:20] equal the load's rd "
        "takes a bubble it does not need (performance only, never correctness).",
        rtl={"stall_lu": "is_load & rd_nz & eq1 | is_load & rd_nz & eq2"})

    decision(
        km, "stall_ldbr (load in MEM, any consumer)", f"{CORE}:506-508",
        [("ifid_valid", "if_id_q.valid", C(CORE, 507, "assign stall_ldbr    = if_id_q.valid & exmem_is_load &")),
         ("mem_load", "exmem_is_load = ex_mem_q.dmem_req & ~ex_mem_q.dmem_we & ex_mem_q.valid",
          C(CORE, 506, "assign exmem_is_load = ex_mem_q.dmem_req & ~ex_mem_q.dmem_we & ex_mem_q.valid;")),
         ("fa_mw", "id_fwd_a == FWD_MEMWB", C(CORE, 508, "((id_fwd_a == FWD_MEMWB) | (id_fwd_b == FWD_MEMWB));")),
         ("fb_mw", "id_fwd_b == FWD_MEMWB", C(CORE, 508, "(id_fwd_b == FWD_MEMWB)"))],
        [],
        ["stall_ldbr"],
        lambda v, ml, fa, fb: (int(v and ml and (fa or fb)),),
        "Two 1-rows. FWD_MEMWB in the early select means the producer now in EX/MEM "
        "(MEM) writes the source and the newer ID/EX producer does not; a load there "
        "would reach EX only through the WB->EX forward TASK-006 removed.",
        rtl={"stall_ldbr": "ifid_valid & mem_load & fa_mw | ifid_valid & mem_load & fb_mw"})

    decision(
        km, "stall_csr (CSR serialization)", f"{CORE}:515-517",
        [("ifid_valid", "if_id_q.valid", C(CORE, 515, "assign stall_csr = if_id_q.valid & id_csr_op &")),
         ("id_csr", "id_csr_op (decode)", C(CORE, 515, "id_csr_op")),
         ("ex_csr", "id_ex_q.valid & id_ex_q.csr_op", C(CORE, 516, "((id_ex_q.valid & id_ex_q.csr_op) |")),
         ("mem_csr", "ex_mem_q.valid & ex_mem_q.csr_op", C(CORE, 517, "(ex_mem_q.valid & ex_mem_q.csr_op));"))],
        [],
        ["stall_csr"],
        lambda v, ic, ec, mc: (int(v and ic and (ec or mc)),),
        "Two 1-rows: an older CSR instruction in EX or MEM. Up to 2 cycles; no CSR forwarding.",
        rtl={"stall_csr": "ifid_valid & id_csr & ex_csr | ifid_valid & id_csr & mem_csr"})


def build_flush_pc(wb):
    km = new_kmap_sheet(wb, "D flush and PC", widths=(14, 40, 30, 16, 40, 14, 14, 14))
    km.sheet_intro("Effective flushes and the next-PC mux",
                   ["The redirect priority and the flush / stall interplay of "
                    "peregrine_core. Flush wins over stall in every pipeline "
                    f"register; flushes are suppressed under mem_wait so the event replays "
                    f"({C(CORE, 542, 'assign if_id_flush_eff  = ((flush_ifid | mem_redirect_nw) & ~mem_wait);')})."])
    inv = [
        ("I1", "ex_flush implies ~ex_m_stall: ex_flush = ex_mispredict & ~ex_m_stall",
         C(CORE, 735, "assign ex_flush  = ex_mispredict & ~ex_m_stall;"),
         lambda mw, mr, ef, st, ms, mi: not (ef and ms), "ex_flush=1 with ex_m_stall=1 ILLEGAL"),
        ("I2", "ex_m_irq implies ex_m_stall (both need ex_m_valid and ~mdu_done)",
         C(CORE, 630, "assign ex_m_irq   = ex_m_valid & ~mdu_idle & ~mdu_done & ~ex_mem_q.valid &"),
         lambda mw, mr, ef, st, ms, mi: not (mi and not ms), "ex_m_irq=1 with ex_m_stall=0 ILLEGAL"),
        ("I3", "ex_m_irq implies ~mem_wait",
         C(CORE, 631, "csr_irq_pending & ~mem_wait;"),
         lambda mw, mr, ef, st, ms, mi: not (mi and mw), "ex_m_irq=1 with mem_wait=1 ILLEGAL"),
    ]
    decision(
        km, "effective flushes", f"{CORE}:542-545",
        [("mem_wait", "mem_wait (port)", C(CORE, 545, "assign ex_mem_flush_eff = (mem_redirect_nw | (ex_m_stall & ~ex_m_irq)) & ~mem_wait;")),
         ("mem_redir", "mem_redirect_nw", C(CORE, 911, "assign mem_redirect_nw = wb_fault | mem_trap_nw | mem_mret_nw | mem_fencei_pend;")),
         ("ex_flush", "ex_flush (= flush_ifid = flush_idex)", C(HAZ, 105, "assign flush_ifid = ex_flush;")),
         ("stall_ifid", "stall_lu | stall_ldbr | stall_csr", C(CORE, 519, "assign stall_ifid = stall_lu | stall_ldbr | stall_csr;")),
         ("ex_m_stall", "ex_m_valid & ~mdu_done", C(CORE, 625, "assign ex_m_stall = ex_m_valid & ~mdu_done;")),
         ("ex_m_irq", "the running M instruction is interrupted", C(CORE, 630, "assign ex_m_irq   = ex_m_valid"))],
        inv,
        ["if_id_flush", "id_ex_flush", "ex_mem_flush"],
        lambda mw, mr, ef, st, ms, mi: (
            int((ef or mr) and not mw),
            int((ef or (st and not ms) or mr) and not mw),
            int((mr or (ms and not mi)) and not mw)),
        "Every row with mem_wait=1 is all-0. ID/EX takes the interlock bubble only "
        "while no M instruction holds it; EX/MEM takes the hold bubble except in the "
        "ex_m_irq cycle, when it takes the tagged instruction.",
        rtl={"if_id_flush": "!mem_wait & ex_flush | !mem_wait & mem_redir",
             "id_ex_flush": "!mem_wait & ex_flush | !mem_wait & stall_ifid & !ex_m_stall"
                            " | !mem_wait & mem_redir",
             "ex_mem_flush": "!mem_wait & mem_redir | !mem_wait & ex_m_stall & !ex_m_irq"},)

    decision(
        km, "next-PC mux (pc_d)", f"{CORE}:284-297",
        [("mem_redir", "mem_redirect_nw", C(CORE, 285, "if (mem_redirect_nw) begin")),
         ("ex_flush", "ex_flush", C(CORE, 287, "end else if (ex_flush) begin")),
         ("hold", "stall_ifid | ex_m_stall", C(CORE, 289, "end else if (stall_ifid | ex_m_stall) begin")),
         ("pred_taken", "if_pred_taken (rv32_bpred lookup of pc)", C(CORE, 291, "end else if (if_pred_taken) begin")),
         ("mem_wait", "mem_wait", C(CORE, 297, "assign pc_d = mem_wait ? pc : pc_d_nw;"))],
        [("I0", "none constrains over these terms (ex_flush with hold is reachable "
                "through stall_ifid)", C(CORE, 735, "ex_mispredict & ~ex_m_stall"), None,
          "no ILLEGAL rows")],
        ["pc_d"],
        lambda mr, ef, h, pt, mw: (
            "pc (held)" if mw else "mem_redirect_pc" if mr else "ex_next_pc" if ef
            else "pc (interlock)" if h else "if_pred_target" if pt else "pc + 4",),
        "Priority from the left: mem_wait, then the MEM redirect (oldest), the EX "
        "redirect, the hold, the guess, sequential. imem_addr_next_nw is the same table "
        "with mem_wait=0.")


def build_commit(wb):
    km = new_kmap_sheet(wb, "D MEM commit", widths=(12, 40, 30, 16, 40, 12, 12, 12, 12, 12, 14))
    km.sheet_intro("The MEM-stage commit point",
                   ["Trap (exception or interrupt), mret, CSR write and fence.i commit "
                    "in MEM, at most one per cycle; a WB bus fault (CACHE_EN=1) wins "
                    "and kills MEM. Then the interrupt attach rule, the irq lock "
                    "and the mret shadow."])
    nm = ["wb_fault", "valid", "mem_exc", "mem_irq", "mret", "fencei", "csr_wen", "mem_wait"]

    def commit(wf, v, ex, ir, mr, fi, cw, mw):
        mv = v and not wf
        trap = (ex or ir) and not wf
        mret = mv and mr and not ex and not ir
        fip = mv and not ex and not ir and fi
        redir = wf or trap or mret or fip
        pc = ("mtvec" if (wf or trap) else "mepc" if mret else
              "next_pc" if fip else "-")
        return (int(trap and not mw), int(mret and not mw),
                int(mv and cw and not ex and not ir and not mw),
                int(fip), int(redir), pc)

    decision(
        km, "MEM commit", f"{CORE}:861-913",
        [("wb_fault", "CACHE_EN & dmem_fault & mem_wb_q.valid & mem_wb_q.is_mem",
          C(CORE, 861, "assign wb_fault  = CACHE_EN & dmem_fault & mem_wb_q.valid & mem_wb_q.is_mem;")),
         ("valid", "ex_mem_q.valid", C(CORE, 863, "assign mem_valid = ex_mem_q.valid & ~wb_fault;")),
         ("mem_exc", "ex_mem_q.valid & (ex_mem_q.exc_cause != EXC_NONE)",
          C(CORE, 865, "assign mem_exc  = ex_mem_q.valid & (ex_mem_q.exc_cause != EXC_NONE);")),
         ("mem_irq", "mem_irq_lv | (ex_mem_q.valid & ex_mem_q.irq_take)",
          C(CORE, 876, "assign mem_irq    = mem_irq_lv | (ex_mem_q.valid & ex_mem_q.irq_take);")),
         ("mret", "ex_mem_q.mret (payload)", C(CORE, 878, "assign mem_mret = mem_valid & ex_mem_q.mret & ~mem_exc & ~mem_irq & ~mem_wait;")),
         ("fencei", "insn[6:0] == 7'b0001111 & insn[14:12] == 3'b001",
          C(CORE, 885, "(ex_mem_q.insn[6:0] == 7'b0001111) &")),
         ("csr_wen", "ex_mem_q.csr_wen (payload)", C(CORE, 879, "assign mem_csr_wen = mem_valid & ex_mem_q.csr_wen & ~mem_exc & ~mem_irq & ~mem_wait;")),
         ("mem_wait", "mem_wait", C(CORE, 877, "assign mem_trap = (mem_exc | mem_irq) & ~wb_fault & ~mem_wait;"))],
        [("I1", "mem_exc implies valid", C(CORE, 865, "ex_mem_q.valid & (ex_mem_q.exc_cause"),
          lambda wf, v, ex, ir, mr, fi, cw, mw: v or not ex, "mem_exc=1, valid=0 ILLEGAL"),
         ("I2", "mem_irq implies valid (both arms carry ex_mem_q.valid)",
          C(CORE, 875, "assign mem_irq_lv = ex_mem_q.valid & ~ex_mem_q.m_op & csr_irq_pending & ~r_mem_irq_lock;"),
          lambda wf, v, ex, ir, mr, fi, cw, mw: v or not ir, "mem_irq=1, valid=0 ILLEGAL"),
         ("I3", "at most one of mret, fencei, csr_wen: one instruction's decode "
                "(mret is SYSTEM funct3 0, a CSR op SYSTEM funct3 != 0, fence.i MISC-MEM); "
                "the payload fields of a record come from the same instruction word",
          C(CORE, 597, "assign ex_csr_wen  = id_ex_q.csr_op &") + ", " + C(DEC, 213, "SYS_MRET:   mret = ZICSR;") + ", " + C(DEC, 233, "csr_op   = ZICSR;"),
          lambda wf, v, ex, ir, mr, fi, cw, mw: (mr + fi + cw) <= 1,
          "rows with two of them ILLEGAL")],
        ["mem_trap", "mem_mret", "mem_csr_wen", "fencei_pend", "redirect_nw", "redirect_pc"],
        commit,
        "wb_fault=1 rows: no MEM commit of any kind, redirect to mtvec (WB's trap). "
        "mem_wait=1 rows: no commit, but redirect_nw and fencei_pend still show the "
        "pending decision (consumers gate mem_wait themselves). An exception or "
        "interrupt blocks mret, the CSR write and fence.i.",
        rtl={"mem_trap": "mem_exc & !wb_fault & !mem_wait | mem_irq & !wb_fault & !mem_wait",
             "mem_mret": "valid & !wb_fault & mret & !mem_exc & !mem_irq & !mem_wait",
             "mem_csr_wen": "valid & !wb_fault & csr_wen & !mem_exc & !mem_irq & !mem_wait",
             "fencei_pend": "valid & !wb_fault & !mem_exc & !mem_irq & fencei"},
        note="redirect_pc is the mem_redirect_pc mux " + C(CORE, 912, "assign mem_redirect_pc = (wb_fault | mem_trap_nw) ? csr_mtvec :")
             + "; '-' means no redirect.")

    decision(
        km, "interrupt attach (mem_irq_lv, mem_irq)", f"{CORE}:875-876",
        [("valid", "ex_mem_q.valid", C(CORE, 875, "assign mem_irq_lv = ex_mem_q.valid")),
         ("m_op", "ex_mem_q.m_op (payload)", C(CORE, 875, "~ex_mem_q.m_op")),
         ("irq_pending", "csr_irq_pending (registered in rv32_csr)", C(CORE, 875, "csr_irq_pending")),
         ("irq_lock", "r_mem_irq_lock (CACHE_EN=1, else 0)", C(CORE, 875, "~r_mem_irq_lock;")),
         ("irq_take", "ex_mem_q.irq_take = ex_m_irq when EX/MEM loaded",
          C(CORE, 814, "assign ex_mem_d.irq_take    = ex_m_irq;"))],
        [("I1", "irq_take implies m_op: ex_m_irq needs ex_m_valid = valid & m_op",
          C(CORE, 623, "assign ex_m_valid = id_ex_q.valid & id_ex_q.m_op;"),
          lambda v, m, p, l, t: m or not t, "irq_take=1, m_op=0 ILLEGAL")],
        ["mem_irq_lv", "mem_irq"],
        lambda v, m, p, l, t: (int(v and not m and p and not l),
                               int((v and not m and p and not l) or (v and t))),
        "A finished M instruction (m_op=1, irq_take=0) never takes an interrupt; a "
        "tagged one always does, whatever irq_pending and the lock say.",
        rtl={"mem_irq_lv": "valid & !m_op & irq_pending & !irq_lock",
             "mem_irq": "valid & !m_op & irq_pending & !irq_lock | valid & irq_take"})

    decision(
        km, "irq lock next state (r_mem_irq_lock, CACHE_EN=1)", f"{CORE}:895",
        [("mem_wait", "mem_wait", C(CORE, 895, "r_mem_irq_lock <= mem_wait & (r_mem_irq_lock | mem_ls_ok | mem_fencei_pend);")),
         ("lock", "r_mem_irq_lock", C(CORE, 895, "r_mem_irq_lock <= mem_wait")),
         ("ls_ok", "mem_ls_ok (MEM presents a load / store)", C(CORE, 1027, "assign mem_ls_ok  = ex_mem_q.dmem_req & ex_mem_q.valid & ~mem_exc & ~mem_irq_lv;")),
         ("fencei_pend", "mem_fencei_pend", C(CORE, 884, "assign mem_fencei_pend = mem_valid & ~mem_exc & ~mem_irq &"))],
        [("I1", "ls_ok and fencei_pend are exclusive: a fence.i is not a load or store (dmem_req=0)",
          C(CORE, 886, "(ex_mem_q.insn[14:12] == 3'b001);"),
          lambda w, l, s, f: not (s and f), "ls_ok=1 with fencei_pend=1 ILLEGAL")],
        ["lock_next"],
        lambda w, l, s, f: (int(w and (l or s or f)),),
        "The lock is 1 in the cycle after a held cycle with a presented access, and "
        "only then: mem_wait=0 rows are all 0. TASK-001 stage 4: without it the "
        "irq_lock program dropped 161 requests.",
        rtl={"lock_next": "mem_wait & lock | mem_wait & ls_ok | mem_wait & fencei_pend"})

    decision(
        km, "mret progress rule (w_irq_block)", f"{CORE}:957",
        [("mem_mret", "mem_mret", C(CORE, 957, "assign w_irq_block = mem_mret | (r_mret_shadow & ~(mem_valid & ~mem_wait));")),
         ("shadow", "r_mret_shadow (w_irq_block last cycle)", C(CORE, 962, "r_mret_shadow <= w_irq_block;")),
         ("mem_valid", "mem_valid", C(CORE, 863, "assign mem_valid = ex_mem_q.valid & ~wb_fault;")),
         ("mem_wait", "mem_wait", C(CORE, 957, "~(mem_valid & ~mem_wait)"))],
        [("I1", "mem_mret implies mem_valid & ~mem_wait",
          C(CORE, 878, "assign mem_mret = mem_valid"),
          lambda m, s, v, w: (not m) or (v and not w), "mem_mret=1 rows with mem_valid=0 or mem_wait=1 ILLEGAL")],
        ["irq_block"],
        lambda m, s, v, w: (int(m or (s and not (v and not w))),),
        "The shadow holds through bubbles and holds, and clears on the first commit "
        "(mem_valid & ~mem_wait) after the mret. TASK-007: with it removed the mext "
        "irq variants livelock (no tohost in 14,600 cycles).",
        rtl={"irq_block": "mem_mret | shadow & !mem_valid | shadow & mem_wait"})

    causes = [
        ("EXC_ECALL", "11", "0", C(CORE, 922, "EXC_ECALL:  mem_trap_cause = {1'b0, MCAUSE_ECALL_M};")),
        ("EXC_EBREAK", "3", "ex_mem_q.pc", C(CORE, 925, "mem_trap_tval  = ex_mem_q.pc;")),
        ("EXC_IALIGN", "0", "ex_mem_q.next_pc", C(CORE, 929, "mem_trap_tval  = ex_mem_q.next_pc;")),
        ("EXC_LALIGN", "4", "ex_mem_q.alu_y", C(CORE, 932, "mem_trap_cause = {1'b0, MCAUSE_LALIGN};")),
        ("EXC_SALIGN", "6", "ex_mem_q.alu_y", C(CORE, 936, "mem_trap_cause = {1'b0, MCAUSE_SALIGN};")),
        ("EXC_IFAULT", "1", "ex_mem_q.pc", C(CORE, 940, "mem_trap_cause = {1'b0, MCAUSE_IFAULT};")),
        ("default (EXC_ILL)", "2", "ex_mem_q.insn", C(CORE, 945, "mem_trap_tval  = ex_mem_q.insn;")),
        ("mem_irq", "irq_take ? r_ex_irq_cause : csr_irq_cause", "0",
         C(CORE, 919, "mem_trap_cause = ex_mem_q.irq_take ? r_ex_irq_cause : csr_irq_cause;")),
        ("wb_fault (WB, wins)", "store ? 7 : 5", "mem_wb_q.alu_y",
         C(CORE, 976, "assign csr_trap_cause = wb_fault ? wb_fault_cause : mem_trap_cause;") + ", "
         + C(CORE, 978, "assign csr_trap_tval  = wb_fault ? mem_wb_q.alu_y : mem_trap_tval;")),
    ]
    km.table("mcause / mtval selection (the case mirrored row by row)", f"{CORE}:916-978",
             ["exception code in MEM", "mcause", "mtval", "cite"], causes,
             note="An interrupt wins over an exception (the instruction never executed). "
                  "mepc is ex_mem_q.pc, or mem_wb_q.pc for a WB fault "
                  + C(CORE, 977, "assign csr_trap_epc   = wb_fault ? mem_wb_q.pc    : ex_mem_q.pc;") + ".")


def build_munit(wb):
    km = new_kmap_sheet(wb, "D M unit", widths=(14, 40, 30, 16, 40, 12, 12, 12))
    km.sheet_intro("The M-unit hold, the EX interrupt path and the predictor write",
                   ["Hold-in-EX (PRD P3): the M instruction waits in EX until rv32_mdu "
                    "is done. TASK-007 lets an interrupt take it while the unit runs."])
    inv_idle = ("I1", "mdu_idle implies ~mdu_done: idle = ~r_busy & ~r_done",
                C(MDU, 273, "assign idle = ~r_busy & ~r_done;"))
    decision(
        km, "M unit start / hold / interrupt", f"{CORE}:623-631",
        [("m_valid", "ex_m_valid = id_ex_q.valid & id_ex_q.m_op", C(CORE, 623, "assign ex_m_valid = id_ex_q.valid & id_ex_q.m_op;")),
         ("idle", "mdu_idle", C(CORE, 624, "assign mdu_start  = ex_m_valid & mdu_idle & ~mem_wait & ~mem_redirect_nw;")),
         ("done", "mdu_done", C(CORE, 625, "assign ex_m_stall = ex_m_valid & ~mdu_done;")),
         ("mem_wait", "mem_wait", C(CORE, 631, "csr_irq_pending & ~mem_wait;")),
         ("mem_redir", "mem_redirect_nw", C(CORE, 624, "~mem_redirect_nw;")),
         ("mem_full", "ex_mem_q.valid", C(CORE, 630, "~ex_mem_q.valid &")),
         ("irq_pend", "csr_irq_pending", C(CORE, 631, "csr_irq_pending"))],
        [inv_idle + (lambda mv, i, d, w, r, f, p: not (i and d), "idle=1, done=1 ILLEGAL")],
        ["mdu_start", "ex_m_stall", "ex_m_irq"],
        lambda mv, i, d, w, r, f, p: (int(mv and i and not w and not r),
                                      int(mv and not d),
                                      int(mv and not i and not d and not f and p and not w)),
        "ex_m_irq needs the unit started (not idle) and not done, MEM empty, an "
        "interrupt pending and no hold. ex_m_irq does not read mem_redirect_nw: with "
        "MEM empty the only redirect is a WB fault, which cancels the unit the same cycle.",
        rtl={"mdu_start": "m_valid & idle & !mem_wait & !mem_redir",
             "ex_m_stall": "m_valid & !done",
             "ex_m_irq": "m_valid & !idle & !done & !mem_full & irq_pend & !mem_wait"})

    decision(
        km, "ex_leaves (predictor write enable)", f"{CORE}:742-743",
        [("valid", "id_ex_q.valid", C(CORE, 742, "assign ex_leaves = id_ex_q.valid & ~mem_wait & (~ex_m_stall | ex_m_irq) &")),
         ("mem_wait", "mem_wait", C(CORE, 742, "~mem_wait")),
         ("ex_m_stall", "ex_m_stall", C(CORE, 742, "(~ex_m_stall | ex_m_irq)")),
         ("ex_m_irq", "ex_m_irq", C(CORE, 630, "assign ex_m_irq   = ex_m_valid")),
         ("mem_redir", "mem_redirect_nw", C(CORE, 743, "~mem_redirect_nw;"))],
        [("I1", "ex_m_irq implies ex_m_stall", C(CORE, 630, "~mdu_done & ~ex_mem_q.valid &"),
          lambda v, w, s, i, r: s or not i, "ex_m_irq=1, ex_m_stall=0 ILLEGAL"),
         ("I2", "ex_m_irq implies ~mem_wait", C(CORE, 631, "& ~mem_wait;"),
          lambda v, w, s, i, r: not (i and w), "ex_m_irq=1, mem_wait=1 ILLEGAL"),
         ("I3", "ex_m_irq implies valid (ex_m_valid)", C(CORE, 623, "id_ex_q.valid & id_ex_q.m_op"),
          lambda v, w, s, i, r: v or not i, "ex_m_irq=1, valid=0 ILLEGAL")],
        ["ex_leaves"],
        lambda v, w, s, i, r: (int(v and not w and (not s or i) and not r),),
        "Written once per instruction leaving EX: never under mem_wait, never during "
        "an M hold except the ex_m_irq cycle, never for an instruction a MEM redirect "
        "kills. TASK-001 stage 3: two write-rule mutants needed their own streams.",
        rtl={"ex_leaves": "valid & !mem_wait & !ex_m_stall & !mem_redir"
                          " | valid & !mem_wait & ex_m_irq & !mem_redir"},
        note="The verdict DIFFERS by design of the invariants, not a defect: I2 and I3 make "
             "ex_m_irq imply valid and ~mem_wait, so the derived cover drops those two "
             "literals from the second term. The RTL repeats them; they cost nothing and "
             "keep the expression readable without the invariants.")


def build_dside(wb):
    km = new_kmap_sheet(wb, "D D-side", widths=(14, 40, 30, 16, 40, 12, 12, 12, 12, 12))
    km.sheet_intro("peregrine_top D-side request, hold and response capture",
                   ["One access in flight; a request is held until accepted; an "
                    "error response is not a completion (TASK-005)."])
    decision(
        km, "w_dvalid (D-side request)", f"{TOP}:448-449",
        [("req_pre", "w_dreq_pre (core dmem_req_pre)", C(TOP, 448, "assign w_dvalid = w_dreq_pre & ~r_mem_done & ~w_fi_busy & ~w_ext_busy & ~w_dfault &")),
         ("mem_done", "r_mem_done", C(TOP, 448, "~r_mem_done")),
         ("fi_busy", "w_fi_busy = w_fencei_req & ~r_fi_done", C(TOP, 406, "assign w_fi_busy       = w_fencei_req & ~r_fi_done;")),
         ("ext_busy", "w_ext_busy = dc_clean_req & ~r_ext_done", C(TOP, 407, "assign w_ext_busy      = dc_clean_req & ~r_ext_done;")),
         ("dfault", "w_dfault = r_have & r_have_err", C(TOP, 461, "assign w_dfault = r_have & r_have_err;")),
         ("outst", "r_outstanding", C(TOP, 449, "(~r_outstanding | w_rsp_ok);")),
         ("rsp_ok", "w_rsp_ok = w_rsp_valid & ~w_rsp_err", C(TOP, 447, "assign w_rsp_ok = w_rsp_valid & ~w_rsp_err;")),
         ("ic_stall", "AXIS THE RTL OMITS: w_ic_stall (the I$ hold)", C(TOP, 423, "assign w_other_hold = w_ic_stall | w_fi_busy | w_ext_busy;"))],
        [("I0", "rsp_ok without outst is reachable: amber's response to a clean-all "
                "arrives with nothing outstanding", C(TOP, 598, "r_outstanding, mem_wait) only while r_outstanding is set."),
          None, "no ILLEGAL rows; such rows behave like outst=0")],
        ["w_dvalid"],
        lambda rp, md, fb, eb, df, o, ok, ic: (int(rp and not md and not fb and not eb and not df and (not o or ok)),),
        "w_dvalid is independent of ic_stall (deliberate, TASK-001 stage 7: the I$ hit "
        "is late and amber's accept-cycle lookup sits behind the valid); r_mem_done keeps "
        "an access accepted under an I$ hold from being presented twice.",
        rtl={"w_dvalid": "req_pre & !mem_done & !fi_busy & !ext_busy & !dfault & !outst"
                         " | req_pre & !mem_done & !fi_busy & !ext_busy & !dfault & rsp_ok"})

    decision(
        km, "w_mem_wait (the core's hold)", f"{TOP}:456-458",
        [("other_hold", "w_ic_stall | w_fi_busy | w_ext_busy", C(TOP, 456, "assign w_mem_wait = w_other_hold |")),
         ("req_pre", "w_dreq_pre", C(TOP, 457, "(w_dreq_pre & ~r_mem_done & ~w_dfault & ~w_dhs) |")),
         ("mem_done", "r_mem_done", C(TOP, 457, "~r_mem_done")),
         ("dfault", "w_dfault", C(TOP, 457, "~w_dfault")),
         ("dhs", "w_dhs = w_dvalid & w_dready", C(TOP, 450, "assign w_dhs    = w_dvalid & w_dready;")),
         ("outst", "r_outstanding", C(TOP, 458, "(r_outstanding & ~w_rsp_ok);")),
         ("rsp_ok", "w_rsp_ok", C(TOP, 458, "~w_rsp_ok"))],
        [("I1", "dhs implies req_pre & ~mem_done & ~dfault & (~outst | rsp_ok): "
                "w_dhs needs w_dvalid", C(TOP, 448, "assign w_dvalid = w_dreq_pre"),
          lambda oh, rp, md, df, hs, o, ok: (not hs) or (rp and not md and not df and (not o or ok)),
          "dhs=1 rows that violate the w_dvalid terms ILLEGAL")],
        ["w_mem_wait"],
        lambda oh, rp, md, df, hs, o, ok: (int(oh or (rp and not md and not df and not hs) or (o and not ok)),),
        "A presented, unaccepted access holds; an accepted one waiting for its response "
        "holds; an error response (rsp_ok=0 with outst=1) holds one more cycle. dhs with "
        "other_hold=1 is reachable: an access accepted under an I$ hold.",
        rtl={"w_mem_wait": "other_hold | req_pre & !mem_done & !dfault & !dhs | outst & !rsp_ok"},)

    def cap(mw, mh, rv, o, md):
        if not mw:
            if mh:
                return ("1 (r_mem_data)", "r_mem_err", "0")
            if rv and o and md:
                return ("1 (response)", "0", "0")
            return ("0", "0", "0")
        if rv and o and md:
            return ("hold", "hold", "1 (response, its err)")
        if rv and o:
            return ("1 (response)", "w_rsp_err", "hold")
        return ("hold", "hold", "hold")

    decision(
        km, "response capture next state", f"{TOP}:755-784",
        [("mem_wait", "w_mem_wait", C(TOP, 755, "if (!w_mem_wait) begin")),
         ("mem_have", "r_mem_have", C(TOP, 759, "if (r_mem_have) begin")),
         ("rsp_valid", "w_rsp_valid (by r_tgt)", C(TOP, 704, "w_rsp_valid = w_clint_rsp_valid;")),
         ("outst", "r_outstanding", C(TOP, 779, "end else if (w_rsp_valid && r_outstanding) begin")),
         ("mem_done", "r_mem_done", C(TOP, 775, "if (w_rsp_valid && r_outstanding && r_mem_done) begin"))],
        [("I1", "mem_have implies mem_done: r_mem_have is set only with r_mem_done, and "
                "both clear on the same !w_mem_wait cycle",
          C(TOP, 776, "r_mem_have <= 1'b1;") + ", " + C(TOP, 756, "r_mem_done <= 1'b0;"),
          lambda mw, mh, rv, o, md: md or not mh, "mem_have=1, mem_done=0 ILLEGAL")],
        ["r_have_next", "r_have_err_next", "r_mem_have_next"],
        cap,
        "Under a hold a response is MEM's exactly when r_mem_done (one access in flight); "
        "an error is always captured on the held side, its bit riding to r_have_err and "
        "so to dmem_fault. 'hold' = unchanged.",
        note="mem_have=1 with outst=1 is not excluded: it needs a second accept, which "
             "w_dvalid's ~r_mem_done forbids; the table shows those rows rather than "
             "claim an invariant no gate checks.")


def build_buserr(wb):
    km = new_kmap_sheet(wb, "D bus error", widths=(14, 40, 30, 16, 40, 12, 12, 12))
    km.sheet_intro("The WB bus-error path in peregrine_core (TASK-005)",
                   ["A load or store whose response was an error traps at WB; MEM's "
                    "instruction is killed; the trap goes to the CSR file with WB's PC."])
    decision(
        km, "wb_fault / wb_trap", f"{CORE}:861-862",
        [("cache_en", "CACHE_EN (parameter)", C(CORE, 861, "assign wb_fault  = CACHE_EN")),
         ("dmem_fault", "dmem_fault (port; r_have & r_have_err in peregrine_top)", C(CORE, 167, "input  logic        dmem_fault,")),
         ("wb_valid", "mem_wb_q.valid", C(CORE, 861, "mem_wb_q.valid")),
         ("wb_is_mem", "mem_wb_q.is_mem (a non-trapping load or store)", C(CORE, 1050, "assign mem_wb_d.is_mem    = ex_mem_q.dmem_req & ~mem_trap_any;")),
         ("mem_wait", "mem_wait", C(CORE, 862, "assign wb_trap   = wb_fault & ~mem_wait;"))],
        [],
        ["wb_fault", "wb_trap", "rd_write_blocked"],
        lambda ce, df, v, m, w: (int(ce and df and v and m), int(ce and df and v and m and not w),
                                 int(ce and df and v and m)),
        "One row of four 1s raises wb_fault; wb_trap adds ~mem_wait. wb_fault also "
        "blocks the register-file write " + C(CORE, 1109, "~wb_fault);")
        + " and every MEM commit (D MEM commit sheet).",
        rtl={"wb_fault": "cache_en & dmem_fault & wb_valid & wb_is_mem",
             "wb_trap": "cache_en & dmem_fault & wb_valid & wb_is_mem & !mem_wait"})


# ---------------------------------------------------------------------------
def save_stable(wb, path):
    """openpyxl stamps the time into docProps and every zip entry; pin both so a
    second run is byte-identical."""
    wb.properties.created = FIXED_TIME
    wb.properties.modified = FIXED_TIME
    wb.properties.creator = "gen_peregrine_contracts_kmaps.py"
    wb.properties.lastModifiedBy = "gen_peregrine_contracts_kmaps.py"
    buf = io.BytesIO()
    wb.save(buf)
    src = zipfile.ZipFile(io.BytesIO(buf.getvalue()))
    out = io.BytesIO()
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as dst:
        for info in src.infolist():
            data = src.read(info.filename)
            if info.filename == "docProps/core.xml":
                text = data.decode()
                # openpyxl writes 'modified' as the save time; force it.
                text = re.sub(r"(<dcterms:modified[^>]*>)[^<]*(<)",
                              r"\g<1>2026-01-01T00:00:00Z\g<2>", text)
                data = text.encode()
            zi = zipfile.ZipInfo(info.filename, date_time=(2026, 1, 1, 0, 0, 0))
            zi.compress_type = zipfile.ZIP_DEFLATED
            dst.writestr(zi, data)
    with open(path, "wb") as f:
        f.write(out.getvalue())


def main():
    wb = openpyxl.Workbook()
    del wb[wb.sheetnames[0]]
    build_core_fetch(wb)
    build_core_data(wb)
    build_core_irq(wb)
    build_rvfi(wb)
    build_top(wb)
    build_hazard(wb)
    build_flush_pc(wb)
    build_commit(wb)
    build_munit(wb)
    build_dside(wb)
    build_buserr(wb)
    # The registry is complete only after every builder ran; gate before writing.
    verify_citations(CITES, REPO)
    save_stable(wb, XLSX)
    print(f"wrote {XLSX} ({len(CITES)} citations checked)")
    for name in wb.sheetnames:
        print(" ", name)


if __name__ == "__main__":
    main()
