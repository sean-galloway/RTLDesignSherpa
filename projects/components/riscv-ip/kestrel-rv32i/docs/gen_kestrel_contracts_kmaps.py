#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Generate kestrel_signal_contracts.xlsx for the kestrel-rv32i RTL.

Scope: kestrel-owned logic only -- kestrel_core (rtl/top), kestrel_mem_loader
and kestrel_mem_bram (rtl/fub).  The shared common-rv32i blocks (rv32i_pkg,
rv32i_decode, rv32i_imm_gen, rv32i_alu) get their own workbook in
common-rv32i; here decode appears only as a Python mirror used to PROVE the
invariants kestrel relies on (one-hot control, no rd write on a halt row, no
access size 11), exhaustively over every {opcode, funct3, funct7} key.

Builds, from scratch (rerunnable, byte-stable):
  * CONTRACT sheets, one per interface: Signal / Width / Dir / Driver /
    legal behaviour / invariant / notes, every row checkable against the RTL.
  * DECISION sheets in the three-part form of
    vault/handbook/design/signal-contracts-and-kmaps.md: TERMS (verbatim RTL,
    file:line), INVARIANTS (each a checked predicate that must exclude
    something), and the DECISION TABLE computed by evaluating a Python mirror
    of the cited expression over every term combination; rows an invariant
    forbids are ILLEGAL(In).  Small dense boolean decisions are K-maps through
    bin/kmaps' KmapWriter.kmap with rtl_sop= for the derived-vs-RTL verdict.

Gates (both fail the run):
  * verify_citations: every quoted snippet must sit on its cited line.
  * invariant bite: an invariant that excludes no row, or every row, aborts.
  * mirror checks: the decode invariants are proven over the decode mirror,
    and the shared comparator / two-bit target adds are checked against the
    32-bit reference arithmetic.

Byte stability: openpyxl stamps wall-clock times into docProps/core.xml and
the zip entries; the saved file is rewritten with fixed timestamps.

Method: vault/handbook/design/signal-contracts-and-kmaps.md
Run (after `source env_python`, which puts bin/ on PYTHONPATH):
    python3 projects/components/riscv-ip/kestrel-rv32i/docs/gen_kestrel_contracts_kmaps.py
"""
import itertools
import os
import random
import re
import sys
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
XLSX = os.path.join(HERE, "kestrel_signal_contracts.xlsx")
REPO = os.path.abspath(os.path.join(HERE, *([".."] * 5)))
sys.path.insert(0, os.path.join(REPO, "bin"))

import openpyxl  # noqa: E402

from kmaps.citations import verify_citations  # noqa: E402
from kmaps.writer import contract_sheet, new_kmap_sheet  # noqa: E402

# ---------------------------------------------------------------------------
# RTL paths and the citation registry
# ---------------------------------------------------------------------------
KROOT = "projects/components/riscv-ip/kestrel-rv32i"
CORE = f"{KROOT}/rtl/top/kestrel_core.sv"
LOADER = f"{KROOT}/rtl/fub/kestrel_mem_loader.sv"
BRAM = f"{KROOT}/rtl/fub/kestrel_mem_bram.sv"
DECODE = "projects/components/riscv-ip/common-rv32i/rtl/fub/rv32i_decode.sv"
PKG = "projects/components/riscv-ip/common-rv32i/rtl/includes/rv32i_pkg.sv"

SHORT = {CORE: "kestrel_core.sv", LOADER: "kestrel_mem_loader.sv",
         BRAM: "kestrel_mem_bram.sv", DECODE: "rv32i_decode.sv",
         PKG: "rv32i_pkg.sv"}

CITES = []


def c(path, line, snippet):
    """Register a citation and return its short 'file:line' label."""
    CITES.append((path, line, snippet))
    return f"{SHORT[path]}:{line}"


def term(name, path, line, snippet, values=(0, 1)):
    """A table term: name, verbatim RTL, cite label, value domain."""
    return (name, snippet, c(path, line, snippet), tuple(values))


# ---------------------------------------------------------------------------
# rv32i_decode mirror -- used ONLY to prove the invariants kestrel relies on.
# M_EXT = ZICSR = 0, as kestrel instantiates it (kestrel_core.sv:171).
# ---------------------------------------------------------------------------
OP, OP_IMM, LOAD, STORE, BRANCH = 0b0110011, 0b0010011, 0b0000011, 0b0100011, 0b1100011
JAL, JALR, LUI, AUIPC, SYSTEM, FENCE = 0b1101111, 0b1100111, 0b0110111, 0b0010111, 0b1110011, 0b0001111


def decode_mirror(opcode, f3, f7, imm12=0):
    """Mirror of rv32i_decode.sv:126-247 at M_EXT = ZICSR = 0.

    Returns the control fields kestrel connects (halt is the cause value).
    """
    d = dict(rd_wen=0, dmem_req=0, dmem_we=0, branch=0, jump=0, jalr=0,
             csr_stub=0, halt=0, lui=0)
    if opcode == OP:
        legal = ((f7 == 0) or (f7 == 0b0100000 and f3 in (0, 5)))
        if f7 == 0b0000001:
            d["halt"] = 0xF                      # M_EXT = 0 (:157-159)
        elif legal:
            d["rd_wen"] = 1
        else:
            d["halt"] = 0xF
    elif opcode == OP_IMM:
        if f3 in (0, 2, 3, 4, 6, 7) or (f3 == 1 and f7 == 0) or \
                (f3 == 5 and f7 in (0, 0b0100000)):
            d["rd_wen"] = 1
        else:
            d["halt"] = 0xF
    elif opcode == LOAD:
        if f3 in (0, 1, 2, 4, 5):
            d.update(rd_wen=1, dmem_req=1)
        else:
            d["halt"] = 0xF
    elif opcode == STORE:
        if f3 in (0, 1, 2):
            d.update(dmem_req=1, dmem_we=1)
        else:
            d["halt"] = 0xF
    elif opcode == BRANCH:
        if f3 in (0, 1, 4, 5, 6, 7):
            d["branch"] = 1
        else:
            d["halt"] = 0xF
    elif opcode == JAL:
        d.update(rd_wen=1, jump=1)
    elif opcode == JALR:
        if f3 == 0:
            d.update(rd_wen=1, jalr=1)
        else:
            d["halt"] = 0xF
    elif opcode == LUI:
        d.update(rd_wen=1, lui=1)
    elif opcode == AUIPC:
        d["rd_wen"] = 1
    elif opcode == SYSTEM:
        if f3 == 0:
            d["halt"] = {0x000: 1, 0x001: 2, 0x302: 0}.get(imm12, 0xF)
        elif f3 == 4:
            d["halt"] = 0xF
        else:
            d.update(csr_stub=1, rd_wen=1)
    elif opcode == FENCE:
        if f3 not in (0, 1):
            d["halt"] = 0xF
    else:
        d["halt"] = 0xF
    return d


def all_decodes():
    """Every {opcode, funct3, funct7} key; SYSTEM priv also over imm12."""
    out = []
    for opc in range(128):
        for f3 in range(8):
            for f7 in range(128):
                if opc == SYSTEM and f3 == 0:
                    for imm12 in (0x000, 0x001, 0x302, 0x105, 0x7FF):
                        out.append(((opc, f3, f7, imm12),
                                    decode_mirror(opc, f3, f7, imm12)))
                else:
                    out.append(((opc, f3, f7, 0), decode_mirror(opc, f3, f7)))
    return out


DECODES = all_decodes()
PROOFS = []          # (claim, count) recorded on the Decode contract sheet


def prove(claim, pred):
    """Check pred over every decoded key; abort on a counterexample."""
    for key, d in DECODES:
        if not pred(key, d):
            raise SystemExit(f"DECODE INVARIANT FAILS: {claim} at key {key}: {d}")
    PROOFS.append((claim, len(DECODES)))


def _onehot_le1(*bits):
    return sum(bits) <= 1


prove("at most one of jump / jalr / branch",
      lambda k, d: _onehot_le1(d["jump"], d["jalr"], d["branch"]))
prove("halt row (cause != 0) sets none of rd_wen, dmem_req, jump, jalr, branch",
      lambda k, d: d["halt"] == 0 or not (d["rd_wen"] or d["dmem_req"] or d["jump"]
                                          or d["jalr"] or d["branch"]))
prove("dmem_req excludes jump / jalr / branch",
      lambda k, d: not (d["dmem_req"] and (d["jump"] or d["jalr"] or d["branch"])))
prove("dmem_req implies funct3[1:0] != 2'b11",
      lambda k, d: not d["dmem_req"] or (k[1] & 3) != 3)
prove("load (dmem_req & ~dmem_we) implies funct3 in {000,001,010,100,101}",
      lambda k, d: not (d["dmem_req"] and not d["dmem_we"]) or k[1] in (0, 1, 2, 4, 5))
prove("jump or jalr implies rd_wen",
      lambda k, d: not (d["jump"] or d["jalr"]) or d["rd_wen"])
prove("branch implies funct3 not in {010, 011}",
      lambda k, d: not d["branch"] or k[1] not in (2, 3))
prove("csr_stub, LUI, load and jump/jalr are mutually exclusive",
      lambda k, d: _onehot_le1(d["csr_stub"], d["lui"],
                               int(d["dmem_req"] and not d["dmem_we"]),
                               int(d["jump"] or d["jalr"])))
prove("decode raises only causes 0, 1, 2, F",
      lambda k, d: d["halt"] in (0, 1, 2, 0xF))


# ---------------------------------------------------------------------------
# Mirror checks of the core's arithmetic shortcuts against 32-bit reference
# ---------------------------------------------------------------------------
MASK32 = 0xFFFF_FFFF


def s32(x):
    return x - (1 << 32) if x & 0x8000_0000 else x


def cmp_lt_mirror(rs1, rs2, f3):
    """kestrel_core.sv:342-345 -- one 33-bit signed compare."""
    cmp_signed = (~f3 >> 1) & 1
    a = ((cmp_signed & (rs1 >> 31)) << 32) | rs1
    b = ((cmp_signed & (rs2 >> 31)) << 32) | rs2
    sa = a - (1 << 33) if a >> 32 else a
    sb = b - (1 << 33) if b >> 32 else b
    return int(sa < sb)


def check_comparator():
    edge = [0, 1, 2, 0x7FFF_FFFE, 0x7FFF_FFFF, 0x8000_0000, 0x8000_0001,
            0xFFFF_FFFE, 0xFFFF_FFFF, 0x1234_5678, 0xEDCB_A988]
    rng = random.Random(20261129)
    pairs = [(a, b) for a in edge for b in edge]
    pairs += [(rng.getrandbits(32), rng.getrandbits(32)) for _ in range(20000)]
    n = 0
    for a, b in pairs:
        for f3 in (0b100, 0b101, 0b110, 0b111):
            ref = (s32(a) < s32(b)) if f3 in (0b100, 0b101) else (a < b)
            if cmp_lt_mirror(a, b, f3) != int(ref):
                raise SystemExit(f"COMPARATOR MIRROR FAILS: {a:#x} {b:#x} f3={f3:03b}")
            n += 1
    return n


def check_target_low_bits():
    """tgt_lo_* (two-bit adds, :397-398) == the 32-bit next-PC targets' low bits."""
    rng = random.Random(7)
    n = 0
    for _ in range(4000):
        pc, rs1, imm = (rng.getrandbits(32) for _ in range(3))
        tgt_lo_pc = ((pc & 3) + (imm & 3)) & 3
        tgt_lo_jalr = (((rs1 & 3) + (imm & 3)) & 3) & 0b10
        if tgt_lo_pc != ((pc + imm) & MASK32) & 3:
            raise SystemExit("TARGET MIRROR FAILS (pc + imm)")
        if tgt_lo_jalr != (((rs1 + imm) & MASK32) & 0xFFFF_FFFE) & 3:
            raise SystemExit("TARGET MIRROR FAILS (jalr)")
        n += 1
    return n


N_CMP = check_comparator()
N_TGT = check_target_low_bits()


# ---------------------------------------------------------------------------
# Three-part decision-table writer (term list -> invariants -> table)
# ---------------------------------------------------------------------------
def decision(wb, sheet, title, intro, terms, invariants, outputs, fn, check,
             order="rows in binary order of the term columns, left to right"):
    """terms: from term(); invariants: (id, text, cite, pred(row) or None).

    pred(row) returns True where the combination IS reachable.  Every
    constraining invariant must exclude at least one and not all rows.
    fn(row) -> dict(output -> value[, 'note' -> str]).
    """
    km = new_kmap_sheet(wb, sheet, widths=(26, 30, 22, 14, 14, 14, 14, 40))
    km.sheet_intro(title, intro + [f"Row order: {order}."])
    km.table("TERMS", "", ["term", "definition (verbatim RTL)", "cite", "values"],
             [(n, ex, ct, " / ".join(str(v) for v in vals))
              for n, ex, ct, vals in terms])
    names = [t[0] for t in terms]
    space = [dict(zip(names, combo))
             for combo in itertools.product(*[t[3] for t in terms])]
    inv_rows = []
    for iid, text, cite, pred in invariants:
        if pred is not None:
            excl = sum(1 for r in space if not pred(r))
            if excl == 0:
                raise SystemExit(f"INVARIANT EXCLUDES NOTHING: {sheet} {iid}")
            if excl == len(space):
                raise SystemExit(f"INVARIANT EXCLUDES EVERYTHING: {sheet} {iid}")
            cons = f"{excl} of {len(space)} rows ILLEGAL({iid})"
        else:
            cons = "independence note: excludes nothing, stated on purpose"
        inv_rows.append((iid, text, cite, cons))
    km.table("INVARIANTS", "", ["#", "invariant", "cite", "consequence"],
             inv_rows or [("-", "none: every combination is reachable", "", "")])
    rows = []
    n_legal = 0
    for r in space:
        bad = [iid for iid, _t, _c, p in invariants
               if p is not None and not p(r)]
        cells = [r[n] for n in names]
        if bad:
            rows.append(cells + [f"ILLEGAL({','.join(bad)})"]
                        + ["-"] * len(outputs) + [""])
            continue
        n_legal += 1
        o = fn(r)
        rows.append(cells + ["legal"] + [o[k] for k in outputs]
                    + [o.get("note", "")])
    km.table(f"DECISION TABLE ({n_legal} legal of {len(space)})", "",
             names + ["verdict"] + outputs + ["note"], rows,
             note=f"CHECK BY INSPECTION: {check}")
    return km


def bits(v, n):
    return format(v, f"0{n}b")


# ---------------------------------------------------------------------------
# CONTRACT sheets
# ---------------------------------------------------------------------------
def build_contracts(wb):
    contract_sheet(wb, "C Core clk-rst-wait", "kestrel_core: clock, reset and memory wait",
        "Single clock. The port reset is synchronized inside the core; every "
        "flop and gate uses w_aresetn. Source: " + c(CORE, 127, "reset_sync #("), [
        ("Clock", "clk", "1", "in", "system", "Every flop of the core and the register "
         "file write port.", "single clock domain", ""),
        ("Reset", "rst_n", "1", "in", "system / memory system core_rst_n",
         "Active low, asynchronous assert of unknown deassert quality. u_reset_sync "
         "(N=3) produces w_aresetn; the core leaves reset on the third rising edge "
         "after rst_n rises.", "w_aresetn = rst_n delayed 3 edges on deassert, "
         "immediate on assert", "Board memory systems drive rst_n = core_rst_n = run_q, "
         "so the first beat follows a run write by the synchronizer depth."),
        ("Reset", "w_aresetn (internal)", "1", "int", "u_reset_sync",
         "While low: x0 is written with zero (" + c(CORE, 215, "assign rf_waddr = w_aresetn ? insn[11:7] : 5'd0;")
         + ", " + c(CORE, 216, "assign rf_wen   = rd_wen_eff | ~w_aresetn;") + "), imem_addr_next = "
         "RESET_ADDR, dmem_req = 0, rvfi_valid = 0.", "~w_aresetn |-> rf_wen && rf_waddr == 0 "
         "&& rd_wdata == 0", "halt_now is NOT gated by w_aresetn ("
         + c(CORE, 406, "assign halt_now        = (|halt_cause_eff) & ~mem_wait;")
         + "): during reset `halt` can follow the word at imem_rdata. Benign "
         "(halt_q holds 0 in reset) but visible on the port."),
        ("Wait", "mem_wait", "1", "in", "memory system (kestrel_mem_bram) or tie 0",
         "High: the memories have not answered. Every state update holds (PC, rf "
         "write, halt latch, retire counter), rvfi_valid = 0, halt_now and halt_cause "
         "are masked.", "mem_wait |-> !rvfi_valid && !rf write && pc stable",
         "riscv-formal drives it freely, at most two consecutive waits."),
    ])
    contract_sheet(wb, "C Core fetch", "kestrel_core: instruction fetch port",
        "Fetch is a wire off the PC; imem_addr_next serves a registered-read memory.", [
        ("Fetch", "imem_addr", "32", "out", "pc register",
         "= pc (" + c(CORE, 153, "assign imem_addr = pc;") + "). Changes only on a clock "
         "edge; holds while halt or mem_wait.", "imem_addr[1:0] == 0 in operation "
         "(IALIGN halt keeps targets aligned)", ""),
        ("Fetch", "imem_addr_next", "32", "out", "pc_d mux",
         "= w_aresetn ? pc_d : RESET_ADDR (" + c(CORE, 423, "assign imem_addr_next = w_aresetn ? pc_d : RESET_ADDR;")
         + "); equals the value pc takes at the coming edge.", "pc(t+1) == imem_addr_next(t)",
         "Leave open with a combinational memory."),
        ("Fetch", "imem_rdata", "32", "in", "memory",
         "The word at imem_addr, valid in the cycle (combinational) or in the first "
         "cycle mem_wait is low.", "stable for the cycle it is sampled", ""),
    ])
    contract_sheet(wb, "C Core data", "kestrel_core: data memory port",
        "No write-enable port: a store is dmem_req with dmem_wstrb != 0.", [
        ("Data", "dmem_req", "1", "out", "decode & gates",
         "= dec_dmem_req & w_aresetn & ~halt_q (" + c(CORE, 274, "assign dmem_req   = dec_dmem_req & w_aresetn & ~halt_q;")
         + "). High through both cycles of a block-RAM load (not gated by mem_wait).",
         "dmem_req |-> !halt_q", "Gating by halt_q is what drops causes 4/5 from "
         "halt_cause after detection (sheet D7)."),
        ("Data", "dmem_addr", "32", "out", "u_alu",
         "= {alu_y[31:2], 2'b00} (" + c(CORE, 293, "assign dmem_addr  = {alu_y[31:2], 2'b00};")
         + "): word address of rs1 + imm.", "dmem_addr[1:0] == 0", "Driven every cycle; "
         "qualified by dmem_req."),
        ("Data", "dmem_wstrb", "4", "out", "L/S lanes",
         "(ls_store & ~ls_misalign) ? (ls_size_mask << ls_offset) : 0 ("
         + c(CORE, 295, "assign dmem_wstrb = (ls_store & ~ls_misalign) ? (ls_size_mask << ls_offset) : 4'b0000;")
         + ").", "wstrb in {0000, 0001,0010,0100,1000, 0011,1100, 1111}; zero on a load "
         "and on a misaligned store", "Sheet D3 enumerates every lane."),
        ("Data", "dmem_wdata", "32", "out", "L/S lanes",
         "rs2_data << 8*ls_offset (" + c(CORE, 294, "assign dmem_wdata = rs2_data << {ls_offset, 3'b000};")
         + "). Bytes outside wstrb are don't-care to the memory.", "only strobed bytes "
         "are architecturally written", ""),
        ("Data", "dmem_rdata", "32", "in", "memory",
         "Word at dmem_addr; rotated by ls_offset and size/sign-extended ("
         + c(CORE, 297, "assign ls_rdata_shifted = dmem_rdata >> {ls_offset, 3'b000};") + ").",
         "valid in the cycle mem_wait is low", ""),
    ])
    contract_sheet(wb, "C Core halt", "kestrel_core: halt outputs",
        "Causes from rv32i_pkg; decode raises 1/2/F, the core 3/4/5.", [
        ("Halt", "halt", "1", "out", "halt_q | halt_now",
         c(CORE, 416, "assign halt       = halt_q | halt_now;") + ". High on the detection "
         "cycle, then held by halt_q until reset.", "$rose(halt) |=> halt until reset",
         "Not reset-gated combinationally (halt_now, see C Core clk-rst-wait)."),
        ("Halt", "halt_cause", "4", "out", "halt_cause_eff",
         "mem_wait ? 0 : halt_cause_eff (" + c(CORE, 417, "assign halt_cause = mem_wait ? 4'd0 : halt_cause_eff;")
         + ").", "on the detection cycle, cause in {1,2,3,4,5,F}",
         "SUSPECTED RTL DEFECT: causes 4/5 are NOT held after detection (sheet D7); "
         "causes 1/2/3/F are held because the frozen instruction re-raises them."),
    ])
    rv = [
        ("rvfi_valid", "1", c(CORE, 463, "assign rvfi_valid     = w_aresetn & ~halt_q & ~mem_wait;"),
         "One beat per retired instruction, plus the trap beat; never in reset, while "
         "waiting, or after the halt."),
        ("rvfi_order", "64", c(CORE, 464, "assign rvfi_order     = retire_count;"),
         "0, 1, 2, ... counting rvfi_valid beats (" + c(CORE, 438, "if (rvfi_valid) begin") + ")."),
        ("rvfi_pc_rdata", "32", c(CORE, 465, "assign rvfi_pc_rdata  = pc;"), "PC of the beat."),
        ("rvfi_pc_wdata", "32", c(CORE, 466, "assign rvfi_pc_wdata  = next_pc;"),
         "next_pc; the misaligned target on a cause-3 trap beat."),
        ("rvfi_insn", "32", c(CORE, 467, "assign rvfi_insn      = insn;"), "The word."),
        ("rvfi_trap", "1", c(CORE, 468, "assign rvfi_trap      = halt_now;"),
         "High on the trap beat. Not gated by rvfi_valid: stays high after a 1/2/3/F "
         "halt (meaningless without valid)."),
        ("rvfi_rs1_addr/rs2_addr", "5+5", c(CORE, 469, "assign rvfi_rs1_addr  = insn[19:15];"),
         "Read-port addresses, always reported."),
        ("rvfi_rs1_rdata/rs2_rdata", "32+32", c(CORE, 471, "assign rvfi_rs1_rdata = rs1_data;"),
         "Read data; x0 reads 0 because entry 0 only ever stores 0."),
        ("rvfi_rd_addr/rd_wdata", "5+32", c(CORE, 462, "assign rd_wb          = rd_wen & (insn[11:7] != 5'd0) & ~halt;"),
         "Zero unless rd_wb: no x0, no halt (riscv-formal: rd_addr == 0 -> rd_wdata == 0)."),
        ("rvfi_mem_addr", "32", c(CORE, 475, "assign rvfi_mem_addr  = ls_ok ? dmem_addr : 32'd0;"),
         "Word address (RISCV_FORMAL_ALIGNED_MEM); 0 unless an aligned access."),
        ("rvfi_mem_rmask/wmask", "4+4", c(CORE, 476, "assign rvfi_mem_rmask = (ls_ok & ~dmem_we) ? (ls_size_mask << ls_offset) : 4'd0;"),
         "Lane mask of the access, the same lanes as the store strobes."),
        ("rvfi_mem_rdata/wdata", "32+32", c(CORE, 479, "assign rvfi_mem_wdata = (ls_ok &  dmem_we) ? ((rs2_data & ls_data_mask) << {ls_offset, 3'b000})"),
         "Raw word read / size-truncated store data in its lanes."),
    ]
    contract_sheet(wb, "C Core RVFI", "kestrel_core: RVFI retire channel (NRET = 1)",
        "17 ports. rvfi_halt/intr/mode/ixl are generated by the formal wrapper, not the core.",
        [("RVFI", n, w, "out", "aggregation", beh, cite, "") for n, w, cite, beh in rv])
    contract_sheet(wb, "C Loader", "kestrel_mem_loader: AXIL slave + core side",
        "Two 16384-word distributed-RAM arrays, combinational reads, sticky run bit.", [
        ("AXIL W", "s_axil_aw*/w*/b*", "18/32/4", "in/out", "host / axil4_slave_wr",
         "AW held in wr_addr_q until its W fires (" + c(LOADER, 191, "assign fub_awready = !wr_addr_pending_q || w_fire;")
         + "); one B outstanding (" + c(LOADER, 194, "assign fub_wready  = wr_addr_pending_q && !b_pending_q;")
         + "); bresp always OKAY.", "W never fires without a pending AW", ""),
        ("AXIL W", "memory write", "-", "-", "loader",
         c(LOADER, 242, "assign ld_wr_fire = w_fire && !wr_addr_q[CTRL_BIT] && !run_q;")
         + ": load mode only; run-mode writes dropped, B OKAY.", "ld_wr_fire |-> !run_q",
         "Testplan ML-09."),
        ("AXIL W", "CTRL run", "1", "-", "loader",
         "Set by a W to addr[17]=1 with wstrb[0] & wdata[0] (" + c(LOADER, 216, "if (wr_addr_q[CTRL_BIT] && fub_wstrb[0] && fub_wdata[0]) begin")
         + "); sticky until aresetn.", "run_q never falls except on reset", ""),
        ("AXIL R", "s_axil_ar*/r*", "18/32", "in/out", "axil4_slave_rd",
         "Single-cycle combinational beat: " + c(LOADER, 311, "assign fub_arready = fub_rready;")
         + ", " + c(LOADER, 312, "assign fub_rvalid  = fub_arvalid;") + ".", "R data stable "
         "while held in the R skid", ""),
        ("Index", "array word index", "14", "-", "loader",
         "Byte-address bits [13:0] on every port (" + c(LOADER, 243, "assign ld_wr_idx  = wr_addr_q[WORD_IDX_W-1:0];")
         + ", " + c(LOADER, 250, "assign core_wr_idx  = dmem_addr[WORD_IDX_W-1:0];") + ").",
         "AXIL byte 4k and core byte 4k hit the same word",
         "SUSPECTED RTL DEFECT (or header drift): the header says addr[15:2]; the RTL "
         "indexes with a byte address, so 3/4 of each array is unreachable by the core "
         "and the core window is 16 KB per region, aliasing every 0x4000."),
        ("Core", "imem_rdata / dmem_rdata", "32", "out", "arrays",
         "Array picked by address bit 16 on both ports (" + c(LOADER, 302, "assign imem_rdata = imem_addr[DMEM_BIT] ? dmem[imem_addr[WORD_IDX_W-1:0]]")
         + ").", "unified map: same address, same word on every port", ""),
        ("Core", "core store", "-", "-", "core",
         c(LOADER, 249, "assign core_wr_fire = run_q && dmem_req && (dmem_wstrb != CORE_STRB_NONE);"),
         "core_wr_fire |-> run_q", "Sheet D14."),
        ("Core", "core_rst_n", "1", "out", "run_q",
         c(LOADER, 169, "assign core_rst_n = run_q;"), "core held while !run_q", ""),
    ])
    contract_sheet(wb, "C BRAM", "kestrel_mem_bram: AXIL slave + core side",
        "One 4096-word block RAM, registered reads on both ports, run writable both ways.", [
        ("Core", "imem_addr_next -> imem_rdata", "32/32", "in/out", "port A",
         c(BRAM, 164, "assign a_idx      = imem_addr_next[IDX_W+1:2];") + "; read every cycle, "
         "so imem_rdata(t+1) = mem[imem_addr_next(t)] = mem[pc(t+1)].",
         "imem_rdata is the word at the core's pc", "Store/fetch to the same word on one "
         "edge: either value (no FENCE.I between them)."),
        ("Core", "mem_wait", "1", "out", "load wait",
         c(BRAM, 178, "assign mem_wait   = run_q && is_load_op && !load_phase_q;")
         + "; " + c(BRAM, 183, "else                        load_phase_q <= mem_wait;"),
         "a load executes over exactly two core cycles",
         "SUSPECTED RTL DEFECT: run_q, not the core's internal reset; a load at "
         "RESET_ADDR misses its wait (sheet D11)."),
        ("Core", "dmem_* / port B", "-", "in/out", "port B owner",
         c(BRAM, 176, "assign core_b     = run_q && dmem_req;") + " always wins port B.",
         "core_b |-> !ar_fire && !ld_wr", "Sheet D12."),
        ("Core", "core_rst_n / o_run / o_halted", "1", "out", "run/status",
         c(BRAM, 156, "assign core_rst_n = run_q;"), "core held while !run_q", ""),
        ("AXIL W", "memory / CTRL write", "-", "-", "write holding",
         c(BRAM, 244, "assign ld_wr  = w_fire && !wr_addr_q[REG_BIT] && !run_q;") + "; "
         + c(BRAM, 245, "assign reg_wr = w_fire &&  wr_addr_q[REG_BIT] && (wr_addr_q[4:2] == 3'd0) && fub_wstrb[0];"),
         "memory writes only in load mode; only offset 0 is writable", "B always OKAY."),
        ("AXIL R", "AR accept", "1", "out", "read stages",
         c(BRAM, 272, "assign fub_arready = !rd_wait_q && !rd_full_q && !ld_wr && !core_b;"),
         "one read in flight; never while port B is owned", "Two registered stages."),
        ("Status", "halted / cause", "1/4", "-", "run/status",
         "Latched once on " + c(BRAM, 352, "if (halt && !mem_wait) begin") + " while run & !halted.",
         "cause_q holds the detection-cycle cause (valid for 4/5)", "Sheet D13."),
    ])
    rows = [("Decode", n, "-", "int", "rv32i_decode mirror",
             f"PROVEN over {cnt} decode keys (every opcode x funct3 x funct7; SYSTEM "
             "priv over imm12 000/001/302/105/7FF).", "", "")
            for n, cnt in PROOFS]
    rows.insert(0, ("Decode", "parameters", "-", "-", "kestrel_core u_decode",
                    "M_EXT = ZICSR = 0 (defaults; kestrel overrides neither): "
                    + c(DECODE, 35, "parameter bit M_EXT = 1'b0,") + ", "
                    + c(DECODE, 36, "parameter bit ZICSR = 1'b0"),
                    "m_op = csr_op = mret = 0", "The mirror in this generator models "
                    "exactly this configuration."))
    contract_sheet(wb, "C Decode use", "rv32i_decode -> kestrel_core: what kestrel relies on",
        "Not a description of decode (that is the common-rv32i workbook) but the "
        "properties of its outputs kestrel's logic depends on, each proven over a "
        "Python mirror of rv32i_decode.sv at kestrel's parameters.", rows)


# ---------------------------------------------------------------------------
# DECISION sheets -- kestrel_core
# ---------------------------------------------------------------------------
def build_next_pc(wb):
    terms = [term("jump", CORE, 364, "if (jump || jalr) begin"),
             term("jalr", CORE, 365, "next_pc = jalr ? ((rs1_data + imm) & JALR_ALIGN_MASK) : (pc + imm);"),
             term("branch", CORE, 359, "assign branch_taken = branch & branch_cond;"),
             term("branch_cond", CORE, 347, "always_comb begin")]
    inv = [("I1", "at most one of jump / jalr / branch (decode mirror, proven)",
            c(DECODE, 194, "{OPCODE_JAL,  F3_DC, F7_DC}"),
            lambda r: r["jump"] + r["jalr"] + r["branch"] <= 1)]

    def fn(r):
        if r["jump"] or r["jalr"]:
            src = "(rs1_data + imm) & ~1" if r["jalr"] else "pc + imm"
        elif r["branch"] and r["branch_cond"]:
            src = "pc + imm"
        else:
            src = "pc + 4"
        note = "branch_cond is a don't-care here" if not r["branch"] and r["branch_cond"] else ""
        return {"next_pc": src, "note": note}
    decision(wb, "D1 next-PC", "next_pc mux (" + c(CORE, 367, "next_pc = pc + imm;") + ")",
             ["The targets are the mux's own adds; alu_y is not a next-PC source.",
              "pc_d = (halt || mem_wait) ? pc : next_pc (" + c(CORE, 422, "assign pc_d           = (halt || mem_wait) ? pc : next_pc;")
              + ") is mapped on D10."], terms, inv, ["next_pc"], fn,
             "rows with two of jump/jalr/branch set must all be ILLEGAL(I1); a legal one "
             "means a decode row started setting two transfer bits.")


def build_branch_cond(wb):
    terms = [term("funct3", CORE, 156, "assign funct3    = insn[14:12];",
                  [bits(v, 3) for v in range(8)]),
             term("cmp_eq", CORE, 343, "assign cmp_eq     = (rs1_data == rs2_data);"),
             term("cmp_lt", CORE, 344, "assign cmp_lt     = ($signed({cmp_signed & rs1_data[31], rs1_data})")]
    c(CORE, 345, "< $signed({cmp_signed & rs2_data[31], rs2_data}));")
    c(CORE, 342, "assign cmp_signed = ~funct3[1];")
    inv = [("I1", "cmp_eq implies !cmp_lt (equal operands are not less-than, signed or unsigned)",
            c(CORE, 343, "assign cmp_eq     = (rs1_data == rs2_data);"),
            lambda r: not (r["cmp_eq"] and r["cmp_lt"])),
           ("I2", "branch = 1 implies funct3 not in {010, 011} (decode mirror, proven): those "
            "rows are reachable for branch_cond but never become branch_taken",
            c(DECODE, 186, "{OPCODE_BRANCH, F3_ADD,  F7_DC}"), None)]
    table = {"000": ("eq", "BEQ"), "001": ("~eq", "BNE"), "100": ("lt", "BLT"),
             "101": ("~lt", "BGE"), "110": ("lt", "BLTU"), "111": ("~lt", "BGEU")}

    def fn(r):
        f = r["funct3"]
        if f not in table:
            return {"branch_cond": 0, "insn": "-", "note": "default arm; not a branch (I2)"}
        sel, nm = table[f]
        v = {"eq": r["cmp_eq"], "~eq": 1 - r["cmp_eq"], "lt": r["cmp_lt"],
             "~lt": 1 - r["cmp_lt"]}[sel]
        sgn = "signed" if f[1] == "0" else "unsigned"
        return {"branch_cond": v, "insn": nm,
                "note": f"cmp_lt is {sgn} here (cmp_signed = ~funct3[1])"}
    decision(wb, "D2 branch cond", "branch_cond (" + c(CORE, 348, "unique case (funct3)") + ")",
             [f"MIRROR CHECK: the single 33-bit comparator (cmp_signed extension) equals "
              f"signed/unsigned less-than on {N_CMP} (operand, funct3) vectors "
              "(edge values plus a fixed-seed random set).",
              "Taken: branch_taken = branch & branch_cond."],
             terms, inv, ["branch_cond", "insn"], fn,
             "every (cmp_eq=1, cmp_lt=1) row is ILLEGAL(I1); for each of the six branch "
             "funct3 values the two legal non-equal rows differ only in the lt column.",
             order="funct3 ascending, then cmp_eq, cmp_lt")


SIZE = {"00": ("byte", 0b0001), "01": ("half", 0b0011), "10": ("word", 0b1111),
        "11": ("word(default)", 0b1111)}


def build_ls_lanes(wb):
    terms = [term("size=funct3[1:0]", CORE, 281, "unique case (funct3[1:0])",
                  ["00", "01", "10", "11"]),
             term("ls_offset", CORE, 278, "assign ls_offset  = rs1_data[1:0] + imm[1:0];",
                  ["00", "01", "10", "11"]),
             term("store", CORE, 277, "assign ls_store   = dmem_req & dmem_we;")]
    c(CORE, 288, "assign ls_misalign = ls_active & ((funct3[1:0] == 2'b01) ? ls_offset[0]")
    c(CORE, 289, ": (funct3[1:0] == 2'b10) ? (ls_offset != 2'b00)")
    inv = [("I1", "an access (dmem_req) never has funct3[1:0] = 11 (decode mirror, proven)",
            c(DECODE, 176, "{OPCODE_LOAD, F3_SLT, F7_DC}"),
            lambda r: r["size=funct3[1:0]"] != "11")]

    def fn(r):
        sz, mask = SIZE[r["size=funct3[1:0]"]]
        off = int(r["ls_offset"], 2)
        f = r["size=funct3[1:0]"]
        mis = (off & 1) if f == "01" else (int(off != 0) if f == "10" else 0)
        lanes = (mask << off) & 0xF
        spill = (mask << off) > 0xF
        if mis:
            cause = "5 SALIGN" if r["store"] else "4 LALIGN"
            return {"ls_misalign": 1, "dmem_wstrb": "0000", "rvfi_mask": "0000",
                    "halt_cause": cause, "note": "access performs nothing; trap beat"}
        return {"ls_misalign": 0,
                "dmem_wstrb": bits(lanes, 4) if r["store"] else "0000",
                "rvfi_mask": ("w " if r["store"] else "r ") + bits(lanes, 4),
                "halt_cause": "0",
                "note": "SPILL past lane 3 would be a defect" if spill else ""}
    decision(wb, "D3 LS lanes", "load/store lanes and the misaligned halt",
             ["dmem_wstrb = (ls_store & ~ls_misalign) ? (ls_size_mask << ls_offset) : 0 ("
              + c(CORE, 295, "assign dmem_wstrb = (ls_store & ~ls_misalign) ? (ls_size_mask << ls_offset) : 4'b0000;") + ").",
              "rvfi masks: " + c(CORE, 477, "assign rvfi_mem_wmask = (ls_ok &  dmem_we) ? (ls_size_mask << ls_offset) : 4'd0;"),
              "Every row assumes dmem_req = 1 (otherwise ls_active = 0: no strobe, no halt)."],
             terms, inv, ["ls_misalign", "dmem_wstrb", "rvfi_mask", "halt_cause"], fn,
             "every legal aligned row keeps its mask inside lanes 3..0 (no SPILL note); "
             "halves halt at offsets 01/11, words at 01/10/11, bytes never.",
             order="size, offset, store")


def build_load_extend(wb):
    terms = [term("funct3", CORE, 300, "unique case (funct3)", [bits(v, 3) for v in range(8)])]
    inv = [("I1", "a load has funct3 in {000,001,010,100,101} (decode mirror, proven)",
            c(DECODE, 178, "{OPCODE_LOAD, F3_SR,  F7_DC}"),
            lambda r: r["funct3"] in ("000", "001", "010", "100", "101"))]
    m = {"000": ("LB", "sext byte", c(CORE, 301, "3'b000:  ls_load_data = {{24{ls_rdata_shifted[7]}},  ls_rdata_shifted[7:0]};")),
         "100": ("LBU", "zext byte", c(CORE, 302, "3'b100:  ls_load_data = {24'b0,                      ls_rdata_shifted[7:0]};")),
         "001": ("LH", "sext half", c(CORE, 303, "3'b001:  ls_load_data = {{16{ls_rdata_shifted[15]}}, ls_rdata_shifted[15:0]};")),
         "101": ("LHU", "zext half", c(CORE, 304, "3'b101:  ls_load_data = {16'b0,                      ls_rdata_shifted[15:0]};")),
         "010": ("LW", "dmem_rdata raw", c(CORE, 305, "default: ls_load_data = dmem_rdata;"))}

    def fn(r):
        nm, ex, ct = m[r["funct3"]]
        return {"insn": nm, "ls_load_data": ex, "cite": ct}
    decision(wb, "D4 load extend", "load size/sign select", [
        "LW takes dmem_rdata unrotated: correct because an aligned word has offset 0 "
        "(D3), and a misaligned one halts without writing."],
        terms, inv, ["insn", "ls_load_data", "cite"], fn,
        "funct3 011/110/111 ILLEGAL(I1); the default arm serves LW only.")


def build_ialign(wb):
    terms = [term("jump", CORE, 399, "assign misalign_link   = (jump & (tgt_lo_pc != 2'b00)) | (jalr & (tgt_lo_jalr != 2'b00));"),
             ("jalr", "(same line)", "kestrel_core.sv:399", (0, 1)),
             term("branch_taken", CORE, 400, "assign misalign_branch = branch_taken & (tgt_lo_pc != 2'b00);"),
             term("lo_pc!=0", CORE, 397, "assign tgt_lo_pc       = pc[1:0] + imm[1:0];"),
             term("lo_jalr!=0", CORE, 398, "assign tgt_lo_jalr     = (rs1_data[1:0] + imm[1:0]) & 2'b10;")]
    inv = [("I1", "at most one of jump / jalr / branch_taken (decode mirror, proven)",
            c(DECODE, 195, "{OPCODE_JALR, F3_ADD, F7_DC}"),
            lambda r: r["jump"] + r["jalr"] + r["branch_taken"] <= 1)]

    def fn(r):
        link = (r["jump"] and r["lo_pc!=0"]) or (r["jalr"] and r["lo_jalr!=0"])
        br = r["branch_taken"] and r["lo_pc!=0"]
        note = ""
        if link:
            note = "rd write suppressed by ~misalign_link (D9)"
        elif br:
            note = "branch writes no rd; not on the rd_wen_eff path"
        return {"misalign_link": int(link), "misalign_branch": int(br),
                "misalign_target": int(link or br), "note": note}
    decision(wb, "D5 IALIGN", "instruction-address-misaligned halt (cause 3)",
             [f"MIRROR CHECK: tgt_lo_pc and tgt_lo_jalr equal the low bits of the 32-bit "
              f"targets pc + imm and (rs1 + imm) & ~1 on {N_TGT} random (pc, rs1, imm).",
              "misalign_target = " + c(CORE, 401, "assign misalign_target = misalign_link | misalign_branch;")],
             terms, inv, ["misalign_link", "misalign_branch", "misalign_target"], fn,
             "with no transfer bit set every row is 0; JALR rows ignore lo_pc, JAL and "
             "branch rows ignore lo_jalr.")


def build_halt_cause(wb):
    terms = [term("dec_halt_cause", CORE, 402, "assign halt_cause_eff  = dec_halt_cause",
                  ["0", "1", "2", "F"]),
             term("misalign_target", CORE, 403, "| (misalign_target ? HALT_IALIGN : HALT_NONE)"),
             term("ls_misalign", CORE, 404, "| (ls_misalign ? (dmem_we ? HALT_SALIGN : HALT_LALIGN)"),
             ("dmem_we", "decode output (internal)", "kestrel_core.sv:404", (0, 1)),
             term("mem_wait", CORE, 417, "assign halt_cause = mem_wait ? 4'd0 : halt_cause_eff;")]
    inv = [("I1", "a decode halt row has no jump/jalr/branch, so misalign_target = 0",
            c(DECODE, 245, "halt_cause = HALT_ILL;"),
            lambda r: r["dec_halt_cause"] == "0" or not r["misalign_target"]),
           ("I2", "a decode halt row has no dmem_req, so ls_misalign = 0",
            c(CORE, 275, "assign ls_active  = dmem_req;"),
            lambda r: r["dec_halt_cause"] == "0" or not r["ls_misalign"]),
           ("I3", "an access row has no transfer bit: misalign_target and ls_misalign exclusive",
            c(CORE, 288, "assign ls_misalign = ls_active & ((funct3[1:0] == 2'b01) ? ls_offset[0]"),
            lambda r: not (r["misalign_target"] and r["ls_misalign"])),
           ("I4", "dmem_we = 1 only on store rows, which raise no decode halt",
            c(DECODE, 181, "{OPCODE_STORE, F3_ADD, F7_DC}"),
            lambda r: not r["dmem_we"] or r["dec_halt_cause"] == "0")]

    def fn(r):
        v = int(r["dec_halt_cause"], 16)
        if r["misalign_target"]:
            v |= 3
        if r["ls_misalign"]:
            v |= 5 if r["dmem_we"] else 4
        now = int(v != 0 and not r["mem_wait"])
        port = 0 if r["mem_wait"] else v
        return {"halt_cause_eff": format(v, "X"), "halt_now": now,
                "halt_cause": format(port, "X"),
                "note": "masked: retires on the cycle the wait drops" if v and r["mem_wait"] else ""}
    decision(wb, "D6 halt cause", "halt_cause_eff, halt_now and the halt_cause port",
             ["halt_now = " + c(CORE, 406, "assign halt_now        = (|halt_cause_eff) & ~mem_wait;"),
              "The OR is safe only because I1-I3 make the sources exclusive: an OR of two "
              "nonzero causes would be a third, wrong, cause."],
             terms, inv, ["halt_cause_eff", "halt_now", "halt_cause"], fn,
             "every legal row has at most one source nonzero, so halt_cause_eff is always "
             "one of 0,1,2,3,4,5,F; a value like 7 would mean the exclusivity broke.")


def build_cause_hold(wb):
    terms = [term("halt_q", CORE, 412, "halt_q <= halt_q | halt_now;   // halt_now is masked by mem_wait"),
             ("source", "class of the halting instruction", "kestrel_core.sv:402-405",
              ("decode 1/2/F", "IALIGN 3", "L/S align 4/5")),
             term("[omitted] dmem_req", CORE, 274, "assign dmem_req   = dec_dmem_req & w_aresetn & ~halt_q;")]
    inv = [("I1", "dmem_req = 0 whenever halt_q = 1 (dmem_req is gated by ~halt_q)",
            c(CORE, 274, "assign dmem_req   = dec_dmem_req & w_aresetn & ~halt_q;"),
            lambda r: not (r["halt_q"] and r["[omitted] dmem_req"])),
           ("I2", "only an access row has dmem_req = 1; a decode or IALIGN halt row has none",
            c(DECODE, 245, "halt_cause = HALT_ILL;"),
            lambda r: r["source"] == "L/S align 4/5" or not r["[omitted] dmem_req"]),
           ("I3", "an L/S-align source on the detection cycle needs dmem_req = 1",
            c(CORE, 275, "assign ls_active  = dmem_req;"),
            lambda r: r["source"] != "L/S align 4/5" or r["halt_q"] or r["[omitted] dmem_req"])]

    def fn(r):
        if not r["halt_q"]:
            return {"halt": 1, "halt_cause": "cause", "rvfi_trap": 1,
                    "note": "detection cycle (mem_wait = 0)"}
        if r["source"] == "L/S align 4/5":
            return {"halt": 1, "halt_cause": "0", "rvfi_trap": 0,
                    "note": "HAZARD: cause lost after detection (SUSPECTED RTL DEFECT)"}
        return {"halt": 1, "halt_cause": "cause (held)", "rvfi_trap": 1,
                "note": "frozen instruction re-raises the cause; rvfi_valid = 0"}
    decision(wb, "D7 cause hold", "is halt_cause held after the halt? (the omitted-axis map)",
             ["Carries dmem_req as an axis because the HOLD depends on it while the cause "
              "logic does not mention halt_q at all: ls_active = dmem_req, and dmem_req is "
              "gated by ~halt_q.",
              "The HAS promised 'cause held on halt_cause until reset'. Not established: "
              "whether any consumer other than kestrel_mem_bram (which latches cause_q on "
              "the detection cycle) reads halt_cause after the halt; a directed test that "
              "samples halt_cause two cycles after a misaligned lh would settle it."],
             terms, inv, ["halt", "halt_cause", "rvfi_trap"], fn,
             "exactly one legal row is a HAZARD: halt_q = 1 with an L/S-align source. If a "
             "fix holds the cause (e.g. a cause register), that row turns to 'held'.")


def build_writeback(wb):
    terms = [term("csr_stub", CORE, 322, "assign rd_wdata   = (csr_stub || (rf_waddr == 5'd0)) ? 32'd0 :"),
             ("waddr0", "rf_waddr == 5'd0", "kestrel_core.sv:322", (0, 1)),
             term("lui", CORE, 323, "(opcode == OPCODE_LUI) ? imm          :"),
             term("ls_load", CORE, 324, "ls_load                ? ls_load_data :"),
             term("link", CORE, 325, "(jump || jalr)         ? (pc + PC_INCR) : alu_y;")]
    inv = [("I1", "csr_stub, LUI, load and jump/jalr are mutually exclusive (decode mirror, proven)",
            c(DECODE, 232, "csr_stub = ~ZICSR;"),
            lambda r: r["csr_stub"] + r["lui"] + r["ls_load"] + r["link"] <= 1)]

    def fn(r):
        if r["csr_stub"] or r["waddr0"]:
            src = "32'd0"
            note = "x0 kept zero by writing it" if r["waddr0"] else "CSR stub"
        elif r["lui"]:
            src, note = "imm", ""
        elif r["ls_load"]:
            src, note = "ls_load_data", ""
        elif r["link"]:
            src, note = "pc + 4", ""
        else:
            src, note = "alu_y", ""
        return {"rd_wdata": src, "note": note}
    decision(wb, "D8 writeback", "rd_wdata priority mux", [
        "rf_waddr = w_aresetn ? insn[11:7] : 0 (" + c(CORE, 215, "assign rf_waddr = w_aresetn ? insn[11:7] : 5'd0;")
        + "): the waddr0 term is also the reset write of x0.",
        "Because I1 makes the selects exclusive, the priority order is not doing any "
        "work except for waddr0, which must win over every source."],
        terms, inv, ["rd_wdata"], fn,
        "every waddr0 = 1 legal row writes 32'd0; rows with two selects are ILLEGAL(I1).")


def build_kmaps(wb):
    km = new_kmap_sheet(wb, "D9 rd_wen_eff")
    km.sheet_intro("rd_wen_eff -- the register-write gate", [
        "Carries dec_halt (the decode halt) as an axis the RTL does NOT read: the gate is "
        "claimed equivalent to gating with `halt`, which is true only if no decode halt "
        "row sets rd_wen.  The map shows independence from dec_halt."])
    km.kmap("rd_wen_eff", c(CORE, 321, "assign rd_wen_eff = rd_wen & ~halt_q & ~mem_wait & ~misalign_link & ~ls_misalign;"),
            "rd_wen & ~halt_q & ~mem_wait & ~misalign_link & ~ls_misalign",
            [("rd_wen", "decode rd_wen", "rv32i_decode.sv"),
             ("halt_q", "halt holding flop", c(CORE, 412, "halt_q <= halt_q | halt_now;   // halt_now is masked by mem_wait")),
             ("mem_wait", "port", "kestrel_core.sv:76"),
             ("misalign_link", "JAL/JALR target misaligned", "kestrel_core.sv:399"),
             ("ls_misalign", "access misaligned", "kestrel_core.sv:288"),
             ("dec_halt", "|dec_halt_cause (omitted axis)", "kestrel_core.sv:402")],
            lambda rw, hq, mw, ml, lm, dh: rw and not hq and not mw and not ml and not lm,
            "the map is identical on the dec_halt=0 and dec_halt=1 pages wherever rd_wen=1 "
            "is reachable; dec_halt=1 & rd_wen=1 is X by R1.",
            depends_only_on="rd_wen, halt_q, mem_wait, misalign_link, ls_misalign as "
            "written; dec_halt and misalign_branch are excluded because no halt row and no "
            "branch row sets rd_wen (C Decode use, proven).",
            relations=[("R1: dec_halt implies !rd_wen (decode mirror)",
                        lambda rw, hq, mw, ml, lm, dh: not (dh and rw), "rv32i_decode.sv:245"),
                       ("R2: misalign_link implies rd_wen (JAL/JALR set rd_wen)",
                        lambda rw, hq, mw, ml, lm, dh: not ml or rw, "rv32i_decode.sv:194"),
                       ("R3: halt_q implies !ls_misalign (dmem_req gated by ~halt_q)",
                        lambda rw, hq, mw, ml, lm, dh: not (hq and lm), "kestrel_core.sv:274")],
            rtl_sop="rd_wen & !halt_q & !mem_wait & !misalign_link & !ls_misalign")

    km = new_kmap_sheet(wb, "D10 gates")
    km.sheet_intro("Small core gates: pc hold, rvfi_valid, dmem_req", [
        "dmem_req carries mem_wait as an omitted axis: it is NOT gated by the wait, by "
        "design -- kestrel_mem_bram needs the request on both cycles of a load."])
    km.kmap("pc hold", c(CORE, 422, "assign pc_d           = (halt || mem_wait) ? pc : next_pc;"),
            "hold = halt | mem_wait",
            [("halt", "halt_q | halt_now", "kestrel_core.sv:416"),
             ("mem_wait", "port", "kestrel_core.sv:76")],
            lambda h, w: h or w, "only (0,0) advances the PC.",
            depends_only_on="halt and mem_wait; reset is the flop's own reset.",
            rtl_sop="halt | mem_wait")
    km.kmap("rvfi_valid", c(CORE, 463, "assign rvfi_valid     = w_aresetn & ~halt_q & ~mem_wait;"),
            "w_aresetn & ~halt_q & ~mem_wait",
            [("w_aresetn", "synchronized reset", c(CORE, 136, ".sync_rst_n (w_aresetn)")),
             ("halt_q", "halt holding flop", "kestrel_core.sv:412"),
             ("mem_wait", "port", "kestrel_core.sv:76"),
             ("halt_now", "trap condition (omitted axis)", "kestrel_core.sv:406")],
            lambda r, hq, mw, hn: r and not hq and not mw,
            "halt_now is absent by design: the trap beat must be VALID; the map is flat in it.",
            depends_only_on="the three terms written; halt_now enters only rvfi_trap.",
            relations=[("R1: mem_wait implies !halt_now (halt_now is masked by mem_wait)",
                        lambda r, hq, mw, hn: not (mw and hn), "kestrel_core.sv:406")],
            rtl_sop="w_aresetn & !halt_q & !mem_wait")
    km.kmap("dmem_req", c(CORE, 274, "assign dmem_req   = dec_dmem_req & w_aresetn & ~halt_q;"),
            "dec_dmem_req & w_aresetn & ~halt_q",
            [("dec_dmem_req", "decode dmem_req", "kestrel_core.sv:178"),
             ("w_aresetn", "synchronized reset", "kestrel_core.sv:136"),
             ("halt_q", "halt holding flop", "kestrel_core.sv:412"),
             ("mem_wait", "port (omitted axis)", "kestrel_core.sv:76")],
            lambda d, r, hq, mw: d and r and not hq,
            "the two mem_wait columns are identical: the request is held through a wait.",
            depends_only_on="dec_dmem_req, w_aresetn, halt_q.",
            relations=[("mem_wait is independent of the request terms (examined, unconstrained)",
                        None, "kestrel_mem_bram.sv:178")],
            rtl_sop="dec_dmem_req & w_aresetn & !halt_q")


# ---------------------------------------------------------------------------
# DECISION sheets -- memory systems
# ---------------------------------------------------------------------------
def build_bram_wait(wb):
    terms = [term("run_q", BRAM, 178, "assign mem_wait   = run_q && is_load_op && !load_phase_q;"),
             term("is_load_op", BRAM, 177, "assign is_load_op = (imem_rdata[6:0] == OPCODE_LOAD);"),
             term("load_phase_q", BRAM, 183, "else                        load_phase_q <= mem_wait;"),
             ("[omitted] core_in_reset", "kestrel_core w_aresetn == 0 (3 edges after run rises)",
              c(CORE, 128, ".N             (3),"), (0, 1))]
    inv = [("I1", "run_q = 0 implies the core is in reset (core_rst_n = run_q)",
            c(BRAM, 156, "assign core_rst_n = run_q;"),
            lambda r: r["run_q"] or r["[omitted] core_in_reset"])]

    def fn(r):
        mw = int(r["run_q"] and r["is_load_op"] and not r["load_phase_q"])
        if r["[omitted] core_in_reset"]:
            note = ("HAZARD: wait phase advances while the core cannot use it" if
                    r["run_q"] and r["is_load_op"] else "core in reset: mem_wait unused")
        elif r["is_load_op"]:
            note = ("first cycle of the load: core holds" if mw else
                    "second cycle: port-B word valid, load retires")
        else:
            note = "not a load: no wait"
        return {"mem_wait": mw, "note": note}
    decision(wb, "D11 BRAM wait", "kestrel_mem_bram load wait", [
        "Carries the core's internal reset as an axis the RTL does not read.",
        "Sequence (N = 3, load at RESET_ADDR): run rises; three reset cycles see "
        "mem_wait = 1,0,1 and load_phase_q = 0,1,0; the first execute cycle has "
        "load_phase_q = 1, so mem_wait = 0 and the load retires with a port-B word "
        "the core never requested (dmem_req is 0 in reset). SUSPECTED RTL DEFECT; a "
        "test whose first instruction is a load would settle it.",
        "The phase bit itself: " + c(BRAM, 183, "else                        load_phase_q <= mem_wait;")],
        terms, inv, ["mem_wait"], fn,
        "core_in_reset = 0 rows behave as specified; the two HAZARD rows are the finding.")


def build_bram_portb(wb):
    terms = [term("core_b", BRAM, 176, "assign core_b     = run_q && dmem_req;"),
             term("ld_wr", BRAM, 244, "assign ld_wr  = w_fire && !wr_addr_q[REG_BIT] && !run_q;"),
             term("ar_fire", BRAM, 273, "assign ar_fire     = fub_arvalid && fub_arready;")]
    inv = [("I1", "core_b needs run_q, ld_wr needs !run_q: never both",
            c(BRAM, 244, "assign ld_wr  = w_fire && !wr_addr_q[REG_BIT] && !run_q;"),
            lambda r: not (r["core_b"] and r["ld_wr"])),
           ("I2", "ar_fire needs !ld_wr && !core_b",
            c(BRAM, 272, "assign fub_arready = !rd_wait_q && !rd_full_q && !ld_wr && !core_b;"),
            lambda r: not (r["ar_fire"] and (r["ld_wr"] or r["core_b"])))]

    def fn(r):
        if r["core_b"]:
            return {"owner": "core", "b_en": 1, "b_we": "dmem_wstrb", "b_idx": "dmem_addr"}
        if r["ld_wr"]:
            return {"owner": "loader write", "b_en": 1, "b_we": "fub_wstrb", "b_idx": "wr_addr_q"}
        if r["ar_fire"]:
            return {"owner": "AXIL read", "b_en": 1, "b_we": "0000", "b_idx": "fub_araddr"}
        return {"owner": "idle", "b_en": 0, "b_we": "0000", "b_idx": "fub_araddr (unused)"}
    decision(wb, "D12 BRAM port B", "kestrel_mem_bram port-B owner (" + c(BRAM, 312, "if (core_b) begin") + ")",
             ["b_en/b_we/b_idx else-branch: " + c(BRAM, 318, "b_en  = ld_wr || ar_fire;") + ", "
              + c(BRAM, 319, "b_we  = ld_wr ? fub_wstrb : 4'b0000;") + ", "
              + c(BRAM, 321, "b_idx = ld_wr ? wr_addr_q[IDX_W+1:2] : fub_araddr[IDX_W+1:2];")],
             terms, inv, ["owner", "b_en", "b_we", "b_idx"], fn,
             "exactly four legal rows, one per owner; any other is ILLEGAL. A legal row with "
             "two owners would mean an AXIL read could steal the core's port.")


def build_bram_status(wb):
    terms = [term("reg_wr", BRAM, 337, "if (reg_wr) begin"),
             term("wdata0", BRAM, 338, "run_q <= fub_wdata[0];"),
             term("run_q", BRAM, 339, "if (fub_wdata[0] && !run_q) begin"),
             term("halted_q", BRAM, 346, "end else if (run_q && !halted_q) begin"),
             term("halt_ok", BRAM, 352, "if (halt && !mem_wait) begin")]
    inv = [("I1", "halt_ok needs a running core: run_q = 0 holds the core in reset, so "
            "halt_q = 0 and halt follows only the reset-time halt_now (see C Core clk-rst-wait); "
            "treated as unreachable for status",
            c(BRAM, 156, "assign core_rst_n = run_q;"),
            lambda r: r["run_q"] or not r["halt_ok"])]

    def fn(r):
        if r["reg_wr"]:
            if r["wdata0"] and not r["run_q"]:
                return {"run_q next": 1, "status": "clear halted/cause/counters"}
            return {"run_q next": r["wdata0"], "status": "hold (CTRL write wins this cycle)"}
        if r["run_q"] and not r["halted_q"]:
            st = "count CYCLES; INSTRET/GP on rvfi_valid"
            if r["halt_ok"]:
                st += "; latch halted, cause_q <= halt_cause"
            return {"run_q next": 1, "status": st}
        return {"run_q next": r["run_q"], "status": "frozen"}
    decision(wb, "D13 BRAM status", "kestrel_mem_bram run/status update priority",
             ["A CTRL write in the same cycle as the halt wins: that cycle's halt is not "
              "latched and CYCLES does not count (if/else-if, " + c(BRAM, 346, "end else if (run_q && !halted_q) begin") + ")."],
             terms, inv, ["run_q next", "status"], fn,
             "reg_wr rows never touch the counters except to clear on a 0->1 run; "
             "halted_q = 1 rows freeze everything.")


def build_loader_wr(wb):
    terms = [term("run_q", LOADER, 242, "assign ld_wr_fire = w_fire && !wr_addr_q[CTRL_BIT] && !run_q;"),
             ("w_fire", "fub_wvalid && fub_wready", c(LOADER, 186, "assign w_fire  = fub_wvalid  && fub_wready;"), (0, 1)),
             ("ctrl_addr", "wr_addr_q[CTRL_BIT]", "kestrel_mem_loader.sv:242", (0, 1)),
             term("core_store", LOADER, 249, "assign core_wr_fire = run_q && dmem_req && (dmem_wstrb != CORE_STRB_NONE);")]
    inv = [("I2", "a core store needs a running core (core_rst_n = run_q holds it in reset otherwise)",
            c(LOADER, 169, "assign core_rst_n = run_q;"),
            lambda r: r["run_q"] or not r["core_store"])]

    def fn(r):
        ld = int(r["w_fire"] and not r["ctrl_addr"] and not r["run_q"])
        core = int(r["run_q"] and r["core_store"])
        note = ""
        if r["w_fire"] and not r["ctrl_addr"] and r["run_q"]:
            note = "run-mode loader write dropped, B OKAY (ML-09)"
        if r["w_fire"] and r["ctrl_addr"]:
            note = "CTRL write (sets run if wstrb[0] & wdata[0])"
        return {"ld_wr_fire": ld, "core_wr_fire": core, "note": note}
    decision(wb, "D14 loader writes", "kestrel_mem_loader array write ownership", [
        "Both clients merge per byte lane into one clocked write per array; exclusivity "
        "is by run_q, not by an arbiter."],
        terms, inv, ["ld_wr_fire", "core_wr_fire"], fn,
        "no legal row has ld_wr_fire = core_wr_fire = 1.")


# ---------------------------------------------------------------------------
# main + byte-stable save
# ---------------------------------------------------------------------------
FIXED_DT = (2026, 1, 1, 0, 0, 0)


def stable_save(wb, path):
    import datetime
    stamp = datetime.datetime(*FIXED_DT)
    wb.properties.creator = "gen_kestrel_contracts_kmaps.py"
    wb.properties.created = stamp
    wb.properties.modified = stamp
    tmp = path + ".tmp"
    wb.save(tmp)
    with zipfile.ZipFile(tmp) as zin, zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as zout:
        for name in sorted(zin.namelist()):
            data = zin.read(name)
            if name == "docProps/core.xml":
                data = re.sub(rb"(<dcterms:(created|modified)[^>]*>)[^<]*",
                              rb"\g<1>2026-01-01T00:00:00Z", data)
            info = zipfile.ZipInfo(name, date_time=FIXED_DT)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            zout.writestr(info, data)
    os.remove(tmp)


def main():
    wb = openpyxl.Workbook()
    del wb[wb.sheetnames[0]]
    build_contracts(wb)
    build_next_pc(wb)
    build_branch_cond(wb)
    build_ls_lanes(wb)
    build_load_extend(wb)
    build_ialign(wb)
    build_halt_cause(wb)
    build_cause_hold(wb)
    build_writeback(wb)
    build_kmaps(wb)
    build_bram_wait(wb)
    build_bram_portb(wb)
    build_bram_status(wb)
    build_loader_wr(wb)
    # The citation gate runs over everything the builders quoted, before the
    # workbook is written: a drifted quote means no workbook.
    verify_citations(CITES, REPO)
    stable_save(wb, XLSX)
    print(f"wrote {XLSX}  ({len(CITES)} citations verified, "
          f"{len(PROOFS)} decode invariants proven over {len(DECODES)} keys, "
          f"{N_CMP} comparator and {N_TGT} target vectors)")
    for name in wb.sheetnames:
        print(" ", name, wb[name].max_row, "rows")


if __name__ == "__main__":
    main()
