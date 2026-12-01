#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: gen_port_tables
# Purpose: Regenerate the port and parameter tables of the common-rv32i MAS
#          from the RTL, so the book cannot drift from the source.  Adapted
#          from peregrine-rv32im/docs/peregrine_mas/gen_port_tables.py, which
#          documented the rv32_* blocks until common-rv32i TASK-004.
#
# Each table sits between marker comments in a chapter:
#     <!-- GEN:ports:rv32_csr -->  ...  <!-- /GEN -->
#     <!-- GEN:params:rv32_csr --> ...  <!-- /GEN -->
# Names, directions, widths and defaults come from the module header.  The
# description is the port's own trailing comment when it has one, otherwise
# the entry in DESC below; a port with neither is an error, as is a DESC or
# GROUPS entry naming a port the module does not have.
#
# Usage: python3 gen_port_tables.py [--check]   (from any directory)
#   --check  exit 1 if any chapter would change (nothing is written)

import pathlib
import re
import sys

BOOK = pathlib.Path(__file__).resolve().parent             # .../docs/common_rv32i_mas
RTL = BOOK.parent.parent / "rtl"
BOOKS = [BOOK]

SOURCES = {
    "rv32i_decode": RTL / "fub/rv32i_decode.sv",
    "rv32i_imm_gen": RTL / "fub/rv32i_imm_gen.sv",
    "rv32i_alu": RTL / "fub/rv32i_alu.sv",
    "rv32_csr": RTL / "fub/rv32_csr.sv",
    "rv32_mdu": RTL / "fub/rv32_mdu.sv",
    "rv32_bpred": RTL / "fub/rv32_bpred.sv",
    "rv32_icache": RTL / "fub/rv32_icache.sv",
    "rv32_clint": RTL / "fub/rv32_clint.sv",
    "rv32_uc_axi": RTL / "fub/rv32_uc_axi.sv",
    "rv32_axi4_arb": RTL / "fub/rv32_axi4_arb.sv",
}

AXI_MASTER = {
    "arid": "Read address id", "araddr": "Read address", "arlen": "Burst length - 1",
    "arsize": "Beat size (log2 bytes)", "arburst": "Burst type", "arvalid": "Read address valid",
    "arready": "Read address ready", "rid": "Read data id", "rdata": "Read data beat",
    "rresp": "Read response", "rlast": "Last read beat", "rvalid": "Read data valid",
    "rready": "Read data ready", "awid": "Write address id", "awaddr": "Write address",
    "awlen": "Burst length - 1", "awsize": "Beat size (log2 bytes)", "awburst": "Burst type",
    "awvalid": "Write address valid", "awready": "Write address ready", "wdata": "Write data beat",
    "wstrb": "Write byte strobes", "wlast": "Last write beat", "wvalid": "Write data valid",
    "wready": "Write data ready", "bid": "Write response id", "bresp": "Write response",
    "bvalid": "Write response valid", "bready": "Write response ready",
    "arlock": "Driven 0", "arcache": "Driven 0", "arprot": "Driven 0", "arqos": "Driven 0",
    "arregion": "Driven 0", "awlock": "Driven 0", "awcache": "Driven 0", "awprot": "Driven 0",
    "awqos": "Driven 0", "awregion": "Driven 0",
}


def axi_desc(name):
    """Generic description of an AXI4 channel signal, by its suffix."""
    for prefix, extra in (("m_axi_", ""), ("s_axi_", " (per master, flattened)")):
        if name.startswith(prefix) and name[len(prefix):] in AXI_MASTER:
            return AXI_MASTER[name[len(prefix):]] + extra
    return None


DESC = {
    "rv32i_decode": {
        "insn": "Instruction word (32 bits; RV32I has no compressed encodings here)",
        "alu_op": "ALU operation (rv32i_pkg::alu_op_e)",
        "imm_sel": "Immediate format (rv32i_pkg::imm_sel_e); rv32i_imm_gen does not read it",
        "alu_src_a_pc": "ALU operand A is the PC (branches, JAL, AUIPC), else rs1",
        "alu_src_b_imm": "ALU operand B is the immediate, else rs2",
        "rd_wen": "The instruction writes rd",
        "dmem_req": "Load or store",
        "dmem_we": "Store",
        "dmem_size": "Access size: 00 byte, 01 half, 10 word",
        "branch": "Conditional branch (funct3 selects the compare)",
        "jump": "JAL",
        "jalr": "JALR",
        "halt_cause": "rv32i_pkg HALT_* code: NONE, ECALL, EBREAK or ILL",
        "csr_stub": "ZICSR=0: CSR-class instruction, retired with a zero writeback",
        "mret": "ZICSR=1: mret (a trap return); 0 when ZICSR=0",
    },
    "rv32i_imm_gen": {
        "insn": "Instruction word",
        "imm": "Sign-extended immediate in the format the major opcode insn[6:2] implies",
    },
    "rv32i_alu": {
        "op": "Operation (rv32i_pkg::alu_op_e); an undefined value yields 0",
        "a": "Operand A", "b": "Operand B (b[4:0] is the shift amount)",
        "y": "Result",
        "eq": "a == b", "lt": "a < b, signed", "ltu": "a < b, unsigned",
    },
    "rv32_csr": {"clk": "Clock", "rst_n": "Asynchronous active-low reset",
                 "raddr": "CSR address of the instruction reading (EX)", "rdata": "Its current value",
                 "r_exists": "The address is implemented (0: the core raises illegal instruction)",
                 "wen": "CSR write committed", "waddr": "Its address", "wdata": "Its value",
                 "trap_take": "Trap entry committed", "trap_cause": "mcause to write",
                 "trap_epc": "mepc to write (the trapping PC)", "trap_tval": "mtval to write",
                 "irq_buserr": "Write-back error status, mip.16 (level; read only when BUSERR_EN)",
                 "buserr_info": "What mbuserr (0x7C0) reads: {line address[31:2], overflow, valid}",
                 "buserr_clear": "A write to mbuserr committed (pulse; 0 when BUSERR_EN=0)",
                 "mret_take": "mret committed",
                 "irq_block": "Hold irq_pending low next cycle (the core's progress rule after an mret)",
                 "irq_software": "MSIP pin (level)", "irq_timer": "MTIP pin (level)",
                 "irq_external": "MEIP pin (level)",
                 "mtvec": "Trap vector (direct mode, bits 1:0 = 0)", "mepc": "Return PC for mret (bits 1:0 = 0)",
                 "irq_pending": "Registered: an enabled interrupt was pending with mstatus.MIE set last cycle",
                 "irq_cause": "Registered mcause of the highest-priority one (BUSERR > MEI > MSI > MTI)"},
    "rv32_mdu": {"clk": "Clock", "rst_n": "Reset (busy, done, count)",
                 "funct3": "M-extension operation (000 mul ... 111 remu)", "idle": "Neither busy nor done",
                 "done": "Result valid, held until consume",
                 "result": "Result word, valid under done"},
    "rv32_bpred": {"clk": "Clock", "rst_n": "Reset (BTB valid bits only)",
                   "lookup_pc": "Fetch PC", "pred_taken": "Predicted taken, one bit per slot",
                   "pred_target": "Predicted target (meaningful when taken), one per slot",
                   "upd_pc": "PC of the resolved instruction", "upd_taken": "Its resolved direction",
                   "upd_target": "Its resolved target"},
    "rv32_icache": {"clk": "Clock", "rst_n": "Reset (state, valid bits, refill registers)",
                    "fetch_rdata": "Word at fetch_addr, the cycle after (FETCH_W=2: the pair, slot i = word i)",
                    "stall": "fetch_rdata is not the word at fetch_addr",
                    "inv_req": "Invalidate request (level, fence.i)",
                    "inv_ack": "Pulses in the cycle every valid bit clears"},
    "rv32_clint": {"clk": "Clock", "rst_n": "Reset", "req_valid": "Register access this cycle",
                   "req_we": "Write", "req_wstrb": "Byte strobes", "req_wdata": "Write data",
                   "rsp_valid": "Response, the cycle after the request (reads and writes)",
                   "rsp_rdata": "Read data (0 for a write or an unmapped offset)",
                   "irq_software": "msip bit 0", "irq_timer": "mtime >= mtimecmp (registered)"},
    "rv32_uc_axi": {"clk": "Clock", "rst_n": "Reset", "req_valid": "Load or store request",
                    "req_ready": "Idle: one transaction at a time", "req_addr": "Byte address (bits 1:0 dropped)",
                    "req_we": "Store", "req_wstrb": "Byte strobes of the 32-bit word", "req_wdata": "Store word",
                    "rsp_valid": "One-cycle response (a store's after B)", "rsp_rdata": "Load word, 0 outside rsp_valid",
                    "rsp_err": "RRESP[1] / BRESP[1] (SLVERR or DECERR), with rsp_valid"},
    "rv32_axi4_arb": {"clk": "Clock", "rst_n": "Reset"},
}

PDESC = {
    "M_EXT": "Sets misa.M", "A_EXT": "Sets misa.A",
    "FETCH_W": "Words per lookup / fetch: 1 or 2",
    "SIZE_BYTES": "Capacity, a power of two", "LINE_BYTES": "Line size, a power of two >= AXI_DW/8",
    "NM": "Number of masters (>= 2)", "MI_W": "Master index width (derived)",
    "STRBW": "Write-strobe width, AXI_DW/8 (derived)",
    "MTIME_DIV": "Clocks per mtime increment (>= 1)",
}
PDESC_MOD = {
    ("rv32i_decode", "M_EXT"): "1: decode the M extension onto m_op; 0: those encodings are illegal",
    ("rv32i_decode", "A_EXT"): "1: decode LR / SC and the nine word AMOs onto a_op (gyrfalcon-A); 0: the AMO opcode is illegal",
    ("rv32i_decode", "ZICSR"): "1: CSR class as csr_op, mret as a trap return, WFI a no-op, priv rd/rs1 checked; 0: kestrel CSR stub",
    ("rv32_bpred", "BP_EN"): "1: BTB + BHT prediction; 0: always not taken, no storage",
    ("rv32_bpred", "BTB_ENTRIES"): "BTB entries, a power of two >= 2",
    ("rv32_bpred", "BHT_ENTRIES"): "BHT counters, a power of two >= BTB_ENTRIES",
    ("rv32_bpred", "FETCH_W"): "Lookup slots: 1, or 2 (the 8-byte-aligned pair holding lookup_pc)",
    ("rv32_icache", "FETCH_W"): "Words per fetch: 1, or 2 (the pair; requires AXI_DW = 64)",
    ("rv32_icache", "PC_FREE"): "0: the consumer holds while the cache stalls (peregrine); 1: its PC moves on (gyrfalcon), the read registers read at fetch_addr_next_nw every cycle",
    ("rv32_axi4_arb", "FIW"): "Fabric id width, AXI_IW + MI_W (derived)",
    ("rv32_axi4_arb", "AXI_IW"): "Master-side id width",
    ("rv32_icache", "AXI_DW"): "Fabric data width, 32 or 64",
    ("rv32_icache", "AXI_IW"): "AXI id width; the I$ always issues id 0",
    ("rv32_uc_axi", "AXI_DW"): "Fabric data width, 32 or 64",
    ("rv32_uc_axi", "AXI_IW"): "AXI id width; the port always issues id 0",
    ("rv32_axi4_arb", "AXI_DW"): "Data width of every port",
    ("rv32_mdu", "MUL_DSP"): "0: multiply iteratively, 32 steps; 1: one registered 32x32 product",
    ("rv32_csr", "BUSERR_EN"): "1: interrupt 16 (mip / mie bit 16) and the mbuserr CSR exist",
}

# Legal range of every int parameter (a bit parameter is 0 or 1; a
# localparam is derived).  Checked against the RTL's own $error guards
# where it has them, and against what elaborates where it does not.
RANGE = {
    ("rv32_bpred", "FETCH_W"): "1 or 2 ($error otherwise)",
    ("rv32_bpred", "BTB_ENTRIES"): "power of two (not checked), >= 2",
    ("rv32_bpred", "BHT_ENTRIES"): "power of two (not checked), >= 2; >= BTB_ENTRIES by design",
    ("rv32_icache", "FETCH_W"): "1, or 2 with AXI_DW = 64 ($error otherwise)",
    ("rv32_icache", "SIZE_BYTES"): "power of two ($error), >= 2 x LINE_BYTES",
    ("rv32_icache", "LINE_BYTES"): "power of two >= AXI_DW/8 ($error), <= 256 x AXI_DW/8",
    ("rv32_icache", "AXI_DW"): "32 or 64 ($error)",
    ("rv32_icache", "AXI_IW"): ">= 1",
    ("rv32_uc_axi", "AXI_DW"): "32 or 64 ($error)",
    ("rv32_uc_axi", "AXI_IW"): ">= 1",
    ("rv32_clint", "MTIME_DIV"): ">= 1 ($error)",
    ("rv32_axi4_arb", "NM"): ">= 2 ($error)",
    ("rv32_axi4_arb", "AXI_DW"): "multiple of 8 (32 or 64 for the blocks above)",
    ("rv32_axi4_arb", "AXI_IW"): ">= 1",
}


def prange(mod, p):
    if p["kind"] == "localparam":
        return "derived"
    if p["type"] == "bit":
        return "0 or 1"
    r = RANGE.get((mod, p["name"]))
    if not r:
        raise SystemExit(f"{mod}.{p['name']}: no legal range in RANGE")
    return r


GROUPS = {
    "rv32_csr": [
        ("Clock and reset", ["clk", "rst_n"]),
        ("Read port", ["raddr", "rdata", "r_exists"]),
        ("Write port, trap entry and return", ["wen", "waddr", "wdata", "trap_take", "trap_cause",
                                               "trap_epc", "trap_tval", "mret_take"]),
        ("Interrupts", ["irq_block", "irq_software", "irq_timer", "irq_external"]),
        ("Bus-error report (BUSERR_EN)", ["irq_buserr", "buserr_info", "buserr_clear"]),
        ("To the commit point and PC mux", ["mtvec", "mepc", "irq_pending", "irq_cause"]),
    ],
    "rv32_icache": [
        ("Clock and reset", ["clk", "rst_n"]),
        ("Fetch side", ["fetch_addr", "fetch_addr_next_nw", "hold", "fetch_rdata", "fetch_fault", "stall"]),
        ("Invalidate", ["inv_req", "inv_ack"]),
        ("AXI4 read master (refill)", ["m_axi_arid", "m_axi_araddr", "m_axi_arlen", "m_axi_arsize",
                                       "m_axi_arburst", "m_axi_arvalid", "m_axi_arready", "m_axi_rid",
                                       "m_axi_rdata", "m_axi_rresp", "m_axi_rlast", "m_axi_rvalid",
                                       "m_axi_rready"]),
    ],
    "rv32_uc_axi": [
        ("Clock and reset", ["clk", "rst_n"]),
        ("Request and response", ["req_valid", "req_ready", "req_addr", "req_we", "req_wstrb",
                                  "req_wdata", "rsp_valid", "rsp_rdata", "rsp_err"]),
        ("AXI4 master: read", ["m_axi_arid", "m_axi_araddr", "m_axi_arlen", "m_axi_arsize",
                               "m_axi_arburst", "m_axi_arvalid", "m_axi_arready", "m_axi_rid",
                               "m_axi_rdata", "m_axi_rresp", "m_axi_rlast", "m_axi_rvalid",
                               "m_axi_rready"]),
        ("AXI4 master: write", ["m_axi_awid", "m_axi_awaddr", "m_axi_awlen", "m_axi_awsize",
                                "m_axi_awburst", "m_axi_awvalid", "m_axi_awready", "m_axi_wdata",
                                "m_axi_wstrb", "m_axi_wlast", "m_axi_wvalid", "m_axi_wready",
                                "m_axi_bid", "m_axi_bresp", "m_axi_bvalid", "m_axi_bready"]),
    ],
    "rv32_axi4_arb": [
        ("Clock and reset", ["clk", "rst_n"]),
        ("Master side: read (NM masters, flattened)", ["s_axi_" + k for k in
            ("arid", "araddr", "arlen", "arsize", "arburst", "arvalid", "arready",
             "rid", "rdata", "rresp", "rlast", "rvalid", "rready")]),
        ("Master side: write (NM masters, flattened)", ["s_axi_" + k for k in
            ("awid", "awaddr", "awlen", "awsize", "awburst", "awvalid", "awready",
             "wdata", "wstrb", "wlast", "wvalid", "wready", "bid", "bresp", "bvalid", "bready")]),
        ("Fabric side: read", ["m_axi_" + k for k in
            ("arid", "araddr", "arlen", "arsize", "arburst", "arlock", "arcache", "arprot", "arqos",
             "arregion", "arvalid", "arready", "rid", "rdata", "rresp", "rlast", "rvalid", "rready")]),
        ("Fabric side: write", ["m_axi_" + k for k in
            ("awid", "awaddr", "awlen", "awsize", "awburst", "awlock", "awcache", "awprot", "awqos",
             "awregion", "awvalid", "awready", "wdata", "wstrb", "wlast", "wvalid", "wready",
             "bid", "bresp", "bvalid", "bready")]),
    ],
}

RE_HDR = re.compile(r"^module\s+(\w+)(?P<body>.*?)^\);", re.S | re.M)
RE_PORT = re.compile(r"^\s*(input|output|inout)\s+(?:logic|wire|reg)?\s*(?:signed\s+)?"
                     r"((?:\[[^\]]+\]\s*)+)?([\w:.]+\s+)?(\w+)\s*,?\s*(?://\s*(.*))?$")
RE_PARAM = re.compile(r"^\s*(parameter|localparam)\s+(.*?)\s*(\w+)\s*=\s*(.+?)\s*,?\s*(?://\s*(.*))?$")


def parse(path):
    text = path.read_text()
    m = RE_HDR.search(text)
    if not m:
        raise SystemExit(f"{path}: no module header")
    body = m.group("body")
    split = re.search(r"^\)\s*\($", body, re.M)       # ") (" between params and ports
    if split:
        pblock, portblock = body[:split.start()], body[split.end():]
    else:
        pblock, portblock = "", body
    params, ports = [], []
    for line in pblock.splitlines():
        pm = RE_PARAM.match(line)
        if pm:
            kind, ptype, name, default, cmt = pm.groups()
            params.append(dict(kind=kind, type=ptype.strip() or "-", name=name,
                               default=default.strip(), cmt=(cmt or "").strip()))
    for line in portblock.splitlines():
        pp = RE_PORT.match(line)
        if pp:
            d, rng, typ, name, cmt = pp.groups()
            if typ and not rng:
                width = typ.strip()            # a struct type, e.g. peregrine_pkg::if_id_t
            else:
                width = (rng or "").strip() or "1"
            ports.append(dict(dir=d, width=width, name=name, cmt=(cmt or "").strip()))
    if not ports:
        raise SystemExit(f"{path}: no ports parsed")
    return params, ports


def esc(s):
    """Escape a table cell: pipes, and dollar signs (pandoc reads $...$ as math)."""
    return s.replace("|", "\\|").replace("$", "\\$")


def esc_code(s):
    """Escape a code-span cell: pipes only ($ is literal inside backticks)."""
    return s.replace("|", "\\|")


def port_tables(mod):
    _, ports = parse(SOURCES[mod])
    names = [p["name"] for p in ports]
    desc = DESC.get(mod, {})
    for k in desc:
        if k not in names:
            raise SystemExit(f"{mod}: DESC names '{k}', not a port")
    groups = GROUPS.get(mod, [("Ports", names)])
    seen = [n for _, g in groups for n in g]
    for n in seen:
        if n not in names:
            raise SystemExit(f"{mod}: GROUPS names '{n}', not a port")
    missing = [n for n in names if n not in seen]
    dup = {n for n in seen if seen.count(n) > 1}
    if missing or dup:
        raise SystemExit(f"{mod}: ports not grouped {missing}, grouped twice {sorted(dup)}")
    by = {p["name"]: p for p in ports}
    out = []
    for title, group in groups:
        rows = ["| Port | Dir | Width | Description |",
                "|----------------------|----------|------------|----------------------------------|"]
        for n in group:
            p = by[n]
            text = p["cmt"] or desc.get(n) or axi_desc(n)
            if not text:
                raise SystemExit(f"{mod}.{n}: no trailing comment and no DESC entry")
            rows.append(f"| `{n}` | {p['dir']} | `{esc_code(p['width'])}` | {esc(text)} |")
        cap = f": {mod} ports" if len(groups) == 1 else f": {mod} ports: {esc(title)}"
        out.append("\n".join(rows) + "\n\n" + cap + "\n")
    return "\n".join(out)


def param_table(mod):
    params, _ = parse(SOURCES[mod])
    if not params:
        return "No parameters.\n"
    rows = ["| Parameter | Kind | Type | Default | Legal range | Description |",
            "|----------------|----------|------------|--------------|--------------|------------------------------|"]
    for p in params:
        text = PDESC_MOD.get((mod, p["name"])) or p["cmt"] or PDESC.get(p["name"])
        if not text:
            raise SystemExit(f"{mod}.{p['name']}: no description")
        rows.append(f"| `{p['name']}` | {p['kind']} | `{esc_code(p['type'])}` | `{esc_code(p['default'])}` "
                    f"| {esc(prange(mod, p))} | {esc(text)} |")
    return "\n".join(rows) + f"\n\n: {mod} parameters\n"


RE_BLOCK = re.compile(r"(<!-- GEN:(ports|params):(\w+) -->\n)(.*?)(<!-- /GEN -->)", re.S)


def regen(text):
    def sub(m):
        body = port_tables(m.group(3)) if m.group(2) == "ports" else param_table(m.group(3))
        return m.group(1) + "\n" + body + "\n" + m.group(5)
    return RE_BLOCK.sub(sub, text)


def main():
    check = "--check" in sys.argv[1:]
    changed = []
    for book in BOOKS:
        for md in sorted(book.rglob("*.md")):
            old = md.read_text()
            new = regen(old)
            if new != old:
                changed.append(md)
                if not check:
                    md.write_text(new)
    for md in changed:
        print(("stale: " if check else "updated: ") + str(md.relative_to(BOOK)))
    if not changed:
        print("port/parameter tables current")
    return 1 if (check and changed) else 0


if __name__ == "__main__":
    sys.exit(main())
