#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Generate andesite_cmd_kmaps.xlsx + generated/*.md for the andesite DDR4/LPDDR4 controller.

Modeled on projects/components/ecc-ip/bch/docs/gen_bch_signal_contracts_kmaps.py.

The DDR4 command decode is diffed against the landed RTL: the generator
parses the opcode -> pin-level case block of
common-ip/rtl/fub/mc_xddr4_dfi_cmd_formatter.sv and fails if it disagrees with
COMMANDS below (MRS 1000, REF 1001, PRE 1010, RD 1101, WR 1100, ZQ 1110, ACT =
ACT_n low with RAS_n/CAS_n/WE_n carrying row A16/A15/A14, idle = DESELECT).
The mode register, refresh controller, formatter and addr mapper citations
point at their .sv files; the ODT policy, the LPDDR4 CA placeholder and the
FGR fence also cite the legacy block MAS pages under
research-ip/andesite-ddr4-lpddr4/docs/andesite_mas/ (the current book is
projects/components/mem-ctrl-ip/docs/andesite_mas/; its Table 11.2 is the
command table). The citation gate catches drift.

Builds, from scratch (rerunnable / idempotent):
  * "DDR4 command decode" sheet -- the ACT_n x RAS_n x CAS_n x WE_n truth
    table as a multi-valued K-map, plus the per-command minimal qualifier
    SOPs derived by Quine-McCluskey
  * "LPDDR4 CA commands" sheet -- contract table of command classes to
    12-bit CA encoding source and carried fields
  * "Address decode maps" sheet -- field-order table and 2-var BG map for
    the DDR4 design-point geometry
  * "MR0-MR6 programming maps" sheet -- per-memtype mode-register semantics
  * "ODT truth table" sheet -- multi-valued K-map of termination policy
  * "FGR refresh select" sheet -- FGR factor to tREFI/tRFC selection
  * generated/01_ddr4_command_table.md through generated/06_fgr_refresh_map.md

Rerun after MAS or RTL changes (from the repo root or this directory):
    python3 projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/docs/kmaps/gen_andesite_kmaps.py
"""
import os
import re
import sys
import zipfile
from datetime import datetime

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, *(".." for _ in range(7))))
sys.path.insert(0, os.path.join(REPO, "bin"))

import openpyxl
from kmaps import (verify_citations, qm_minimize, sop_str,
                   new_kmap_sheet)

XLSX = os.path.join(HERE, "andesite_cmd_kmaps.xlsx")
GEN = os.path.join(HERE, "generated")

# Fixed zip timestamp + core properties so reruns are byte-identical.
# openpyxl sets zip entry date_time from the wall clock and also writes
# dcterms:modified in docProps/core.xml from the current time; we rewrite both
# to constants after save.
_FIXED_ZIP_DATE = (2026, 10, 3, 0, 0, 0)
_FIXED_CORE_MODIFIED = "2026-10-03T00:00:00Z"


def _normalize_xlsx_timestamps(path):
    """Rewrite zip entry date_times and fix dcterms:modified in core.xml."""
    core_re = re.compile(
        r"(<dcterms:modified[^>]*>)[^<]*(</dcterms:modified>)")
    tmp = path + ".tmp"
    with zipfile.ZipFile(path, "r") as zin:
        with zipfile.ZipFile(tmp, "w", compression=zipfile.ZIP_DEFLATED) as zout:
            for info in zin.infolist():
                data = zin.read(info.filename)
                if info.filename == "docProps/core.xml":
                    text = data.decode("utf-8")
                    text = core_re.sub(
                        r"\g<1>" + _FIXED_CORE_MODIFIED + r"\g<2>", text)
                    data = text.encode("utf-8")
                info.date_time = _FIXED_ZIP_DATE
                zout.writestr(info, data)
    os.replace(tmp, path)


# ---------------------------------------------------------------------------
# Citation paths (RTL first; legacy block-MAS fences where no RTL carries them)
# ---------------------------------------------------------------------------
CMD = ("projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/docs/"
       "andesite_mas/ch02_blocks/01_cmd_formatter.md")
COMMON_FUB = "projects/components/mem-ctrl-ip/common-ip/rtl/fub/"
FMT = COMMON_FUB + "mc_xddr4_dfi_cmd_formatter.sv"
MAS_NEW = "projects/components/mem-ctrl-ip/docs/andesite_mas/"
DFI_PLANE_MAS = MAS_NEW + "ch06_training_dfi/02_dfi_4p0_plane.md"
AM = ("projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/docs/"
      "andesite_mas/ch02_blocks/04_addr_mapper.md")
MR = ("projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/docs/"
      "andesite_mas/ch02_blocks/03_mode_register.md")
AM_RTL = ("projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/rtl/fub/"
          "andesite_addr_mapper.sv")
MR_RTL = COMMON_FUB + "mc_xddr4_mode_register.sv"
REF_RTL = COMMON_FUB + "mc_xddr4_refresh_ctrl.sv"
ODT_RTL = ("projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/rtl/fub/"
           "andesite_odt_ctrl.sv")
ODT = ("projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/docs/"
       "andesite_mas/ch02_blocks/08_odt_ctrl.md")
REF = ("projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/docs/"
       "andesite_mas/ch02_blocks/06_refresh_ctrl.md")
CTR = ("projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/docs/"
       "andesite_mas/ch04_contracts/01_core_contracts.md")
HAS_DP = ("projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/docs/"
          "andesite_has/ch02_overview/04_design_point.md")

CITES = [
    # the DDR4 command decode -- the formatter RTL (the workbook also diffs
    # the parsed case block against COMMANDS, see rtl_pin_levels())
    (FMT, 130, "unique case (op_i)"),
    (FMT, 131, "OP_ACT"),
    (FMT, 54, "AP (A10) is an address input, not a pin"),
    (FMT, 32, "ACT_n is low for ACT and for nothing else"),
    (FMT, 50, "Idle is DESELECT (CS_n high)"),
    (FMT, 22, "op            ACT_n RAS_n CAS_n WE_n   A10"),
    (DFI_PLANE_MAS, 75, "Table 11.2: DDR4 pin levels per opcode"),
    # LPDDR4 CA placeholder fence (legacy block MAS; no RTL carries it yet)
    (CMD, 140, "Command class -> CA encoding source"),
    (CMD, 149, "REFpb    -> kmap table (bank carried in command)"),
    # address decode structure -- cited at the RTL anchor block (the MAS
    # page fence stays the design citation; the RTL carries the same text)
    (AM_RTL, 65, "sys_addr -> { cs[CS-1:0],"),
    (AM_RTL, 66, "bg[BG-1:0]       (DDR4: BG0/BG1; LPDDR4: constant 0),"),
    (AM_RTL, 67, "bank[BANK-1:0]   (DDR4: 2 bits; LPDDR4: 3 bits),"),
    (AM_RTL, 69, "Field boundaries are runtime CSRs (ADDR_MAP-style),"),
    # design-point geometry
    (HAS_DP, 37, "4 bank groups × 4 banks = 16 banks"),
    # DDR4 MR semantics table -- cited at the RTL anchor block (moved to
    # common-ip mc_xddr4_mode_register.sv)
    (MR_RTL, 31, "| Register | Fields (semantics-binding) |"),
    (MR_RTL, 32, "| MR0 | Burst length (fixed 8 or on-the-fly 4/8), read burst type (sequential/interleaved), CAS latency select, DLL reset bit, write recovery"),
    (MR_RTL, 33, "| MR1 | DLL enable, additive latency (AL), RTT_NOM, write-leveling enable, TDQS enable, output driver impedance"),
    (MR_RTL, 34, "| MR2 | CAS write latency (CWL), RTT_WR, write CRC mode bits (inert this edition per HAS Ch 3.1), LP ASR |"),
    (MR_RTL, 35, "| MR3 | MPR operation and page select, FGR refresh factor (1x/2x/4x), gear-down mode, MPR read format"),
    (MR_RTL, 36, "| MR4 | Temperature status, preamble, CAL"),
    (MR_RTL, 37, "| MR5 | Read DBI enable, write DBI enable, RTT_PARK, data-mask enable, CA parity latency/mode (A[2:0]), parity persistent-error (A9), parity error status (A4)"),
    (MR_RTL, 38, "| MR6 | VrefDQ training range and value, tCCD_L select"),
    (MR_RTL, 39, "LPDDR4 doesn't use the same MRS command as DDR4."),
    # ODT policy state fence (the odt_ctrl RTL header, then the legacy MAS page)
    (ODT_RTL, 66, "PARK     -- no rank selected (RTT_PARK); pin asserted"),
    (ODT_RTL, 67, "RD_NOM   -- a read granted to any rank: this rank presents RTT_NOM"),
    (ODT_RTL, 68, "RD_SELF  -- a read granted to THIS rank: its ODT goes off"),
    (ODT_RTL, 69, "WR       -- a write granted to THIS rank: RTT_WR"),
    (ODT, 89, "state        | RTT applied   | entered when"),
    (ODT, 90, "PARK         | RTT_PARK      | no rank selected (park policy)"),
    (ODT, 91, "RD_NOM       | RTT_NOM       | a read granted to another rank (this rank terminates)"),
    (ODT, 92, "RD_SELF      | ODT off       | a read granted to this rank (its own ODT stays off)"),
    (ODT, 93, "WR           | RTT_WR        | a write granted to this rank"),
    # FGR interval arithmetic: refresh_ctrl RTL, then the legacy MAS fence
    (REF_RTL, 142, "(tREFI_effective = tREFI / fgr_factor per the MAS 06 fence;"),
    (REF_RTL, 151, "assign w_fgr_shift = (fgr_factor_i > 2'd2) ? 2'd0 : fgr_factor_i;"),
    (REF_RTL, 152, "assign w_refi_eff_fgr = w_refi_eff >> w_fgr_shift;"),
    (REF_RTL, 163, "tRFC_active = tRFC(fgr)"),
    (REF, 100, "fgr_factor = {1x:1, 2x:2, 4x:4}   (MR3 image, runtime CSR)"),
    (REF, 101, "tREFI_effective = tREFI / fgr_factor   (counter reload value)"),
    (REF, 102, "tRFC_active = tRFC(fgr)                 (CSR per density)"),
    # the MAS ch04 anchor map names these fences as the contracts' sources
    (CTR, 47, "truth table fence"),
]

# ---------------------------------------------------------------------------
# The decode itself -- single source of truth for xlsx and markdown.
# Authority: the formatter's own case block (mc_xddr4_dfi_cmd_formatter.sv,
# header table :22-30, case :130-173); the generator parses that block and
# fails on any disagreement (rtl_pin_levels / check_against_rtl below).
# Code = (ACT_n, RAS_n, CAS_n, WE_n) MSB-first, CS_n = 0 slice.
#
# ACT is not one code: ACT_n low IS the activate, and with ACT_n low a DDR4
# device reads RAS_n / CAS_n / WE_n as row bits A16 / A15 / A14, so the three
# pins are free (X) for ACT -- the kmap models ACT as ACT_n = 0 with any
# RAS_n/CAS_n/WE_n. MRS and REF therefore have ACT_n HIGH (1000 / 1001);
# driven with ACT_n low (the old 0000 / 0001) they would be activates.
# ---------------------------------------------------------------------------
VARS = ["ACT_n", "RAS_n", "CAS_n", "WE_n"]
# (name, code string for display, minterm index set)
COMMANDS = [
    ("ACT", "0XXX", tuple(range(0, 8))),
    ("MRS", "1000", (0b1000,)),
    ("REF", "1001", (0b1001,)),
    ("PRE", "1010", (0b1010,)),
    ("WR",  "1100", (0b1100,)),
    ("RD",  "1101", (0b1101,)),
    ("ZQ",  "1110", (0b1110,)),
    ("NOP", "1111", (0b1111,)),
]
# Pin levels the formatter drives per command (None = row bit, free).
# NOP appears here only as a device decode: the formatter never drives it --
# OP_NOP and every op with no DDR4 encoding go out as DESELECT (CS_n high).
EXPECTED_PINS = {
    "ACT": (0, None, None, None),
    "MRS": (1, 0, 0, 0),
    "REF": (1, 0, 0, 1),
    "PRE": (1, 0, 1, 0),
    "WR":  (1, 1, 0, 0),
    "RD":  (1, 1, 0, 1),
    "ZQ":  (1, 1, 1, 0),
}
# formatter case label -> kmap command
OP_TO_CMD = {"OP_ACT": "ACT", "OP_RD": "RD", "OP_RDA": "RD", "OP_WR": "WR",
             "OP_WRA": "WR", "OP_MRS": "MRS", "OP_REF": "REF",
             "OP_PRE": "PRE", "OP_PREA": "PRE", "OP_ZQCS": "ZQ",
             "OP_ZQCL": "ZQ"}
BY_CODE = {}
for _name, _disp, _ones in COMMANDS:
    for _i in _ones:
        BY_CODE[tuple((_i >> (3 - k)) & 1 for k in range(4))] = _name
UNUSED = [tuple((i >> (3 - k)) & 1 for k in range(4)) for i in range(16)
          if tuple((i >> (3 - k)) & 1 for k in range(4)) not in BY_CODE]


def decode(*bits):
    """Multi-valued map cell: command name, or None (don't-care) for the
    codes outside the table (1011) -- an X, never a forced 0."""
    return BY_CODE.get(tuple(bits))


def sop_rows():
    """Per-command minimal qualifier SOPs: the unused codes are free to join
    the cover."""
    unused_idx = [sum(b << (3 - k) for k, b in enumerate(u)) for u in UNUSED]
    rows = []
    for name, disp, ones in COMMANDS:
        cubes = qm_minimize(4, list(ones), unused_idx)
        rows.append((name, disp, sop_str(cubes, VARS)))
    return rows


def rtl_pin_levels():
    """Parse the formatter's case block: {kmap command: (act_n, ras_n, cas_n,
    we_n)} with None where the pin carries a row bit; also returns the set of
    ops that fall to the default (DESELECT) branch. Fails loudly if the block
    cannot be parsed -- a silent empty parse would pass the diff vacuously."""
    with open(os.path.join(REPO, FMT)) as f:
        text = f.read()
    m = re.search(r"unique case \(op_i\)(.*?)endcase", text, re.S)
    if not m:
        sys.exit("formatter case block not found in " + FMT)
    levels = {}
    for lm in re.finditer(r"((?:OP_\w+\s*,?\s*)+):\s*begin(.*?)\bend\b",
                          m.group(1), re.S):
        ops = re.findall(r"OP_\w+", lm.group(1))
        pins = {"act": 1, "ras": 1, "cas": 1, "we": 1}   # block defaults
        for am in re.finditer(r"w_(act|ras|cas|we)_n\s*=\s*([^;]+);",
                              lm.group(2)):
            rhs = am.group(2).strip()
            pins[am.group(1)] = (int(rhs[-1]) if re.fullmatch(r"1'b[01]", rhs)
                                 else None)
        tup = (pins["act"], pins["ras"], pins["cas"], pins["we"])
        for op in ops:
            levels[OP_TO_CMD[op]] = tup if op in OP_TO_CMD else None
            if op not in OP_TO_CMD:
                sys.exit("formatter op %s has no kmap command mapping" % op)
    if not levels:
        sys.exit("formatter case block parsed to nothing: " + FMT)
    return levels


def check_against_rtl():
    """Diff COMMANDS / EXPECTED_PINS against the formatter RTL. Exits non-zero
    on any disagreement; returns the parsed levels for the sheet."""
    rtl = rtl_pin_levels()
    bad = []
    if set(rtl) != set(EXPECTED_PINS):
        bad.append("commands: RTL %s vs model %s"
                   % (sorted(rtl), sorted(EXPECTED_PINS)))
    for cmd, pins in EXPECTED_PINS.items():
        if rtl.get(cmd) != pins:
            bad.append("%s: RTL %s vs model %s" % (cmd, rtl.get(cmd), pins))
    # the model's decode must agree with the pins it claims
    for cmd, pins in EXPECTED_PINS.items():
        for code, name in BY_CODE.items():
            if name == cmd and any(p is not None and p != c
                                   for p, c in zip(pins, code)):
                bad.append("%s: code %s outside its pin levels" % (cmd, code))
    if bad:
        print("RTL DECODE DRIFT -- %s disagrees with the kmap model:" % FMT,
              file=sys.stderr)
        for b in bad:
            print("  " + b, file=sys.stderr)
        sys.exit(1)
    return rtl


def pin_str(pins):
    return " ".join("X" if p is None else str(p) for p in pins)


# ---------------------------------------------------------------------------
# LPDDR4 CA command contract (sheet 02)
# ---------------------------------------------------------------------------
LPDDR4_CA_COMMANDS = [
    ("NOP", "TBC(JESD209-4)", "None"),
    ("ACT", "TBC(JESD209-4)", "Row + bank + bank-group (DDR4-style fields carried to CA mapper)"),
    ("RD", "TBC(JESD209-4)", "Bank + column"),
    ("WR", "TBC(JESD209-4)", "Bank + column"),
    ("MPC", "TBC(JESD209-4)", "MPC opcode"),
    ("MRW", "TBC(JESD209-4)", "MR address + write data"),
    ("MRR", "TBC(JESD209-4)", "MR address"),
    ("REFab", "TBC(JESD209-4)", "None"),
    ("REFpb", "TBC(JESD209-4)", "Bank (controller-directed per-bank refresh)"),
]


def build_lpddr4_ca_commands(wb):
    km = new_kmap_sheet(wb, "LPDDR4 CA commands")
    km.sheet_intro(
        "andesite LPDDR4 CA command contract (encodings TBC(JESD209-4); no RTL encodes the CA bus yet)",
        ["Contract-style table: command class, 12-bit CA encoding source, and",
         "carried fields. Exact CA bit encodings are deliberately not fabricated;",
         "they are TBC at the JESD209-4 cold-storage read (HAS Q1).",
         "Verdict posture: citations pin the landed RTL or the legacy block-MAS fence; the sheet is a mirrored model, not rtl_sop-diffed."])
    km.table(
        "LPDDR4 CA command placeholder", f"{CMD}:140",
        ["Command", "CA encoding (12-bit, two-cycle)", "Carries"],
        LPDDR4_CA_COMMANDS,
        note=("NOP/ACT/RD/WR/MPC/MRW/MRR/REFab/REFpb are the command classes "
              "listed in the MAS placeholder fence. REFpb carries the bank; "
              "MPC carries its opcode; MRW carries MR address and data."))


def write_lpddr4_ca_command_table():
    os.makedirs(GEN, exist_ok=True)
    path = os.path.join(GEN, "02_lpddr4_ca_command_table.md")
    lines = []
    lines.append("# LPDDR4 CA Command Table (generated)")
    lines.append("")
    lines.append("Generated by `docs/kmaps/gen_andesite_kmaps.py` from the "
                 "placeholder fence in")
    lines.append("`research-ip/andesite-ddr4-lpddr4/docs/andesite_mas/ch02_blocks/01_cmd_formatter.md` (Table 2.4). "
                 "Do not edit; rerun the generator.")
    lines.append("")
    lines.append("LPDDR4 uses a 6-bit double-data-rate CA bus, two cycles per "
                 "command, so each entry is a 12-bit symbol split across two "
                 "half-rate beats. The exact CA encodings are deliberately not "
                 "fabricated; they are pinned as `TBC(JESD209-4)` pending the "
                 "HAS Q1 cold-storage read.")
    lines.append("")
    lines.append("| Command | CA encoding (12-bit, two-cycle) | Carries |")
    lines.append("|---|---|---|")
    for cmd, enc, carries in LPDDR4_CA_COMMANDS:
        lines.append("| {} | {} | {} |".format(cmd, enc, carries))
    lines.append("")
    lines.append("Verdict posture: citations pin the landed RTL or the legacy "
                 "block-MAS fence and the gate fails on drift; this table is a "
                 "mirrored model and is not diffed against the RTL. Rerun after RTL or MAS changes.")
    lines.append("")
    with open(path, "w") as f:
        f.write("\n".join(lines))
    return path


# ---------------------------------------------------------------------------
# Address decode maps (sheet 03)
# ---------------------------------------------------------------------------
ADDR_FIELD_ORDER = [
    ("DDR4", "CS -> BG[1:0] -> BA[1:0] -> row -> col",
     "Chip select, bank group, bank, row, column"),
    ("LPDDR4", "CS -> BA[2:0] -> row -> col",
     "Chip select, bank, row, column (no bank group -- degenerate, not special-cased)"),
]


def bg_map(*bits):
    """2-var map: (BG1, BG0) -> bank-group number 0..3."""
    bg1, bg0 = bits
    return (bg1 << 1) | bg0


def build_address_decode_maps(wb):
    km = new_kmap_sheet(wb, "Address decode maps")
    km.sheet_intro(
        "andesite address decode maps (structural map; cited at andesite_addr_mapper.sv)",
        ["Field-order table from the address-mapper decode fence and a 2-var",
         "K-map of the DDR4 design-point bank-group geometry.",
         "Verdict posture: citations pin the landed RTL or the legacy block-MAS fence; the sheet is a mirrored model, not rtl_sop-diffed."])
    km.table(
        "Field order by memtype", f"{AM_RTL}:65",
        ["Memtype", "Field order", "Note"],
        ADDR_FIELD_ORDER,
        note=("Field boundaries are runtime ADDR_MAP-style CSRs, reset to the "
              "design-point geometry. LPDDR4 has no bank group; the BG stage "
              "is degenerate, not special-cased."))
    km.kmap(
        "bg = {BG1, BG0}", f"{HAS_DP}:37",
        "bg = {BG1, BG0}   -- DDR4 design-point bank-group decode",
        [("BG1", "bank group bit 1", f"{AM_RTL}:66"),
         ("BG0", "bank group bit 0", f"{AM_RTL}:66")],
        bg_map,
        "Each cell is the bank-group number selected by (BG1, BG0); the design "
        "point is 4 bank groups x 4 banks = 16 banks.",
        values={0: "BG0", 1: "BG1", 2: "BG2", 3: "BG3"},
        depends_only_on=(
            "BG1 and BG0. The map is a slice of the DDR4 address path with "
            "memtype=DDR4; LPDDR4 has no bank group (BG width = 0)."))


def write_address_decode_maps():
    os.makedirs(GEN, exist_ok=True)
    path = os.path.join(GEN, "03_addr_decode_maps.md")
    lines = []
    lines.append("# Address Decode Maps (generated)")
    lines.append("")
    lines.append("Generated by `docs/kmaps/gen_andesite_kmaps.py` from the "
                 "decode-structure fence in")
    lines.append("`research-ip/andesite-ddr4-lpddr4/docs/andesite_mas/ch02_blocks/04_addr_mapper.md` (Figure 2.2) "
                 "and the design-point geometry in")
    lines.append("`andesite_has/ch02_overview/04_design_point.md` (Table 2.4). "
                 "Do not edit; rerun the generator.")
    lines.append("")
    lines.append("## Field order by memtype")
    lines.append("")
    lines.append("Field boundaries are runtime `ADDR_MAP`-style CSRs, reset to "
                 "the design-point geometry.")
    lines.append("")
    lines.append("| Memtype | Field order | Note |")
    lines.append("|---|---|---|")
    for memtype, order, note in ADDR_FIELD_ORDER:
        lines.append("| {} | {} | {} |".format(memtype, order, note))
    lines.append("")
    lines.append("## DDR4 design-point bank-group decode")
    lines.append("")
    lines.append("2-var map over `(BG1, BG0)`. The design point is "
                 "`4 bank groups x 4 banks = 16 banks`.")
    lines.append("")
    lines.append("| BG1 | BG0 | Bank group |")
    lines.append("|---|---|---|")
    for bg1 in (0, 1):
        for bg0 in (0, 1):
            bg = bg_map(bg1, bg0)
            lines.append("| {} | {} | BG{} |".format(bg1, bg0, bg))
    lines.append("")
    lines.append("Verdict posture: citations pin the landed RTL or the legacy "
                 "block-MAS fence and the gate fails on drift; this table is a "
                 "mirrored model and is not diffed against the RTL. Rerun after RTL or MAS changes.")
    lines.append("")
    with open(path, "w") as f:
        f.write("\n".join(lines))
    return path


# ---------------------------------------------------------------------------
# MR0-MR6 programming maps (sheet 04)
# ---------------------------------------------------------------------------
MRProgrammingRows = [
    # DDR4
    ("DDR4", "MR0", "Burst length", "Fixed 8 or on-the-fly 4/8",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR0", "Read burst type", "Sequential or interleaved",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR0", "CAS latency", "CL select",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR0", "DLL reset", "DLL reset bit",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR0", "Write recovery", "WR select",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR1", "DLL enable", "DLL on/off",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR1", "Additive latency", "AL select",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR1", "RTT_NOM", "Nominal termination value",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR1", "Write leveling", "Write-leveling enable",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR2", "CAS write latency", "CWL select",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR2", "RTT_WR", "Write termination value",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR2", "Write CRC mode", "Inert this edition per HAS Ch 3.1",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR2", "LP ASR", "Low-power auto self-refresh select",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR3", "MPR access/select", "MPR operation and page select",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR3", "FGR select", "1x / 2x / 4x refresh granularity",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR3", "Gear-down", "Gear-down mode",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR4", "Temperature status", "Temperature status",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR4", "Preamble", "Preamble mode",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR4", "CAL", "Command address latency",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR5", "RD DBI", "Read DBI enable",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR5", "WR DBI", "Write DBI enable",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR5", "RTT_PARK", "Idle termination value",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR5", "CA parity", "CA parity latency/mode",
     "bit map per JESD79-4 (HAS Q1)"),
    ("DDR4", "MR6", "VrefDQ", "VrefDQ training range and value",
     "bit map per JESD79-4 (HAS Q1)"),
    # LPDDR4
    ("LPDDR4", "MRW set", "ODT/DQ-ODT", "Termination programming",
     "bit map per JESD209-4 (HAS Q1)"),
    ("LPDDR4", "MRW set", "Drive strength", "Output driver impedance",
     "bit map per JESD209-4 (HAS Q1)"),
    ("LPDDR4", "MRW set", "CA training patterns", "CA training patterns",
     "bit map per JESD209-4 (HAS Q1)"),
    ("LPDDR4", "MRW set", "Refresh-related", "Refresh mode bits",
     "bit map per JESD209-4 (HAS Q1)"),
    ("LPDDR4", "MRW set", "Vendor area", "Vendor-specific MR space",
     "bit map per JESD209-4 (HAS Q1)"),
]


def build_mr_programming_maps(wb):
    km = new_kmap_sheet(wb, "MR0-MR6 programming maps")
    km.sheet_intro(
        "andesite MR0-MR6 / LPDDR4 MRW programming maps (cited at common-ip mc_xddr4_mode_register.sv; bit maps Q1)",
        ["Per-memtype mode-register semantics. Bit positions are named, not",
         "numbered; the exact bit maps are confirmed at the JESD79-4 /",
         "JESD209-4 cold-storage read (HAS Q1).",
         "Verdict posture: citations pin the landed RTL or the legacy block-MAS fence; the sheet is a mirrored model, not rtl_sop-diffed."])
    km.table(
        "MR programming map", f"{MR_RTL}:31",
        ["Memtype", "MR", "Field", "Function", "Values/notes"],
        MRProgrammingRows,
        note=("DDR4 MR0-MR6 are MRS-programmed; LPDDR4 MRs are MRW-programmed "
              "over the 6-bit CA bus and read back by MRR."))


def write_mr_programming_maps():
    os.makedirs(GEN, exist_ok=True)
    path = os.path.join(GEN, "04_mr_programming_maps.md")
    lines = []
    lines.append("# MR0-MR6 / LPDDR4 MRW Programming Maps (generated)")
    lines.append("")
    lines.append("Generated by `docs/kmaps/gen_andesite_kmaps.py` from the "
                 "mode-register semantics table in")
    lines.append("`research-ip/andesite-ddr4-lpddr4/docs/andesite_mas/ch02_blocks/03_mode_register.md` (Table 2.7; same text at common-ip mc_xddr4_mode_register.sv:31-39). "
                 "Do not edit; rerun the generator.")
    lines.append("")
    lines.append("Bit positions are intentionally named, not numbered; the "
                 "exact bit maps are confirmed at the JESD79-4 / JESD209-4 "
                 "cold-storage read (HAS Q1).")
    lines.append("")
    lines.append("| Memtype | MR | Field | Function | Values/notes |")
    lines.append("|---|---|---|---|---|")
    for memtype, mr, field, func, vals in MRProgrammingRows:
        lines.append("| {} | {} | {} | {} | {} |".format(
            memtype, mr, field, func, vals))
    lines.append("")
    lines.append("Verdict posture: citations pin the landed RTL or the legacy "
                 "block-MAS fence and the gate fails on drift; this table is a "
                 "mirrored model and is not diffed against the RTL. Rerun after RTL or MAS changes.")
    lines.append("")
    with open(path, "w") as f:
        f.write("\n".join(lines))
    return path


# ---------------------------------------------------------------------------
# ODT truth table (sheet 05)
# ---------------------------------------------------------------------------
ODT_VALUES = {
    "PARK": "RTT_PARK",
    "NOM": "RTT_NOM",
    "OFF": "ODT off",
    "WR": "RTT_WR",
}


def odt_policy(*bits):
    """Multi-valued ODT policy: bits = (access[1], access[0], self).

    access encoding: 00=idle, 01=read, 10=write.
    self: 1 = command targets this rank, 0 = other rank.
    """
    access = (bits[0] << 1) | bits[1]
    self = bits[2]
    if access == 0:
        return "PARK"
    if access == 1:       # read
        return "OFF" if self else "NOM"
    if access == 2:       # write
        return "WR" if self else "NOM"
    return "PARK"         # 11: illegal access encoding, clamp to PARK


def build_odt_truth_table(wb):
    km = new_kmap_sheet(wb, "ODT truth table")
    km.sheet_intro(
        "andesite ODT termination policy (andesite_odt_ctrl.sv; NOT instantiated in andesite_top today, BUG-031)",
        ["Multi-valued K-map over access type and self/other rank. Mirrors the",
         "policy-state fence in the MAS ODT controller page.",
         "Verdict posture: citations pin the landed RTL or the legacy block-MAS fence; the sheet is a mirrored model, not rtl_sop-diffed."])
    km.kmap(
        "rtt = odt_policy(access[1:0], self)", f"{ODT_RTL}:66",
        "rtt = odt_policy(access[1:0], self)",
        [("access[1]", "MSB of access encoding", f"{ODT_RTL}:66"),
         ("access[0]", "LSB of access encoding", f"{ODT_RTL}:66"),
         ("self", "command targets this rank", f"{ODT_RTL}:66")],
        odt_policy,
        "IDLE/illegal -> RTT_PARK; read to other rank -> RTT_NOM; read to self "
        "-> ODT off; write to self -> RTT_WR; write to other -> RTT_NOM.",
        values=ODT_VALUES,
        depends_only_on=(
            "access[1:0] (idle/read/write) and self. The policy is per-rank; "
            "NUM_RANKS > 1 is held in the surrounding structure. Illegal access "
            "encoding 11 clamps to PARK."))


def write_odt_truth_table():
    os.makedirs(GEN, exist_ok=True)
    path = os.path.join(GEN, "05_odt_truth_table.md")
    lines = []
    lines.append("# ODT Truth Table (generated)")
    lines.append("")
    lines.append("Generated by `docs/kmaps/gen_andesite_kmaps.py` from the "
                 "policy-state fence in")
    lines.append("`research-ip/andesite-ddr4-lpddr4/docs/andesite_mas/ch02_blocks/08_odt_ctrl.md`. Do not edit; rerun "
                 "the generator.")
    lines.append("")
    lines.append("Termination is per-rank. `access` encodes the granted command "
                 "type: `00` = idle, `01` = read, `10` = write. `self` is 1 "
                 "when the command targets the rank whose ODT is being decided.")
    lines.append("")
    lines.append("| access[1] | access[0] | self | RTT selection |")
    lines.append("|---|---|---|---|")
    for a1 in (0, 1):
        for a0 in (0, 1):
            for self_ in (0, 1):
                sel = ODT_VALUES[odt_policy(a1, a0, self_)]
                access = ((a1 << 1) | a0)
                desc = {0: "idle", 1: "read", 2: "write", 3: "illegal"}[access]
                if access == 3:
                    desc = "illegal (clamp to PARK)"
                lines.append("| {} | {} | {} | {} |".format(
                    a1, a0, self_, sel))
    lines.append("")
    lines.append("The MAS policy states are: IDLE -> RTT_PARK; RD (other) -> "
                 "RTT_NOM; WR (self) -> RTT_WR. The read-to-self and "
                 "write-to-other cases follow from per-rank dynamic ODT: the "
                 "accessed rank turns ODT off during reads, and non-accessed "
                 "ranks present RTT_NOM during writes.")
    lines.append("")
    lines.append("Verdict posture: citations pin the landed RTL or the legacy "
                 "block-MAS fence and the gate fails on drift; this table is a "
                 "mirrored model and is not diffed against the RTL. Rerun after RTL or MAS changes.")
    lines.append("")
    with open(path, "w") as f:
        f.write("\n".join(lines))
    return path


# ---------------------------------------------------------------------------
# FGR refresh select (sheet 06)
# ---------------------------------------------------------------------------
FGR_ROWS = [
    ("1x", "1", "tREFI / 1", "tRFC(1x)"),
    ("2x", "2", "tREFI / 2", "tRFC(2x)"),
    ("4x", "4", "tREFI / 4", "tRFC(4x)"),
    ("illegal encoding", "clamp", "clamped to 1x (tREFI / 1)", "tRFC(1x)"),
]


def build_fgr_refresh_map(wb):
    km = new_kmap_sheet(wb, "FGR refresh select")
    km.sheet_intro(
        "andesite FGR refresh select (cited at common-ip mc_xddr4_refresh_ctrl.sv)",
        ["FGR factor from the MR3 image to effective tREFI reload and tRFC",
         "selection. Mirrors the interval-arithmetic fence in the MAS refresh",
         "controller page.",
         "Verdict posture: citations pin the landed RTL or the legacy block-MAS fence; the sheet is a mirrored model, not rtl_sop-diffed."])
    km.table(
        "FGR refresh select", f"{REF_RTL}:151",
        ["FGR select (MR3 image)", "Factor", "tREFI reload", "tRFC select"],
        FGR_ROWS,
        note=("The credit-window ceiling (+-8) is unchanged; bookkeeping tracks "
              "effective refreshes, not raw commands. Illegal encodings clamp "
              "to the 1x row per the MAS/HAS note."))


def write_fgr_refresh_map():
    os.makedirs(GEN, exist_ok=True)
    path = os.path.join(GEN, "06_fgr_refresh_map.md")
    lines = []
    lines.append("# FGR Refresh Select (generated)")
    lines.append("")
    lines.append("Generated by `docs/kmaps/gen_andesite_kmaps.py` from the "
                 "interval-arithmetic fence in")
    lines.append("`research-ip/andesite-ddr4-lpddr4/docs/andesite_mas/ch02_blocks/06_refresh_ctrl.md`. Do not edit; "
                 "rerun the generator.")
    lines.append("")
    lines.append("DDR4 MR3 selects 1x, 2x, or 4x refresh granularity. The "
                 "controller scales its interval arithmetic by the FGR factor "
                 "and selects the matching tRFC CSR.")
    lines.append("")
    lines.append("| FGR select (MR3 image) | Factor | tREFI reload | tRFC select |")
    lines.append("|---|---|---|---|")
    for sel, factor, trefi, trfc in FGR_ROWS:
        lines.append("| {} | {} | {} | {} |".format(sel, factor, trefi, trfc))
    lines.append("")
    lines.append("Timing values are named, not numbered; the exact values are "
                 "runtime CSRs derived from the JESD79-4 speed bin at "
                 "CSR-derivation time (HAS Ch 5; numeric constants are HAS open "
                 "question Q1).")
    lines.append("")
    lines.append("Verdict posture: citations pin the landed RTL or the legacy "
                 "block-MAS fence and the gate fails on drift; this table is a "
                 "mirrored model and is not diffed against the RTL. Rerun after RTL or MAS changes.")
    lines.append("")
    with open(path, "w") as f:
        f.write("\n".join(lines))
    return path


# ---------------------------------------------------------------------------
# DDR4 command decode (sheet 01)
# ---------------------------------------------------------------------------
def build_ddr4_command_decode(wb):
    km = new_kmap_sheet(wb, "DDR4 command decode")
    km.sheet_intro(
        "andesite DDR4 command decode (diffed against mc_xddr4_dfi_cmd_formatter.sv on every run)",
        ["One K-map over the four DFI command pins, CS_n=0 slice. Each cell is",
         "the decoded command; the one code outside the table (1011) is X.",
         "ACT = ACT_n low with ANY RAS_n/CAS_n/WE_n: with ACT_n low a DDR4 device",
         "reads those three pins as row bits A16/A15/A14, so for ACT they are",
         "free; the model keeps ACT_n=0 and treats the other three as X. MRS is",
         "1000 and REF is 1001 (ACT_n HIGH): with ACT_n low they would be activates.",
         "Idle is DESELECT (CS_n high), not NOP: the formatter drives OP_NOP and",
         "every op with no DDR4 encoding as DES; NOP (CS_n low, 1111) is decoded",
         "by a device but never driven (gear-down sync / MPSM exit only).",
         "Verdict posture: the generator parses the formatter's case block and",
         "FAILS on any disagreement with this model (check_against_rtl); the",
         "per-command SOP table below is DERIVED by Quine-McCluskey (the decode",
         "is multi-valued, so no rtl_sop diff applies to the K-map itself)."])
    km.kmap(
        "op = decode(ACT_n, RAS_n, CAS_n, WE_n)", f"{FMT}:130",
        "op = decode(ACT_n, RAS_n, CAS_n, WE_n)   -- CS_n = 0 slice",
        [("ACT_n", "DFI activate select pin (low = ACTIVATE)", f"{FMT}:32"),
         ("RAS_n", "DFI RAS_n pin; row bit A16 when ACT_n is low", f"{FMT}:24"),
         ("CAS_n", "DFI CAS_n pin; row bit A15 when ACT_n is low", f"{FMT}:24"),
         ("WE_n",  "DFI WE_n pin; row bit A14 when ACT_n is low", f"{FMT}:24")],
        decode,
        "ACT fills the whole ACT_n=0 half; one command per cell in the "
        "ACT_n=1 half; 1011 is X. RDA/WRA/PREA/ZQCL are NOT separate cells -- "
        "AP (A10) is an address input qualifying the same rows.",
        values={name: name for name, _, _ in COMMANDS},
        depends_only_on=(
            "these four pins. The slice holds CS_n=0 (CS_n=1 is DES, the idle "
            "the formatter drives, outside the decode), CKE registered high "
            "(SRE/SRX are CKE-qualified entries, outside the slice), and "
            "memtype=DDR4 (LPDDR4's CA path is a different submodule). AP (A10) "
            "is an address input, not a pin: the auto-precharge and ZQ-long "
            "variants are the RD/WR/PRE/ZQ rows with AP=1."))
    km.table(
        "Per-command minimal qualifier SOPs", f"{FMT}:131",
        ["Command", "Code (ACT_n RAS_n CAS_n WE_n)", "Minimal qualifier SOP"],
        [(n, c, s) for n, c, s in sop_rows()],
        note=("Each SOP is derived by Quine-McCluskey with the unused code "
              "(1011) as a don't-care. NOP is a device decode only."))
    rtl = check_against_rtl()
    rows = [(cmd, pin_str(pins), "parsed from the formatter case block")
            for cmd, pins in rtl.items()]
    rows.append(("DES (OP_NOP and every op without a DDR4 encoding)",
                 "1 1 1 1", "CS_n HIGH (default branch)"))
    km.table(
        "Formatter pin levels per opcode (parsed from the RTL)", f"{FMT}:130",
        ["Command", "ACT_n RAS_n CAS_n WE_n (X = row bit)", "Source"],
        rows,
        note=("check_against_rtl() diffs these against the model above and "
              "exits non-zero on any difference. ACT: RAS_n/CAS_n/WE_n carry "
              "row A16/A15/A14 and the whole row is also on dfi_address. "
              "The older andesite MAS Table 2.3 (legacy block page) still shows "
              "MRS 0000 and REF 0001 with ACT_n low; those rows are wrong, "
              "the formatter and current MAS Table 11.2 are the authority."))


def write_ddr4_command_table():
    os.makedirs(GEN, exist_ok=True)
    path = os.path.join(GEN, "01_ddr4_command_table.md")
    rtl = check_against_rtl()
    lines = []
    lines.append("# DDR4 Command Truth Table (generated)")
    lines.append("")
    lines.append("Generated by `docs/kmaps/gen_andesite_kmaps.py` from the "
                 "formatter RTL")
    lines.append("`common-ip/rtl/fub/mc_xddr4_dfi_cmd_formatter.sv` "
                 "(header table :22-30, case block :130-173; the current MAS "
                 "table is Table 11.2 in")
    lines.append("`mem-ctrl-ip/docs/andesite_mas/ch06_training_dfi/"
                 "02_dfi_4p0_plane.md`). The generator parses the case block "
                 "and fails if it disagrees with this table. Do not edit; "
                 "rerun the generator.")
    lines.append("")
    lines.append("Slice: `CS_n = 0`, CKE registered high, memtype = DDR4. "
                 "The one code outside the table (1011) is ILLEGAL/unused "
                 "(X), never forced to 0. RDA/WRA/PREA/ZQCL are the "
                 "RD/WR/PRE/ZQ rows with the AP address bit (A10) set -- AP "
                 "is an input, not a pin variant.")
    lines.append("")
    lines.append("ACT is `ACT_n = 0` with any `RAS_n`/`CAS_n`/`WE_n`: with "
                 "`ACT_n` low a DDR4 device reads those three pins as row "
                 "bits A16/A15/A14, so they are free for ACT (the formatter "
                 "drives them with the row). MRS and REF have `ACT_n` HIGH; "
                 "driven with `ACT_n` low they would be activates.")
    lines.append("")
    lines.append("| ACT_n | RAS_n | CAS_n | WE_n | Command |")
    lines.append("|---|---|---|---|---|")
    for name, disp, ones in COMMANDS:
        label = name
        if name == "NOP":
            label = "NOP (decoded by a device; never driven by the formatter)"
        lines.append("| {} | {} | {} | {} | {} |".format(*disp, label))
    lines.append("| — | — | — | — | DES (CS_n=1): idle; what the formatter "
                 "drives for OP_NOP and every op with no DDR4 encoding |")
    lines.append("")
    lines.append("## Pin levels as the formatter encodes them (parsed)")
    lines.append("")
    lines.append("| Command | ACT_n RAS_n CAS_n WE_n (X = row bit) |")
    lines.append("|---|---|")
    for cmd, pins in rtl.items():
        lines.append("| {} | {} |".format(cmd, pin_str(pins)))
    lines.append("")
    lines.append("## Minimal qualifier SOPs")
    lines.append("")
    lines.append("Derived by Quine-McCluskey with the unused code (1011) as a "
                 "don't-care (it is free to join the cover):")
    lines.append("")
    lines.append("| Command | Code | Minimal qualifier SOP |")
    lines.append("|---|---|---|")
    for name, code, sop in sop_rows():
        lines.append("| {} | {} | `{}` |".format(name, code, sop))
    lines.append("")
    lines.append("Verdict posture: citations pin the RTL decode lines and the "
                 "parsed case block is diffed against this table on every "
                 "run; the decode is multi-valued, so the SOP table is "
                 "derived, not rtl_sop-diffed.")
    lines.append("")
    with open(path, "w") as f:
        f.write("\n".join(lines))
    return path


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    verify_citations(CITES, REPO)
    check_against_rtl()
    wb = openpyxl.Workbook()
    del wb[wb.sheetnames[0]]           # drop the default sheet
    # fixed document properties so reruns are byte-identical
    wb.properties.creator = "RTL Design Sherpa"
    wb.properties.lastModifiedBy = "RTL Design Sherpa"
    stamp = datetime(2026, 10, 3)
    wb.properties.created = stamp
    wb.properties.modified = stamp

    build_ddr4_command_decode(wb)
    build_lpddr4_ca_commands(wb)
    build_address_decode_maps(wb)
    build_mr_programming_maps(wb)
    build_odt_truth_table(wb)
    build_fgr_refresh_map(wb)

    paths = []
    paths.append(write_ddr4_command_table())
    paths.append(write_lpddr4_ca_command_table())
    paths.append(write_address_decode_maps())
    paths.append(write_mr_programming_maps())
    paths.append(write_odt_truth_table())
    paths.append(write_fgr_refresh_map())

    wb.save(XLSX)
    _normalize_xlsx_timestamps(XLSX)
    print(f"wrote {XLSX}")
    for name in wb.sheetnames:
        print("  ", name)
    for p in paths:
        print(f"wrote {p}")


if __name__ == "__main__":
    main()
