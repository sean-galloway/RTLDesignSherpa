# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""andesite: the scheduler register block of the generated map against Table CV.2
(docs/shared_mas/ch_scheduler_plane/02_convergence_proposed.md) and the
settings file: offsets, fields and their bits, registers the class does not
build left as holes, reserved bits, and every field's reset (memory-
controllers MC-063 Part 3). Pure Python: reads regs/generated. What is checked
is written in common-ip/dv/tbclasses/mc_sched_suite_checks.py.

A second check holds the andesite-specific part of the map by register name:
the build-driven gear field is read-only, the features andesite_core does not
build are holes, and the DDR4 registers andesite_top drives exist.
"""
import importlib.util
import os
import sys

sys.path.insert(0, os.path.abspath(os.path.join(
    os.path.dirname(__file__), *[".."] * 5, "common-ip", "dv", "tbclasses")))
from mc_sched_suite_checks import csr_map_errors  # noqa: E402

ROCK = "andesite"
REGMAP = os.path.abspath(os.path.join(
    os.path.dirname(__file__), *[".."] * 3, "regs", "generated", f"{ROCK}_csr_regmap.py"))

# registers another map has and andesite must not (no such feature built)
HOLES = ("MON_CTRL", "MON_BASE_ADDR", "SCHED_BANK_CNT_RD0", "SCHED_BANK_CNT_WR0",
         "STORE_STATS_MERGE", "STORE_STATS_RD_MERGE", "REF_STATUS", "STATUS_HISTORY",
         "SCHED_TUNING", "INIT_TUNING")
# the DDR4 / LPDDR4 registers andesite_top drives or reads
DDR4 = ("MR4", "MR5", "MR6", "TIMINGS_BG_LS", "REF_FGR_CFG", "TIMINGS_RFC_FGR",
        "INIT_TIMING3", "ZQ_LP4_CFG", "RDLVL_CFG", "RDLVL_STATUS1", "CATRN_CFG",
        "CATRN_STATUS1", "MR_DECODE")


def _regmap() -> dict:
    spec = importlib.util.spec_from_file_location(f"{ROCK}_csr_regmap", REGMAP)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.top_block


def test_andesite_csr_map():
    bad, counts = csr_map_errors(ROCK, REGMAP)
    assert counts["registers"] >= 6 and counts["fields"] >= 20 and counts["resets"] >= 18, (
        f"{ROCK}: the check looked at too little: {counts}")
    assert not bad, f"{ROCK}: {len(bad)} differences from Table CV.2:\n  " + "\n  ".join(bad)


def test_andesite_csr_map_ddr4_shape():
    regs = _regmap()
    bad = []
    phase = regs["DFI_PHASE"]
    if phase["gear_ratio"]["sw"] != "r" or phase["gear_ratio"]["offset"] != "8:7":
        bad.append(f"DFI_PHASE.gear_ratio must be read-only [8:7]: {phase['gear_ratio']}")
    if "row_phase" in phase:
        bad.append("DFI_PHASE.row_phase present: mc_dfi_4p0_plane has no row lane (MC-066)")
    if regs["SCHED_POLICY"]["dual_issue"]["default"] not in ("0x0", "0"):
        bad.append("SCHED_POLICY.dual_issue must reset 0 (CFG_DUAL_ISSUE 0, no row lane)")
    bad += [f"{r} present: andesite builds no such feature" for r in HOLES if r in regs]
    bad += [f"{r} missing" for r in DDR4 if r not in regs]
    if any(int(r["offset"], 16) == 0x1A8 for r in regs.values() if isinstance(r, dict)
           and r.get("type") == "reg"):
        bad.append("0x1A8 is used: it is empty in every map")
    assert not bad, f"{ROCK}: " + "\n  ".join(bad)


# MR0..MR6 resets: ONE valid DDR4-1600 set (CL 11, CWL 9, WR 12), the same in
# andesite's and diorite's maps (memory-controllers BUG-027 / BUG-029). Read by
# register name from the generated maps; the bit meanings are JESD79-4's.
_MR_RESET_PEERS = ("research-ip/andesite-ddr4-lpddr4/regs/generated/andesite_csr_regmap.py",
                   "perf-efficient-ip/diorite-ddr4-lpddr4/regs/generated/diorite_csr_regmap.py")


def _mr_resets(path: str) -> dict:
    spec = importlib.util.spec_from_file_location("mr_regmap", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return {i: int(str(mod.top_block[f"MR{i}"]["VAL"]["default"]), 0) for i in range(7)}


def test_andesite_mr_resets_are_a_valid_ddr4_1600_set():
    mine = _mr_resets(REGMAP)
    bad = []
    if not mine[5] & (1 << 10):
        bad.append(f"MR5 resets 0x{mine[5]:04X}: A10 = 0 is data mask DISABLED, and the "
                   f"controller pads partial bursts with zero-strobe beats")
    if mine[5] & 0x1800:
        bad.append(f"MR5 resets 0x{mine[5]:04X} with a DBI bit (A12 / A11): not supported")
    if mine[5] & 0x7:
        bad.append(f"MR5 resets 0x{mine[5]:04X} with CA parity on: not built")
    if not mine[1] & 1:
        bad.append(f"MR1 resets 0x{mine[1]:04X}: A0 = 0 is DLL DISABLED on DDR4")
    if mine[1] & (1 << 11):
        bad.append(f"MR1 resets 0x{mine[1]:04X}: TDQS (A11) disables the data mask")
    cl = ((mine[0] >> 12) & 1, (mine[0] >> 4) & 7, (mine[0] >> 2) & 1)
    if cl != (0, 1, 0):
        bad.append(f"MR0 resets 0x{mine[0]:04X}: CL field (A12, A6:A4, A2) = {cl}, CL 11 is (0, 1, 0)")
    if (mine[0] >> 9) & 7 != 1:
        bad.append(f"MR0 resets 0x{mine[0]:04X}: WR (A11:A9) is not 001 = 12 nCK (15 ns at 1.25 ns)")
    if mine[0] & 0x3:
        bad.append(f"MR0 resets 0x{mine[0]:04X}: A1:A0 is not BL8")
    if (mine[2] >> 3) & 7 != 0:
        bad.append(f"MR2 resets 0x{mine[2]:04X}: CWL (A5:A3) is not 000 = 9")
    if (mine[6] >> 10) & 7 != 1:
        bad.append(f"MR6 resets 0x{mine[6]:04X}: A12:A10 is not 001 = tCCD_L 5 (DDR4-1600)")
    root = os.path.abspath(os.path.join(os.path.dirname(__file__), *[".."] * 5))
    for peer in _MR_RESET_PEERS:
        theirs = _mr_resets(os.path.join(root, peer))
        if theirs != mine:
            bad.append(f"MR resets differ from {os.path.basename(peer)}: "
                       f"{ {k: hex(v) for k, v in mine.items()} } vs "
                       f"{ {k: hex(v) for k, v in theirs.items()} }")
    assert not bad, "\n  ".join(bad)
