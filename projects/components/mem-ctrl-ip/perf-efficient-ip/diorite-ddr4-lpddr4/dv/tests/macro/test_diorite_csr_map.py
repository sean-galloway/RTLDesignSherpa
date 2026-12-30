# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""diorite: the scheduler register block of the generated map against Table CV.2
(docs/shared_mas/ch_scheduler_plane/02_convergence_proposed.md) and the
settings file: offsets, fields and their bits, registers the class does not
build left as holes, reserved bits, and every field's reset (memory-
controllers MC-063 Part 3). Pure Python: reads regs/generated. What is checked
is written in common-ip/dv/tbclasses/mc_sched_suite_checks.py, where diorite
is a perf-efficient-class controller (CLASS).
"""
import importlib.util
import os
import sys

sys.path.insert(0, os.path.abspath(os.path.join(
    os.path.dirname(__file__), *[".."] * 5, "common-ip", "dv", "tbclasses")))
from mc_sched_suite_checks import csr_map_errors  # noqa: E402

ROCK = "diorite"
REGMAP = os.path.abspath(os.path.join(
    os.path.dirname(__file__), *[".."] * 3, "regs", "generated", f"{ROCK}_csr_regmap.py"))


def test_diorite_csr_map():
    bad, counts = csr_map_errors(ROCK, REGMAP)
    assert counts["registers"] >= 6 and counts["fields"] >= 20 and counts["resets"] >= 18, (
        f"{ROCK}: the check looked at too little: {counts}")
    assert not bad, f"{ROCK}: {len(bad)} differences from Table CV.2:\n  " + "\n  ".join(bad)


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


def test_diorite_mr_resets_are_a_valid_ddr4_1600_set():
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
