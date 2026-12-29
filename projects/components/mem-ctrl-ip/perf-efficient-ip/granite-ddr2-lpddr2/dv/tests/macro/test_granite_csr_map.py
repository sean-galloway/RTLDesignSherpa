# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""granite: the scheduler register block of the generated map against Table CV.2
(docs/shared_mas/ch_scheduler_plane/02_convergence_proposed.md) and the
settings file: offsets, fields and their bits, registers the class does not
build left as holes, reserved bits, and every field's reset (memory-
controllers MC-063 Part 3). Pure Python: reads regs/generated. What is checked
is written in common-ip/dv/tbclasses/mc_sched_suite_checks.py.
"""
import os
import sys

sys.path.insert(0, os.path.abspath(os.path.join(
    os.path.dirname(__file__), *[".."] * 5, "common-ip", "dv", "tbclasses")))
from mc_sched_suite_checks import csr_map_errors  # noqa: E402

ROCK = "granite"
REGMAP = os.path.abspath(os.path.join(
    os.path.dirname(__file__), *[".."] * 3, "regs", "generated", f"{ROCK}_csr_regmap.py"))


def test_granite_csr_map():
    bad, counts = csr_map_errors(ROCK, REGMAP)
    assert counts["registers"] >= 6 and counts["fields"] >= 20 and counts["resets"] >= 18, (
        f"{ROCK}: the check looked at too little: {counts}")
    assert not bad, f"{ROCK}: {len(bad)} differences from Table CV.2:\n  " + "\n  ".join(bad)
