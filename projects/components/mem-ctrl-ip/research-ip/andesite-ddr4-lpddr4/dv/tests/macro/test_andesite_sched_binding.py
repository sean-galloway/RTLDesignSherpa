# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""andesite: the mc_scheduler_plane instance binds every policy parameter from
andesite_sched_cfg.svh, and the shared macro bench builds the same binding and
the same store (memory-controllers MC-063 Part 3). Pure Python: reads the RTL.
What is checked is written in common-ip/dv/tbclasses/mc_sched_suite_checks.py.
"""
import os
import sys

sys.path.insert(0, os.path.abspath(os.path.join(
    os.path.dirname(__file__), *[".."] * 5, "common-ip", "dv", "tbclasses")))
from mc_sched_suite_checks import binding_errors  # noqa: E402
from mc_store_sched_planes_tb import POINTS  # noqa: E402

ROCK = "andesite"


def test_andesite_sched_binding():
    bad, counts = binding_errors(ROCK, POINTS)
    assert counts["policy"] > 40 and counts["bench"] == counts["policy"] and counts["store"] >= 8, (
        f"{ROCK}: the check looked at too little: {counts}")
    assert not bad, f"{ROCK}: {len(bad)} binding errors:\n  " + "\n  ".join(bad)
