# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""diorite: the mc_scheduler_plane instance binds every policy parameter from
diorite_sched_cfg.svh, and the shared macro bench builds the same binding and
the same store (memory-controllers MC-063 Part 3). Pure Python: reads the RTL.
What is checked is written in common-ip/dv/tbclasses/mc_sched_suite_checks.py;
the instance it reads is rtl/top/diorite_core.sv (INSTANCES in common-ip
dv/tests/macro/test_mc_sched_cfg_alignment.py).
"""
import os
import sys

sys.path.insert(0, os.path.abspath(os.path.join(
    os.path.dirname(__file__), *[".."] * 5, "common-ip", "dv", "tbclasses")))
from mc_sched_suite_checks import binding_errors  # noqa: E402
from mc_store_sched_planes_tb import POINTS  # noqa: E402

ROCK = "diorite"


def test_diorite_sched_binding():
    bad, counts = binding_errors(ROCK, POINTS)
    assert counts["policy"] > 40 and counts["bench"] == counts["policy"] and counts["store"] >= 8, (
        f"{ROCK}: the check looked at too little: {counts}")
    assert not bad, f"{ROCK}: {len(bad)} binding errors:\n  " + "\n  ".join(bad)
