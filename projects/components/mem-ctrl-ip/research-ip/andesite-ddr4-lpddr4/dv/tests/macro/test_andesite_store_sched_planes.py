# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""andesite: its store (mc_store_cam) feeding mc_scheduler_plane, bound from
andesite_sched_cfg.svh at andesite's point (DDR4, four bank groups), on the shared macro bench
(memory-controllers MC-063 Part 3). The bench, its traffic shapes and every
checker are in common-ip/dv/tbclasses/mc_store_sched_planes_tb.py; this file
only names the controller.
"""
import os
import sys

import cocotb
import pytest

from TBClasses.shared.test_levels import reg_level_grid

sys.path.insert(0, os.path.abspath(os.path.join(
    os.path.dirname(__file__), *[".."] * 5, "common-ip", "dv", "tbclasses")))
from mc_store_sched_planes_tb import run_bench, run_sim  # noqa: E402

ROCK = "andesite"


@cocotb.test(timeout_time=2000, timeout_unit="ms")
async def cocotb_test_andesite_store_sched_planes(dut):
    await run_bench(dut, ROCK)


@pytest.mark.parametrize("test_level", reg_level_grid())
def test_andesite_store_sched_planes(request, test_level):
    run_sim(__file__, ROCK, test_level, "cocotb_test_andesite_store_sched_planes")
