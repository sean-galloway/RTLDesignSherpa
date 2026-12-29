# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""The checkers of the shared store + scheduler-plane bench catch what they
claim to (memory-controllers MC-063 Part 3): the mutation check, kept as a
test. For each controller the bench is built as that controller's macro suite
builds it and each fault of mc_store_sched_planes_tb.FAULTS is made once, in
its own cocotb test from reset, after a clean phase; the cell passes only if
every fault is reported by the checker named for it and every clean phase
reports nothing.

The faults are in the bench (a lost, repeated or altered observation, swapped
write data, a timing value programmed short, a ring that stops freeing); the
RTL is the controllers' own, unchanged.
"""
import os
import sys

import cocotb
import pytest

from TBClasses.shared.test_levels import reg_level_grid

sys.path.insert(0, os.path.abspath(os.path.join(
    os.path.dirname(__file__), "..", "..", "tbclasses")))
from mc_store_sched_planes_tb import FAULTS, POINTS, run_fault, run_sim  # noqa: E402


def _fault_test(fault):
    async def _run(dut):
        await run_fault(dut, os.environ["MC_BENCH_ROCK"], fault)
    _run.__name__ = _run.__qualname__ = f"cocotb_test_fault_{fault}"
    return cocotb.test(timeout_time=2000, timeout_unit="ms")(_run)


# one cocotb test per fault, each from reset: cocotb_test_fault_<name>
for _fault in FAULTS:
    globals()[f"cocotb_test_fault_{_fault}"] = _fault_test(_fault)


@pytest.mark.parametrize("rock", sorted(POINTS))
@pytest.mark.parametrize("test_level", reg_level_grid())
def test_mc_store_sched_planes_faults(request, rock, test_level):
    # testcase None: every cocotb_test_fault_* of this module, in one build
    run_sim(__file__, rock, test_level, None, env={"MC_BENCH_ROCK": rock})
