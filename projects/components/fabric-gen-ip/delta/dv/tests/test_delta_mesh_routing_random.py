# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# delta mesh cell unicast routing at the power-on table: rtl/delta_mesh_cell.sv
# through dv/tb/delta_mesh_cell_th.sv. Checks live in
# dv/tbclasses/delta_mesh_route_tb.py.
#
#   sweep   every legal (input, dst, VC, qos) one packet at a time, at the
#           centre, the four corners of the 4x4 grid
#   random  all inputs at once, as a matrix of VC mix (vc0, vc1, mixed)
#           against backpressure (none, tready, credit, both), so a failure
#           names the condition it needs
#   spec    the sweep at the centre and the random matrix with SPECULATION=1
#
# Every build compiles the cell's FORMAL assertions.
#
# Not covered here: multicast, source routing, torus datelines, mode images and
# the diagonal links, table rewrites, 3-D grids, multi-cell paths.

import os
import sys

import cocotb
import pytest
from cocotb_test.simulator import run
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import level_env, reg_level_grid
from TBClasses.shared.utilities import get_paths, get_wave_config, sim_build_path

_TBCLASSES = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', 'tbclasses'))
if _TBCLASSES not in sys.path:
    sys.path.insert(0, _TBCLASSES)
from delta_mesh_route_tb import BACKPRESSURE, VC_MIXES, DeltaMeshRouteTB

FILELIST = 'projects/components/fabric-gen-ip/delta/rtl/filelists/delta_mesh.f'
# test-side harness (pure wiring; lives with the test, not in an RTL filelist)
HARNESS = 'projects/components/fabric-gen-ip/delta/dv/tb/delta_mesh_cell_th.sv'
DUT_TOP = 'delta_mesh_cell_th'

POSITIONS = ((1, 1), (0, 0), (3, 0), (0, 3), (3, 3))


@cocotb.test(timeout_time=20, timeout_unit="ms")
async def cocotb_test_delta_mesh_route_sweep(dut):
    tb = DeltaMeshRouteTB(dut)
    await tb.setup_clocks_and_reset()
    await tb.run_sweep()


@cocotb.test(timeout_time=20, timeout_unit="ms")
async def cocotb_test_delta_mesh_route_random(dut):
    tb = DeltaMeshRouteTB(dut)
    await tb.setup_clocks_and_reset()
    await tb.run_random(os.environ['ROUTE_VC_MIX'], os.environ['ROUTE_BP'])


def _run(testcase, test_level, cell_id, pos=(1, 1), env=None,
         speculation=0):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=FILELIST)
    verilog_sources = verilog_sources + [os.path.join(repo_root, HARNESS)]

    worker_id = os.environ.get('PYTEST_XDIST_WORKER', '')
    worker_suffix = f"_{worker_id}" if worker_id else ""
    sim_build_name = f"test_{DUT_TOP}_{testcase}_{cell_id}_{test_level}{worker_suffix}"
    log_path = os.path.join(log_dir, f'{sim_build_name}.log')
    results_path = os.path.join(log_dir, f'results_{sim_build_name}.xml')
    sim_build = sim_build_path(tests_dir, sim_build_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)

    waves = get_wave_config(sim_build)
    run(
        python_search=[tests_dir, os.path.join(tests_dir, '..', 'tbclasses')],
        verilog_sources=verilog_sources,
        includes=includes,
        toplevel=DUT_TOP,
        module=module,
        testcase=testcase,
        parameters={'POS_X': pos[0], 'POS_Y': pos[1],
                    'SPECULATION': speculation},
        sim_build=sim_build,
        waves=False,
        extra_args=['--assert', '-DFORMAL', '-Wno-WIDTHEXPAND', '-Wno-DECLFILENAME'] + waves['extra_args'],
        plus_args=waves['sim_args'],
        extra_env={
            'COCOTB_LOG_LEVEL': 'INFO',
            'LOG_PATH': log_path,
            'COCOTB_RESULTS_FILE': results_path,
            'TEST_POS_X': str(pos[0]),
            'TEST_POS_Y': str(pos[1]),
            **(env or {}),
            **level_env(test_level),
            **waves['extra_env'],
        },
    )


@pytest.mark.parametrize("pos", POSITIONS, ids=[f"x{x}y{y}" for x, y in POSITIONS])
@pytest.mark.parametrize("test_level", reg_level_grid())
def test_delta_mesh_route_sweep(request, pos, test_level):
    _run("cocotb_test_delta_mesh_route_sweep", test_level,
         f"x{pos[0]}y{pos[1]}", pos=pos)


@pytest.mark.parametrize("backpressure", BACKPRESSURE)
@pytest.mark.parametrize("vc_mix", tuple(VC_MIXES))
@pytest.mark.parametrize("test_level", reg_level_grid())
def test_delta_mesh_route_random(request, vc_mix, backpressure, test_level):
    _run("cocotb_test_delta_mesh_route_random", test_level,
         f"{vc_mix}_{backpressure}",
         env={'ROUTE_VC_MIX': vc_mix, 'ROUTE_BP': backpressure})


@pytest.mark.parametrize("backpressure", BACKPRESSURE)
@pytest.mark.parametrize("vc_mix", tuple(VC_MIXES))
@pytest.mark.parametrize("test_level", reg_level_grid())
def test_delta_mesh_route_spec(request, vc_mix, backpressure, test_level):
    _run("cocotb_test_delta_mesh_route_random", test_level,
         f"spec_{vc_mix}_{backpressure}", speculation=1,
         env={'ROUTE_VC_MIX': vc_mix, 'ROUTE_BP': backpressure})


@pytest.mark.parametrize("test_level", reg_level_grid())
def test_delta_mesh_route_spec_sweep(request, test_level):
    _run("cocotb_test_delta_mesh_route_sweep", test_level, "spec", speculation=1)
