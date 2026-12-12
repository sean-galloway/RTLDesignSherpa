# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt_top Device-read flush of a dirty region (basalt BUG-001).

The rigs' flush standalone (basalt_flush_tb.py): a region written whole
(dirty), read twice (hits), then read with AxCACHE 0000 from DEPTH readers
at once, each burst on a new AXI ID, so every read's walk evicts a dirty
line and passes to memory while the other reads wait in the read table.
Every beat against the shadow, matched to its read by RID; one evict_dev and
one pass_rd per line. The return order is checked as well: on counter IDs
at depth 3 or more the flush must come back out of AR order (the case the
rigs' in-order read checker miscounted as 1,984 bad beats, BUG-001), and on
one ID it must come back in order (AXI same-ID order). Depth 2 completes in
AR order by construction (basalt BUG-002; the bench docstring says why).

GATE:  64 lines, depth 8, counter IDs, normal profile (memory out of order)
FUNC:  + 256 lines (the rigs' 16k region) at depth 8 counter IDs under the
         fast and stress profiles, depth 8 with a fixed ID, depth 1 counter
FULL:  lines {64, 256} x depth {1, 2, 4, 8} x ID mode x profile
"""
import os
import random
import sys
from itertools import product

import pytest
import cocotb
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import create_view_cmd, get_paths, get_repo_root, sim_build_path

repo_root = get_repo_root()
sys.path.insert(0, repo_root)
from projects.components.cache_ip.basalt_wb_l2.dv.tbclasses.basalt_flush_tb import (  # noqa: E402
    BasaltFlushTB,
)

FILELIST = 'projects/components/cache-ip/basalt-wb-l2/rtl/filelists/basalt_top.f'
DUT_TOP = 'basalt_top'


@cocotb.test(timeout_time=2000, timeout_unit="ms")
async def cocotb_test_basalt_flush(dut):
    tb = BasaltFlushTB(dut)
    await tb.setup_clocks_and_reset()
    ok = await tb.run()
    report = tb.get_test_report()
    tb.log.info(f"Test report: {report}")
    assert ok, (f"basalt_flush: {report['mismatches']} mismatches in {report['checks']} checks; "
                f"first: {tb.errors[:3]}")


# (lines, depth, idmode, profile, test_level)
def generate_params():
    reg_level = os.environ.get('REG_LEVEL', 'FUNC').upper()
    gate = [(64, 8, 'counter', 'normal', 'gate')]
    if reg_level == 'GATE':
        return gate
    func = gate + [(256, 8, 'counter', 'normal', 'func'),
                   (256, 8, 'counter', 'fast', 'func'),
                   (256, 8, 'counter', 'stress', 'func'),
                   (256, 8, 'fixed', 'normal', 'func'),
                   (256, 1, 'counter', 'normal', 'func')]
    if reg_level == 'FUNC':
        return func
    full = [(n, d, i, p, 'full') for n, d, i, p in product(
        (64, 256), (1, 2, 4, 8), ('counter', 'fixed'), ('fast', 'normal', 'stress'))]
    return func + full


@pytest.mark.parametrize("lines, depth, idmode, profile, test_level", generate_params())
def test_basalt_flush(request, lines, depth, idmode, profile, test_level):
    enable_waves = bool(int(os.environ.get('WAVES', '0')))
    module, repo_root, tests_dir, log_dir, _rtl_dict = get_paths({})
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=FILELIST)

    reg_level = os.environ.get("REG_LEVEL", "FUNC").upper()
    name = (f"test_basalt_flush_n{lines:03d}_d{depth}_{idmode}_{profile}"
            f"_{test_level}_{reg_level}")
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, f'{name}.log')
    sim_build = sim_build_path(tests_dir, name)
    os.makedirs(sim_build, exist_ok=True)
    results_path = os.path.join(log_dir, f'results_{name}.xml')

    # the rigs' geometry: basalt_top's defaults (128 KB / 8 ways / MSHR 8 /
    # victim 2), 8-bit IDs
    rtl_parameters = {'AXI_ID_WIDTH': '8'}
    extra_env = {
        'TRACE_FILE': f"{sim_build}/dump.fst",
        'VERILATOR_TRACE': '1' if enable_waves else '0',
        'DUT': DUT_TOP,
        'LOG_PATH': log_path,
        'COCOTB_LOG_LEVEL': 'INFO',
        'COCOTB_RESULTS_FILE': results_path,
        'SEED': os.environ.get('SEED', str(random.randint(0, 100000))),
        'TEST_LEVEL': test_level,
        'TEST_PROFILE': profile,
        'TEST_CACHE_KB': '128',
        'TEST_WAYS': '8',
        'TEST_SPAN_KB': '64',
        'TEST_LINES': str(lines),
        'TEST_DEPTH': str(depth),
        'TEST_IDMODE': idmode,
    }
    compile_args = ["-Wall", "-Wno-SYNCASYNCNET", "-DUSE_ASYNC_RESET", "-Wno-UNUSED",
                    "-Wno-DECLFILENAME", "-Wno-PINCONNECTEMPTY"]
    sim_args, plus_args = [], []
    if enable_waves:
        compile_args += ["--trace-fst", "--trace-depth", "99"]
        sim_args += ["--trace", "--trace-depth", "99"]
        plus_args += ["--trace"]
    create_view_cmd(os.path.dirname(log_path), log_path, sim_build, module, name)
    run(
        python_search=[tests_dir],
        verilog_sources=verilog_sources,
        includes=includes,
        toplevel=DUT_TOP,
        module=module,
        testcase="cocotb_test_basalt_flush",
        parameters=rtl_parameters,
        sim_build=sim_build,
        extra_env=extra_env,
        waves=enable_waves,
        keep_files=True,
        compile_args=compile_args,
        sim_args=sim_args,
        plusargs=plus_args,
    )
