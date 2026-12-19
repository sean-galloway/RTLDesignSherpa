# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt_top standalone transparency test (basalt TASK-001 step 1, MAS 5.1).

Shadow-memory scoreboard on every read beat, final read-back of every
touched line, counter conservation, and every MonBus event class against
its counter, net of the drop reports (basalt_top_tb.py).

GATE:  default geometry (128 KB / 8 ways), MSHR 8, VICTIM 2, LRU, normal
FUNC:  + the formal geometry (2 KB / 2 ways: 16 sets) at MSHR {1, 2} x
         VICTIM {1, 2}, FIFO and RANDOM, stress and fast profiles, and one
         cell each whose MonBus takes 15% and 2% of cycles (drops reported
         exactly; drops past the drop counter's saturating ceiling)
FULL:  geometry {2 KB/2, 32 KB/4, 128 KB/8} x MSHR {1, 2, 8, 16} x
         VICTIM {1, 2, 4} x policy {LRU, FIFO, RANDOM} at the stress profile
Larger caches (TASK-002, the Genesys2 builds): FUNC runs 256 KB / 8 ways
and 512 KB / 16 ways at the board's MSHR 8, VICTIM 8, three write slots and
mode 1; FULL sweeps both x MSHR {2, 16} x VICTIM {1, 8} x the three
policies at three write slots.

Speculation (basalt TASK-006): a cell's `sp` is cfg_spec_mode in a SPEC_EN
build (1 predicted, 2 always, 3 predicted on misses alone); 0 builds without
it (the name carries no tag). GATE runs the shipped default, SPEC_EN 1 at
mode 1. FUNC runs it at the default geometry (both modes), the thrashing tiny cache
and one MSHR (always: every pick that can speculates), and three write slots;
FULL sweeps geometry x MSHR x VICTIM in mode 2.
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
from projects.components.cache_ip.basalt_wb_l2.dv.tbclasses.basalt_top_tb import (  # noqa: E402
    BasaltTopTB,
)

FILELIST = 'projects/components/cache-ip/basalt-wb-l2/rtl/filelists/basalt_top.f'
DUT_TOP = 'basalt_top'
POLICY = {'lru': 0, 'fifo': 2, 'random': 3}


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_basalt_top(dut):
    tb = BasaltTopTB(dut)
    await tb.setup_clocks_and_reset()
    ok = await tb.run()
    report = tb.get_test_report()
    tb.log.info(f"Test report: {report}")
    assert ok, (f"basalt_top: {report['mismatches']} mismatches in {report['checks']} checks; "
                f"first: {tb.errors[:3]}")


# (cache_kb, ways, mshr, victim, policy, profile, test_level, mon_ready[, wr_slots]);
# mon_ready '' is the profile's MonBus ready probability; wr_slots (basalt
# TASK-003) defaults to 2, and a cell with more runs one more writer than slots
def _cell(kb, w, m, v, p, prof, lvl, mr='', ws=2, sp=0):
    return (kb, w, m, v, p, prof, lvl, mr, ws, sp)


def generate_params():
    reg_level = os.environ.get('REG_LEVEL', 'FUNC').upper()
    gate = [_cell(128, 8, 8, 2, 'lru', 'normal', 'gate', sp=1)]
    if reg_level == 'GATE':
        return gate
    func = gate + [_cell(128, 8, 8, 2, 'lru', 'normal', 'func'),   # SPEC_EN 0
                   _cell(2, 2, 1, 1, 'lru', 'stress', 'func'),
                   _cell(2, 2, 2, 1, 'fifo', 'stress', 'func'),
                   _cell(2, 2, 2, 2, 'random', 'normal', 'func'),
                   _cell(32, 4, 8, 2, 'lru', 'stress', 'func'),
                   _cell(128, 8, 16, 4, 'lru', 'fast', 'func'),
                   # a starved MonBus: drops reported exactly (0.15), and
                   # drops past the 8-bit counter's ceiling (0.02)
                   _cell(2, 2, 8, 2, 'lru', 'fast', 'func', '0.15'),
                   _cell(2, 2, 8, 2, 'lru', 'fast', 'func', '0.02'),
                   # three and four write slots (TASK-003): a thrashing tiny
                   # cache, a mid one, and the default geometry
                   _cell(2, 2, 2, 1, 'lru', 'stress', 'func', '', 3),
                   _cell(32, 4, 8, 2, 'random', 'stress', 'func', '', 3),
                   _cell(128, 8, 8, 4, 'lru', 'stress', 'func', '', 3),
                   _cell(2, 2, 1, 1, 'fifo', 'stress', 'func', '', 4),
                   _cell(128, 8, 16, 4, 'lru', 'fast', 'func', '', 4),
                   # the speculative memory AR (TASK-006); mode 3 is the
                   # predictor without its victim filter
                   _cell(32, 4, 8, 2, 'lru', 'stress', 'func', sp=3),
                   _cell(128, 8, 8, 2, 'lru', 'stress', 'func', sp=2),
                   _cell(2, 2, 1, 1, 'lru', 'stress', 'func', sp=2),
                   _cell(2, 2, 2, 2, 'random', 'stress', 'func', sp=2),
                   _cell(32, 4, 8, 2, 'lru', 'fast', 'func', sp=1),
                   _cell(128, 8, 8, 4, 'lru', 'stress', 'func', '', 3, sp=2),
                   _cell(2, 2, 8, 2, 'lru', 'fast', 'func', '0.15', sp=2),
                   # the larger-cache board builds (TASK-002): 256 KB / 8 ways
                   # and the PRD maximum 512 KB / 16 ways, at the board's
                   # MSHR 8, victim 8, 3 write slots, spec mode 1
                   _cell(256, 8, 8, 8, 'lru', 'stress', 'func', '', 3, sp=1),
                   _cell(512, 16, 8, 8, 'lru', 'stress', 'func', '', 3, sp=1)]
    if reg_level == 'FUNC':
        return func
    full = [_cell(kb, w, m, v, p, 'stress', 'full')
            for (kb, w), m, v, p in product(((2, 2), (32, 4), (128, 8)), (1, 2, 8, 16),
                                            (1, 2, 4), ('lru', 'fifo', 'random'))]
    full += [_cell(kb, w, m, v, p, 'stress', 'full', '', ws)
             for (kb, w), m, v, p, ws in product(((2, 2), (32, 4), (128, 8)), (2, 8), (1, 4),
                                                 ('lru', 'random'), (3, 4))]
    full += [_cell(kb, w, m, v, 'lru', 'stress', 'full', sp=2)
             for (kb, w), m, v in product(((2, 2), (32, 4), (128, 8)), (1, 2, 8, 16), (1, 2, 4))]
    full += [_cell(kb, w, m, v, p, 'stress', 'full', '', 3)
             for (kb, w), m, v, p in product(((256, 8), (512, 16)), (2, 16), (1, 8),
                                             ('lru', 'fifo', 'random'))]
    return func + full


@pytest.mark.parametrize("cache_kb, ways, mshr, victim, policy, profile, test_level, mon_ready, wr_slots, "
                         "spec", generate_params())
def test_basalt_top(request, cache_kb, ways, mshr, victim, policy, profile, test_level, mon_ready,
                    wr_slots, spec):
    enable_waves = bool(int(os.environ.get('WAVES', '0')))
    module, repo_root, tests_dir, log_dir, _rtl_dict = get_paths({})
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=FILELIST)

    reg_level = os.environ.get("REG_LEVEL", "FUNC").upper()
    mon_tag = f"_mr{mon_ready.replace('.', 'p')}" if mon_ready else ''
    ws_tag = f"_s{wr_slots}" if wr_slots != 2 else ''
    sp_tag = f"_sp{spec}" if spec else ''
    name = (f"test_basalt_top_k{cache_kb:03d}w{ways}_m{mshr:02d}v{victim}{ws_tag}{sp_tag}_{policy}_{profile}"
            f"{mon_tag}_{test_level}_{reg_level}")
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, f'{name}.log')
    sim_build = sim_build_path(tests_dir, name)
    os.makedirs(sim_build, exist_ok=True)
    results_path = os.path.join(log_dir, f'results_{name}.xml')

    rtl_parameters = {'CACHE_KB': str(cache_kb), 'WAYS': str(ways), 'MSHR_COUNT': str(mshr),
                      'VICTIM_DEPTH': str(victim), 'REPL_POLICY': str(POLICY[policy]),
                      'WR_SLOTS': str(wr_slots), 'AXI_ID_WIDTH': '8',
                      'SPEC_EN': '1' if spec else '0'}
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
        'TEST_CACHE_KB': str(cache_kb),
        'TEST_WAYS': str(ways),
        'TEST_MON_READY': mon_ready,
        'TEST_WRITERS': str(wr_slots + 1 if wr_slots != 2 else 2),
        'TEST_SPEC_MODE': str(spec),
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
        testcase="cocotb_test_basalt_top",
        parameters=rtl_parameters,
        sim_build=sim_build,
        extra_env=extra_env,
        waves=enable_waves,
        keep_files=True,
        compile_args=compile_args,
        sim_args=sim_args,
        plusargs=plus_args,
    )
