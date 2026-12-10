# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt on onyx's memory port: onyx's pair-rig grid (basalt TASK-001 step 5).

onyx's pair rig (dv/tb/onyx_pair_rig_tb.sv: two jet_prime caches, onyx_ccu,
the shared sdpram) built with ``L2_SEL = 1``, so basalt_top sits between
onyx's memory port and the memory. The TB is OnyxPairRigTB with only its
memory backdoor seeing through basalt (BasaltOnyxRigTB); every scoreboard is
onyx's. PRD criterion 4: the grid passes with basalt in place.

Cells: onyx's two geometries, crossed with basalt configurations --
  tiny  2 KiB / 2 ways, MSHR 2, VICTIM 1 (the formal geometry: constant
        eviction against the rig's working set)
  blk   2 KiB / 2 ways, MSHR 1 (the blocking configuration)
  mid   32 KiB / 4 ways, MSHR 8, VICTIM 2
  dflt  128 KiB / 8 ways, MSHR 8, VICTIM 2 (the PRD default)
and with basalt's speculative memory AR built (SPEC_EN, basalt TASK-006) at
cfg_spec_mode 1 (predicted) or 2 (always): mid_sp1, tiny_sp2, dflt_sp1,
blk_sp2.
gate: tiny; func: tiny, blk, mid, mid_sp1, tiny_sp2; full: all of them, plus onyx's L1 knob sweep
(MSHR {2,16} x VICTIM {1,4} x {LRU, FIFO}, and the two interior samples at
the larger geometry) against tiny.
"""
import os
import sys

import cocotb
import pytest
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.tbbase import TBBase
from TBClasses.shared.test_levels import level_env, reg_level_grid
from TBClasses.shared.utilities import create_view_cmd, get_paths, get_repo_root, sim_build_path

repo_root = get_repo_root()
sys.path.insert(0, repo_root)

from projects.components.cache_ip.basalt_wb_l2.dv.tbclasses.basalt_onyx_rig_tb import (  # noqa: E402
    BasaltOnyxRigTB,
)

FILELISTS = (
    'projects/components/cache-ip/jet-prime-mesi-l1/rtl/filelists/jet_prime_top.f',
    'projects/components/cache-ip/onyx-ace-ccu/rtl/filelists/onyx_top.f',
    'projects/components/cache-ip/basalt-wb-l2/rtl/filelists/basalt_top.f',
)
# onyx's rig harness (test-side wiring), built with L2_SEL = 1
HARNESS = 'projects/components/cache-ip/onyx-ace-ccu/dv/tb/onyx_pair_rig_tb.sv'

GEOMS = [(16, 2), (128, 4)]                       # onyx's rig geometries, 64 B / 64-bit
L1_DEFAULT = (8, 2, 0)                            # onyx's default knob cell
L2_CFGS = {                                       # name: (CACHE_KB, WAYS, MSHR, VICTIM, spec mode)
    'tiny': (2, 2, 2, 1, 0),
    'blk':  (2, 2, 1, 1, 0),
    'mid':  (32, 4, 8, 2, 0),
    'dflt': (128, 8, 8, 2, 0),
    'mid_sp1':  (32, 4, 8, 2, 1),
    'tiny_sp2': (2, 2, 2, 1, 2),
    'dflt_sp1': (128, 8, 8, 2, 1),
    'blk_sp2':  (2, 2, 1, 1, 2),
}
LEVEL_L2 = {'gate': ('tiny',), 'func': ('tiny', 'blk', 'mid', 'mid_sp1', 'tiny_sp2'),
            'full': ('tiny', 'blk', 'mid', 'dflt', 'mid_sp1', 'tiny_sp2', 'dflt_sp1', 'blk_sp2')}
L1_CORNERS = [(m, v, r) for r in (0, 2) for m in (2, 16) for v in (1, 4)]
L1_INTERIOR = [(4, 2, 0), (8, 2, 2)]


@cocotb.test(timeout_time=3600, timeout_unit="ms")
async def cocotb_test_basalt_onyx_rig(dut):
    tb = BasaltOnyxRigTB(dut)
    await tb.setup_clocks_and_reset()
    ok = await tb.run()
    report = tb.get_test_report()
    tb.log.info(f"Test report: {report}")
    assert ok, f"basalt_onyx_rig: {report['mismatches']} mismatches in {report['checks']} checks"


def _cells():
    cells = []
    for test_level in reg_level_grid():
        for sets, ways in GEOMS:
            for l2 in LEVEL_L2[test_level]:
                cells.append((sets, ways, L1_DEFAULT, l2, test_level))
            if test_level == 'full':
                knobs = L1_CORNERS + (L1_INTERIOR if (sets, ways) == (128, 4) else [])
                for k in knobs:
                    cells.append((sets, ways, k, 'tiny', test_level))
    return cells


def _id(c):
    sets, ways, (m, v, r), l2, lvl = c
    return f"s{TBBase.format_dec(sets, 3)}w{ways}_l1m{m:02d}v{v}r{r}_{l2}_{lvl}"


@pytest.mark.parametrize("cell", _cells(), ids=[_id(c) for c in _cells()])
def test_basalt_onyx_rig(request, cell):
    sets, ways, (mshr, victim, repl), l2, test_level = cell
    l2_kb, l2_ways, l2_mshr, l2_victim, l2_spec = L2_CFGS[l2]
    module, repo_root, tests_dir, log_dir, rtl_dict = get_paths({})

    verilog_sources, includes = [], []
    for fl in FILELISTS:
        srcs, incs = get_sources_from_filelist(repo_root=repo_root, filelist_path=fl)
        verilog_sources += [s for s in srcs if s not in verilog_sources]
        includes += [i for i in incs if i not in includes]
    verilog_sources.append(os.path.join(repo_root, HARNESS))

    # the TB working set, as onyx's runner sizes it
    line_bytes, bus_width = 64, 64
    set_bits = (sets - 1).bit_length()
    span = min(max(sets * 16, 32 << set_bits, 64), 4096)
    mem_depth = span * (line_bytes // (bus_width // 8))

    name = f"test_basalt_onyx_rig_{_id(cell)}"
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, f'{name}.log')
    sim_build = sim_build_path(tests_dir, name)
    rtl_parameters = {
        'SETS': str(sets), 'WAYS': str(ways), 'LINE_BYTES': str(line_bytes),
        'BUS_WIDTH': str(bus_width), 'USE_MONITOR': '1', 'MSHR_COUNT': str(mshr),
        'VICTIM_DEPTH': str(victim), 'REPL_POLICY': str(repl), 'MEM_DEPTH': str(mem_depth),
        'L2_SEL': '1', 'L2_CACHE_KB': str(l2_kb), 'L2_WAYS': str(l2_ways),
        'L2_MSHR': str(l2_mshr), 'L2_VICTIM': str(l2_victim),
        'L2_SPEC_EN': '1' if l2_spec else '0', 'L2_SPEC_MODE': str(l2_spec),
    }
    extra_env = level_env(test_level, SETS=sets, WAYS=ways, LINE_BYTES=line_bytes,
                          BUS_WIDTH=bus_width, USE_MONITOR='1', MSHR_COUNT=mshr,
                          VICTIM_DEPTH=victim, REPL_POLICY=repl, MEM_DEPTH=mem_depth,
                          L2_CACHE_KB=l2_kb, L2_WAYS=l2_ways, L2_VICTIM=l2_victim,
                          DUT='basalt_onyx_rig', LOG_PATH=log_path,
                          COCOTB_LOG_LEVEL='INFO')
    waves = bool(int(os.environ.get('WAVES', '0')))
    cmd_filename = create_view_cmd(log_dir, log_path, sim_build, module, name)
    print(f"\n{'=' * 60}\nRunning {name}\nLog: {log_path}\n{'=' * 60}")
    try:
        run(
            python_search=[tests_dir],
            verilog_sources=verilog_sources,
            includes=includes,
            toplevel='onyx_pair_rig_tb',
            module=module,
            testcase='cocotb_test_basalt_onyx_rig',
            parameters=rtl_parameters,
            sim_build=sim_build,
            extra_env=extra_env,
            waves=waves,
            keep_files=True,
            compile_args=["--trace-fst", "--trace-structs"] if waves else [],
            sim_args=["--trace-fst", "--trace-structs"] if waves else [],
            plusargs=["+trace"] if waves else [],
        )
    except Exception as e:
        print(f"FAIL {name}: {e}\nLog: {log_path}\nView: {cmd_filename}")
        raise
