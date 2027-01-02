# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt_top latency probe (basalt ISSUE-002, MAS Chapter 3.1).

One transaction at a time at zero BFM delay: a write's AW-to-B and
WLAST-to-B, a read's AR-to-last-R, and memory's own AW-to-B on a write basalt
passes through, each timed at basalt's pins (basalt_latency_tb.py). Every
kind is checked against its expected cycle count, so a change to a path
shows here first.

Geometry is the default (128 KB / 8 ways), MSHR 8, VICTIM 2, LRU. GATE runs
a subset of the cells; FUNC adds every cell at func depth; FULL adds them all
again at full depth. Depth is the number of probe lines per kind (4 / 8 / 16),
every one held to the same exact cycle count.

The read sweep (basalt TASK-006; test_basalt_latency_read_sweep) times a
read miss and a hit at memory delays 1 to 24. It checks that basalt's own part
of a miss (AR to first R less memory's AR to first R) does not change with the
delay, so a memory read started earlier saves its head start in full, and logs
that head start for an AR issued at the lookup's pick.

The dirty stream (basalt TASK-004; test_basalt_latency_dirty) runs over
write slots 2 to 4, victim depth 2 / 4 / 8 and memory delay 1 (the fast
profile's) and 16 (a DRAM-like write response): a clean control stream, then
allocating writes that each evict a dirty line, each checked exactly against
DIRTY_STREAM, with the engines' occupancy logged.

The read-victim probe (basalt TASK-007; test_basalt_latency_rd_victims): read
misses whose victim is clean against misses whose victim is dirty, one at a
time and as a stream from one or four readers, at memory delay 1 and 16,
checked exactly against RV_PROBE / RV_STREAM. The memory BFM has no DRAM rows,
so this is basalt's own victim-path cost on a read, apart from the row cost
a controller adds.
"""
import os
import sys

import pytest
import cocotb
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import level_env, reg_level_grid
from TBClasses.shared.utilities import create_view_cmd, get_paths, get_repo_root, sim_build_path

repo_root = get_repo_root()
sys.path.insert(0, repo_root)
from projects.components.cache_ip.basalt_wb_l2.dv.tbclasses.basalt_latency_tb import (  # noqa: E402
    BasaltLatencyTB, LATENCY, STREAM_BY_SLOTS, DIRTY_STREAM, MISS_OWN, SPEC_HEAD,
    RV_PROBE, RV_STREAM,
)

FILELIST = 'projects/components/cache-ip/basalt-wb-l2/rtl/filelists/basalt_top.f'
DUT_TOP = 'basalt_top'


@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_basalt_latency(dut):
    tb = BasaltLatencyTB(dut)
    await tb.setup_clocks_and_reset()
    ok = await tb.run()
    rows = tb.table()
    for kind, vals in rows:
        tb.log.info("LATENCY %-14s %s" % (kind, "  ".join(
            f"{k} {lo}" if lo == hi else f"{k} {lo}..{hi}" for k, (lo, hi) in sorted(vals.items()))))
    assert ok, f"basalt_latency: data or handshake errors; first: {tb.errors[:3]}"
    ws = int(os.environ.get('TEST_WR_SLOTS', '2'))
    bad = []
    for kind, vals in rows:
        for k, (lo, hi) in vals.items():
            if lo != hi:
                bad.append(f"{kind}.{k} varies {lo}..{hi} on a delay-free run")
            exp = (STREAM_BY_SLOTS.get(ws) if kind == 'wr_alloc_stream'
                   else LATENCY.get(kind, {}).get(k))
            if exp is None:
                bad.append(f"{kind}.{k} = {lo}: no expectation recorded")
            elif lo != exp or hi != exp:
                bad.append(f"{kind}.{k} = {lo}..{hi}, expected {exp}")
    assert not bad, "; ".join(bad)


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_basalt_dirty_stream(dut):
    tb = BasaltLatencyTB(dut)
    await tb.setup_clocks_and_reset()
    ok = await tb.run_dirty()
    rows = tb.table()
    for kind, vals in rows:
        tb.log.info("LATENCY %-14s %s" % (kind, "  ".join(
            f"{k} {lo}" if lo == hi else f"{k} {lo}..{hi}" for k, (lo, hi) in sorted(vals.items()))))
    assert ok, f"basalt_dirty_stream: data or handshake errors; first: {tb.errors[:3]}"
    key = (int(os.environ['TEST_WR_SLOTS']), int(os.environ['TEST_VICTIM_DEPTH']),
           int(os.environ['TEST_MEM_DELAY']))
    exp = DIRTY_STREAM.get(key)
    got = {kind: {k: lo for k, (lo, _hi) in vals.items()} for kind, vals in rows}
    assert exp is not None, f"wr_dirty_stream {key}: no expectation recorded; got {got}"
    assert got == exp, f"wr_dirty_stream {key}: got {got}, expected {exp}"


@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_basalt_read_sweep(dut):
    tb = BasaltLatencyTB(dut)
    await tb.setup_clocks_and_reset()
    ok = await tb.run_reads()
    assert ok, f"basalt_read_sweep: data or handshake errors; first: {tb.errors[:3]}"
    delay = int(os.environ['TEST_MEM_DELAY'])
    spec = int(os.environ.get('TEST_SPEC_MODE', '0'))
    # with the speculative AR (TASK-006) the memory read leaves at the pick,
    # SPEC_HEAD cycles before the fill AR would: basalt's own part shrinks by it
    own_exp = MISS_OWN - (SPEC_HEAD if spec else 0)
    bad = []
    for s in tb.samples.get('rd_line_miss', []):
        own = s['ar_r0'] - s['mar_mr0']
        # the head start of a memory AR registered at the pick over the fill
        # AR (both through the AR register and the skid); meaningful in a
        # run without speculation, where the fill AR follows the verdict
        head = (s['ar_v'] + s['v_far']) - (s['ar_pk'] + 1)
        tb.log.info("SWEEP mem_delay %2d miss: ar_pk %d ar_v %d mar_mr0 %d ar_r0 %d own %d "
                    "pick-AR head start %d -> ar_r0 %d"
                    % (delay, s['ar_pk'], s['ar_v'], s['mar_mr0'], s['ar_r0'], own, head,
                       s['ar_r0'] - head))
        if own != own_exp:
            bad.append(f"miss: basalt's own part {own} at mem_delay {delay} (spec mode {spec}), "
                       f"expected {own_exp}")
    for s in tb.samples.get('rd_line_hit', []):
        tb.log.info("SWEEP mem_delay %2d hit: ar_pk %d ar_v %d ar_r0 %d"
                    % (delay, s['ar_pk'], s['ar_v'], s['ar_r0']))
        if s['ar_r0'] != LATENCY['rd_line_hit']['ar_r0']:
            bad.append(f"hit: ar_r0 {s['ar_r0']} at mem_delay {delay}")
    if not tb.samples.get('rd_line_miss') or not tb.samples.get('rd_line_hit'):
        bad.append("no read samples")
    assert not bad, "; ".join(bad)


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_basalt_rd_victims(dut):
    """basalt TASK-007: read misses evicting clean vs dirty lines."""
    tb = BasaltLatencyTB(dut)
    await tb.setup_clocks_and_reset()
    ok = await tb.run_rd_victims(int(os.environ['TEST_RD_Q']))
    rows = tb.table()
    for kind, vals in rows:
        tb.log.info("RDVIC %-18s %s" % (kind, "  ".join(
            f"{k} {lo}" if lo == hi else f"{k} {lo}..{hi}" for k, (lo, hi) in sorted(vals.items()))))
    assert ok, f"basalt_rd_victims: data or handshake errors; first: {tb.errors[:3]}"
    q, d = int(os.environ['TEST_RD_Q']), int(os.environ['TEST_MEM_DELAY'])
    exp = dict(RV_PROBE[d], **RV_STREAM[(q, d)])
    bad = []
    for kind, vals in rows:
        for k, (lo, hi) in vals.items():
            want = exp.get(kind, {}).get(k)
            if lo != hi:
                bad.append(f"{kind}.{k} varies {lo}..{hi}")
            elif want != lo:
                bad.append(f"{kind}.{k} = {lo}, expected {want}")
    missing = set(exp) - {kind for kind, _ in rows}
    if missing:
        bad.append(f"no samples for {sorted(missing)}")
    assert not bad, f"rd_victims q{q} md{d}: " + "; ".join(bad)


def _cells(cells, gate_cells):
    """(test_level, *cell) for the REG_LEVEL grid; gate runs ``gate_cells``."""
    return [(lv,) + c for lv in reg_level_grid() for c in (gate_cells if lv == 'gate' else cells)]


SWEEP_CELLS = [(d, 0) for d in (1, 4, 8, 16, 24)] + [(d, 2) for d in (1, 4, 16, 24)]


@pytest.mark.parametrize("test_level, mem_delay, spec",
                         _cells(SWEEP_CELLS, [(1, 0), (16, 0), (16, 2)]))
def test_basalt_latency_read_sweep(request, test_level, mem_delay, spec):
    _run_latency(test_level, 2, 2, mem_delay, "cocotb_test_basalt_read_sweep", spec)


@pytest.mark.parametrize("test_level, wr_slots", _cells([(2,), (3,), (4,)], [(2,)]))
def test_basalt_latency(request, test_level, wr_slots):
    _run_latency(test_level, wr_slots, 2, None, "cocotb_test_basalt_latency")


# (write slots, victim depth, memory delay): memory delay 1 is the fast
# profile's; 16 is a DRAM-like write response, where the victim buffer's
# lifetime shows (basalt TASK-004)
DIRTY_CELLS = [(ws, v, d) for d in (1, 16) for ws in (2, 3, 4) for v in (2, 4, 8)]


@pytest.mark.parametrize("test_level, wr_slots, victim_depth, mem_delay",
                         _cells(DIRTY_CELLS, [(2, 2, 1), (3, 8, 16)]))
def test_basalt_latency_dirty(request, test_level, wr_slots, victim_depth, mem_delay):
    _run_latency(test_level, wr_slots, victim_depth, mem_delay, "cocotb_test_basalt_dirty_stream")


# basalt TASK-007: the rig's geometry (3 write slots, victim depth 8), one
# reader and four, memory delay 1 and 16
@pytest.mark.parametrize("test_level, rd_q, mem_delay",
                         _cells([(q, d) for q in (1, 4) for d in (1, 16)], [(1, 1), (4, 16)]))
def test_basalt_latency_rd_victims(request, test_level, rd_q, mem_delay):
    _run_latency(test_level, 3, 8, mem_delay, "cocotb_test_basalt_rd_victims", rd_q=rd_q)


def _run_latency(test_level, wr_slots, victim_depth, mem_delay, testcase, spec=0, rd_q=1):
    enable_waves = bool(int(os.environ.get('WAVES', '0')))
    module, repo_root, tests_dir, log_dir, _rtl_dict = get_paths({})
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=FILELIST)

    reg_level = os.environ.get("REG_LEVEL", "FUNC").upper()
    ws_tag = f"_s{wr_slots}" if wr_slots != 2 else ''
    if mem_delay is None:
        name = f"test_basalt_latency_k128w8_m08v2{ws_tag}_lru_fast_{test_level}_{reg_level}"
    elif testcase == "cocotb_test_basalt_read_sweep":
        sp_tag = f"_sp{spec}" if spec else ''
        name = (f"test_basalt_latency_read_sweep_k128w8_m08v2"
                f"_md{mem_delay:02d}{sp_tag}_lru_fast_{test_level}_{reg_level}")
    elif testcase == "cocotb_test_basalt_rd_victims":
        name = (f"test_basalt_latency_rd_victims_k128w8_m08v{victim_depth}_s{wr_slots}"
                f"_q{rd_q}_md{mem_delay:02d}_lru_fast_{test_level}_{reg_level}")
    else:
        name = (f"test_basalt_latency_dirty_k128w8_m08v{victim_depth}_s{wr_slots}"
                f"_md{mem_delay:02d}_lru_fast_{test_level}_{reg_level}")
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, f'{name}.log')
    sim_build = sim_build_path(tests_dir, name)
    os.makedirs(sim_build, exist_ok=True)
    results_path = os.path.join(log_dir, f'results_{name}.xml')

    rtl_parameters = {'CACHE_KB': '128', 'WAYS': '8', 'MSHR_COUNT': '8',
                      'VICTIM_DEPTH': str(victim_depth), 'WR_SLOTS': str(wr_slots), 'REPL_POLICY': '0',
                      'AXI_ID_WIDTH': '8', 'SPEC_EN': '1' if spec else '0'}
    extra_env = {
        'TRACE_FILE': f"{sim_build}/dump.fst",
        'VERILATOR_TRACE': '1' if enable_waves else '0',
        'DUT': DUT_TOP,
        'LOG_PATH': log_path,
        'COCOTB_LOG_LEVEL': 'INFO',
        'COCOTB_RESULTS_FILE': results_path,
        **level_env(test_level),
        'TEST_PROFILE': 'fast',
        'TEST_CACHE_KB': '128',
        'TEST_WAYS': '8',
        'TEST_MON_READY': '1.0',
        'TEST_WR_SLOTS': str(wr_slots),
        'TEST_VICTIM_DEPTH': str(victim_depth),
        'TEST_MEM_DELAY': '' if mem_delay is None else str(mem_delay),
        'TEST_SPEC_MODE': str(spec),
        'TEST_RD_Q': str(rd_q),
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
        testcase=testcase,
        parameters=rtl_parameters,
        sim_build=sim_build,
        extra_env=extra_env,
        waves=enable_waves,
        keep_files=True,
        compile_args=compile_args,
        sim_args=sim_args,
        plusargs=plus_args,
    )
