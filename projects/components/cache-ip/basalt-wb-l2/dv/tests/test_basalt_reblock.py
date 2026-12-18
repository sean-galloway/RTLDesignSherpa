# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt_top write re-block test (basalt ISSUE-001, MAS 2.2, the write claim).

Read misses and one allocating write race for the ways of one set while
fills hold them (basalt_reblock_tb.py). Checks, on every write: no read
allocates in the write's set while the write waits (relost 0, the sim form
of the formal lemma ab_claim_set), and the write's WAIT rounds stay within
RB_MAX_ROUNDS. Data is checked by the shadow and read back at the end.
The end-point trials (the `ep` cells) race Device reads against a write
waiting on the read slot; the walk trials (the `walk` cells) race reads that
evict dirty lines against a walking write waiting for a victim entry (no
read takes one while it waits: vlost 0, and its victim waits stay within
RB_WALK_MAX_VROUNDS). The rswalk trials (the `rswalk` cells) are the walk
trials with the read slot walking (a Device read): the same checks hold
through its victim claim. The rsturn trials (the `rsturn` cells) wake the
read slot's walk and two claimed writes off one fill: on the read slot's
turn no claimed write takes the pick (rs_turn_lost 0, checked in every
kind), and the trial must build the race (rs_turn > 0). The G1 trials (the `g1` cells) wake a walk without a
claim and a younger claimed write in the same cycle: the pick must not pass
over the walk (g1pass 0, every cell), and the trial must build the race
(g1walk > 0). All kinds check the sticky wake every cycle: a write slot
whose wait cleared stays a pick candidate until its lookup.

GATE, FUNC and FULL: the formal geometry (2 KB / 2 ways: 16 sets), MSHR
{4, 8}, VICTIM 2, write slots 2, the fast upstream profile with memory
delay 16 (fills stay in flight long enough for the race). FULL adds memory
delay 32 and three write slots; the g1 cells use three write slots.
"""
import os
import random
import sys

import pytest
import cocotb
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import create_view_cmd, get_paths, get_repo_root, sim_build_path

repo_root = get_repo_root()
sys.path.insert(0, repo_root)
from projects.components.cache_ip.basalt_wb_l2.dv.tbclasses.basalt_reblock_tb import (  # noqa: E402
    BasaltReblockTB, RB_MAX_ROUNDS, RB_WALK_MAX_VROUNDS,
)

FILELIST = 'projects/components/cache-ip/basalt-wb-l2/rtl/filelists/basalt_top.f'
DUT_TOP = 'basalt_top'


def _check(tb, ok):
    for readers, delay, s, rounds, relost, aw_b in tb.results:
        tb.log.info(f"REBLOCK readers {readers} delay {delay:2d} set {s:2d}: "
                    f"rounds {rounds} relost {relost} aw_b {aw_b}")
    assert ok, f"basalt_reblock: data or handshake errors; first: {tb.errors[:3]}"
    assert tb.results, "basalt_reblock: no write completed"
    waited = sum(1 for r in tb.results if r[3] > 0)
    assert waited, "basalt_reblock: no write was told WAIT; the probe built no race"
    relost = [r for r in tb.results if r[4]]
    assert not relost, (f"basalt_reblock: {len(relost)} writes lost their set to a read "
                        f"while waiting; first (readers, delay, set, rounds, relost, aw_b): "
                        f"{relost[0]}")
    over = [r for r in tb.results if r[3] > RB_MAX_ROUNDS]
    assert not over, (f"basalt_reblock: {len(over)} writes over {RB_MAX_ROUNDS} WAIT rounds; "
                      f"first: {over[0]}")
    assert tb.woken, "basalt_reblock: no waiting write slot ever woke"
    assert tb.woke_lost == 0, (f"basalt_reblock: {tb.woke_lost} of {tb.woken} woken write slots "
                               f"went back to waiting before their lookup (the sticky wake)")
    assert tb.rt_woke_lost == 0, (f"basalt_reblock: {tb.rt_woke_lost} of {tb.rt_woken} woken read "
                                  f"entries went back to waiting before their lookup")
    tb.log.info(f"REBLOCK read entries: {tb.rt_woken} wakes, {tb.rt_woke_lost} lost")
    assert tb.g1pass == 0, (f"basalt_reblock: {tb.g1pass} write picks passed over an older "
                           f"walking candidate for a younger slot's claim (G1)")
    tb.log.info(f"REBLOCK G1 picks of an unclaimed walk: {tb.g1walk}, passed over: {tb.g1pass}")
    assert tb.rs_turn_lost == 0, (f"basalt_reblock: {tb.rs_turn_lost} of {tb.rs_turn} picks on the "
                                  f"read slot's turn went to a claimed write slot")
    tb.log.info(f"REBLOCK read-slot turns: {tb.rs_turn}, lost: {tb.rs_turn_lost}")
    tb.log.info(f"REBLOCK {len(tb.results)} writes, {waited} waited, "
                f"max rounds {max(r[3] for r in tb.results)}, {tb.woken} wakes, "
                f"{tb.woke_lost} lost")


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_basalt_reblock(dut):
    tb = BasaltReblockTB(dut)
    await tb.setup_clocks_and_reset()
    _check(tb, await tb.run())


def _check_walk(tb, ok):
    for delay, vrounds, vlost, aw_b in tb.walks:
        tb.log.info(f"REBLOCK walk delay {delay:2d}: vrounds {vrounds} vlost {vlost} aw_b {aw_b}")
    assert ok, f"basalt_reblock: data or handshake errors; first: {tb.errors[:3]}"
    assert tb.walks, "basalt_reblock: no walk completed"
    waited = sum(1 for w in tb.walks if w[1] > 0)
    assert waited, "basalt_reblock: no walk waited for a victim entry; the probe built no race"
    lost = [w for w in tb.walks if w[2]]
    assert not lost, (f"basalt_reblock: {len(lost)} walks lost a victim entry to a read or a younger write while "
                      f"waiting for one; first (delay, vrounds, vlost, aw_b): {lost[0]}")
    over = [w for w in tb.walks if w[1] > RB_WALK_MAX_VROUNDS]
    assert not over, (f"basalt_reblock: {len(over)} walks over {RB_WALK_MAX_VROUNDS} victim "
                      f"waits; first: {over[0]}")
    assert tb.woke_lost == 0 and tb.rt_woke_lost == 0, "basalt_reblock: a sticky wake was lost"
    assert tb.g1pass == 0, (f"basalt_reblock: {tb.g1pass} write picks passed over an older "
                           f"walking candidate for a younger slot's claim (G1)")
    tb.log.info(f"REBLOCK G1 picks of an unclaimed walk: {tb.g1walk}, passed over: {tb.g1pass}")
    assert tb.rs_turn_lost == 0, (f"basalt_reblock: {tb.rs_turn_lost} of {tb.rs_turn} picks on the "
                                  f"read slot's turn went to a claimed write slot")
    tb.log.info(f"REBLOCK read-slot turns: {tb.rs_turn}, lost: {tb.rs_turn_lost}")
    tb.log.info(f"REBLOCK younger-write verdicts while a walk waits (action: count): {tb.yv}")
    tb.log.info(f"REBLOCK {len(tb.walks)} walks, {waited} waited for a victim entry, "
                f"max vrounds {max(w[1] for w in tb.walks)}")


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_basalt_reblock_walk(dut):
    tb = BasaltReblockTB(dut)
    await tb.setup_clocks_and_reset()
    _check_walk(tb, await tb.run_walk())


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_basalt_reblock_walkw(dut):
    tb = BasaltReblockTB(dut)
    await tb.setup_clocks_and_reset()
    _check_walk(tb, await tb.run_walk(racer='write'))


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_basalt_reblock_rswalk(dut):
    tb = BasaltReblockTB(dut)
    await tb.setup_clocks_and_reset()
    _check_walk(tb, await tb.run_walk(walker_kind='read'))


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_basalt_reblock_g1(dut):
    tb = BasaltReblockTB(dut)
    await tb.setup_clocks_and_reset()
    ok = await tb.run_g1()
    assert ok, f"basalt_reblock: data or handshake errors; first: {tb.errors[:3]}"
    assert tb.woke_lost == 0 and tb.rt_woke_lost == 0, "basalt_reblock: a sticky wake was lost"
    assert tb.g1pass == 0, (f"basalt_reblock: {tb.g1pass} write picks passed over an older "
                           f"walking candidate for a younger slot's claim (G1)")
    assert tb.g1walk, "basalt_reblock: no G1 pick took an unclaimed walk; the trial built no race"
    tb.log.info(f"REBLOCK G1 picks of an unclaimed walk: {tb.g1walk}, passed over: {tb.g1pass}")
    assert tb.rs_turn_lost == 0, (f"basalt_reblock: {tb.rs_turn_lost} of {tb.rs_turn} picks on the "
                                  f"read slot's turn went to a claimed write slot")
    tb.log.info(f"REBLOCK read-slot turns: {tb.rs_turn}, lost: {tb.rs_turn_lost}")


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_basalt_reblock_rsturn(dut):
    tb = BasaltReblockTB(dut)
    await tb.setup_clocks_and_reset()
    ok = await tb.run_rsturn()
    assert ok, f"basalt_reblock: data or handshake errors; first: {tb.errors[:3]}"
    assert tb.woke_lost == 0 and tb.rt_woke_lost == 0, "basalt_reblock: a sticky wake was lost"
    assert tb.rs_turn_lost == 0, (f"basalt_reblock: {tb.rs_turn_lost} of {tb.rs_turn} picks on the "
                                  f"read slot's turn went to a claimed write slot")
    assert tb.rs_turn, "basalt_reblock: the read slot never had the turn; the trial built no race"
    tb.log.info(f"REBLOCK read-slot turns: {tb.rs_turn}, lost: {tb.rs_turn_lost}")


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_basalt_reblock_ep(dut):
    tb = BasaltReblockTB(dut)
    await tb.setup_clocks_and_reset()
    _check(tb, await tb.run_ep())


# (kind, mshr, mem_delay, wr_slots, test_level); kind 'set' is the set race,
# 'ep' the read-slot race, 'walk' / 'walkw' a walking write's victim race
# against reads / younger writes, 'rswalk' the read slot's walk (a Device
# read) against reads, 'rsturn' the read slot's turn against claimed
# writes, 'g1' a walking write's pick against a younger write's claim
def generate_params():
    reg_level = os.environ.get('REG_LEVEL', 'FUNC').upper()
    gate = [('set', 4, 16, 2, 'gate'), ('ep', 4, 16, 2, 'gate'), ('walk', 4, 16, 2, 'gate'),
            ('walkw', 4, 16, 2, 'gate'), ('g1', 4, 16, 3, 'gate'), ('rswalk', 4, 16, 2, 'gate'),
            ('rsturn', 4, 16, 3, 'gate')]
    if reg_level == 'GATE':
        return gate
    func = gate + [('set', 8, 16, 2, 'func'), ('ep', 8, 4, 2, 'func'),
                   ('walk', 8, 32, 2, 'func')]
    if reg_level == 'FUNC':
        return func
    return func + [('set', 4, 32, 2, 'full'), ('set', 8, 32, 3, 'full'),
                   ('ep', 4, 32, 3, 'full'), ('walk', 4, 32, 3, 'full'),
                   ('walkw', 4, 32, 3, 'full'), ('g1', 4, 32, 3, 'full')]


@pytest.mark.parametrize("kind, mshr, mem_delay, wr_slots, test_level", generate_params())
def test_basalt_reblock(request, kind, mshr, mem_delay, wr_slots, test_level):
    enable_waves = bool(int(os.environ.get('WAVES', '0')))
    module, repo_root, tests_dir, log_dir, _rtl_dict = get_paths({})
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=FILELIST)

    reg_level = os.environ.get("REG_LEVEL", "FUNC").upper()
    name = (f"test_basalt_reblock_{kind}_k002w2_m{mshr:02d}v2_s{wr_slots}_md{mem_delay:02d}"
            f"_lru_fast_{test_level}_{reg_level}")
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, f'{name}.log')
    sim_build = sim_build_path(tests_dir, name)
    os.makedirs(sim_build, exist_ok=True)
    results_path = os.path.join(log_dir, f'results_{name}.xml')

    rtl_parameters = {'CACHE_KB': '2', 'WAYS': '2', 'MSHR_COUNT': str(mshr),
                      'VICTIM_DEPTH': '2', 'WR_SLOTS': str(wr_slots), 'REPL_POLICY': '0',
                      'AXI_ID_WIDTH': '8', 'SPEC_EN': '0'}
    extra_env = {
        'TRACE_FILE': f"{sim_build}/dump.fst",
        'VERILATOR_TRACE': '1' if enable_waves else '0',
        'DUT': DUT_TOP,
        'LOG_PATH': log_path,
        'COCOTB_LOG_LEVEL': 'INFO',
        'COCOTB_RESULTS_FILE': results_path,
        'SEED': os.environ.get('SEED', str(random.randint(0, 100000))),
        'TEST_LEVEL': test_level,
        'TEST_PROFILE': 'fast',
        'TEST_CACHE_KB': '2',
        'TEST_WAYS': '2',
        'TEST_MON_READY': '1.0',
        'TEST_SPAN_KB': '256',
        'TEST_MEM_DELAY': str(mem_delay),
        'TEST_SPEC_MODE': '0',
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
        testcase="cocotb_test_basalt_reblock" + ('' if kind == 'set' else f"_{kind}"),
        parameters=rtl_parameters,
        sim_build=sim_build,
        extra_env=extra_env,
        waves=enable_waves,
        keep_files=True,
        compile_args=compile_args,
        sim_args=sim_args,
        plusargs=plus_args,
    )
