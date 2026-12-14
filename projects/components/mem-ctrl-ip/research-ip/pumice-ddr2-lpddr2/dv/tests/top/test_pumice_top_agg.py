# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""
The aggregation CAM through pumice_top (memory-controllers MC-044,
common-ip/docs/mc_agg_cam.md).

Built with AGG_DEPTH > 0, the record plane gathers consecutive same-id
sub-burst transactions to one DRAM burst into one record: writes merge by
byte and get one B per AW; reads become one record whose member mask gives
each AR its own beats and its own RLAST.

What it checks, per cell:
  * gather: per id, one-beat writes then one-beat reads over consecutive beats,
    several ids at once, issued back to back (the engine-style runner, so the
    store backs up and the backlog-gated wait engages). Every read beat equals
    the test's reference memory; the R beat count on the bus is exact.
  * mixed: random ids, lengths (sub-burst to several bursts), offsets.
  * the merge counters (STORE_STATS_MERGE / STORE_STATS_RD_MERGE, the AWs and
    ARs that joined an entry) move with AGG.enable = 1 and stay still with
    AGG.enable = 0.

Cells: bl4x32_agg (2 AXI beats per DRAM burst, the BL8 board build's ratio;
this bench's DFI slave takes device == beat, so it is BL4 on a 32-bit device),
bl8_agg (4 beats per burst), bl4x32_off (built, AGG.enable = 0).
"""

import os
import sys
import random

import pytest
import cocotb
from cocotb.triggers import ClockCycles, FallingEdge, ReadOnly
from cocotb_test.simulator import run

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)
_TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
if _TESTS_DIR not in sys.path:
    sys.path.insert(0, _TESTS_DIR)

from CocoTBFramework.components.axi4.axi4_sequence import (  # noqa: E402
    AXI4Sequence, run_axi4_sequence_engine)
from test_pumice_top import (  # noqa: E402
    _bringup, _geom_params, _FILELIST, DW, BL_WORDS, NUM_BANKS, ROW_WIDTH, COL_WIDTH,
)

BPW = DW // 8
BASE = 0x40000
_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_SIZE = {"GATE": dict(ids=4, run=16, mixed=40),
         "FUNC": dict(ids=4, run=64, mixed=150),
         "FULL": dict(ids=8, run=128, mixed=500)}


async def _engine(tb, seq):
    return await run_axi4_sequence_engine(seq, master_wr=tb.axi_master_wr,
                                          master_rd=tb.axi_master_rd, log=tb.log,
                                          raise_on_error=True)


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_pumice_top_agg(dut):
    agg_on = os.environ.get("AGG_ENABLE", "1") == "1"
    tb = await _bringup(dut, mem_type="DDR2", page_policy=2)
    await tb.csr_write_field("AGG", "enable", 1 if agg_on else 0)
    await tb.csr_write_field("AGG", "age", 16)
    await ClockCycles(dut.aclk, 10)
    rng = random.Random(int(os.environ.get("SEED", "1")))
    mask = (1 << DW) - 1
    sz = _SIZE.get(_LEVEL, _SIZE["FUNC"])

    r_beats = 0

    async def _count_r():
        nonlocal r_beats
        while True:
            await FallingEdge(dut.aclk)
            await ReadOnly()
            try:
                if int(dut.s_axi_rvalid.value) and int(dut.s_axi_rready.value):
                    r_beats += 1
            except ValueError:
                pass
    counter = cocotb.start_soon(_count_r())

    wm0 = await tb.csr_read_register("STORE_STATS_MERGE")
    rm0 = await tb.csr_read_register("STORE_STATS_RD_MERGE")
    ref = {}
    fails = []
    exp_r = 0

    # 1. gather: per id a run of one-beat transactions over consecutive beats
    region = 0x4000
    wr = AXI4Sequence(name="gather_wr", data_width=DW)
    for k in range(sz["run"]):
        for s in range(sz["ids"]):
            a = BASE + s * region + k * BPW
            v = rng.randrange(1 << DW) & mask
            wr.add_write(a, [v], axid=s)
            ref[a] = v
    await _engine(tb, wr)
    await ClockCycles(dut.aclk, 200)
    rd = AXI4Sequence(name="gather_rd", data_width=DW)
    order = []
    for k in range(sz["run"]):
        for s in range(sz["ids"]):
            a = BASE + s * region + k * BPW
            rd.add_read(a, 1, axid=s)
            order.append(a)
    res = await _engine(tb, rd)
    exp_r += len(order)
    got = {}
    for r in res:
        if r.get("data"):
            got[r["addr"]] = r["data"][0] & mask
    for a in order:
        if got.get(a) != ref[a]:
            fails.append(f"gather read @ {a:#x}: {got.get(a)} != {ref[a]:#x}")
            break

    # 2. mixed: random ids, lengths and offsets (a burst never crosses 4 KB)
    for i in range(sz["mixed"]):
        L = rng.choice([1, 1, 2, BL_WORDS, BL_WORDS + 1, 3 * BL_WORDS])
        while True:
            a = BASE + 0x20000 + rng.randrange(0, 0x8000 // BPW) * BPW
            if (a >> 12) == ((a + L * BPW - 1) >> 12):
                break
        tid = rng.randrange(8)
        if rng.random() < 0.6:
            vals = [rng.randrange(1 << DW) & mask for _ in range(L)]
            w = AXI4Sequence(name=f"mw{i}", data_width=DW)
            w.add_write(a, vals, axid=tid)
            await _engine(tb, w)
            for j, v in enumerate(vals):
                ref[a + j * BPW] = v
        else:
            if any((a + j * BPW) not in ref for j in range(L)):
                continue
            r_ = AXI4Sequence(name=f"mr{i}", data_width=DW)
            r_.add_read(a, L, axid=tid)
            out = await _engine(tb, r_)
            exp_r += L
            data = out[0]["data"] if out and out[0].get("data") else []
            if len(data) != L:
                fails.append(f"mixed read @ {a:#x} L {L}: {len(data)} beats")
                break
            for j in range(L):
                if (data[j] & mask) != ref[a + j * BPW]:
                    fails.append(f"mixed read @ {a:#x} beat {j}: {data[j] & mask:#x} != "
                                 f"{ref[a + j * BPW]:#x}")
                    break
            if fails:
                break

    await ClockCycles(dut.aclk, 300)
    counter.kill()
    wm = (await tb.csr_read_register("STORE_STATS_MERGE")) - wm0
    rm = (await tb.csr_read_register("STORE_STATS_RD_MERGE")) - rm0
    tb.log.info("agg %s: write joins %d, read joins %d, %d R beats (expected %d)",
                "on" if agg_on else "off", wm, rm, r_beats, exp_r)
    if r_beats != exp_r and not fails:
        fails.append(f"{r_beats} R beats on the bus, expected {exp_r}")
    if agg_on and not fails and (wm == 0 or rm == 0):
        fails.append(f"AGG on but nothing joined (write {wm}, read {rm})")
    if not agg_on and (wm or rm):
        fails.append(f"AGG.enable = 0 but {wm} writes / {rm} reads joined an entry")
    for f in fails:
        tb.log.error(f)
    assert not fails, f"{len(fails)} failure(s); first: {fails[0]}"


# ---------------------------------------------------------------------------
# pytest wrapper (Pattern B)
# ---------------------------------------------------------------------------
_CELLS = {
    "bl4x32_agg": ("bl4x32", "1"),
    "bl8_agg":    ("bl8", "1"),
    "bl4x32_off": ("bl4x32", "0"),
}


@pytest.mark.parametrize("cell", list(_CELLS))
def test_pumice_top_agg(request, cell):
    geom, enable = _CELLS[cell]
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_top_csr_tb_top"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=_FILELIST)
    os.makedirs(log_dir, exist_ok=True)
    gp, genv = _geom_params(geom)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "NUM_ENTRIES": "16", "N_SRAM_SLOTS": "16",
              "AGG_DEPTH": "4", **gp}
    worker = os.environ.get("PYTEST_XDIST_WORKER", "")
    sim_build = sim_build_path(tests_dir, f"agg_{geom}" + (f"_{worker}" if worker else ""))
    os.makedirs(sim_build, exist_ok=True)
    seed = os.environ.get("PUMICE_SEED", str(random.randint(0, 100000)))
    print(f"[seed] {cell} PUMICE_SEED={seed}")
    tag = f"test_pumice_top_agg_{cell}"
    env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
           "COCOTB_LOG_LEVEL": "INFO",
           "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
           "SEED": seed, "AGG_ENABLE": enable,
           "DFI_RATE": params["DFI_RATE"], "DRAM_BEAT_WIDTH": params["DRAM_BEAT_WIDTH"],
           "DRAM_BL": params["DRAM_BL"], "NUM_RANKS": params["NUM_RANKS"], **genv}
    env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_pumice_top_agg",
        sim_build=sim_build, simulator="verilator", extra_env=env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT],
        waves=(os.environ.get("WAVES", "0") == "1"),
        plus_args=(["--trace"] if os.environ.get("WAVES", "0") == "1" else []),
        keep_files=True, timescale="1ns/1ps")
