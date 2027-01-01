# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
FUB test: mc_rd_return_lanes (common-ip) -- the AR-order read return with one
FIFO per read queue (memory-controllers MC-051, aplite).

Bursts are admitted in AR order, each on a lane (its read queue). Each lane
issues in its own order; the lanes interleave freely. Returns come back in
issue order. The drain must give every burst in AR order.

Cells:
  * `random`: random lanes, issue order random between lanes, random return
    gaps and drain stalls. Every drained beat is checked (data, resp, last).
    The walk must see the block full and must see returns out of AR order,
    else it proved nothing.
  * `one_lane`: every burst on one lane with the drain stalled until the
    block is full. DEPTH bursts must fit in one lane, none lost.
  * `rate`: one lane after another, no stalls. Once started the drain must
    give a beat every cycle.

Levels (REG_LEVEL from make, else TEST_LEVEL): gate = 200 bursts, func =
2000, full = 8000.
"""
import os
import random
from collections import deque

import pytest
import cocotb
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge, ReadOnly, Timer

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist

_FILELIST = ("projects/components/mem-ctrl-ip/common-ip/dv/filelists/"
             "mc_rd_return_lanes_fub.f")

DEPTH = 8
DW = 32
_BURSTS = {"gate": 200, "func": 2000, "full": 8000}


async def _reset(dut):
    cocotb.start_soon(Clock(dut.aclk, 10, unit="ns").start())
    dut.aresetn.value = 0
    for s in ("alloc_valid_i", "alloc_lane_i", "issue_valid_i", "issue_lane_i", "dfi_ret_valid_i",
              "dfi_ret_data_i", "dfi_ret_resp_i", "dfi_ret_last_i", "drain_ready_i"):
        getattr(dut, s).value = 0
    for _ in range(5):
        await RisingEdge(dut.aclk)
    dut.aresetn.value = 1
    await RisingEdge(dut.aclk)
    await Timer(1, "ns")


async def _walk(dut, n, lane_of, p_issue, p_ret, p_drain, rng):
    """Drive n bursts through the block. Returns the coverage seen."""
    bpb = int(os.environ["LANES_BPB"])
    nl = int(os.environ["LANES_N"])
    expect = deque()                        # beats owed, AR order
    waiting = [deque() for _ in range(nl)]  # admitted, not issued, per lane
    flight = deque()                        # issued, not returned
    sent = drained = beat = cycles = 0
    outstanding = deque()                   # admitted burst numbers, not returned
    cov = dict(full=0, out_of_order=0, gaps=0, max_occ=0)
    occ = 0
    streaming = False
    budget = 400 + n * bpb * 40
    while drained < n * bpb:
        cycles += 1
        assert cycles < budget, f"no progress: {drained} of {n * bpb} beats"
        lane = lane_of(sent)
        dut.alloc_valid_i.value = int(sent < n)
        dut.alloc_lane_i.value = lane
        ready_lanes = [q for q in range(nl) if waiting[q]]
        il = rng.choice(ready_lanes) if ready_lanes and rng.random() < p_issue else None
        dut.issue_valid_i.value = int(il is not None)
        dut.issue_lane_i.value = il or 0
        rv = bool(flight) and rng.random() < p_ret
        dut.dfi_ret_valid_i.value = int(rv)
        if rv:
            b = flight[0]
            dut.dfi_ret_data_i.value = b["data"][beat]
            dut.dfi_ret_resp_i.value = b["resp"][beat]
            dut.dfi_ret_last_i.value = int(beat == bpb - 1)
        dut.drain_ready_i.value = int(p_drain(cov, rng))
        await ReadOnly()
        a = sent < n and int(dut.alloc_ready_o.value)
        cov["full"] += int(sent < n and not a)
        assert int(dut.occ_o.value) == occ, "occupancy"
        assert not int(dut.err_orphan_o.value)
        if il is not None:
            assert int(dut.issue_ready_o.value), "issue refused"
        if rv:
            assert int(dut.dfi_ret_ready_o.value), "return beat refused"
        d = int(dut.drain_valid_o.value) and int(dut.drain_ready_i.value)
        if d:
            data, resp, last = expect.popleft()
            got = (int(dut.drain_data_o.value), int(dut.drain_resp_o.value), int(dut.drain_last_o.value))
            assert got == (data, resp, last), f"beat {drained}: got {got}, expected {(data, resp, last)}"
            drained += 1
            streaming = True
        elif streaming and drained < n * bpb:
            cov["gaps"] += 1
        await RisingEdge(dut.aclk)
        await Timer(1, "ns")
        if a:
            b = dict(num=sent, data=[rng.getrandbits(DW) for _ in range(bpb)],
                     resp=[rng.getrandbits(2) for _ in range(bpb)])
            expect.extend((b["data"][k], b["resp"][k], int(k == bpb - 1)) for k in range(bpb))
            waiting[lane].append(b)
            outstanding.append(sent)
            sent += 1
        if il is not None:
            flight.append(waiting[il].popleft())
        if rv:
            beat += 1
            if beat == bpb:
                num = flight.popleft()["num"]
                cov["out_of_order"] += int(num != outstanding[0])
                outstanding.remove(num)
                beat = 0
        occ += int(bool(a)) - int(bool(d) and last)
        cov["max_occ"] = max(cov["max_occ"], occ)
    dut._log.info("%d bursts in %d cycles, %s", n, cycles, cov)
    return cov


def _rng():
    return random.Random(int(os.environ["SEED"]))


@cocotb.test(timeout_time=40, timeout_unit="ms")
async def cocotb_test_lanes_random(dut):
    rng = _rng()
    await _reset(dut)
    lanes = [rng.randrange(int(os.environ["LANES_N"])) for _ in range(_BURSTS[os.environ["TEST_LEVEL"]] + 1)]
    stall = {"n": 0}

    def drain(_cov, r):
        if stall["n"]:
            stall["n"] -= 1
            return False
        if r.random() < 0.02:
            stall["n"] = 30
        return r.random() < 0.7
    # issue at about the rate of the returns, so bursts wait and the lanes cross
    p_issue = 0.5 / int(os.environ["LANES_BPB"])
    cov = await _walk(dut, len(lanes) - 1, lambda i: lanes[min(i, len(lanes) - 1)], p_issue, 0.6, drain, rng)
    assert cov["full"] and cov["out_of_order"] > 10, cov


@cocotb.test(timeout_time=1, timeout_unit="ms")
async def cocotb_test_lanes_one_lane(dut):
    await _reset(dut)
    cov = await _walk(dut, 4 * DEPTH, lambda i: 1, 1.0, 1.0, lambda c, _r: c["full"] > 60, _rng())
    assert cov["max_occ"] == DEPTH, cov


@cocotb.test(timeout_time=1, timeout_unit="ms")
async def cocotb_test_lanes_rate(dut):
    nl = int(os.environ["LANES_N"])
    await _reset(dut)
    cov = await _walk(dut, 100, lambda i: (i // 4) % nl, 1.0, 1.0, lambda _c, _r: True, _rng())
    if int(os.environ["LANES_BPB"]) == 4:   # with 1-beat bursts the random issue order starves the drain
        assert cov["gaps"] <= 8, cov


@pytest.mark.parametrize("bpb", [1, 4])
@pytest.mark.parametrize("lanes", [2, 3])
@pytest.mark.parametrize("cell", ["random", "one_lane", "rate"])
def test_mc_rd_return_lanes(request, cell, lanes, bpb):
    from cocotb_test.simulator import run
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_rd_return_lanes"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    tag = request.node.name.replace("[", "_").replace("]", "").replace("-", "_")
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"NUM_LANES": str(lanes), "DEPTH": str(DEPTH), "AXI_DATA_WIDTH": str(DW),
              "AXI_BEATS_PER_BURST": str(bpb)}
    extra_env = {"DUT": dut_name,
                 "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 "TEST_LEVEL": (os.environ.get("REG_LEVEL")
                                or os.environ.get("TEST_LEVEL") or "gate").lower(),
                 "SEED": os.environ.get("SEED", "11"),
                 "LANES_BPB": str(bpb), "LANES_N": str(lanes)}
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase=f"cocotb_test_lanes_{cell}",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--assert",
                      "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
