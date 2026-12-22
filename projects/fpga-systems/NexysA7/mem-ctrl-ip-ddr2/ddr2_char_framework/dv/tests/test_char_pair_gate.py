# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
FUB test: char_pair_gate, the harness's write-back pair gate
(memory-controllers MC-054, the Micro Architect's ruling of 2026-12-21),
through mem_char_framework/dv/rtl/char_pair_gate_tb_top.sv.

The gate couples a refill reader's AR to a victim writer's AW the way
basalt-wb-l2's victim buffer does: every refill holds one of `depth` slots
until its victim's B returns, one copy engine copies victims serially, and a
victim's AW waits for its copy.

Who drives what (all RDS-DV GAXI BFMs, randomized by FlexConfigGen profiles):
  * arm (master): the refill engine's ARs, tags 0..N-1;
  * ars (slave):  the merge accepting them, a random ready profile;
  * awm (master): the victim engine's AWs, tags 0..N-1;
  * aws (slave):  the merge accepting them, a random ready profile;
  * bm (master):  the controller's B, one per accepted AW after a random
                  latency (the wrapper accepts every B; that handshake is the
                  gate's b_hs_i).

What is checked, every cycle (ReadOnly), against the rule rather than the RTL:
  * armed, an AR passes exactly when fewer than `depth` slots are held, where
    held = ARs accepted - Bs returned (no needless stall, no over-issue);
  * armed, an AW passes exactly when a copied victim is waiting, where copy i
    starts at max(AR i accepted + 1, copy i-1 done + 1) and takes copy + 1
    cycles (one copy engine, serial);
  * a VALID the gate let through stays up until accepted (AXI A3.2.1), and
    the tags pass through untouched;
  * disarmed, both channels are wires;
  * every AR, AW and B completes (liveness), and the slot count never
    exceeds `depth`.

Cells: armed over depth 1/2/4 x copy 0/8 x ready profile, and disarmed.
"""
import os
import random
import sys
from collections import deque

import cocotb
import pytest
from cocotb.clock import Clock
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import current_level, level_env, reg_level_grid
from TBClasses.shared.utilities import get_paths, sim_build_path
from CocoTBFramework.components.gaxi.gaxi_factories import create_gaxi_master, create_gaxi_slave
from CocoTBFramework.components.shared.field_config import FieldConfig, FieldDefinition
from CocoTBFramework.components.shared.flex_config_gen import FlexConfigGen

_FILELIST = "projects/fpga-systems/rtl/mem_char_framework/dv/filelists/char_pair_gate_tb.f"
_TXNS = {"gate": 64, "func": 256, "full": 1024}


def _fc():
    fc = FieldConfig()
    fc.add_field(FieldDefinition(name="tag", bits=8, format="hex"))
    return fc


def _profile(name, field):
    return FlexConfigGen(profiles=[name], fields=[field]).build()[name]


@cocotb.test(timeout_time=20, timeout_unit="ms")
async def cocotb_test_pair_gate(dut):
    e = os.environ
    en, depth, copy = int(e["PG_EN"]), int(e["PG_DEPTH"]), int(e["PG_COPY"])
    rprof = e["PG_RPROF"]
    n = _TXNS[current_level()]
    rng = random.Random(int(e.get("SEED", "1")))

    cocotb.start_soon(Clock(dut.aclk, 10, unit="ns").start())
    dut.aresetn.value = 0
    dut.en.value = en
    dut.depth.value = depth
    dut.copy.value = copy
    dut.clear.value = 0

    kw = dict(dut=dut, clock=dut.aclk, multi_sig=True, log=dut._log)
    arm = create_gaxi_master(title="arm", prefix="arm", field_config=_fc(), **kw)
    ars = create_gaxi_slave(title="ars", prefix="ars", field_config=_fc(), **kw)
    awm = create_gaxi_master(title="awm", prefix="awm", field_config=_fc(), **kw)
    aws = create_gaxi_slave(title="aws", prefix="aws", field_config=_fc(), **kw)
    bm = create_gaxi_master(title="bm", prefix="bm", field_config=_fc(), **kw)
    arm.randomizer = _profile("bursty", "valid_delay")
    awm.randomizer = _profile("backtoback", "valid_delay")
    ars.randomizer = _profile(rprof, "ready_delay")
    aws.randomizer = _profile(rprof, "ready_delay")

    for _ in range(6):
        await RisingEdge(dut.aclk)
    dut.aresetn.value = 1
    await RisingEdge(dut.aclk)

    b_due = deque()       # (tag, earliest cycle) per accepted AW
    st = dict(cyc=0)

    def on_aw(pkt):
        b_due.append((int(pkt.tag), st["cyc"] + rng.randint(2, 40)))
    aws.add_callback(on_aw)

    async def b_return():
        while True:
            await RisingEdge(dut.aclk)
            if b_due and b_due[0][1] <= st["cyc"]:
                tag, _ = b_due.popleft()
                await bm.send(bm.create_packet(tag=tag))

    async def producers():
        await arm.send_burst([arm.create_packet(tag=i & 0xFF) for i in range(n)])

    async def victims():
        await awm.send_burst([awm.create_packet(tag=i & 0xFF) for i in range(n)])

    cocotb.start_soon(b_return())
    cocotb.start_soon(producers())
    cocotb.start_soon(victims())

    fails = []
    ar_t, aw_t = [], []            # accept cycles per transfer
    done_t = []                    # copy-done cycles (the rule's serial copy engine)
    n_b = 0
    max_held = 0
    prev = dict(ars_v=0, ars_r=1, aws_v=0, aws_r=1)

    def copies_done_by(cyc):
        # copy i is done (combinationally) at cycle done_t[i]; its AW may pass from done_t[i] + 1
        return sum(1 for t in done_t if t < cyc)

    budget = n * 400 + 20000
    # Sample mid-cycle: the BFMs drive just after the rising edge, so by the
    # falling edge every input holds the value the next rising edge captures.
    vcnt = dict(ar=0, aw=0)
    while st["cyc"] < budget:
        await FallingEdge(dut.aclk)
        await ReadOnly()
        st["cyc"] += 1
        c = st["cyc"]
        arm_v, ars_v, ars_r = int(dut.arm_valid.value), int(dut.ars_valid.value), int(dut.ars_ready.value)
        awm_v, aws_v, aws_r = int(dut.awm_valid.value), int(dut.aws_valid.value), int(dut.aws_ready.value)
        arm_r, awm_r = int(dut.arm_ready.value), int(dut.awm_ready.value)
        b_hs = int(dut.bm_valid.value) & int(dut.bm_ready.value)
        vcnt["ar"] += arm_v
        vcnt["aw"] += awm_v

        if int(dut.ars_tag.value) != int(dut.arm_tag.value) or int(dut.aws_tag.value) != int(dut.awm_tag.value):
            fails.append(f"cyc {c}: tag changed through the gate")
        if prev["ars_v"] and not prev["ars_r"] and arm_v and not ars_v:
            fails.append(f"cyc {c}: AR valid withdrawn before its handshake")
        if prev["aws_v"] and not prev["aws_r"] and awm_v and not aws_v:
            fails.append(f"cyc {c}: AW valid withdrawn before its handshake")

        held = len(ar_t) - n_b
        if en:
            want_ar = arm_v and held < depth
            want_aw = awm_v and copies_done_by(c) > len(aw_t)
        else:
            want_ar, want_aw = arm_v, awm_v
        if ars_v != want_ar:
            fails.append(f"cyc {c}: ars_valid {ars_v}, rule says {int(want_ar)} (held {held}/{depth})")
        if aws_v != want_aw:
            fails.append(f"cyc {c}: aws_valid {aws_v}, rule says {int(want_aw)} "
                         f"(copied {copies_done_by(c)}, AWs {len(aw_t)})")
        if arm_r != (ars_r and (want_ar or not arm_v) if en else ars_r) and arm_v:
            fails.append(f"cyc {c}: arm_ready {arm_r} with ars_ready {ars_r}, allow {int(want_ar)}")
        if awm_r != (aws_r and (want_aw or not awm_v) if en else aws_r) and awm_v:
            fails.append(f"cyc {c}: awm_ready {awm_r} with aws_ready {aws_r}, allow {int(want_aw)}")

        # state for the next cycle: this cycle's handshakes land at the edge
        if ars_v and ars_r:
            ar_t.append(c)
            if en:
                start = max(c + 1, (done_t[-1] + 1) if done_t else 0)
                done_t.append(start + copy)
        if aws_v and aws_r:
            aw_t.append(c)
        n_b += b_hs
        max_held = max(max_held, len(ar_t) - n_b)
        prev = dict(ars_v=ars_v, ars_r=ars_r, aws_v=aws_v, aws_r=aws_r)
        if len(fails) > 20:
            break
        if len(ar_t) == n and len(aw_t) == n and n_b == n:
            break

    if en:
        if max_held > depth:
            fails.append(f"{max_held} slots held, depth {depth}")
        for i, (a, w) in enumerate(zip(ar_t, aw_t)):
            if w < a + copy + 2:
                fails.append(f"AW {i} at {w} before its copy (AR at {a}, copy {copy})")
                break
    if (len(ar_t), len(aw_t), n_b) != (n, n, n):
        fails.append(f"incomplete after {st['cyc']} cycles: AR {len(ar_t)}/{n}, AW {len(aw_t)}/{n}, B {n_b}/{n}")
        fails.append(f"  BFM view: ars got {len(ars._recvQ)}, aws got {len(aws._recvQ)}, B queued {len(b_due)}, valid cycles {vcnt}")
    dut._log.info(f"pair gate en={en} depth={depth} copy={copy} {rprof}: {n} pairs in "
                  f"{st['cyc']} cycles, max held {max_held}")
    assert not fails, "\n".join(fails[:20])


# ---------------------------------------------------------------------------
# pytest wrappers
# ---------------------------------------------------------------------------
def _run(request, test_level, en, depth, copy, rprof):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "char_pair_gate_tb_top"
    # PG_FILELIST / PG_BUILD_TAG: a mutation check points the cell at a
    # mutant copy of the gate, in a build directory of its own
    filelist = os.environ.get("PG_FILELIST") or _FILELIST
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=filelist)
    tag = request.node.name.replace("[", "_").replace("]", "").replace("-", "_")
    tag += os.environ.get("PG_BUILD_TAG", "")
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    extra_env = {"DUT": dut_name, "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 "PG_EN": str(en), "PG_DEPTH": str(depth), "PG_COPY": str(copy), "PG_RPROF": rprof,
                 **level_env(test_level)}
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_pair_gate",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env,
        compile_args=["+define+USE_ASYNC_RESET"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")


@pytest.mark.parametrize("test_level", reg_level_grid())
@pytest.mark.parametrize("rprof", ["backtoback", "bursty", "stress"])
@pytest.mark.parametrize("copy", [0, 8])
@pytest.mark.parametrize("depth", [1, 2, 4])
def test_char_pair_gate_armed(request, depth, copy, rprof, test_level):
    _run(request, test_level, 1, depth, copy, rprof)


@pytest.mark.parametrize("test_level", reg_level_grid())
@pytest.mark.parametrize("rprof", ["backtoback", "stress"])
def test_char_pair_gate_disarmed(request, rprof, test_level):
    _run(request, test_level, 0, 2, 8, rprof)
