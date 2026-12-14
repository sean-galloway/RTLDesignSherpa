# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""mc_rec_wr_cam: the record write CAM and its W pool (MC-043 pkg 2; c22: slots
reclaimed out of order from a free list).

Pattern B. The wrapper (dv/rtl/mc_rec_wr_cam_tb_top.sv) flattens the typed
ports; RDS-DV GAXI masters drive the record insert and the W beats, GAXI
slaves take the DFI drain and the B release, each under a named delay profile
from bin/TBClasses/amba/amba_random_configs.py (GAXI_RANDOMIZER_CONFIGS). The
commit port is driven by a scheduler model that picks among the CAM's
schedulable entries (sch_valid), as the pick core would, under one of three
policies:

  random   any candidate
  stream   keep issuing the record last issued (the record lock), else oldest
  starve   the oldest live record issues only when nothing else can: its data
           holds a slot while later records issue and drain, so the slots
           they free must take new W (out-of-order reclaim) or W stalls
  flood    withhold every commit until the pool is full (W has filled every
           slot -- the system case of a read batch keeping writes out), then
           issue at random for a window, then withhold again: commits issue
           INTO a full pool, the case the no-deadlock argument rests on
  hold     pick a victim (the oldest live record) and refuse it for HOLD
           cycles while everything else issues at random; then the next
           victim. Finite, so never a deadlock; the victim's filled burst
           stays undrained while the bursts behind it drain and free slots

The checker (dv/tbclasses/mc_rec_wr_model.py) is written from the spec. Per
cycle it checks every per-entry vector, every event of the cycle before
against the vectors it announced (ins / rsync for 0->1 candidacy, pop or
step with the entry's drop flag for 1->0, exactly one of pop and step per
commit, ins only for the youngest of its bank), an mc_bank_head_records
HEAD_EXACT RECORD instance fed by those events (head slot and
behind_same_row per bank: the record's own later bursts and pending
same-row records counted, the BUG-027 rule), every drained beat (data, strobe, burst
last, the zero-strobe padding), and every B (one per AW, AW order, after the
last burst of its last record has drained, carrying the record count).
Every test ends with the pool empty, every AW answered and busy low, within
a cycle bound (no deadlock).

Cells:
  basic     mixed lengths and starts, random policy, constrained profiles
  multi     long AWs over 2-burst chunks: many records per AW, stream policy
  pad       short and burst-unaligned AWs only: every padding window
  w_early   records slow, W back to back: W waits for its AW
  w_late    records fast, W slow: records wait for their W
  poolfull  starve policy, W back to back, a slow DFI drain, long AWs:
            pool-full stalls of W (every slot holds an undrained burst; with
            out-of-order reclaim a drain frees a slot the cycle it frees a
            drain-queue place, so commits no longer issue INTO a full pool)
  fullcm    flood policy, W back to back, a fast drain: commit_in_full > 0
            (commits issued while every slot holds an undrained burst), with
            data, padding and B order checked as everywhere
  ooo       starve policy, W back to back, a fast drain, short AWs over many
            records: slots drained out of order take new W while an older
            burst is still pending -- a burst lands at least N_SRAM_SLOTS
            stream positions past the oldest undrained one (impossible with
            the in-order reclaim of earlier builds); data, padding and B
            order checked as in every cell
  slots32   N_SRAM_SLOTS 32 (the NQ5 cell), random profiles
  bpb1      one AXI beat per DRAM burst (the pumice board geometry): no
            padding exists, every record boundary is a beat boundary
  bp        every BFM on a randomly chosen profile, random policy

Levels: REG_LEVEL selects the grid (GATE: every cell at gate depth; FUNC:
every cell at func; FULL: every cell at func and full). TEST_LEVEL is the
depth of one cell: gate 40 AWs, func 300, full 1200 (times the cell factor).
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb.clock import Clock
from cocotb.triggers import FallingEdge, RisingEdge, Timer
from cocotb_test.simulator import run

from CocoTBFramework.components.gaxi.gaxi_factories import (
    create_gaxi_master, create_gaxi_slave)
from CocoTBFramework.components.shared.field_config import FieldConfig, FieldDefinition
from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer
from TBClasses.amba.amba_random_configs import GAXI_RANDOMIZER_CONFIGS
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path

_HERE = os.path.dirname(os.path.abspath(__file__))
_TBC = os.path.abspath(os.path.join(_HERE, "..", "..", "tbclasses"))
if _TBC not in sys.path:
    sys.path.insert(0, _TBC)

from mc_rec_wr_model import Geometry, RecWrChecker, split_aw  # noqa: E402

_FILELIST = "projects/components/mem-ctrl-ip/common-ip/dv/filelists/mc_rec_wr_cam_fub.f"

_BASE = {"NUM_ENTRIES": 16, "NUM_BANKS": 8, "ROW_WIDTH": 14, "COL_WIDTH": 10,
         "AXI_ID_WIDTH": 4, "AXI_DATA_WIDTH": 32, "AXI_BEATS_PER_BURST": 4,
         "COL_STRIDE": 8, "MAX_BURSTS": 256, "N_SRAM_SLOTS": 16, "WR_DRAIN_AHEAD": 2}

# per cell: params, AW length range (beats), chunk bursts, start-alignment,
# policy, issue probability, profiles {ins, wd, cm, b}, AW-count factor
_CELLS = {
    "basic":    dict(params={}, lens=(1, 40), chunk=4, unaligned=0.5, policy="random",
                     p_issue=0.7, prof=dict(ins="constrained", wd="constrained",
                                            cm="constrained", b="constrained"), f=1),
    "multi":    dict(params={}, lens=(16, 64), chunk=2, unaligned=0.3, policy="stream",
                     p_issue=0.9, prof=dict(ins="fast", wd="fast", cm="fast", b="fast"), f=1),
    "pad":      dict(params={}, lens=(1, 6), chunk=4, unaligned=0.9, policy="random",
                     p_issue=0.8, prof=dict(ins="fast", wd="constrained", cm="fast",
                                            b="constrained"), f=2),
    "w_early":  dict(params={}, lens=(1, 24), chunk=4, unaligned=0.5, policy="random",
                     p_issue=0.8, prof=dict(ins="slow_producer", wd="backtoback", cm="fast",
                                            b="fast"), f=1),
    "w_late":   dict(params={}, lens=(1, 24), chunk=4, unaligned=0.5, policy="stream",
                     p_issue=0.8, prof=dict(ins="backtoback", wd="slow_producer", cm="fast",
                                            b="fast"), f=1),
    "poolfull": dict(params={}, lens=(24, 64), chunk=8, unaligned=0.2, policy="starve",
                     p_issue=0.9, prof=dict(ins="backtoback", wd="backtoback",
                                            cm="slow_producer", b="fast"), f=1),
    "fullcm":   dict(params={}, lens=(8, 40), chunk=4, unaligned=0.3, policy="flood",
                     p_issue=1.0, prof=dict(ins="backtoback", wd="backtoback", cm="fast",
                                            b="fast"), f=1),
    "ooo":      dict(params={}, lens=(4, 24), chunk=2, unaligned=0.3, policy="hold",
                     p_issue=0.9, prof=dict(ins="backtoback", wd="backtoback", cm="fast",
                                            b="fast"), f=1),
    "slots32":  dict(params={"N_SRAM_SLOTS": 32}, lens=(1, 64), chunk=4, unaligned=0.5,
                     policy="random", p_issue=0.7, prof=None, f=1),
    "bpb1":     dict(params={"AXI_BEATS_PER_BURST": 1, "COL_STRIDE": 4}, lens=(1, 40), chunk=8,
                     unaligned=0.0, policy="stream", p_issue=0.8, prof=None, f=1),
    "bp":       dict(params={}, lens=(1, 48), chunk=4, unaligned=0.5, policy="random",
                     p_issue=0.6, prof=None, f=1),
}
_RAND_PROFILES = ["constrained", "fast", "backtoback", "burst_pause", "slow_producer",
                  "gaxi_stress", "gaxi_realistic", "gaxi_backpressure"]


def _fc(fields):
    fc = FieldConfig()
    for name, bits in fields:
        fc.add_field(FieldDefinition(name=name, bits=bits, format="hex"))
    return fc


def _bits(v, n, w=1):
    m = (1 << w) - 1
    return [(v >> (i * w)) & m for i in range(n)]


@cocotb.test(timeout_time=3600, timeout_unit="sec")
async def cocotb_test_mc_rec_wr_cam(dut):
    cname = os.environ["TEST_CELL"]
    cell = _CELLS[cname]
    seed = int(os.environ.get("SEED", "1"))
    rng = random.Random(seed)
    level = os.environ.get("TEST_LEVEL", "gate").lower()
    n_aw = {"gate": 40, "func": 300, "full": 1200}.get(level, 40) * cell["f"]
    p = {k: int(getattr(dut, k).value) for k in _BASE}
    ne, nb = p["NUM_ENTRIES"], p["NUM_BANKS"]
    bpb, dw = p["AXI_BEATS_PER_BURST"], p["AXI_DATA_WIDTH"]
    lw = (p["MAX_BURSTS"]).bit_length()
    btw = max(1, (bpb - 1).bit_length())
    bkw = max(1, (nb - 1).bit_length())
    ptrw = max(1, (ne - 1).bit_length())
    p["LW"] = lw
    prof = cell["prof"] or {k: rng.choice(_RAND_PROFILES) for k in ("ins", "wd", "cm", "b")}
    dut._log.info(f"TEST_LEVEL={level}: cell {cname} seed {seed} AWs {n_aw} profiles {prof} "
                  f"params {p}")

    cocotb.start_soon(Clock(dut.aclk, 10, unit="ns").start())
    dut.aresetn.value = 0
    dut.commit_valid.value = 0
    dut.commit_slot.value = 0
    age_thresh = rng.choice([0, 0, 2, 6])
    dut.age_thresh.value = age_thresh
    for _ in range(5):
        await RisingEdge(dut.aclk)

    kw = dict(dut=dut, clock=dut.aclk, multi_sig=True, log=dut._log)
    ins_fc = _fc([("bank", bkw), ("row", p["ROW_WIDTH"]), ("col", p["COL_WIDTH"]),
                  ("id", p["AXI_ID_WIDTH"]), ("qos", 4), ("left", lw), ("skip", btw),
                  ("keep", btw), ("first", 1), ("last", 1)])
    m_ins = create_gaxi_master(title="ins_m", prefix="ins", field_config=ins_fc, **kw)
    m_wd = create_gaxi_master(title="wd_m", prefix="wd",
                              field_config=_fc([("data", dw), ("strb", dw // 8)]), **kw)
    s_cm = create_gaxi_slave(title="cm_s", prefix="cm",
                             field_config=_fc([("data", dw), ("strb", dw // 8), ("last", 1)]),
                             **kw)
    s_b = create_gaxi_slave(title="b_s", prefix="b",
                            field_config=_fc([("id", p["AXI_ID_WIDTH"]), ("nrec", lw)]), **kw)
    m_ins.randomizer = FlexRandomizer(GAXI_RANDOMIZER_CONFIGS[prof["ins"]]["master"])
    m_wd.randomizer = FlexRandomizer(GAXI_RANDOMIZER_CONFIGS[prof["wd"]]["master"])
    s_cm.randomizer = FlexRandomizer(GAXI_RANDOMIZER_CONFIGS[prof["cm"]]["slave"])
    s_b.randomizer = FlexRandomizer(GAXI_RANDOMIZER_CONFIGS[prof["b"]]["slave"])

    # ---- stimulus: n_aw AWs over a small address range (same rows recur) ----
    g = Geometry(bpb=bpb, stride=p["COL_STRIDE"], nb=nb, rows=3, chunk_bursts=cell["chunk"],
                 colw=p["COL_WIDTH"], idw=p["AXI_ID_WIDTH"], dwb=dw // 8)
    chunk = cell["chunk"] * bpb
    chk = RecWrChecker(p, dut._log)
    aws = []
    for a in range(n_aw):
        n = rng.randint(*cell["lens"])
        start = rng.randrange(0, 6 * nb * chunk)
        if rng.random() >= cell["unaligned"]:
            start -= start % bpb
        aw = split_aw(g, a, start, n, rng.randrange(1 << p["AXI_ID_WIDTH"]),
                      rng.randrange(16), rng)
        aws.append(aw)
        chk.push_aw(aw)

    dut.aresetn.value = 1
    for _ in range(2):
        await RisingEdge(dut.aclk)

    async def ins_gen():
        for aw in aws:
            await m_ins.send_burst([m_ins.create_packet(**r.fields()) for r in aw.recs])

    async def wd_gen():
        for aw in aws:
            await m_wd.send_burst([m_wd.create_packet(data=d, strb=s)
                                   for r in aw.recs for d, s in r.beats])

    cocotb.start_soon(ins_gen())
    cocotb.start_soon(wd_gen())

    # stream positions (insert order, one per burst) for the out-of-order
    # reclaim check: a burst that lands N_SRAM_SLOTS or more positions past
    # the oldest filled, undrained burst took a slot freed out of order
    pos0, nxt = {}, 0
    for aw in aws:
        for r in aw.recs:
            pos0[id(r)] = nxt
            nxt += r.left
    committed = []          # positions committed, drain order
    undrained = set()       # filled, not yet drained (min = the oldest)
    filled_n = 0
    ooo_reuse = 0
    ooo_span = 0

    total_beats = sum(len(r.beats) for aw in aws for r in aw.recs)
    limit = 400 + 60 * total_beats
    last_commit = None
    hold_victim, hold_rec, hold_t0, HOLD = None, None, 0, 400
    flood_open, flood_t0, FLOOD_WIN, pool_full_prev = False, 0, 40, False
    steps_pend = 0
    t = 0
    while True:
        await FallingEdge(dut.aclk)
        valid = _bits(int(dut.sch_valid.value), ne)
        cands = [i for i in range(ne) if valid[i]]
        pick = None
        if cands and rng.random() < cell["p_issue"]:
            older = _bits(int(dut.sch_older.value), ne * ne)
            def age_rank(i):
                return sum(older[j * ne + i] for j in cands if j != i)   # older ones
            if cell["policy"] == "stream" and last_commit in cands:
                pick = last_commit
            elif cell["policy"] in ("stream",):
                pick = min(cands, key=age_rank)
            elif cell["policy"] == "flood":
                if not flood_open and pool_full_prev:
                    flood_open, flood_t0 = True, t
                elif flood_open and t - flood_t0 > FLOOD_WIN:
                    flood_open = False
                # never withhold forever: with nothing left to fill, issue
                starved = chk.done_filling() if hasattr(chk, "done_filling") else not chk.fill_q
                pick = rng.choice(cands) if (flood_open or starved) else None
            elif cell["policy"] == "hold":
                live = [i for i in range(ne) if chk.slots[i] is not None
                        and chk.slots[i].issued < chk.slots[i].left]
                # a new victim only once the last one has issued everything
                # (a released victim is never re-held)
                vr = chk.slots[hold_victim] if hold_victim is not None else None
                if (vr is None or vr is not hold_rec or vr.issued == vr.left) and live:
                    hold_victim = min(live, key=lambda i: chk.slots[i].age)
                    hold_rec, hold_t0 = chk.slots[hold_victim], t
                rest = [i for i in cands if i != hold_victim or t - hold_t0 > HOLD]
                pick = rng.choice(rest) if rest else None
            elif cell["policy"] == "starve":
                # hold the OLDEST live record while anything else can issue:
                # its data sits at the pool head, the pool fills behind it and
                # W stalls with commits still going
                live = [i for i in range(ne) if chk.slots[i] is not None
                        and chk.slots[i].issued < chk.slots[i].left]
                oldest = min(live, key=lambda i: chk.slots[i].age)
                rest = [i for i in cands if i != oldest]
                pick = rng.choice(rest) if rest else oldest
            else:
                pick = rng.choice(cands)
        dut.commit_valid.value = int(pick is not None)
        dut.commit_slot.value = pick if pick is not None else 0
        await Timer(1, unit="ns")
        s = {n: int(getattr(dut, n).value) for n in (
            "ins_valid", "ins_ready", "wd_valid", "wd_ready", "wd_data", "wd_strb",
            "commit_valid", "commit_slot", "commit_ready_now", "cm_valid", "cm_ready",
            "cm_data", "cm_strb", "cm_last", "b_valid", "b_ready", "b_id", "b_nrec",
            "ev_ins", "ev_ins_slot", "ev_ins_bank", "ev_pop", "ev_pop_slot", "ev_rsync",
            "ev_rsync_bank", "ev_alloc", "ev_alloc_slot", "ev_free", "ev_free_bank",
            "ev_step", "ev_step_slot", "pool_head", "pool_fill", "pool_alloc", "busy")}
        for f, w in (("bank", bkw), ("row", p["ROW_WIDTH"]), ("col", p["COL_WIDTH"]),
                     ("id", p["AXI_ID_WIDTH"]), ("qos", 4), ("left", lw), ("skip", btw),
                     ("keep", btw), ("first", 1), ("last", 1)):
            s[f"ins_{f}"] = int(getattr(dut, f"ins_{f}").value)
        for v in ("sch_valid", "sch_pend", "sch_more", "sch_age_exceed", "sch_drop"):
            s[v] = _bits(int(getattr(dut, v).value), ne)
        for v, w in (("sch_bank", bkw), ("sch_row", p["ROW_WIDTH"]),
                     ("sch_col", p["COL_WIDTH"]), ("sch_qos", 4), ("sch_left", lw)):
            s[v] = _bits(int(getattr(dut, v).value), ne, w)
        ob = _bits(int(dut.sch_older.value), ne * ne)
        s["sch_older"] = [[ob[i * ne + j] for j in range(ne)] for i in range(ne)]
        s["hr_vld"] = _bits(int(dut.hr_vld.value), nb)
        s["hr_bsr"] = _bits(int(dut.hr_bsr.value), nb)
        s["hr_slot"] = _bits(int(dut.hr_slot.value), nb, 8)
        s["commit_fire"] = int(s["commit_valid"] and s["commit_ready_now"])
        pw = len(dut.pool_head)             # PW-bit free-running positions
        s["pool_fill"] = s["pool_head"] + ((s["pool_fill"] - s["pool_head"]) % (1 << pw))
        if s["commit_fire"]:
            last_commit = s["commit_slot"]
            rc = chk.slots[s["commit_slot"]]
            if rc is not None:
                committed.append(pos0[id(rc)] + rc.issued)
        if s["cm_valid"] and s["cm_ready"] and s["cm_last"] and committed:
            undrained.discard(committed.pop(0))
        while filled_n < s["pool_fill"]:      # bursts that landed since last cycle
            if undrained:
                span = filled_n - min(undrained)
                ooo_span = max(ooo_span, span)
                if span >= p["N_SRAM_SLOTS"]:
                    ooo_reuse += 1
            undrained.add(filled_n)
            filled_n += 1
        chk.step(s, t)
        pool_full_prev = (s["pool_fill"] - s["pool_head"]) == p["N_SRAM_SLOTS"]
        steps_pend = chk.stat["step_pend"]
        t += 1
        if chk.fails:
            break
        if chk.done() and not s["busy"] and s["pool_head"] == s["pool_fill"] \
                and t > 10:
            break
        if t > limit:
            chk.fail(f"no progress: {t} cycles, {len(chk.aw_q)} AWs owe a B, "
                     f"{len(chk.ins_q)} records not inserted, {len(chk.drain_q)} bursts "
                     f"not drained, pool head {s['pool_head']} fill {s['pool_fill']} "
                     f"alloc {s['pool_alloc']}")
            break
        await RisingEdge(dut.aclk)

    st = chk.stat
    dut._log.info(f"{t} cycles; {st}; steps into pending {steps_pend}; "
                  f"out-of-order slot reuse {ooo_reuse} (max span {ooo_span})")
    assert not chk.fails, "\n  ".join(chk.fails[:20])
    assert st["b"] == n_aw, f"{st['b']} Bs for {n_aw} AWs"
    if bpb > 1:
        assert st["pads"] > 0, "no padding beat was ever drained"
    if cname not in ("w_early",):      # records arrive one at a time there
        assert st["hr_bsr"] > 0, "behind_same_row never seen"
    if cname in ("poolfull", "multi"):
        assert st["hr_bsr_pend"] > 0, "behind_same_row never counted a pending record"
        assert st["step_pend"] > 0, "no record ever stepped into pending"
    if cname == "multi":
        assert st["multi_aw"] > n_aw // 2, "too few multi-record AWs"
    if cname == "w_early":
        assert st["w_wait_aw"] > 0, "W never arrived ahead of its AW"
    if cname == "poolfull":
        assert st["pool_full"] > 0, "W never stalled on a full pool"
    if cname == "fullcm":
        assert st["pool_full"] > 0 and st["commit_in_full"] > 0, (
            "no commit issued into a full pool")
    if cname == "ooo":
        assert ooo_reuse > 0, (
            f"no burst landed {p['N_SRAM_SLOTS']}+ positions past a pending one "
            f"(max span {ooo_span}): freed slots never took new W out of order")


def _grid():
    """REG_LEVEL selects the grid (every cell at the level's depth; FULL adds
    the func depth too); TEST_LEVEL (per cell) sets the AW count."""
    reg = os.environ.get("REG_LEVEL", "FUNC").upper()
    levels = {"GATE": ["gate"], "FUNC": ["func"], "FULL": ["func", "full"]}.get(reg, ["func"])
    return [(c, lv) for lv in levels for c in _CELLS]


@pytest.mark.parametrize("cell, test_level", _grid())
def test_mc_rec_wr_cam(request, cell, test_level):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_rec_wr_cam_tb_top"
    test_name = f"test_mc_rec_wr_cam_{cell}_{test_level}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(log_dir, exist_ok=True)
    params = {k: str(v) for k, v in _BASE.items()}
    params.update({k: str(v) for k, v in _CELLS[cell]["params"].items()})
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_mc_rec_wr_cam", sim_build=sim_build,
        simulator="verilator", parameters=params,
        extra_env={"TEST_CELL": cell,
                   "TEST_LEVEL": test_level,
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw",
                      "-Wno-UNUSEDPARAM", "-Wno-UNUSEDSIGNAL"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True, timescale="1ns/1ps")
