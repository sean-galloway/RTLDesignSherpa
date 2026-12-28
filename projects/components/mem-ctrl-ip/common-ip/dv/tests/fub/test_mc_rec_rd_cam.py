# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
FUB test: the record store's read side (memory-controllers MC-043 package 3,
common-ip/docs/mc_record_store.md sections 1, 4, 6): mc_rec_rd_cam (records,
STEP on issue, the same-id issue gate) feeding mc_rec_rd_return (a plain FIFO
in issue order: a burst entry and its metadata taken at issue, the beat window
and RLAST on R), through
dv/rtl/mc_rec_rd_tb_top.sv.

Who drives what:
  * records go in through an RDS-DV GAXI master (prefix ins), with a
    randomized valid profile;
  * the testbench plays the scheduler: each cycle it reads the CAM's
    column-candidate vector (sch_col_ok) and issues one slot, by a policy
    (youngest first, which leans on the gate hardest, or random);
  * the DFI return model answers each issued burst, in issue order, after a
    random latency, with data that is a pure function of (record, burst,
    beat) (mc_rec_rd_model.beat_data);
  * R leaves through an RDS-DV GAXI slave (prefix r) with a FlexConfigGen
    ready profile.

What is checked, every cycle, against mc_rec_rd_model (dv/tbclasses):
  * sch_valid / sch_col_ok / sch_sid / sch_more against the model's live set
    and its same-id gate (exact: the gate is registered and post-edge);
  * each issue: the slot was a column candidate in the MODEL (no older
    same-id record live), the column is col0 + k x stride, bank and row
    unchanged; the event is STEP, or pop + free on the record's last burst;
  * each insert: ev ins / alloc name the slot the record went into;
  * every R beat: the head of its id's expectation (AR order, each burst's
    beats skip..keep, RLAST on the AR's last kept beat, the burst's resp),
    and the next kept beat in ISSUE order across all ids (the return is a
    FIFO; ruling 2026-12-10);
  * a credit-full stall holds the issue (issue_ready low only with occ = DEPTH);
  * err_orphan never; at the end every beat delivered, nothing live, idle.

Cells:
  directed  : multi-burst records, an AR split across two banks plus a
              same-id record in a third bank (order held), a different id
              that passes them, an AxLEN = 0 read and a short unaligned read.
  random    : model-driven walk, few ids, records of 1..12 bursts, random
              windows, random back-pressure per FlexConfigGen profile.
  ring_full : records longer than the return FIFO (40..64 bursts) with R
              stalled: all DEPTH burst entries fill, issue stops, then
              everything drains. (Cell name kept from the ring era.)

Levels: REG_LEVEL (make run-*-<gate|func|full>) selects the grid of `random`
cells (gate 1 level, func 2, full 3, through TBClasses.shared.test_levels);
each cell's TEST_LEVEL sets its depth: 60 / 400 / 1500 ARs.
"""
import json
import os
import random
import sys
from collections import deque

import cocotb
import pytest
from cocotb.clock import Clock
from cocotb.triggers import ReadOnly, RisingEdge, Timer
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import level_env, reg_level_grid
from TBClasses.shared.utilities import get_paths, sim_build_path
from CocoTBFramework.components.gaxi.gaxi_factories import (
    create_gaxi_master, create_gaxi_slave)
from CocoTBFramework.components.shared.field_config import FieldConfig, FieldDefinition
from CocoTBFramework.components.shared.flex_config_gen import FlexConfigGen
from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer

_TB_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../tbclasses"))
if _TB_DIR not in sys.path:
    sys.path.insert(0, _TB_DIR)
from mc_rec_rd_model import Record, RecRdModel, beat_data, burst_resp  # noqa: E402

_FILELIST = "projects/components/mem-ctrl-ip/common-ip/dv/filelists/mc_rec_rd_fub.f"


def _cfg():
    e = os.environ
    return dict(ne=int(e.get("REC_NE", "16")), nb=int(e.get("REC_NB", "8")),
                rw=int(e.get("REC_RW", "14")), cw=int(e.get("REC_CW", "10")),
                iw=int(e.get("REC_IW", "4")), dw=int(e.get("REC_DW", "32")),
                bpb=int(e.get("REC_BPB", "4")), stride=int(e.get("REC_STRIDE", "8")),
                depth=int(e.get("REC_DEPTH", "32")))


def _bcw(bpb):
    return max(1, (bpb - 1).bit_length())


def _fc(fields):
    fc = FieldConfig()
    for name, bits in fields:
        fc.add_field(FieldDefinition(name=name, bits=bits, format="hex"))
    return fc


def _bits(v, n, w=1):
    return [(v >> (i * w)) & ((1 << w) - 1) for i in range(n)]


# ---------------------------------------------------------------------------
# Record generation (the testbench plays the record intake)
# ---------------------------------------------------------------------------
class RecGen:
    def __init__(self, c, rng):
        self.c, self.rng = c, rng
        self.uid = 0

    def rec(self, rid, bank, left, skip=0, keep=None, rlast=True, row=None, col=None):
        c = self.c
        if keep is None:
            keep = c["bpb"] - 1
        page_bursts = (1 << c["cw"]) // c["stride"]
        if col is None:
            col = c["stride"] * self.rng.randrange(0, page_bursts - left + 1)
        if row is None:
            row = self.rng.randrange(1 << c["rw"])
        self.uid += 1
        return Record(self.uid, bank, row, col, rid, left, skip, keep, rlast,
                      qos=self.rng.randrange(16))

    def ar(self, rid, n_rec, lefts, win=True):
        """One AR: n_rec records (a page split), consecutive, same id, banks
        differing; skip on the first, keep and rlast on the last."""
        bpb, rng = self.c["bpb"], self.rng
        banks = rng.sample(range(self.c["nb"]), n_rec)
        out = []
        for i in range(n_rec):
            left = lefts[i]
            skip = rng.randrange(bpb) if (win and i == 0 and rng.random() < 0.5) else 0
            keep = rng.randrange(bpb) if (win and i == n_rec - 1 and rng.random() < 0.5) else bpb - 1
            if left == 1 and skip > keep:
                skip, keep = keep, skip
            out.append(self.rec(rid, banks[i], left, skip, keep, rlast=(i == n_rec - 1)))
        return out


# ---------------------------------------------------------------------------
# The walk
# ---------------------------------------------------------------------------
async def _walk(dut, c, rng, ars, policy, r_profile, ins_profile, r_stall=0,
                budget=200000, want=()):
    ne, nb, rw, cw, iw = c["ne"], c["nb"], c["rw"], c["cw"], c["iw"]
    bpb, depth = c["bpb"], c["depth"]
    bcw = _bcw(bpb)
    lw = 9
    ptrw = max(1, (ne - 1).bit_length())

    cocotb.start_soon(Clock(dut.aclk, 10, unit="ns").start())
    dut.aresetn.value = 0
    for s in ("issue_valid", "issue_slot", "dfi_ret_valid", "dfi_ret_data",
              "dfi_ret_resp", "dfi_ret_last"):
        getattr(dut, s).value = 0

    kw = dict(dut=dut, clock=dut.aclk, multi_sig=True, log=dut._log)
    ins = create_gaxi_master(title="ins_m", prefix="ins", field_config=_fc([
        ("bank", max(1, (nb - 1).bit_length())), ("row", rw), ("col", cw), ("id", iw),
        ("qos", 4), ("left", lw), ("skip", bcw), ("keep", bcw), ("rlast", 1)]), **kw)
    rsl = create_gaxi_slave(title="r_s", prefix="r", field_config=_fc([
        ("data", c["dw"]), ("resp", 2), ("id", iw), ("last", 1)]), **kw)
    ins.randomizer = FlexConfigGen(profiles=[ins_profile], fields=["valid_delay"]).build()[ins_profile]
    if r_stall:
        rsl.randomizer = FlexRandomizer({"ready_delay": ([(r_stall, r_stall)], [1])})
    else:
        rsl.randomizer = FlexConfigGen(profiles=[r_profile], fields=["ready_delay"]).build()[r_profile]

    for _ in range(6):
        await RisingEdge(dut.aclk)
    dut.aresetn.value = 1
    await RisingEdge(dut.aclk)

    model = RecRdModel(ne, bpb, c["stride"], cw, c["dw"])
    fails = []

    def on_r(pkt):
        try:
            model.r_beat(int(pkt.id), int(pkt.data), int(pkt.resp), int(pkt.last))
        except AssertionError as exc:
            fails.append(f"R: {exc}")
    rsl.add_callback(on_r)

    pending = deque()
    all_recs = [r for ar in ars for r in ar]

    async def producer():
        for ar in ars:
            pkts = []
            for r in ar:
                pending.append(r)
                pkts.append(ins.create_packet(**r.fields()))
            await ins.send_burst(pkts)
    cocotb.start_soon(producer())

    dfi_q = deque()           # (uid, k, earliest cycle) in issue order
    dfi_cur, dfi_beat = None, 0
    last_ready_at = 0
    cyc = 0
    n_ins = 0
    w_full_hold = 0
    max_occ = 0
    issued_at_full = None
    sel = None
    stall_done = (r_stall == 0)

    while True:
        cyc += 1
        if cyc > budget:
            fails.append(f"walk stuck at cycle {cyc}: {n_ins}/{len(all_recs)} inserted, "
                         f"{model.bursts_issued} bursts issued, {model.owed()} beats owed, "
                         f"live slots {[r.slot for r in model.live()]}")
            break
        await ReadOnly()
        # ---- vectors vs the model (state after the last edge) ----
        v = (int(dut.sch_valid.value), int(dut.sch_col_ok.value), int(dut.sch_sid.value),
             int(dut.sch_more.value))
        mv = model.vectors()
        if v != mv:
            fails.append(f"cycle {cyc}: vectors valid/col_ok/sid/more DUT "
                         f"{[hex(x) for x in v]} model {[hex(x) for x in mv]}")
        if int(dut.err_orphan.value):
            fails.append(f"cycle {cyc}: err_orphan")
        occ = int(dut.occ.value)
        max_occ = max(max_occ, occ)
        if int(dut.ev_rsync.value):
            fails.append(f"cycle {cyc}: rsync raised (the record CAM never needs one)")

        # ---- insert ----
        ins_fire = int(dut.ins_valid.value) and int(dut.ins_ready.value)
        if ins_fire != int(dut.ev_ins.value) or ins_fire != int(dut.ev_alloc.value):
            fails.append(f"cycle {cyc}: ins fire {ins_fire} ev.ins {int(dut.ev_ins.value)} "
                         f"ev.alloc {int(dut.ev_alloc.value)}")
        ins_slot = int(dut.ev_ins_slot.value)
        # ---- issue ----
        iss_fire = int(dut.issue_valid.value) and int(dut.issue_ready.value)
        if int(dut.issue_valid.value) and not int(dut.issue_ready.value):
            w_full_hold += 1
            if occ != depth:
                fails.append(f"cycle {cyc}: issue refused with the return at {occ}/{depth}")
            if issued_at_full is None:
                issued_at_full = model.bursts_issued
        if iss_fire:
            s = int(dut.issue_slot.value)
            r_m = model.slots[s]
            col = _bits(int(dut.sch_col.value), ne, cw)[s]
            bank = _bits(int(dut.sch_bank.value), ne, max(1, (nb - 1).bit_length()))[s]
            row = _bits(int(dut.sch_row.value), ne, rw)[s]
            try:
                r, k, last = model.issue(s)
                if (col, bank, row) != (model.expected_col(r, k), r.bank, r.row):
                    fails.append(f"cycle {cyc}: slot {s} burst {k} of uid {r.uid}: col/bank/row "
                                 f"{col}/{bank}/{row}, expected "
                                 f"{model.expected_col(r, k)}/{r.bank}/{r.row}")
                ev = (int(dut.ev_step.value), int(dut.ev_pop.value), int(dut.ev_free.value))
                if last:
                    ok = ev == (0, 1, 1) and int(dut.ev_pop_slot.value) == s \
                        and int(dut.ev_free_bank.value) == r.bank
                else:
                    ok = ev == (1, 0, 0) and int(dut.ev_step_slot.value) == s \
                        and int(dut.ev_step_bank.value) == r.bank
                if not ok:
                    fails.append(f"cycle {cyc}: slot {s} burst {k}/{r.left}: events "
                                 f"step/pop/free {ev}")
                lat = rng.randrange(3, 12)
                last_ready_at = max(last_ready_at, cyc + lat)
                dfi_q.append((r.uid, k, last_ready_at))
            except AssertionError as exc:
                fails.append(f"cycle {cyc}: {exc} (record {r_m.uid if r_m else None})")
        elif int(dut.ev_step.value) or int(dut.ev_pop.value):
            fails.append(f"cycle {cyc}: step/pop with no issue")
        if ins_fire:
            if not pending:
                fails.append(f"cycle {cyc}: insert with nothing sent")
            else:
                rec = pending.popleft()
                if int(dut.ev_ins_bank.value) != rec.bank:
                    fails.append(f"cycle {cyc}: ev ins_bank {int(dut.ev_ins_bank.value)} != {rec.bank}")
                try:
                    model.insert(rec, ins_slot)
                except AssertionError as exc:
                    fails.append(f"cycle {cyc}: {exc}")
                n_ins += 1
        # ---- DFI return ----
        if int(dut.dfi_ret_valid.value) and int(dut.dfi_ret_ready.value):
            dfi_beat += 1
            if dfi_beat == bpb:
                dfi_cur, dfi_beat = None, 0
        if fails:
            break

        await RisingEdge(dut.aclk)
        await Timer(1, "ns")
        if not stall_done and cyc >= r_stall:
            rsl.randomizer = FlexConfigGen(profiles=[r_profile], fields=["ready_delay"]).build()[r_profile]
            stall_done = True

        # ---- scheduler: one column candidate per cycle ----
        cand = [s for s, b in enumerate(_bits(int(dut.sch_col_ok.value), ne)) if b]
        if cand and rng.random() < 0.85:
            if policy == "youngest" or (policy == "mixed" and rng.random() < 0.5):
                sel = max(cand, key=lambda s: model.slots[s].seq if model.slots[s] else -1)
            else:
                sel = rng.choice(cand)
            dut.issue_valid.value = 1
            dut.issue_slot.value = sel
        else:
            dut.issue_valid.value = 0

        # ---- DFI return: issue order, after the latency, beats back to back ----
        if dfi_cur is None and dfi_q and dfi_q[0][2] <= cyc:
            dfi_cur = dfi_q.popleft()
            dfi_beat = 0
        if dfi_cur is not None and rng.random() < 0.9:
            uid, k, _ = dfi_cur
            dut.dfi_ret_valid.value = 1
            dut.dfi_ret_data.value = beat_data(uid, k, dfi_beat, c["dw"])
            dut.dfi_ret_resp.value = burst_resp(uid, k)
            dut.dfi_ret_last.value = int(dfi_beat == bpb - 1)
        else:
            dut.dfi_ret_valid.value = 0
            dut.dfi_ret_last.value = 0

        if n_ins == len(all_recs) and model.drained() and not int(dut.busy.value) \
                and dfi_cur is None and not dfi_q:
            break

    for _ in range(4):
        await RisingEdge(dut.aclk)
    stats = dict(cycles=cyc, records=n_ins, bursts=model.bursts_issued, beats=model.beats_out,
                 gated_ins=model.w_gated_ins, gated_xbank=model.w_gated_xbank,
                 id_pass=model.w_id_pass, multi=model.w_multi, window=model.w_window,
                 full_hold=w_full_hold, max_occ=max_occ, issued_at_full=issued_at_full)
    dut._log.info(f"walk: {stats}")
    assert not fails, "\n  ".join(fails[:20])
    owed = model.owed()
    assert owed == 0, f"{owed} R beats never delivered"
    for rid, n in model.ar_open.items():
        assert model.rlast_seen[rid] == n, f"id {rid}: {model.rlast_seen[rid]} RLAST of {n} ARs"
    for w in want:
        assert stats[w], f"scenario witness '{w}' is zero: {stats}"
    return stats


# ---------------------------------------------------------------------------
# cocotb tests
# ---------------------------------------------------------------------------
@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_rec_directed(dut):
    c = _cfg()
    rng = random.Random(int(os.environ.get("SEED", "5")))
    g = RecGen(c, rng)
    bpb = c["bpb"]
    last = bpb - 1
    ars = [
        # AR1, id 1: page split across banks 0 and 1, multi-burst, ragged ends
        [g.rec(1, 0, 3, skip=min(1, last), keep=last, rlast=False),
         g.rec(1, 1, 2, skip=0, keep=max(0, last - 1), rlast=True)],
        # AR2, id 1, bank 2: same id, another bank -- must wait for AR1
        [g.rec(1, 2, 4)],
        # AR3, id 2, bank 3: a short unaligned read inside one burst
        [g.rec(2, 3, 1, skip=min(1, last), keep=max(min(1, last), last - 1))],
        # AR4, id 1, bank 4: AxLEN = 0 -- one beat
        [g.rec(1, 4, 1, skip=0, keep=0)],
        # AR5, id 3, bank 0, same bank and row as AR1's first record
        [g.rec(3, 0, 2)],
    ]
    st = await _walk(dut, c, rng, ars, "youngest", "backtoback", "backtoback",
                     want=("gated_xbank", "id_pass", "multi", "window"))
    dut._log.info(f"PASS directed: {st}")


@cocotb.test(timeout_time=2000, timeout_unit="ms")
async def cocotb_test_rec_random(dut):
    c = _cfg()
    level = os.environ.get("TEST_LEVEL", "gate").lower()
    n_ar = {"gate": 60, "func": 400, "full": 1500}.get(level, 60)
    rng = random.Random(int(os.environ.get("SEED", "11")))
    g = RecGen(c, rng)
    ids = list(range(int(os.environ.get("REC_NIDS", "3"))))
    ars = []
    for _ in range(n_ar):
        n_rec = rng.choice((1, 1, 1, 2, 2, 3))
        lefts = [rng.choice((1, 1, 2, 3, 4, 8, rng.randint(1, 12))) for _ in range(n_rec)]
        ars.append(g.ar(rng.choice(ids), n_rec, lefts))
    profile = os.environ.get("REC_RPROF", "constrained")
    # at one AXI beat per DRAM burst every window is the whole burst
    want = ("gated_ins", "gated_xbank", "id_pass", "multi") + (("window",) if c["bpb"] > 1 else ())
    st = await _walk(dut, c, rng, ars, os.environ.get("REC_POLICY", "mixed"), profile,
                     "constrained", budget=n_ar * 400 + 5000, want=want)
    dut._log.info(f"PASS random ({profile}): {st}")
    if os.environ.get("REC_STATS"):
        with open(os.environ["REC_STATS"], "w") as fh:
            json.dump(dict(st, level=level, profile=profile, bpb=c["bpb"]), fh)


@cocotb.test(timeout_time=1000, timeout_unit="ms")
async def cocotb_test_rec_ring_full(dut):
    c = _cfg()
    rng = random.Random(int(os.environ.get("SEED", "7")))
    g = RecGen(c, rng)
    ars = []
    for i in range(6):
        ars.append(g.ar(i % 3, 1, [rng.randint(40, 64)]))
    st = await _walk(dut, c, rng, ars, "random", "fast", "backtoback", r_stall=400,
                     budget=60000, want=("full_hold", "gated_ins", "multi"))
    assert st["max_occ"] == c["depth"], f"return never filled: max occ {st['max_occ']}"
    assert st["issued_at_full"] == c["depth"], (
        f"issue first refused after {st['issued_at_full']} bursts, expected DEPTH {c['depth']}")
    dut._log.info(f"PASS ring_full: {st}")


@cocotb.test(timeout_time=10, timeout_unit="ms")
async def cocotb_test_rec_age_wrap(dut):
    """The aging flag of a waiting record stays set past the age counter's
    wrap. AGE_WIDTH is 6 here (wrap every 64 cycles) and age_thresh 1 (16
    cycles): one record is inserted and never issued, and sch_age_exceed for
    its slot must rise once and then hold for four wrap periods."""
    cocotb.start_soon(Clock(dut.aclk, 10, unit="ns").start())
    dut.aresetn.value = 0
    for s in ("issue_valid", "issue_slot", "dfi_ret_valid", "dfi_ret_data", "dfi_ret_resp",
              "dfi_ret_last", "r_ready", "ins_valid", "ins_bank", "ins_row", "ins_col",
              "ins_id", "ins_qos", "ins_left", "ins_skip", "ins_keep", "ins_rlast"):
        getattr(dut, s).value = 0
    dut.age_thresh.value = 1
    for _ in range(6):
        await RisingEdge(dut.aclk)
    dut.aresetn.value = 1
    await RisingEdge(dut.aclk)
    dut.ins_valid.value = 1
    dut.ins_left.value = 1
    dut.ins_rlast.value = 1
    slot = None
    for _ in range(20):
        await RisingEdge(dut.aclk)
        if int(dut.ev_ins.value):
            slot = int(dut.ev_ins_slot.value)
            break
    dut.ins_valid.value = 0
    assert slot is not None, "the record was never inserted"
    wrap = 1 << len(dut.u_cam.r_age_ctr)
    assert wrap == 64, f"the cell expects AGE_WIDTH 6, got a wrap of {wrap}"
    rose_at, dropped_at = None, None
    for cyc in range(4 * wrap):
        await RisingEdge(dut.aclk)
        ex = (int(dut.sch_age_exceed.value) >> slot) & 1
        if ex and rose_at is None:
            rose_at = cyc
        if rose_at is not None and not ex and dropped_at is None:
            dropped_at = cyc
    assert rose_at is not None and rose_at <= 24, f"age_exceed rose at {rose_at}, expected by 24"
    assert dropped_at is None, (
        f"age_exceed rose at cycle {rose_at} and dropped at cycle {dropped_at}: "
        f"a waiting record lost its aging flag when the {wrap}-cycle age counter wrapped")
    dut._log.info(f"PASS age_wrap: slot {slot}, age_exceed from cycle {rose_at}, held {4 * wrap} cycles")


# ---------------------------------------------------------------------------
# pytest wrappers
# ---------------------------------------------------------------------------
_RPROFS = ["backtoback", "constrained", "bursty", "stress", "slow"]


def _run(request, cell, bpb, extra=None, test_level="gate", iss_reg=0, tot_split=0, age_width=16):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_rec_rd_tb_top"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    tag = request.node.name.replace("[", "_").replace("]", "").replace("-", "_")
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    c = dict(REC_NE="16", REC_NB="8", REC_RW="14", REC_CW="10", REC_IW="4", REC_DW="32",
             REC_BPB=str(bpb), REC_STRIDE="8", REC_DEPTH="32")
    params = {"NUM_ENTRIES": c["REC_NE"], "NUM_BANKS": c["REC_NB"], "ROW_WIDTH": c["REC_RW"],
              "COL_WIDTH": c["REC_CW"], "AXI_ID_WIDTH": c["REC_IW"],
              "AXI_DATA_WIDTH": c["REC_DW"], "AXI_BEATS_PER_BURST": c["REC_BPB"],
              "COL_STRIDE": c["REC_STRIDE"], "RD_RET_DEPTH": c["REC_DEPTH"],
              "ISS_REG": str(iss_reg), "TOT_SPLIT": str(tot_split),
              "AGE_WIDTH": str(age_width)}
    # REG_LEVEL (the Makefile) selects the grid; TEST_LEVEL (per cell) the depth.
    extra_env = {"DUT": dut_name, "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 "REC_STATS": os.path.join(sim_build, "walk_stats.json"),
                 **level_env(test_level)}
    extra_env.update(c)
    extra_env.update(extra or {})
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase=f"cocotb_test_rec_{cell}",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")


@pytest.mark.parametrize("bpb", [4, 2])
def test_mc_rec_rd_cam_directed(request, bpb):
    _run(request, "directed", bpb)


@pytest.mark.parametrize("test_level", reg_level_grid())
@pytest.mark.parametrize("bpb", [4, 1])
@pytest.mark.parametrize("rprof", _RPROFS)
def test_mc_rec_rd_cam_random(request, bpb, rprof, test_level):
    _run(request, "random", bpb, {"REC_RPROF": rprof}, test_level)


@pytest.mark.parametrize("bpb", [4])
def test_mc_rec_rd_cam_ring_full(request, bpb):
    _run(request, "ring_full", bpb)


@pytest.mark.parametrize("iss_reg", [0, 1])
def test_mc_rec_rd_cam_age_wrap(request, iss_reg):
    _run(request, "age_wrap", 4, iss_reg=iss_reg, age_width=6)


# memory-controllers MC-048: ISS_REG (the issue applied a cycle late, every
# output the effective view) must be indistinguishable at the ports -- the same
# cycle-by-cycle model checks as the cells above, same seeds
@pytest.mark.parametrize("bpb", [4, 2])
def test_mc_rec_rd_cam_directed_issreg(request, bpb):
    _run(request, "directed", bpb, iss_reg=1)


@pytest.mark.parametrize("test_level", reg_level_grid())
@pytest.mark.parametrize("bpb", [4, 1])
@pytest.mark.parametrize("rprof", _RPROFS)
def test_mc_rec_rd_cam_random_issreg(request, bpb, rprof, test_level):
    _run(request, "random", bpb, {"REC_RPROF": rprof}, test_level, iss_reg=1)


@pytest.mark.parametrize("bpb", [4])
def test_mc_rec_rd_cam_ring_full_issreg(request, bpb):
    _run(request, "ring_full", bpb, iss_reg=1)


# memory-controllers MC-049: TOT_SPLIT (the same-id total formed as r_ahead +
# r_left from flops, no stored r_tot) must be indistinguishable at the ports,
# alone and under ISS_REG -- the same cycle-by-cycle model checks, same seeds
@pytest.mark.parametrize("iss_reg", [0, 1])
@pytest.mark.parametrize("bpb", [4, 2])
def test_mc_rec_rd_cam_directed_totsplit(request, bpb, iss_reg):
    _run(request, "directed", bpb, iss_reg=iss_reg, tot_split=1)


@pytest.mark.parametrize("iss_reg", [0, 1])
@pytest.mark.parametrize("test_level", reg_level_grid())
@pytest.mark.parametrize("bpb", [4, 1])
@pytest.mark.parametrize("rprof", _RPROFS)
def test_mc_rec_rd_cam_random_totsplit(request, bpb, rprof, test_level, iss_reg):
    _run(request, "random", bpb, {"REC_RPROF": rprof}, test_level, iss_reg=iss_reg, tot_split=1)


@pytest.mark.parametrize("iss_reg", [0, 1])
@pytest.mark.parametrize("bpb", [4])
def test_mc_rec_rd_cam_ring_full_totsplit(request, bpb, iss_reg):
    _run(request, "ring_full", bpb, iss_reg=iss_reg, tot_split=1)
