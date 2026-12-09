# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""mc_perf_counters: every counter against a cycle model, across snaps.

The block observes four handshake-like streams and a set of per-bank records.
The wrapper (dv/rtl/mc_perf_counters_tb_top.sv) exposes each stream as a
valid / ready / payload set, and RDS-DV GAXI masters and slaves drive both
sides with randomized valid and ready timing:

  cmd   the release FIFO's output (the command COUNTS): random ops (ACT, RD,
        RDA, WR, WRA, PRE, PREA, REF, NOP), the auto-precharge bit, the row
        lane's ACT / PRE bits
  pk    the PICK (the ROW OUTCOME): random ops on random banks, a small row
        set so an ACT's row matches its bank's head now and then, the
        auto-precharge bit, and the row lane (an ACT / PRE to another bank)
  iss   the read issue, a random store slot
  ar    AR handshakes on random ids
  r     R beats answering the ARs taken: one burst at a time when R_PER_ID
        is 0 (the AR-order products), bursts of different ids interleaved
        beat by beat when it is 1 (pumice's per-id return ring)

The read-head records (head and 2nd: vld / hit / slot), the per-slot rows
and the bank image change every few cycles under the test's own random walk.
The snap pulse fires at random intervals.

The model is sampled at every falling edge (the values the next rising edge
takes) and applies the block's contract: every counter accumulates its
increment, saturating; a snap copies the live values to the shadows and
restarts each live counter from THIS cycle's increment; the occupancy states
are untouched by a snap. The row outcome is the pick's, per store slot, two
register stages late with a twice-delayed snap (so an event still lands in
the window of its own cycle); the head's row is looked up a cycle after the
pick, from the slot registered at the pick: a row command on a bank classifies that bank's
record's slot (the 2nd record in the cycle after a read pick on the bank,
HEAD_LAG), a PRE (PREA: open banks only; a WRA's) of a head whose hit is 0 as
a conflict, an ACT of the head's row as an empty, and the read issue of an
unclassified slot as a hit. After every snap all fifteen shadows are compared.

Cells:
  basic    default widths, R_PER_ID 0, HEAD_LAG 1, random traffic and snaps
  per_id   R_PER_ID 1, AXI_ID_WIDTH 4, interleaved R bursts
  exact    HEAD_LAG 0 (pumice's exact head-record store)
  sat      CNT_W 16, PRE-heavy traffic long enough to saturate the 16-bit
           counters (cmd_pre, ar_stall), checked against 0xFFFF

Pattern B: cocotb_test_* function, pytest wrapper launches it.
"""

import os
import random
from collections import defaultdict, deque

import cocotb
import pytest
from cocotb.clock import Clock
from cocotb.triggers import FallingEdge, RisingEdge
from cocotb_test.simulator import run

from CocoTBFramework.components.gaxi.gaxi_factories import (
    create_gaxi_master, create_gaxi_slave)
from CocoTBFramework.components.shared.field_config import FieldConfig, FieldDefinition
from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path

OP = {"NOP": 0, "ACT": 1, "RD": 2, "RDA": 3, "WR": 4, "WRA": 5, "PRE": 6,
      "PREA": 7, "REF": 8}
KEYS = ("cycles", "cmd_rd", "cmd_rda", "cmd_wr", "cmd_wra", "cmd_act", "cmd_pre",
        "row_hit", "row_empty", "row_conflict", "ar_stall", "rdq_occ_sum",
        "rdq_occ_max", "rd_lat_sum", "rd_lat_cnt")
ROWK = ("row_hit", "row_empty", "row_conflict")

_CELLS = {
    "basic":  {"params": {}, "cycles": 20000, "snap_every": (150, 600), "pre_heavy": False},
    "per_id": {"params": {"R_PER_ID": 1, "AXI_ID_WIDTH": 4}, "cycles": 20000,
               "snap_every": (150, 600), "pre_heavy": False},
    "exact":  {"params": {"HEAD_LAG": 0}, "cycles": 12000,
               "snap_every": (150, 600), "pre_heavy": False},
    "sat":    {"params": {"CNT_W": 16}, "cycles": 160000, "snap_every": None,
               "pre_heavy": True},
}


def _fc(fields):
    fc = FieldConfig()
    for name, bits in fields:
        fc.add_field(FieldDefinition(name=name, bits=bits, format="hex"))
    return fc


class Model:
    """The counter contract, one cycle per step()."""

    def __init__(self, p):
        self.p = p
        self.cw, self.ww, self.ow = p["CNT_W"], p["WIDE_W"], p["OCC_W"]
        nb = p["NUM_BANKS"]
        self.live = {k: 0 for k in KEYS}
        self.shadow = {k: 0 for k in KEYS}
        self.rd_out = 0
        self.nofirst = 0
        self.mid = defaultdict(bool)
        # row outcome state: stage-1 register, per-slot classified bits
        self.rdcol_q = [False] * nb
        self.s0 = None                      # stage 0: last cycle's pick + records
        self.s1 = {"pre": [False] * nb, "act": [False] * nb, "slot": [0] * nb,
                   "iss": False, "iss_slot": 0}
        self.snap_q = [False, False]
        self.done = defaultdict(bool)

    def _w(self, k):
        return self.ww if k in ("cycles", "rdq_occ_sum", "rd_lat_sum") else (
            self.ow if k == "rdq_occ_max" else self.cw)

    def step(self, s):
        p, nb = self.p, self.p["NUM_BANKS"]
        inc = {k: 0 for k in KEYS}
        inc["cycles"] = 1
        # ---- counts: the FIFO output ----
        fire = s["cmd_valid"] and s["cmd_ready"]
        op = s["cmd_op"]
        is_rd = fire and op in (OP["RD"], OP["RDA"])
        is_wr = fire and op in (OP["WR"], OP["WRA"])
        ap = op in (OP["RDA"], OP["WRA"]) or s["cmd_ap"]
        inc["cmd_rd"], inc["cmd_wr"] = int(is_rd), int(is_wr)
        inc["cmd_rda"], inc["cmd_wra"] = int(is_rd and ap), int(is_wr and ap)
        inc["cmd_act"] = int(fire and op == OP["ACT"]) + int(fire and s["cmd_act2"])
        inc["cmd_pre"] = (int(fire and (op in (OP["PRE"], OP["PREA"]) or
                                        ((is_rd or is_wr) and ap)))
                          + int(fire and s["cmd_pre2"]))
        # ---- row outcome, stage 2 (last cycle's stage-1 register) ----
        s1 = self.s1
        if p["ROW_CLASS_EN"]:
            if s1["iss"] and not self.done[s1["iss_slot"]]:
                inc["row_hit"] += 1
            sets = []
            for b in range(nb):
                d = self.done[s1["slot"][b]]
                if s1["pre"][b] and not d:
                    inc["row_conflict"] += 1
                    sets.append(s1["slot"][b])
                elif s1["act"][b] and not d:
                    inc["row_empty"] += 1
                    sets.append(s1["slot"][b])
            if s1["iss"]:
                self.done[s1["iss_slot"]] = False
            for sl in sets:
                self.done[sl] = True
        # ---- row outcome, stage 1 (last cycle's stage 0, this cycle's rows) ----
        new = {"pre": [False] * nb, "act": [False] * nb, "slot": [0] * nb,
               "iss": False, "iss_slot": 0}
        z = self.s0
        if z is not None:
            new["iss"], new["iss_slot"] = z["iss"], z["iss_slot"]
            for b in range(nb):
                v, h, sl = z["rec"][b]
                new["slot"][b] = sl
                new["pre"][b] = bool(v and not h and z["open"][b] and
                                     (z["prea"] or (z["pre_one"] and z["pb"] == b)
                                      or (z["pre2"] and z["pb2"] == b)))
                # the head's row is looked up THIS cycle, from stage 0's slot
                # of the ACT's bank (as the block does)
                a1 = (z["act"] and z["pb"] == b
                      and s["slot_row"][z["rec"][z["pb"]][2]] == z["row"])
                a2 = (z["act2"] and z["pb2"] == b
                      and s["slot_row"][z["rec"][z["pb2"]][2]] == z["row2"])
                new["act"][b] = bool(v and (a1 or a2))
        # ---- row outcome, stage 0 (this cycle's pick and records) ----
        pk = s["pk_valid"] and s["pk_ready"]
        pop = s["pk_op"]
        pb, pb2 = s["pk_bank"], s["pk_bank2"]
        self.s0 = {
            "rec": [((s["h2_vld"][b], s["h2_hit"][b], s["h2_slot"][b])
                     if (p["HEAD_LAG"] and self.rdcol_q[b])
                     else (s["hd_vld"][b], s["hd_hit"][b], s["hd_slot"][b]))
                    for b in range(nb)],
            "open": list(s["bank_open"]), "pb": pb, "pb2": pb2,
            "prea": pk and pop == OP["PREA"],
            "pre_one": pk and (pop == OP["PRE"] or pop == OP["WRA"]
                               or (pop == OP["WR"] and s["pk_ap"])),
            "act": pk and pop == OP["ACT"], "act2": pk and s["pk_act2"],
            "pre2": pk and s["pk_pre2"], "row": s["pk_row"], "row2": s["pk_row2"],
            "iss": s["iss_valid"] and s["iss_ready"], "iss_slot": s["iss_slot"]}
        self.rdcol_q = [bool(pk and pop in (OP["RD"], OP["RDA"]) and pb == b)
                        for b in range(nb)]
        # ---- AXI ----
        ar_hs = s["ar_valid"] and s["ar_ready"]
        r_hs = s["r_valid"] and s["r_ready"]
        inc["ar_stall"] = int(s["ar_valid"] and not s["ar_ready"])
        inc["rd_lat_cnt"] = int(ar_hs)
        inc["rdq_occ_sum"] = self.rd_out
        inc["rd_lat_sum"] = self.nofirst
        first = r_hs and not self.mid[s["r_id"] if p["R_PER_ID"] else 0]

        for k in KEYS:
            sn = self.snap_q[1] if k in ROWK else s["snap"]
            mx = (1 << self._w(k)) - 1
            base = 0 if sn else self.live[k]
            nv = max(base, self.rd_out) if k == "rdq_occ_max" else min(base + inc[k], mx)
            if sn:
                self.shadow[k] = self.live[k]
            self.live[k] = nv
        omax = (1 << self.ow) - 1
        if not (ar_hs and self.rd_out == omax):
            self.rd_out = (self.rd_out + int(ar_hs) - int(r_hs and s["r_last"])) & omax
        if not (ar_hs and self.nofirst == omax):
            self.nofirst = (self.nofirst + int(ar_hs) - int(first)) & omax
        if r_hs:
            self.mid[s["r_id"] if p["R_PER_ID"] else 0] = not s["r_last"]
        self.s1 = new
        self.snap_q = [s["snap"], self.snap_q[0]]


@cocotb.test(timeout_time=1200, timeout_unit="sec")
async def cocotb_test_mc_perf_counters(dut):
    cell = _CELLS[os.environ["TEST_CELL"]]
    seed = int(os.environ.get("SEED", "1"))
    rng = random.Random(seed)
    p = {k: int(getattr(dut, k).value) for k in (
        "NUM_BANKS", "NUM_ENTRIES", "ROW_WIDTH", "AXI_ID_WIDTH", "R_PER_ID",
        "CNT_W", "WIDE_W", "OCC_W", "HEAD_LAG")}
    p["ROW_CLASS_EN"] = 1
    nb, ne = p["NUM_BANKS"], p["NUM_ENTRIES"]
    slotw = max(1, (ne - 1).bit_length())
    bkw = (nb - 1).bit_length()
    rw = p["ROW_WIDTH"]
    rows = [rng.randrange(1 << rw) for _ in range(4)]
    dut._log.info(f"cell {os.environ['TEST_CELL']} seed {seed} params {p}")

    cocotb.start_soon(Clock(dut.aclk, 10, unit="ns").start())
    for sig in ("snap", "hd_vld", "hd_hit", "hd_slot", "h2_vld", "h2_hit", "h2_slot",
                "slot_row", "bank_open", "aresetn"):
        getattr(dut, sig).value = 0
    for _ in range(5):
        await RisingEdge(dut.aclk)

    kw = dict(dut=dut, clock=dut.aclk, multi_sig=True, log=dut._log)
    fcs = {
        "cmd": _fc([("op", 5), ("ap", 1), ("act2", 1), ("pre2", 1)]),
        "pk": _fc([("op", 5), ("bank", bkw), ("row", rw), ("ap", 1), ("act2", 1),
                   ("pre2", 1), ("bank2", bkw), ("row2", rw)]),
        "iss": _fc([("slot", slotw)]),
        "ar": _fc([("id", p["AXI_ID_WIDTH"])]),
        "r": _fc([("id", p["AXI_ID_WIDTH"]), ("last", 1)]),
    }
    m, sl = {}, {}
    for ch, fc in fcs.items():
        m[ch] = create_gaxi_master(title=f"{ch}_m", prefix=ch, field_config=fc, **kw)
        sl[ch] = create_gaxi_slave(title=f"{ch}_s", prefix=ch, field_config=fc, **kw)
        m[ch].randomizer = FlexRandomizer({"valid_delay": ([(0, 0), (1, 3)], [4, 1])})
        sl[ch].randomizer = FlexRandomizer({"ready_delay": ([(0, 0), (1, 2)], [4, 1])})
    sl["ar"].randomizer = FlexRandomizer({"ready_delay": ([(0, 0), (1, 3), (8, 20)],
                                                          [3, 3, 1])})
    m["r"].randomizer = FlexRandomizer({"valid_delay": ([(0, 0), (1, 2), (5, 10)],
                                                        [5, 3, 1])})

    model = Model(p)
    ar_taken = deque()
    fails = []
    stop = [False]
    names = ["ACT", "RD", "RDA", "WR", "WRA", "PRE", "PREA", "REF", "NOP"]
    wts = [6, 6, 2, 4, 2, 4, 1, 1, 1] if not cell["pre_heavy"] else \
          [1, 1, 1, 1, 1, 12, 1, 0, 0]

    async def cmd_gen():
        while not stop[0]:
            await m["cmd"].send_burst([m["cmd"].create_packet(
                op=OP[rng.choices(names, wts)[0]], ap=int(rng.random() < 0.1),
                act2=int(rng.random() < 0.1), pre2=int(rng.random() < 0.1))
                for _ in range(16)])

    async def pick_gen():
        while not stop[0]:
            batch = []
            for _ in range(16):
                b = rng.randrange(nb)
                lane = rng.random()
                batch.append(m["pk"].create_packet(
                    op=OP[rng.choices(names, wts)[0]], bank=b, row=rng.choice(rows),
                    ap=int(rng.random() < 0.1), act2=int(lane < 0.1),
                    pre2=int(0.1 <= lane < 0.2),
                    bank2=(b + 1 + rng.randrange(nb - 1)) % nb, row2=rng.choice(rows)))
            await m["pk"].send_burst(batch)

    async def iss_gen():
        while not stop[0]:
            await m["iss"].send_burst([m["iss"].create_packet(slot=rng.randrange(ne))
                                       for _ in range(8)])

    async def ar_gen():
        while not stop[0]:
            await m["ar"].send_burst([m["ar"].create_packet(
                id=rng.randrange(1 << p["AXI_ID_WIDTH"])) for _ in range(8)])

    async def r_gen():
        while not stop[0]:
            if not ar_taken:
                await RisingEdge(dut.aclk)
                continue
            group = [ar_taken.popleft()]
            if p["R_PER_ID"]:
                while ar_taken and len(group) < 3 and ar_taken[0] not in group:
                    group.append(ar_taken.popleft())
            bursts = [[(i, j == n - 1) for j in range(n)]
                      for i, n in ((g, rng.randint(1, 4)) for g in group)]
            beats = []
            while any(bursts):
                k = rng.choice([x for x in range(len(bursts)) if bursts[x]])
                beats.append(bursts[k].pop(0))
            await m["r"].send_burst([m["r"].create_packet(id=i, last=int(last))
                                     for i, last in beats])

    async def records():
        while not stop[0]:
            for v in ("hd_vld", "hd_hit", "h2_vld", "h2_hit", "bank_open"):
                getattr(dut, v).value = rng.getrandbits(nb)
            dut.hd_slot.value = rng.getrandbits(nb * slotw)
            dut.h2_slot.value = rng.getrandbits(nb * slotw)
            word = 0
            for e in range(ne):
                word |= rng.choice(rows) << (e * rw)
            dut.slot_row.value = word
            for _ in range(rng.randint(2, 12)):
                await RisingEdge(dut.aclk)

    def bits(sig, n, w=1):
        v = int(getattr(dut, sig).value)
        return [(v >> (i * w)) & ((1 << w) - 1) for i in range(n)]

    def sample():
        s = {n: int(getattr(dut, n).value) for n in (
            "snap", "cmd_valid", "cmd_ready", "cmd_op", "cmd_ap", "cmd_act2", "cmd_pre2",
            "pk_valid", "pk_ready", "pk_op", "pk_bank", "pk_row", "pk_ap", "pk_act2",
            "pk_pre2", "pk_bank2", "pk_row2", "iss_valid", "iss_ready", "iss_slot",
            "ar_valid", "ar_ready", "r_valid", "r_ready", "r_id", "r_last")}
        for v in ("hd_vld", "hd_hit", "h2_vld", "h2_hit", "bank_open"):
            s[v] = bits(v, nb)
        s["hd_slot"] = bits("hd_slot", nb, slotw)
        s["h2_slot"] = bits("h2_slot", nb, slotw)
        s["slot_row"] = bits("slot_row", ne, rw) + [0] * ((1 << slotw) - ne)
        if s["ar_valid"] and s["ar_ready"]:
            ar_taken.append(int(dut.ar_id.value))
        return s

    def compare(tag):
        for k in KEYS:
            got = int(getattr(dut, k).value)
            if got != model.shadow[k]:
                fails.append(f"{tag}: {k} DUT {got} model {model.shadow[k]}")

    # reset releases at a rising edge; the model counts from the next cycle
    await RisingEdge(dut.aclk)
    dut.aresetn.value = 1
    for c in (cmd_gen(), pick_gen(), iss_gen(), ar_gen(), r_gen(), records()):
        cocotb.start_soon(c)

    next_snap = (rng.randint(*cell["snap_every"]) if cell["snap_every"]
                 else cell["cycles"] - 10)
    snaps, t = 0, 0
    while t < cell["cycles"]:
        dut.snap.value = int(t == next_snap)
        await FallingEdge(dut.aclk)
        s = sample()
        model.step(s)
        await RisingEdge(dut.aclk)
        t += 1
        if not s["snap"]:
            continue
        # the snap edge has passed; the row shadows load two edges later
        dut.snap.value = 0
        for _ in range(2):
            await FallingEdge(dut.aclk)
            model.step(sample())
            await RisingEdge(dut.aclk)
        await FallingEdge(dut.aclk)
        snaps += 1
        compare(f"snap {snaps} at cycle {t}")
        model.step(sample())
        await RisingEdge(dut.aclk)
        t += 3
        if snaps <= 3 or snaps % 10 == 0:
            dut._log.info(f"snap {snaps} @ {t}: " + ", ".join(
                f"{k} {model.shadow[k]}" for k in KEYS))
        if cell["snap_every"]:
            next_snap = t + rng.randint(*cell["snap_every"])
    stop[0] = True
    if cell["pre_heavy"]:
        top = (1 << p["CNT_W"]) - 1
        if model.shadow["cmd_pre"] != top:
            fails.append(f"sat: cmd_pre {model.shadow['cmd_pre']} never saturated at {top}")
        for k in ("cmd_pre", "ar_stall"):
            if int(getattr(dut, k).value) != top:
                fails.append(f"sat: DUT {k} {int(getattr(dut, k).value)} != {top}")
    classified = sum(model.shadow[k] for k in ROWK)
    dut._log.info(f"{snaps} snaps compared, {len(fails)} mismatches; final shadows "
                  + ", ".join(f"{k} {model.shadow[k]}" for k in KEYS))
    assert snaps >= 1 and not fails, "\n  ".join(fails[:20])
    assert cell["pre_heavy"] or classified > 0, "no read was ever classified"


@pytest.mark.parametrize("cell", list(_CELLS))
def test_mc_perf_counters(request, cell):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_perf_counters_tb_top"
    test_name = f"test_mc_perf_counters_{cell}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path="projects/components/mem-ctrl-ip/common-ip/dv/filelists/"
                      "mc_perf_counters_fub.f")
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"NUM_BANKS": "8", "ROW_WIDTH": "14", "NUM_ENTRIES": "8",
              "AXI_ID_WIDTH": "4", "R_PER_ID": "0", "HEAD_LAG": "1", "CNT_W": "32",
              "WIDE_W": "48", "OCC_W": "16"}
    params.update({k: str(v) for k, v in _CELLS[cell]["params"].items()})
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_mc_perf_counters", sim_build=sim_build,
        simulator="verilator", parameters=params,
        extra_env={"TEST_CELL": cell,
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw",
                      "-Wno-UNUSEDPARAM"],
        keep_files=True, timescale="1ns/1ps")
