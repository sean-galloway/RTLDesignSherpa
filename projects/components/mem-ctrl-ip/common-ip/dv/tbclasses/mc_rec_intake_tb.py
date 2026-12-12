# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
Testbench for the MC-043 record intakes (mc_rec_rd_intake, mc_rec_wr_intake)
behind mc_axi4_narrow_pack, on dv/rtl/mc_rec_intake_tb_top.sv.

Who drives (RDS-DV BFMs only):
  * host AXI4 master read / write on s_axi_* (narrow sizes go through the pack);
  * GAXI slaves sink the read records (rrec), write records (wrec) and the
    W beats (wd, the host's, unpadded), each with a randomized ready profile --
    this is the back-pressure on the record output;
  * GAXI masters drive the read return (ret: one beat per DRAM-burst beat with
    the issue-time beat window) and the per-AW completion (bd).

The two store models stand in for the record store (they act on the RECEIVED
records, so a wrong field shows up as wrong bytes):
  * read: every received record is answered with `left` whole bursts read
    from the DRAM image at unmap(bank, row, col + k * stride), each beat
    tagged with the window burst_window() derives from the record;
  * write: as mc_rec_wr_cam does, the store pads: an AW's records (first ..
    last) take the host's beats in order, burst m of a record writing beats
    lo..hi of its window and zero strobes elsewhere; then, after a random
    4..24-cycle drain latency, one completion, in AW order.

Independent checks, from the post-pack AR / AW / W handshakes (m_*) and the
reference model (mc_rec_split_model):
  * every record's fields equal split() of its command, in order, and the
    struct padding above the used bits is zero;
  * the wd stream is exactly the good AWs' W beats, AW after AW;
  * FIXED / WRAP: no record, SLVERR on R (len + 1 beats) / B, data untouched;
  * the host sees exactly its bytes (reads against the image, writes by
    comparing the DRAM image with the host image byte for byte).
"""
import os
import random
from collections import deque
from typing import Dict, List, Optional, Tuple

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge

from TBClasses.shared.tbbase import TBBase
from TBClasses.amba.amba_random_configs import GAXI_RANDOMIZER_CONFIGS

from CocoTBFramework.components.axi4.axi4_factories import (
    create_axi4_master_rd, create_axi4_master_wr)
from CocoTBFramework.components.gaxi.gaxi_factories import (
    create_gaxi_master, create_gaxi_slave)
from CocoTBFramework.components.shared.axi_burst import beat_addr, beat_lanes
from CocoTBFramework.components.shared.field_config import FieldConfig, FieldDefinition
from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer

from mc_rec_split_model import INCR, Geometry, MapCfg, Record, burst_window, split, unmap

IW = 4
MEM_BYTES = 1 << 16

GEOMETRIES = {
    # x16 DDR2 BL8 behind a 32-bit host: 4 beats per DRAM burst, 2 KB page
    "bl8": Geometry(dw=32, abpb=4, bow=1, cw=10, nb=8, rw=14),
    # one beat per DRAM burst (the board shape): the 256-burst record
    "bl4": Geometry(dw=32, abpb=1, bow=1, cw=10, nb=8, rw=14),
    # 8 beats per burst: 3-bit beat windows
    "bl16": Geometry(dw=32, abpb=8, bow=1, cw=10, nb=8, rw=14),
}


def _fc(fields):
    fc = FieldConfig()
    for name, bits in fields:
        fc.add_field(FieldDefinition(name=name, bits=bits, format="hex"))
    return fc


class RecIntakeTB(TBBase):
    """Host BFMs + record-store models around the two record intakes."""

    def __init__(self, dut, geom: Geometry, profile: str, seed: int):
        super().__init__(dut)
        self.g = geom
        self.profile = profile
        self.rng = random.Random(seed)
        self.map = MapCfg(bank_lsb=geom.cw)
        self.dram = bytearray(self.rng.getrandbits(8) for _ in range(MEM_BYTES))
        self.host = bytearray(self.dram)          # what the host has written
        self.errors: List[str] = []
        self.abw = max(1, (geom.abpb - 1).bit_length())
        # expectations from the post-pack command monitors
        self.exp_rrec: deque = deque()
        self.exp_wrec: deque = deque()
        self.exp_slverr = {"ar": 0, "aw": 0}
        self.seen_slverr = {"ar": 0, "aw": 0}
        self.aw_q: deque = deque()                # good / error AWs awaiting their W
        self.w_cur: List[Tuple[int, int]] = []
        self.w_bursts: deque = deque()            # completed W bursts awaiting their AW
        self.exp_wd: deque = deque()
        self.wd_beats: List[Tuple[int, int]] = []
        self.wd_checked = 0
        self.pad_errors = 0
        # store models
        self.rd_recs: deque = deque()
        self.wr_groups: List[List[dict]] = []
        self.wr_open: Optional[List[dict]] = None
        self.wd_pos = 0                           # next unconsumed W beat
        # coverage
        self.cov = dict(rrec=0, wrec=0, skip=0, keep=0, multi=0, maxleft=0, bpress=0,
                        narrow=0, len0=0, len255=0, slverr_r=0, slverr_b=0)

    # ------------------------------------------------------------------ setup
    async def setup_clocks_and_reset(self):
        await self.start_clock("aclk", 10, "ns")
        self.dut.bank_lsb.value = self.map.bank_lsb
        self.dut.hash_en.value = 0
        self.dut.hash_seed.value = 0
        await self.assert_reset()
        self._create_bfms()
        await self.wait_clocks("aclk", 5)
        await self.deassert_reset()
        await self.wait_clocks("aclk", 2)
        for coro in (self._cmd_monitor("ar"), self._cmd_monitor("aw"), self._w_monitor(),
                     self._ret_driver(), self._wr_store(), self._misc_monitor()):
            cocotb.start_soon(coro)

    async def assert_reset(self):
        self.dut.aresetn.value = 0

    async def deassert_reset(self):
        self.dut.aresetn.value = 1

    def set_map(self, bank_lsb: int, hash_en: int = 0, hash_seed: int = 0):
        """Quasi-static CSR: change only while the intakes are idle."""
        self.map = MapCfg(bank_lsb=bank_lsb, hash_en=hash_en, hash_seed=hash_seed)
        self.dut.bank_lsb.value = bank_lsb
        self.dut.hash_en.value = hash_en
        self.dut.hash_seed.value = hash_seed

    def _create_bfms(self):
        g, d = self.g, self.dut
        kw = dict(data_width=g.dw, id_width=IW, addr_width=32, user_width=1, multi_sig=True)
        self.mwr = create_axi4_master_wr(d, d.aclk, prefix="s_axi_", log=self.log,
                                         ifc_name="host_wr",
                                         pipelined=self.profile != "backtoback", **kw)
        self.mrd = create_axi4_master_rd(d, d.aclk, prefix="s_axi_", log=self.log,
                                         ifc_name="host_rd", **kw)
        self.mrd["interface"].timeout_cycles = 200000
        self.mwr["interface"].timeout_cycles = 200000
        bkw = (g.nb - 1).bit_length()
        rec = [("bank", bkw), ("row", g.rw), ("col", g.cw), ("left", g.left_w),
               ("skip", self.abw), ("keep", self.abw), ("first", 1), ("last", 1),
               ("id", IW), ("qos", 4)]
        gk = dict(dut=d, clock=d.aclk, multi_sig=True, log=self.log)
        self.s_rrec = create_gaxi_slave(title="rrec_s", prefix="rrec", field_config=_fc(rec), **gk)
        self.s_wrec = create_gaxi_slave(title="wrec_s", prefix="wrec", field_config=_fc(rec),
                                        **gk)
        self.s_wd = create_gaxi_slave(title="wd_s", prefix="wd",
                                      field_config=_fc([("data", g.dw), ("strb", g.dw // 8)]),
                                      **gk)
        self.m_ret = create_gaxi_master(title="ret_m", prefix="ret",
                                        field_config=_fc([("data", g.dw), ("resp", 2),
                                                          ("id", IW), ("lo", self.abw),
                                                          ("hi", self.abw), ("rlast", 1)]),
                                        **gk)
        self.m_bd = create_gaxi_master(title="bd_m", prefix="bd",
                                       field_config=_fc([("id", IW), ("resp", 2)]), **gk)
        self.s_rrec.add_callback(self._on_rrec)
        self.s_wrec.add_callback(self._on_wrec)
        self.s_wd.add_callback(self._on_wd)
        cfg = GAXI_RANDOMIZER_CONFIGS[self.profile]
        for comp in (self.s_rrec, self.s_wrec, self.s_wd):
            comp.randomizer = FlexRandomizer(cfg["slave"])
        for comp in (self.m_ret, self.m_bd):
            comp.randomizer = FlexRandomizer(cfg["master"])
        for bfm, chans, role in ((self.mwr, ("AW", "W"), "master"), (self.mrd, ("AR",), "master"),
                                 (self.mwr, ("B",), "slave"), (self.mrd, ("R",), "slave")):
            for ch in chans:
                comp = bfm.get(ch)
                if comp is not None and hasattr(comp, "randomizer"):
                    comp.randomizer = FlexRandomizer(cfg[role])

    # ------------------------------------------------------- command monitors
    async def _cmd_monitor(self, ch: str):
        """Post-pack AR / AW handshakes -> expected records (wire order)."""
        d = self.dut
        while True:
            await FallingEdge(d.aclk)
            await ReadOnly()
            if int(d.aresetn.value) == 0:
                continue
            if not (int(getattr(d, f"m_{ch}valid").value) and int(getattr(d, f"m_{ch}ready").value)):
                continue
            addr = int(getattr(d, f"m_{ch}addr").value)
            ln = int(getattr(d, f"m_{ch}len").value)
            bu = int(getattr(d, f"m_{ch}burst").value)
            idv = int(getattr(d, f"m_{ch}id").value)
            recs = split(self.g, self.map, addr, ln, bu)
            if recs is None:
                self.exp_slverr[ch] += 1
            if ch == "ar":
                for r in recs or []:
                    self.exp_rrec.append((r, idv))
            else:
                self.aw_q.append((addr, bu, recs, idv))
                for r in recs or []:
                    self.exp_wrec.append((r, idv, len(recs)))
                self._pair_w()

    def _pair_w(self):
        """Match completed W bursts to AWs, both in order. Either may come
        first: the intake's W skid takes beats (a whole short burst, WLAST
        included) before its AW handshake, which AXI allows."""
        while self.aw_q and self.w_bursts:
            _addr, _bu, recs, _ = self.aw_q.popleft()
            beats = self.w_bursts.popleft()
            if recs is not None:
                self.exp_wd.extend(beats)

    async def _w_monitor(self):
        """Post-pack W beats -> the expected wd stream: a good AW's beats as
        they are, an error AW's none."""
        d = self.dut
        while True:
            await FallingEdge(d.aclk)
            await ReadOnly()
            if int(d.aresetn.value) == 0:
                continue
            if not (int(d.m_wvalid.value) and int(d.m_wready.value)):
                continue
            self.w_cur.append((int(d.m_wdata.value), int(d.m_wstrb.value)))
            if int(d.m_wlast.value):
                self.w_bursts.append(self.w_cur)
                self.w_cur = []
                self._pair_w()

    async def _misc_monitor(self):
        d = self.dut
        while True:
            await FallingEdge(d.aclk)
            await ReadOnly()
            if int(d.aresetn.value) == 0:
                continue
            self.seen_slverr["ar"] += int(d.ar_slverr.value)
            self.seen_slverr["aw"] += int(d.aw_slverr.value)
            if (int(d.rrec_valid.value) or int(d.wrec_valid.value)) and int(d.rec_pad_nz.value):
                self.pad_errors += 1
            for v, r in (("rrec_valid", "rrec_ready"), ("wrec_valid", "wrec_ready"),
                         ("wd_valid", "wd_ready")):
                if int(getattr(d, v).value) and not int(getattr(d, r).value):
                    self.cov["bpress"] += 1

    def _check_rec(self, kind: str, got, exp: Record, exp_id: int):
        want = dict(exp.fields(), id=exp_id)
        bad = {k: (getattr(got, k), v) for k, v in want.items() if getattr(got, k) != v}
        if bad:
            self.errors.append(f"{kind} record for 0x{exp.addr:x} (beats {exp.beats}): "
                               f"(got, expected) {bad}")
        self.cov["skip"] += int(exp.skip != 0)
        self.cov["keep"] += int(exp.keep != self.g.abpb - 1)
        self.cov["multi"] += int(not (exp.first and exp.last))
        self.cov["maxleft"] = max(self.cov["maxleft"], exp.left)

    # ------------------------------------------------------- read store model
    def _on_rrec(self, pkt):
        self.cov["rrec"] += 1
        if not self.exp_rrec:
            self.errors.append(f"read record with no AR behind it: {pkt}")
        else:
            exp, idv = self.exp_rrec.popleft()
            self._check_rec("read", pkt, exp, idv)
        self.rd_recs.append(pkt)

    async def _ret_driver(self):
        g = self.g
        while True:
            if not self.rd_recs:
                await RisingEdge(self.dut.aclk)
                continue
            r = self.rd_recs.popleft()
            beats = []
            for j in range(r.left):
                lo, hi, rl = burst_window(g, _AsRecord(r), j)
                base = unmap(g, self.map, r.bank, r.row, (r.col + j * g.stride) % (1 << g.cw))
                for i in range(g.abpb):
                    a = (base + i * g.beat) % MEM_BYTES
                    data = int.from_bytes(self.dram[a:a + g.beat], "little")
                    beats.append(self.m_ret.create_packet(data=data, resp=0, id=r.id,
                                                          lo=lo, hi=hi, rlast=rl))
            await self.m_ret.send_burst(beats)

    # ------------------------------------------------------ write store model
    def _on_wrec(self, pkt):
        self.cov["wrec"] += 1
        if not self.exp_wrec:
            self.errors.append(f"write record with no AW behind it: {pkt}")
        else:
            exp, idv, _k = self.exp_wrec.popleft()
            self._check_rec("write", pkt, exp, idv)
        rec = dict(bank=pkt.bank, row=pkt.row, col=pkt.col, left=pkt.left, id=pkt.id,
                   skip=pkt.skip, keep=pkt.keep, first=pkt.first, last=pkt.last)
        if pkt.first:
            self.wr_open = []
            self.wr_groups.append(self.wr_open)
        if self.wr_open is None:
            self.errors.append("write record before any first record")
            return
        self.wr_open.append(rec)

    def _on_wd(self, pkt):
        # The beats leave as the host's W streams through, before the AW's
        # WLAST builds its expectation, so the stream is compared in
        # check_wd() rather than here.
        self.wd_beats.append((pkt.data, pkt.strb))

    def check_wd(self):
        """The wd stream so far against every good AW's W beats, in order."""
        while self.exp_wd and self.wd_checked < len(self.wd_beats):
            exp = self.exp_wd.popleft()
            beat = self.wd_beats[self.wd_checked]
            if beat != exp:
                self.errors.append(f"W beat {self.wd_checked}: got (0x{beat[0]:x}, "
                                   f"0x{beat[1]:x}), expected (0x{exp[0]:x}, 0x{exp[1]:x})")
            self.wd_checked += 1
        if self.wd_checked < len(self.wd_beats):
            self.errors.append(f"{len(self.wd_beats) - self.wd_checked} W beats out "
                               "with no host W behind them")

    @staticmethod
    def _group_beats(grp: List[dict], g: Geometry) -> int:
        """Host beats an AW's records consume: the sum of their windows."""
        n = 0
        for r in grp:
            for j in range(r["left"]):
                lo, hi, _ = burst_window(g, _AsRecord(r), j)
                n += hi - lo + 1
        return n

    async def _wr_store(self):
        """The store pads (as mc_rec_wr_cam): burst m of a record writes the
        next host beats into window positions lo..hi, zero strobe elsewhere."""
        g = self.g
        while True:
            await RisingEdge(self.dut.aclk)
            if not self.wr_groups:
                continue
            grp = self.wr_groups[0]
            if not grp or not grp[-1]["last"]:
                continue
            need = self._group_beats(grp, g)
            if len(self.wd_beats) - self.wd_pos < need:
                continue
            self.wr_groups.pop(0)
            for r in grp:
                for j in range(r["left"]):
                    lo, hi, _ = burst_window(g, _AsRecord(r), j)
                    base = unmap(g, self.map, r["bank"], r["row"],
                                 (r["col"] + j * g.stride) % (1 << g.cw))
                    for i in range(lo, hi + 1):
                        data, strb = self.wd_beats[self.wd_pos]
                        self.wd_pos += 1
                        a = base + i * g.beat
                        for b in range(g.beat):
                            if (strb >> b) & 1:
                                self.dram[(a + b) % MEM_BYTES] = (data >> (8 * b)) & 0xFF
            # the store answers after its last burst drains to DRAM
            for _ in range(self.rng.randint(4, 24)):
                await RisingEdge(self.dut.aclk)
            await self.m_bd.send(self.m_bd.create_packet(id=grp[0]["id"], resp=0))

    # ------------------------------------------------------------- host side
    def _beats(self, addr, length, size, burst):
        for i in range(length + 1):
            strb, lane = beat_lanes(addr, i, size, burst, length, self.g.beat)
            a = beat_addr(addr, i, size, burst, length)
            yield i, strb, lane, a - (a % self.g.beat)

    async def write(self, addr: int, length: int, size: Optional[int] = None,
                    burst: int = INCR, txn_id: int = 0) -> int:
        """Host write; returns the B resp. Updates the host image on OKAY."""
        full = (self.g.beat).bit_length() - 1
        size = full if size is None else size
        nb = 1 << size
        data = [self.rng.getrandbits(8 * min(nb, self.g.beat)) for _ in range(length + 1)]
        res = await self.mwr["interface"].write_transaction(
            addr, data, burst_len=length + 1, id=txn_id, size=size, burst_type=burst)
        resp = res.get("response")
        if resp is None:
            self.errors.append(f"write 0x{addr:x} len {length} failed: {res.get('error')}")
            return -1
        if burst == INCR and resp != 0:
            self.errors.append(f"INCR write 0x{addr:x} len {length} answered resp {resp}")
        if burst != INCR:
            self.cov["slverr_b"] += int(resp == 2)
            if resp != 2:
                self.errors.append(f"burst {burst} write 0x{addr:x} answered {resp}, not SLVERR")
            return resp
        for i, strb, lane, word in self._beats(addr, length, size, burst):
            value = data[i] << (8 * lane) if nb < self.g.beat else data[i]
            for b in range(self.g.beat):
                if (strb >> b) & 1:
                    self.host[word + b] = (value >> (8 * b)) & 0xFF
        self.cov["narrow"] += int(size < full and length > 0)
        self.cov["len0"] += int(length == 0)
        self.cov["len255"] += int(length == 255)
        return resp

    async def read_check(self, addr: int, length: int, size: Optional[int] = None,
                         burst: int = INCR, txn_id: int = 0) -> int:
        """Host read checked against the DRAM image; returns bad bytes."""
        full = (self.g.beat).bit_length() - 1
        size = full if size is None else size
        try:
            got = await self.mrd["interface"].read_transaction(
                addr, burst_len=length + 1, id=txn_id, size=size, burst_type=burst)
        except RuntimeError as e:
            if burst != INCR and "SLVERR" in str(e):
                self.cov["slverr_r"] += 1
                return 0
            self.errors.append(f"read 0x{addr:x} len {length} burst {burst}: {e}")
            return 1
        if burst != INCR:
            self.errors.append(f"burst {burst} read 0x{addr:x} answered OKAY, not SLVERR")
            return 1
        bad = 0
        for i, strb, _lane, word in self._beats(addr, length, size, burst):
            for b in range(self.g.beat):
                if (strb >> b) & 1 and ((got[i] >> (8 * b)) & 0xFF) != self.dram[word + b]:
                    bad += 1
                    if bad <= 4:
                        self.errors.append(
                            f"read 0x{addr:x} len {length} size {size}: beat {i} byte {b} got "
                            f"0x{(got[i] >> (8 * b)) & 0xFF:02x} expected 0x{self.dram[word + b]:02x}")
        self.cov["narrow"] += int(size < full and length > 0)
        self.cov["len0"] += int(length == 0)
        self.cov["len255"] += int(length == 255)
        return bad

    def image_diff(self) -> int:
        """Bytes where the DRAM image (what the records wrote) differs from
        what the host wrote."""
        diffs = [a for a in range(MEM_BYTES) if self.dram[a] != self.host[a]]
        for a in diffs[:6]:
            self.errors.append(f"DRAM byte 0x{a:x} = 0x{self.dram[a]:02x}, host wrote 0x{self.host[a]:02x}")
        return len(diffs)

    async def drain(self, cycles: int = 200):
        """Wait until both intakes and every model queue are empty."""
        d = self.dut
        quiet = 0
        for _ in range(200000):
            await RisingEdge(d.aclk)
            busy = (int(d.rd_busy.value) or int(d.wr_busy.value) or self.rd_recs
                    or self.wr_groups or self.exp_rrec or self.exp_wrec)
            quiet = 0 if busy else quiet + 1
            if quiet >= cycles:
                return
        self.errors.append("drain: intakes never went idle")

    def legal_addr(self, length: int, beats_off: int, near_end: bool) -> int:
        """A start address for an INCR burst of length+1 full beats that stays
        inside one 4 KB window and the memory; near_end puts it a few bursts
        before a chunk end so it crosses."""
        g = self.g
        span = (length + 1) * g.beat
        chunk = 1 << g.chunk_log2(self.map.bank_lsb)
        for _ in range(1000):
            if near_end:
                base = self.rng.randrange(1, MEM_BYTES // chunk) * chunk
                addr = base - self.rng.randint(1, 3) * g.burst_bytes + beats_off * g.beat
            else:
                addr = self.rng.randrange(0, MEM_BYTES - span) & ~(g.burst_bytes - 1)
                addr += beats_off * g.beat
            if addr < 0 or addr + span > MEM_BYTES:
                continue
            if (addr >> 12) == ((addr + span - 1) >> 12):
                return addr
        raise RuntimeError(f"no legal address for len {length}")

    def finish(self):
        self.check_wd()
        for name in ("exp_rrec", "exp_wrec", "exp_wd", "aw_q", "w_bursts"):
            q = getattr(self, name)
            if q:
                self.errors.append(f"{name}: {len(q)} expected items never seen")
        if self.exp_slverr["ar"] != self.seen_slverr["ar"]:
            self.errors.append(f"AR SLVERR pulses {self.seen_slverr['ar']}, "
                               f"expected {self.exp_slverr['ar']}")
        if self.exp_slverr["aw"] != self.seen_slverr["aw"]:
            self.errors.append(f"AW SLVERR pulses {self.seen_slverr['aw']}, "
                               f"expected {self.exp_slverr['aw']}")
        if self.wd_pos != len(self.wd_beats):
            self.errors.append(f"write store consumed {self.wd_pos} W beats, "
                               f"{len(self.wd_beats)} came out")
        if self.pad_errors:
            self.errors.append(f"record struct padding non-zero on {self.pad_errors} cycles")


class _AsRecord:
    """Adapter: a received record (packet or dict) viewed as a model Record
    for burst_window()."""

    def __init__(self, src):
        get = src.__getitem__ if isinstance(src, dict) else (lambda k: getattr(src, k))
        self.skip, self.keep, self.left, self.last = (get("skip"), get("keep"),
                                                      get("left"), get("last"))


def level_scale() -> str:
    """gate / func / full: make/tests.mk sets REG_LEVEL; TEST_LEVEL is the
    hand-run fallback (the same order the other common-ip fub tests read)."""
    return (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "gate").lower()


# ---------------------------------------------------------------- test plumbing
_FILELIST = "projects/components/mem-ctrl-ip/common-ip/dv/filelists/mc_rec_intake_fub.f"
MAPS = {"rowmajor": (None, 0), "blsb6": (6, 0), "hash": (None, 1)}
GATE_LENGTHS = [1, 2, 3, 4, 5, 7, 8, 9, 16, 17, 33, 35]

CELLS = [
    ("bl8", "rowmajor", "gaxi_realistic"),
    ("bl8", "blsb6", "gaxi_stress"),
    ("bl4", "rowmajor", "backtoback"),
    ("bl4", "blsb6", "gaxi_realistic"),
]
FULL_CELLS = [
    ("bl16", "rowmajor", "gaxi_fine_grain"),
    ("bl16", "blsb6", "gaxi_backpressure"),
    ("bl8", "hash", "constrained"),
]


def rec_intake_cells() -> list:
    """(geometry, map, delay profile) cells; full adds bl16 and a hashed map."""
    return CELLS + (FULL_CELLS if level_scale() == "full" else [])


async def setup_tb(dut) -> RecIntakeTB:
    geom = GEOMETRIES[os.environ["REC_GEOM"]]
    tb = RecIntakeTB(dut, geom, os.environ["REC_PROFILE"], int(os.environ.get("SEED", "11")))
    await tb.setup_clocks_and_reset()
    blsb, hash_en = MAPS[os.environ["REC_MAP"]]
    tb.set_map(geom.cw if blsb is None else blsb, hash_en, 0x5A if hash_en else 0)
    await tb.wait_clocks("aclk", 2)
    return tb


def run_rec_intake_cell(paths, request, testcase: str, geom: str, mapname: str, profile: str):
    """pytest-side runner shared by the two record-intake test files; `paths`
    is the caller's get_paths({})."""
    from cocotb_test.simulator import run
    from TBClasses.shared.utilities import sim_build_path
    from TBClasses.shared.filelist_utils import get_sources_from_filelist
    g = GEOMETRIES[geom]
    module, repo_root, tests_dir, log_dir, _ = paths
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=_FILELIST)
    tag = request.node.name.replace("[", "_").replace("]", "").replace("-", "_")
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": str(IW), "AXI_DATA_WIDTH": str(g.dw),
              "AXI_BEATS_PER_BURST": str(g.abpb), "BYTE_OFFSET_WIDTH": str(g.bow),
              "COL_WIDTH": str(g.cw), "NUM_BANKS": str(g.nb), "ROW_WIDTH": str(g.rw)}
    extra_env = {"DUT": "mc_rec_intake_tb_top",
                 "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 "TEST_LEVEL": level_scale(),
                 "SEED": os.environ.get("SEED", "11"),
                 "REC_GEOM": geom, "REC_MAP": mapname, "REC_PROFILE": profile}
    tb_dir = os.path.dirname(os.path.abspath(__file__))
    run(python_search=[tests_dir, tb_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel="mc_rec_intake_tb_top", module=module, testcase=testcase,
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--assert",
                      "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
