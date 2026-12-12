# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""The testbench's own measurement of what mc_perf_counters counts.

A product top test builds with <PRODUCT>_PERF_CNT = 1, snaps PERF_CTRL.snap
around known traffic, reads the PERF_* registers BY NAME, and compares each
with what this probe measured independently:

  commands      decoded from the DFI pins (RAS#/CAS#/WE# per selected phase,
                A10 for auto-precharge / precharge-all), not from the
                scheduler
  AXI read side the core's s_axi_ar* / s_axi_r* handshakes, timestamped
  window        the cycles between two snap pulses (PERF_CTRL.snap as it
                reaches the core): a snap at cycle s closes the window
                [s_prev, s) -- the counter's contract
  row outcome   a row model replayed from the DFI pins, for SERIALIZED reads
                (one outstanding): for each read, the first command on its bank
                after its AR handshake that acts for it -- its own column (hit),
                an ACT of its row (empty), or a PRE of another open row
                (conflict); a PRE of its own row, or an ACT of another row,
                does not classify it. That is the counter's definition at the
                pick, measured on the wire.

Every sample is taken at the FALLING edge of the controller clock, so a
handshake stamped t is the one the rising edge t+1/2 later completes, and the
snap pulse is stamped the same way. The probe assumes one clock for aclk and
the DFI pins when the row model is used (DFI_CDC_EN 0); command counts and the
AXI figures need only that the window edges are quiet (quiet_around()).
"""

from collections import defaultdict, deque
from typing import Dict, List, Optional, Tuple

import cocotb
from cocotb.triggers import FallingEdge

# (ras_n, cas_n, we_n) -> command, DDR2 / DDR3 truth table
_DECODE = {(0, 1, 1): "ACT", (1, 0, 1): "RD", (1, 0, 0): "WR",
           (0, 1, 0): "PRE", (0, 0, 1): "REF", (0, 0, 0): "MRS",
           (1, 1, 0): "ZQ"}

# PERF_* register -> (counter key, high-half register or None)
PERF_REGS = {
    "cycles": ("PERF_CYCLES_LO", "PERF_CYCLES_HI"),
    "cmd_rd": ("PERF_CMD_RD", None),
    "cmd_rda": ("PERF_CMD_RDA", None),
    "cmd_wr": ("PERF_CMD_WR", None),
    "cmd_wra": ("PERF_CMD_WRA", None),
    "cmd_act": ("PERF_CMD_ACT", None),
    "cmd_pre": ("PERF_CMD_PRE", None),
    "row_hit": ("PERF_ROW_HIT", None),
    "row_empty": ("PERF_ROW_EMPTY", None),
    "row_conflict": ("PERF_ROW_CONFLICT", None),
    "ar_stall": ("PERF_AR_STALL", None),
    "rdq_occ_sum": ("PERF_RDQ_OCC_SUM_LO", "PERF_RDQ_OCC_SUM_HI"),
    "rdq_occ_max": ("PERF_RDQ_OCC_MAX", None),
    "rd_lat_sum": ("PERF_RD_LAT_SUM_LO", "PERF_RD_LAT_SUM_HI"),
    "rd_lat_cnt": ("PERF_RD_LAT_CNT", None),
}


async def read_perf(csr) -> Dict[str, int]:
    """Every PERF_* counter, by register name (a _LO / _HI pair joined)."""
    out = {}
    for key, (lo, hi) in PERF_REGS.items():
        v = await csr.read_field(lo, "VAL")
        if hi:
            v |= await csr.read_field(hi, "VAL") << 32
        out[key] = v
    return out


class PerfProbe:
    """Timestamped AXI read handshakes, snap pulses and DFI commands.

    clk        the controller clock (aclk)
    core       the core instance handle (s_axi_ar* / s_axi_r* / perf_snap_i)
    dfi        object with the DFI pin handles as attributes cs_n, ras_n,
               cas_n, we_n, bank, address (each DFI_RATE phases wide)
    """

    def __init__(self, clk, core, dfi_clk, dfi: Dict[str, object], *,
                 dfi_rate: int, row_width: int, num_banks: int):
        self.clk, self.core, self.dfi_clk, self.dfi = clk, core, dfi_clk, dfi
        self.n, self.row_width, self.num_banks = dfi_rate, row_width, num_banks
        self.cycle = 0
        self.snaps: List[int] = []
        self.ar: List[Tuple[int, int]] = []          # (cycle, id)
        self.ar_stall: List[int] = []                # cycles
        self.r_first: List[Tuple[int, int]] = []     # (cycle, id)
        self.r_last: List[Tuple[int, int]] = []      # (cycle, id)
        self.wire: List[tuple] = []                  # (cycle, cmd, bank, addr, a10)
        self.picks: List[tuple] = []                 # (cycle, cmd, bank, row, ap, rd slot|None)
        self.pushes: List[tuple] = []                # (cycle, bank, row, slot|None)
        self._pick = None
        self._dbg_perf = None
        self.rtl_cls: List[tuple] = []               # diagnostics only
        self.model_cls: List[tuple] = []
        self.slot_miss: List[tuple] = []             # RD with a slot the row model never saw pushed
        self._mid = defaultdict(bool)

    def start(self, same_clock: bool = True):
        """same_clock: the DFI pins are sampled in the aclk loop (the benches
        that drive dfi_clk in phase with aclk). False: a second loop samples
        them at every dfi_clk falling edge and stamps them with the current
        aclk cycle (a crossing build whose DFI clock is faster)."""
        self._same = same_clock
        cocotb.start_soon(self._sample())
        if not same_clock:
            cocotb.start_soon(self._pins_loop())

    async def _pins_loop(self):
        while True:
            await FallingEdge(self.dfi_clk)
            self._pins()

    async def _sample(self):
        # one loop, one stamp: the pins are sampled at the controller clock's
        # falling edge too (the benches drive dfi_clk and aclk in phase)
        c = self.core
        while True:
            await FallingEdge(self.clk)
            self.cycle += 1
            t = self.cycle
            if self._pick is not None:
                self._sample_pick(t)
            if self._dbg_perf is not None:
                u = self._dbg_perf
                cf, e = int(u.w_cls_conf.value), int(u.w_cls_empty.value)
                for b in range(self.num_banks):
                    # stage 2 runs two cycles after the pick (stages 0, 1)
                    if (cf >> b) & 1:
                        self.rtl_cls.append((t - 2, b, "conflict"))
                    if (e >> b) & 1:
                        self.rtl_cls.append((t - 2, b, "empty"))
            if self._same:
                self._pins()
            if int(c.perf_snap_i.value):
                self.snaps.append(t)
            arv, arr = int(c.s_axi_arvalid.value), int(c.s_axi_arready.value)
            if arv and arr:
                self.ar.append((t, int(c.s_axi_arid.value)))
            elif arv:
                self.ar_stall.append(t)
            if int(c.s_axi_rvalid.value) and int(c.s_axi_rready.value):
                rid, last = int(c.s_axi_rid.value), int(c.s_axi_rlast.value)
                if not self._mid[rid]:
                    self.r_first.append((t, rid))
                if last:
                    self.r_last.append((t, rid))
                self._mid[rid] = not last

    # ---- the scheduler's pick and the read store's push (hierarchy) ---------
    _OPS = {1: "ACT", 2: "RD", 3: "RD", 4: "WR", 5: "WR", 6: "PRE", 7: "PREA",
            8: "REF", 9: "REF"}

    def watch_pick(self, plane, entry: Dict[str, object]):
        """Record the scheduler's fired commands where it PICKS them (the
        plane's a_cmd_valid && a_cmd_ready and the row lane a2_*), and each
        read as it ENTERS its bank's queue in the store: entry = {"valid",
        "bank", "row"} handles, plus "ready" when the event is a handshake.
        On the per-bank FIFO store that is the queue write (w_ar_fire with
        w_ars_bank / w_ars_row: an AR may wait in the store's hold register
        first); on pumice's CAM store it is the CAM insert (ar_push valid &&
        ready). Read through the hierarchy (--public-flat-rw), not through
        any port the counters use: the row model below replays this stream,
        and check_pick_vs_pins() ties the pick stream to the DFI pins (same
        commands, same banks, same ACT rows).

        Optional SLOT keys (a store with slot identity: pumice's record
        store): "slot" is the insert's store slot (with the push), and
        "iss_valid" / "iss_ready" / "iss_slot" name the read issue the pick
        core fires with a read column. With them, a read column retires the
        read that ACTUALLY issued (row_classes_pick), as the counters' per-slot
        classification does; without them, the oldest waiting read of the
        open row (a store with no lane past a gated head)."""
        self._pick = (plane, entry)

    def _sample_pick(self, t):
        pl, co = self._pick
        if int(pl.a_cmd_valid.value) and int(pl.a_cmd_ready.value):
            op = int(pl.a_cmd_op.value)
            name = self._OPS.get(op)
            if name:
                ap = int(op in (3, 5)) | int(pl.a_cmd_ap.value)
                slot = None
                if name == "RD" and "iss_slot" in co:
                    if int(co["iss_valid"].value) and int(co["iss_ready"].value):
                        slot = int(co["iss_slot"].value)
                self.picks.append((t, name, int(pl.a_cmd_bank.value),
                                   int(pl.a_cmd_row.value), ap if name in ("RD", "WR") else 0,
                                   slot))
        if int(pl.a2_act.value):
            self.picks.append((t, "ACT", int(pl.a2_bank.value), int(pl.a2_row.value), 0, None))
        if int(pl.a2_pre.value):
            self.picks.append((t, "PRE", int(pl.a2_bank.value), int(pl.a2_row.value), 0, None))
        if int(co["valid"].value) and ("ready" not in co or int(co["ready"].value)):
            self.pushes.append((t, int(co["bank"].value), int(co["row"].value),
                                int(co["slot"].value) if "slot" in co else None))

    def watch_rtl_classes(self, perf_inst):
        """DIAGNOSTICS ONLY (never a reference): the counters' own stage-2
        empty / conflict events, stamped with their pick cycle, so a model
        mismatch can be located."""
        self._dbg_perf = perf_inst

    def class_diff(self, s0: int, s1: int) -> List[str]:
        rt = sorted(x for x in self.rtl_cls if s0 <= x[0] < s1)
        md = sorted(x for x in self.model_cls if s0 <= x[0] < s1)
        out = []
        for x in sorted(set(rt) ^ set(md)):
            t, b, _c = x
            ctx = [p for p in self.picks if t - 30 <= p[0] <= t + 3 and p[2] == b]
            psh = [p for p in self.pushes if t - 60 <= p[0] <= t and p[1] == b]
            out.append(f"{'rtl' if x in rt else 'model'} only {x}; picks on bank "
                       f"{ctx}; pushes {psh}")
        return out

    def check_pick_vs_pins(self, s0: int, s1: int) -> List[str]:
        """The pick stream and the DFI pins carry the same commands: per
        (command, bank) count, and every ACT's row, over the picks of [s0, s1)
        and the pins after them (the release delay), on a quiet window."""
        from collections import Counter
        pk = Counter((c, b, r if c == "ACT" else 0)
                     for t, c, b, r, *_ in self.picks if s0 <= t < s1 and c != "PREA")
        pk.update(("PRE", -1, 0) for t, c, *_ in self.picks if s0 <= t < s1 and c == "PREA")
        wn = Counter()
        for t, c, b, a, a10 in self.wire:
            if not (s0 <= t < s1) or c not in ("ACT", "RD", "WR", "PRE", "REF"):
                continue
            if c == "PRE" and a10:
                wn[("PRE", -1, 0)] += 1
            else:
                wn[(c, b, a if c == "ACT" else 0)] += 1
        pk = Counter({k: v for k, v in pk.items() if k[0] != "REF"})
        wn = Counter({k: v for k, v in wn.items() if k[0] != "REF"})
        return [] if pk == wn else [f"pick stream != DFI pins: only picked "
                                    f"{dict(pk - wn)}, only on pins {dict(wn - pk)}"]

    def row_classes_pick(self, s0: int, s1: int, lag: int = 1) -> Dict[str, int]:
        """The row model at the PICK, for any traffic (reads and writes in
        flight). Every read joins its bank's queue `lag` cycles after it
        enters the store (watch_pick's entry event), when the record the pick
        core decodes first shows it: 1 on the per-bank FIFO store (HEAD_BYPASS
        registers an empty queue's new head at the queue-write edge: gabbro,
        granite), 2 on pumice's pooled CAM store with lagged head records (the
        CAM takes the entry at the insert edge, the records one edge later).
        Found by seed sweeps: timing a FIFO-store read from its AXI-plane push
        missed the store's AR hold (granite), and lag 1 on pumice let a WRA
        picked the cycle after an insert classify a read the core had not yet
        been shown. The queue is oldest first. Replaying the pick stream:
          RD   takes the read that issued when the pick names its slot (the
               record store: a row-hit lane may pass a GATED head, and the
               head keeps its own classification -- MC-043 r12, seed 27 /
               RANDOM_SEED 1796912824), else the oldest waiting read of the
               open row (the head, or a row-hit lookup past it); not yet
               classified -> hit
          ACT  of the head's row, head not classified -> empty
          PRE  (PREA: every open bank; a WRA: its bank) of an open row that is
               not the head's, head not classified -> conflict
        A read pushed before s0 still counts if its classification lands in
        the window, as the counters do."""
        open_row: Dict[int, Optional[int]] = {b: None for b in range(self.num_banks)}
        out = {"row_hit": 0, "row_empty": 0, "row_conflict": 0}
        q: Dict[int, deque] = defaultdict(deque)
        pushes = sorted(self.pushes, key=lambda p: p[0])
        pi = 0
        evs = sorted(self.picks, key=lambda e: e[0])
        for t, cmd, b, row, ap, rslot in evs:
            while pi < len(pushes) and pushes[pi][0] + lag <= t:
                _, pb, pr, ps = pushes[pi]
                q[pb].append({"row": pr, "done": False, "slot": ps})
                pi += 1
            inw = s0 <= t < s1
            if cmd == "RD":
                pick = None
                if rslot is not None:
                    # the read that issued (a lane may pass a gated head):
                    # its own classification, as the counters' per-slot bit
                    pick = next((e for e in q[b] if e["slot"] == rslot), None)
                    if pick is None:
                        self.slot_miss.append((t, b, rslot))
                if pick is None:
                    pick = next((e for e in q[b] if e["row"] == open_row[b]), None)
                if pick is None and q[b]:
                    pick = q[b][0]
                if pick is not None:
                    if not pick["done"] and inw:
                        out["row_hit"] += 1
                    q[b].remove(pick)
                if ap:
                    open_row[b] = None
                continue
            if cmd == "ACT":
                h = q[b][0] if q[b] else None
                if h is not None and not h["done"] and h["row"] == row:
                    h["done"] = True
                    out["row_empty"] += int(inw)
                    self.model_cls.append((t, b, "empty"))
                open_row[b] = row
                continue
            if cmd in ("PRE", "PREA") or (cmd == "WR" and ap):
                banks = range(self.num_banks) if cmd == "PREA" else [b]
                for bb in banks:
                    h = q[bb][0] if q[bb] else None
                    if (h is not None and not h["done"] and open_row[bb] is not None
                            and h["row"] != open_row[bb]):
                        h["done"] = True
                        out["row_conflict"] += int(inw)
                        self.model_cls.append((t, bb, "conflict"))
                    open_row[bb] = None
        return out

    def _pins(self):
        d, n = self.dfi, self.n
        bw = len(d["bank"]) // n
        aw = len(d["address"]) // n
        cs = int(d["cs_n"].value)
        if cs == (1 << n) - 1:
            return
        ras, cas, we = (int(d["ras_n"].value), int(d["cas_n"].value),
                        int(d["we_n"].value))
        bank, addr = int(d["bank"].value), int(d["address"].value)
        for p in range(n):
            if (cs >> p) & 1:
                continue
            name = _DECODE.get(((ras >> p) & 1, (cas >> p) & 1, (we >> p) & 1))
            if name is None:
                continue
            a = (addr >> (p * aw)) & ((1 << aw) - 1)
            self.wire.append((self.cycle, name,
                              (bank >> (p * bw)) & ((1 << bw) - 1),
                              a, (a >> 10) & 1))

    # ---- window bookkeeping -------------------------------------------------
    def quiet_around(self, s: int, span: int = 48) -> List[tuple]:
        """Wire commands within `span` cycles of a snap: a window edge the
        scheduler-to-pin latency could straddle. Must be empty."""
        return [w for w in self.wire if abs(w[0] - s) <= span
                and w[1] in ("ACT", "RD", "WR", "PRE")]

    def expected(self, s0: int, s1: int) -> Dict[str, int]:
        """What every counter must read for the window [s0, s1)."""
        inw = lambda t: s0 <= t < s1
        e = {k: 0 for k in PERF_REGS}
        e["cycles"] = s1 - s0
        for t, cmd, _b, _a, a10 in self.wire:
            if not inw(t):
                continue
            if cmd == "RD":
                e["cmd_rd"] += 1
                e["cmd_rda"] += a10
                e["cmd_pre"] += a10
            elif cmd == "WR":
                e["cmd_wr"] += 1
                e["cmd_wra"] += a10
                e["cmd_pre"] += a10
            elif cmd == "ACT":
                e["cmd_act"] += 1
            elif cmd == "PRE":
                e["cmd_pre"] += 1
        e["ar_stall"] = sum(1 for t in self.ar_stall if inw(t))
        e["rd_lat_cnt"] = sum(1 for t, _ in self.ar if inw(t))
        # pair each AR with its first R / RLAST: AXI keeps one id in order
        q_first, q_last = defaultdict(deque), defaultdict(deque)
        for t, i in self.ar:
            q_first[i].append(t)
            q_last[i].append(t)
        first = [(q_first[i].popleft(), t) for t, i in self.r_first]
        last = [(q_last[i].popleft(), t) for t, i in self.r_last]
        open_first = [(a, None) for q in q_first.values() for a in q]
        open_last = [(a, None) for q in q_last.values() for a in q]

        def area(pairs):
            # a read counts in cycle t for a < t <= r (r = None: still open)
            tot, delta = 0, defaultdict(int)
            for a, r in pairs:
                lo = max(a + 1, s0)
                hi = min(r if r is not None else s1 - 1, s1 - 1)
                if hi >= lo:
                    tot += hi - lo + 1
                delta[a + 1] += 1
                if r is not None:
                    delta[r + 1] -= 1
            return tot, delta

        e["rd_lat_sum"], _ = area(first + open_first)
        e["rdq_occ_sum"], dl = area(last + open_last)
        # max over t in [s0, s1) of occ(t) = sum of deltas at x <= t
        pts = sorted(dl)
        cand = [s0] + [t for t in pts if s0 < t < s1]
        occ, mx, k = 0, 0, 0
        for t in cand:
            while k < len(pts) and pts[k] <= t:
                occ += dl[pts[k]]
                k += 1
            mx = max(mx, occ)
        e["rdq_occ_max"] = mx
        e["_reads_first"] = len(first)
        return e

    def row_classes(self, reads: List[tuple], s0: int, s1: int) -> Dict[str, int]:
        """The row model, for SERIALIZED reads: reads = [(ar_cycle, bank, row)]
        or [(ar_cycle, bank, row, n_columns)] -- an AR that the controller
        splits into n DRAM reads of one row on one bank. One AR outstanding
        at a time. Replays the wire from the start to keep the open-row
        image; each waiting column, oldest first per bank, is classified by
        the first command that acts for it (module docstring)."""
        open_row: Dict[int, Optional[int]] = {b: None for b in range(self.num_banks)}
        out = {"row_hit": 0, "row_empty": 0, "row_conflict": 0}
        pend: Dict[int, deque] = defaultdict(deque)   # bank -> waiting columns
        rq = sorted(r for r in reads if s0 <= r[0] < s1)
        ri = 0
        for t, cmd, b, addr, a10 in sorted(self.wire, key=lambda w: w[0]):
            while ri < len(rq) and rq[ri][0] <= t:
                r = rq[ri]
                for _ in range(r[3] if len(r) > 3 else 1):
                    pend[r[1]].append({"row": r[2], "done": False})
                ri += 1
            closes = (cmd == "PRE") or (cmd == "WR" and a10)
            banks = range(self.num_banks) if (cmd == "PRE" and a10) else [b]
            for bb in banks:
                if not pend[bb]:
                    continue
                p = pend[bb][0]
                if cmd == "RD" and bb == b:
                    if not p["done"]:
                        out["row_hit"] += 1
                    pend[bb].popleft()
                elif p["done"]:
                    continue
                elif cmd == "ACT" and addr == p["row"]:
                    out["row_empty"] += 1
                    p["done"] = True
                elif closes and open_row[bb] is not None and open_row[bb] != p["row"]:
                    out["row_conflict"] += 1
                    p["done"] = True
            if cmd == "ACT":
                open_row[b] = addr
            elif cmd == "PRE":
                for bb in banks:
                    open_row[bb] = None
            elif cmd in ("RD", "WR") and a10:
                open_row[b] = None
        out["unclassified"] = sum(len(q) for q in pend.values()) + sum(
            (r[3] if len(r) > 3 else 1) for r in rq[ri:])
        return out


class CpuifCsr:
    """A PeakRDL passthrough cpuif (s_cpuif_*), addressed by register and
    field NAME through a generated *_regmap.py (top_block). For the product
    tops whose own test bench has no by-name helper."""

    def __init__(self, dut, clk, regmap_py: str):
        import importlib.util
        from TBClasses.apb.register_map import RegisterMap
        spec = importlib.util.spec_from_file_location("perf_regmap", regmap_py)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        self.dut, self.clk, self.regs, self._rm = dut, clk, mod.top_block, RegisterMap

    def addr(self, reg: str) -> int:
        return self._rm.reg_address(self.regs[reg])

    def default(self, reg: str) -> int:
        return self._rm.reg_default(self.regs[reg])

    def field(self, reg: str, name: str) -> Tuple[int, int]:
        off = str(self.regs[reg][name]["offset"])
        hi, lo = (int(x) for x in off.split(":")) if ":" in off else (int(off),) * 2
        return lo, hi - lo + 1

    async def _access(self, addr: int, wr: bool, data: int = 0) -> int:
        from cocotb.triggers import RisingEdge
        d = self.dut
        d.s_cpuif_addr.value = addr
        d.s_cpuif_wr_data.value = data
        d.s_cpuif_wr_biten.value = 0xFFFF_FFFF
        d.s_cpuif_req_is_wr.value = int(wr)
        d.s_cpuif_req.value = 1
        ack = d.s_cpuif_wr_ack if wr else d.s_cpuif_rd_ack
        err = d.s_cpuif_wr_err if wr else d.s_cpuif_rd_err
        val = None
        for _ in range(100):
            await RisingEdge(self.clk)
            if int(ack.value):
                if int(err.value):
                    raise AssertionError(f"CSR access 0x{addr:03X} returned an error")
                val = 0 if wr else int(d.s_cpuif_rd_data.value)
                break
        d.s_cpuif_req.value = 0
        d.s_cpuif_req_is_wr.value = 0
        await RisingEdge(self.clk)
        if val is None:
            raise AssertionError(f"CSR access 0x{addr:03X} never acked")
        return val

    async def read(self, reg: str) -> int:
        return await self._access(self.addr(reg), False)

    async def read_field(self, reg: str, name: str) -> int:
        lo, w = self.field(reg, name)
        return (await self.read(reg) >> lo) & ((1 << w) - 1)

    async def write(self, reg: str, **fields: int) -> int:
        """Named fields over the register's RESET value (not read-modify-write)."""
        word = self.default(reg)
        for name, val in fields.items():
            lo, w = self.field(reg, name)
            word = (word & ~(((1 << w) - 1) << lo)) | ((int(val) & ((1 << w) - 1)) << lo)
        await self._access(self.addr(reg), True, word)
        return word
