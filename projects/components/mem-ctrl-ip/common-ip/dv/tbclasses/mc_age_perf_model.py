# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""Reference model for mc_age_perf_counters (memory-controllers MC-058): the
per-bank FIFO store's pool-age counters behind PERF_CTRL.snap.

AgePerfModel  the block's contract, one step per clock: every counter adds its
              increment and saturates; a snap copies the live values to the
              shadows and restarts each live counter from that cycle's
              increment.
AgePerfProbe  the same model driven from a live mc_bank_fifo_store: the pops
              and the heads' age-0 flags sampled every cycle, delayed by the
              store's one event register, with the snap as the core sees it.
              Its shadow is what the PERF_AGE_* CSRs must read.
read_age_perf every PERF_AGE_* register, by name.
"""

from typing import Dict

import cocotb
from cocotb.triggers import FallingEdge

TOP32 = (1 << 32) - 1
# mc_age_perf_stat_t, MSB first: (field, width)
AGE_STAT = (("ret", 32), ("ret_ooo", 32), ("ret_none0", 32), ("ret_tie", 32), ("cyc_any0", 32),
            ("cyc_multi0", 32), ("ret_h2_0", 32), ("cyc_h2_0", 32), ("heads0_max", 8),
            ("wq_depth_max", 8), ("rq_depth_max", 8), ("wq_over", 32), ("rq_over", 32))
AGE_KEYS = tuple(k for k, _ in AGE_STAT)
AGE_REGS = {"ret": "PERF_AGE_RET", "ret_ooo": "PERF_AGE_RET_OOO",
            "ret_none0": "PERF_AGE_RET_NONE0",
            "ret_tie": "PERF_AGE_RET_TIE", "cyc_any0": "PERF_AGE_CYC_ANY0",
            "cyc_multi0": "PERF_AGE_CYC_MULTI0", "heads0_max": "PERF_AGE_HEADS0_MAX",
            "ret_h2_0": "PERF_AGE_RET_H2_0", "cyc_h2_0": "PERF_AGE_CYC_H2_0",
            "wq_depth_max": "PERF_QDEPTH_WR_MAX", "rq_depth_max": "PERF_QDEPTH_RD_MAX",
            "wq_over": "PERF_QDEPTH_WR_OVER", "rq_over": "PERF_QDEPTH_RD_OVER"}
_MAX_KEYS = ("heads0_max", "wq_depth_max", "rq_depth_max")


def unpack_age_stat(val: int) -> Dict[str, int]:
    """mc_age_perf_stat_t as a packed integer -> its fields."""
    out, pos = {}, sum(w for _, w in AGE_STAT)
    for k, w in AGE_STAT:
        pos -= w
        out[k] = (val >> pos) & ((1 << w) - 1)
    return out


class AgePerfModel:
    def __init__(self):
        self.live = {k: 0 for k in AGE_KEYS}
        self.shadow = {k: 0 for k in AGE_KEYS}
        self.snaps = 0
        self.wr_thresh = 8          # PERF_QDEPTH_CFG resets
        self.rd_thresh = 8

    def step(self, snap: int, ret: int, at0: int, heads0: int,
             rh2: int = 0, h2: int = 0, wqd: int = 0, rqd: int = 0,
             wpush: int = 0, wpd: int = 0, rpush: int = 0, rpd: int = 0) -> None:
        """rh2: the retired queue's second record was at age 0; h2: any second
        record at age 0."""
        # a head not at age 0: out of order only if ANOTHER head was at age 0;
        # with none flagged (the registered strobe has not stepped yet) the
        # pick had no age class to honour
        inc = {"ret": int(ret), "ret_ooo": int(ret and not at0 and heads0 > 0),
               "ret_none0": int(ret and heads0 == 0),
               "ret_tie": int(ret and at0 and heads0 > 1),
               "cyc_any0": int(heads0 > 0), "cyc_multi0": int(heads0 > 1),
               "ret_h2_0": int(ret and rh2), "cyc_h2_0": int(h2),
               # a push into a queue already at or over the depth under test
               "wq_over": int(wpush and wpd >= self.wr_thresh),
               "rq_over": int(rpush and rpd >= self.rd_thresh)}
        if snap:
            self.shadow = dict(self.live)
            self.snaps += 1
        base = {k: (0 if snap else v) for k, v in self.live.items()}
        for k, i in inc.items():
            self.live[k] = min(TOP32, base[k] + i)
        self.live["heads0_max"] = max(base["heads0_max"], heads0)
        self.live["wq_depth_max"] = max(base["wq_depth_max"], wqd)
        self.live["rq_depth_max"] = max(base["rq_depth_max"], rqd)


class AgePerfProbe:
    """clk    the controller clock
    store  the mc_bank_fifo_store instance (w_wq_pop / w_rq_pop / w_wq_thr /
           w_rq_thr, one bit per bank)
    snap   the snap pulse handle as the counter block sees it"""

    def __init__(self, clk, store, snap, wr_thresh=None, rd_thresh=None):
        """wr_thresh / rd_thresh: the counter block's threshold inputs
        (handles), sampled every cycle; None keeps the reset value 8."""
        self.model = AgePerfModel()
        self._thr = (wr_thresh, rd_thresh)
        self.samples = 0
        self.max_pops = 0
        cocotb.start_soon(self._run(clk, store, snap))

    async def _run(self, clk, store, snap):
        reg = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)   # the store's event register
        nb = len(store.r_wq_cnt)
        while True:
            # mid-cycle: the values the next rising edge takes
            await FallingEdge(clk)
            if self._thr[0] is not None:
                self.model.wr_thresh = int(self._thr[0].value)
                self.model.rd_thresh = int(self._thr[1].value)
            self.model.step(int(snap.value), *reg)
            wpop, rpop = int(store.w_wq_pop.value), int(store.w_rq_pop.value)
            wthr, rthr = int(store.w_wq_thr.value), int(store.w_rq_thr.value)
            # the second records' age-0 flags (head2, first peek position)
            wh2, rh2 = int(store.w_ev_wh2.value), int(store.w_ev_rh2.value)
            self.max_pops = max(self.max_pops, bin(wpop).count("1") + bin(rpop).count("1"))
            reg = (int(bool(wpop | rpop)), int(bool((wpop & wthr) | (rpop & rthr))),
                   bin(wthr).count("1") + bin(rthr).count("1"),
                   int(bool((wpop & wh2) | (rpop & rh2))), int(bool(wh2 | rh2)))
            # queue depth: the deepest queue per direction, and the pushed
            # queue's occupancy before the push
            wc = [int(store.r_wq_cnt[b].value) for b in range(nb)]
            rc = [int(store.r_rq_cnt[b].value) for b in range(nb)]
            wpu, rpu = int(store.w_wq_push.value), int(store.w_rq_push.value)
            wpd = max([wc[b] for b in range(nb) if (wpu >> b) & 1], default=0)
            rpd = max([rc[b] for b in range(nb) if (rpu >> b) & 1], default=0)
            reg = reg + (max(wc), max(rc), int(bool(wpu)), wpd, int(bool(rpu)), rpd)
            self.samples += 1


async def read_age_perf(csr) -> Dict[str, int]:
    """Every PERF_AGE_* counter, by register name."""
    return {k: await csr.read_field(reg, "VAL") for k, reg in AGE_REGS.items()}
