# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""gabbro's PERF_* counters (mc_perf_counters), read by name through the regmap.

The controller keeps live counters; a write to PERF_CTRL.snap copies them into
read-only shadows and clears them in one cycle. A measurement window is
therefore: snap (discard what it returns), run, snap, read. The char flow
opens a window where pumice_char clears the harness timer (timer_clear) and
closes it where it reads the timer back (timer), so each window is one timed
phase of one cell -- the same window the cell's MB/s is computed over, plus
the few UART transactions on either side (idle cycles: they add to `cycles`
and nothing else).

Bitstreams without the counters (GABBRO_PERF_CNT 0, PERF_INFO.built 0) or with
a regmap that predates them: every call is a no-op, so the same host runs
against both.

The same code runs on the board (UART) and in the cocotb UART harness.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional

#: counter -> (low register, high register or None); every field is VAL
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

#: the CSV / print columns, raw then derived
RAW_COLS = tuple(PERF_REGS)

# The store's pool-age and bank-queue-depth counters (mc_age_perf_counters;
# memory-controllers MC-058, on gabbro since 2026-12-26). They ride the same
# snap. A bitstream older than the port has none of these registers: read_all
# leaves the columns out and the CSV cells stay empty.
AGE_REGS = {
    "age_ret": "PERF_AGE_RET", "age_ret_ooo": "PERF_AGE_RET_OOO",
    "age_ret_none0": "PERF_AGE_RET_NONE0", "age_ret_tie": "PERF_AGE_RET_TIE",
    "age_cyc_any0": "PERF_AGE_CYC_ANY0", "age_cyc_multi0": "PERF_AGE_CYC_MULTI0",
    "age_heads0_max": "PERF_AGE_HEADS0_MAX",
    "age_ret_h2_0": "PERF_AGE_RET_H2_0", "age_cyc_h2_0": "PERF_AGE_CYC_H2_0",
    "age_wq_depth_max": "PERF_QDEPTH_WR_MAX", "age_rq_depth_max": "PERF_QDEPTH_RD_MAX",
    "age_wq_over": "PERF_QDEPTH_WR_OVER", "age_rq_over": "PERF_QDEPTH_RD_OVER",
}
AGE_COLS = (*AGE_REGS, "age_wq_thresh", "age_rq_thresh")
DERIVED_COLS = ("row_hit_pct", "row_empty_pct", "row_conflict_pct",
                "rd_lat_avg_cyc", "rdq_depth_avg", "act_per_col",
                "mix_rd_pct", "mix_wr_pct", "mix_act_pct", "mix_pre_pct")


def built(ctrl) -> bool:
    """True when this bitstream carries the counters."""
    return ctrl.has("PERF_INFO") and ctrl.field("PERF_INFO", "built") == 1


def snap(ctrl) -> None:
    ctrl.write("PERF_CTRL", snap=1)


def read_all(ctrl) -> Dict[str, int]:
    out = {}
    for k, (lo, hi) in PERF_REGS.items():
        v = ctrl.field(lo, "VAL")
        if hi:
            v |= ctrl.field(hi, "VAL") << 32
        out[k] = v
    if ctrl.has("PERF_QDEPTH_CFG"):
        for k, reg in AGE_REGS.items():
            out[k] = ctrl.field(reg, "VAL")
        out["age_wq_thresh"] = ctrl.field("PERF_QDEPTH_CFG", "wr_thresh")
        out["age_rq_thresh"] = ctrl.field("PERF_QDEPTH_CFG", "rd_thresh")
    return out


def derived(c: Dict[str, int], span: Optional[int] = None) -> Dict[str, Optional[float]]:
    """Row-hit / empty / conflict % (None on a window with no read: N/A),
    mean read latency (cycles, AR to first R; None with no AR), mean
    read-queue depth (bursts outstanding) over `span` -- the phase's timed
    engine span (the cell's wr_cycles / rd_cycles), NOT the snap window,
    which also holds the idle UART cycles on either side (None without a
    span), command mix."""
    def pct(n: int, d: int) -> Optional[float]:
        return 100.0 * n / d if d else None
    rows = c["row_hit"] + c["row_empty"] + c["row_conflict"]
    cols = c["cmd_rd"] + c["cmd_wr"]
    cmds = cols + c["cmd_act"] + c["cmd_pre"]
    return {
        "row_hit_pct": pct(c["row_hit"], rows),
        "row_empty_pct": pct(c["row_empty"], rows),
        "row_conflict_pct": pct(c["row_conflict"], rows),
        "rd_lat_avg_cyc": c["rd_lat_sum"] / c["rd_lat_cnt"] if c["rd_lat_cnt"] else None,
        # the occupancy sum is all in the engine span (nothing is outstanding
        # in the idle UART cycles around it), so this is the span's mean depth
        "rdq_depth_avg": c["rdq_occ_sum"] / span if span else None,
        "act_per_col": c["cmd_act"] / cols if cols else 0.0,
        "mix_rd_pct": pct(c["cmd_rd"], cmds),
        "mix_wr_pct": pct(c["cmd_wr"], cmds),
        "mix_act_pct": pct(c["cmd_act"], cmds),
        "mix_pre_pct": pct(c["cmd_pre"], cmds),
    }


def fmt(v: Optional[float], spec: str = ".1f") -> str:
    """A derived figure for print / CSV: N/A when undefined."""
    return "N/A" if v is None else format(v, spec)


@dataclass
class PerfWindow:
    """One snapped window: which cell, which timed phase, the counters."""
    cell: int
    phase: str
    counters: Dict[str, int]
    derived: Dict[str, Optional[float]] = field(default_factory=dict)


class PerfTracker:
    """The per-cell window bookkeeping the char driver delegates to.

    open()  at the harness timer clear: snap, discard
    close() at the harness timer read:  snap, read, record under (cell, phase)
    The cell index comes from pumice_char.run_matrix's progress callback (one
    call per cell, in record order); the phase from which engine start ran.
    """

    def __init__(self, ctrl, enable: Optional[bool] = None):
        self.ctrl = ctrl
        self._enable = enable
        self.cell = 0
        self.phase = "?"
        self.windows: List[PerfWindow] = []
        self._open = False

    @property
    def enabled(self) -> bool:
        if self._enable is None:
            self._enable = built(self.ctrl)
        return self._enable

    def open(self) -> None:
        if self.enabled:
            snap(self.ctrl)
            self._open = True

    def close(self) -> Optional[PerfWindow]:
        if not (self.enabled and self._open):
            return None
        snap(self.ctrl)
        c = read_all(self.ctrl)
        w = PerfWindow(self.cell, self.phase, c, derived(c))   # span: attach_perf
        self.windows.append(w)
        self._open = False
        return w

    def by_cell(self) -> Dict[int, List[PerfWindow]]:
        out: Dict[int, List[PerfWindow]] = {}
        for w in self.windows:
            out.setdefault(w.cell, []).append(w)
        return out


def describe(w: PerfWindow) -> str:
    c, d = w.counters, w.derived
    return (f"{w.phase}: RD {c['cmd_rd']} (RDA {c['cmd_rda']}) WR {c['cmd_wr']} "
            f"(WRA {c['cmd_wra']}) ACT {c['cmd_act']} PRE {c['cmd_pre']}; rows "
            f"hit {fmt(d['row_hit_pct'])}% empty {fmt(d['row_empty_pct'])}% conflict "
            f"{fmt(d['row_conflict_pct'])}%; rd lat {fmt(d['rd_lat_avg_cyc'])} cyc; "
            f"q {fmt(d['rdq_depth_avg'], '.2f')} over the engine span (max "
            f"{c['rdq_occ_max']}); AR stall {c['ar_stall']}; {c['cycles']} cycles "
            f"in the snap window")
