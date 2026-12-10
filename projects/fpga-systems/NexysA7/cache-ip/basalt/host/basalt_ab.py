"""One rig (b) row, with and without basalt: granite's engines on granite.

A row is a region (lines x 64 B, line-aligned 8-beat bursts, the shape basalt
allocates), a read depth (the read engine's max outstanding), an AXI ID mode
and a seed. The ID mode matters to basalt: its read table holds one read per
ID (MAS 2.1), so on a FIXED ID it serves the engine's reads one at a time
while granite pipelines them in order; COUNTER gives each burst its own ID,
the way onyx presents its slots. Each
side runs the same three passes from the same state:

  wr   the write engine writes the region (LFSR data from the seed);
  rd1  the read engine reads it back and checks the CRC;
  rd2  the same read again (in basalt: the lines that stayed resident hit).

basalt's side starts with its counters cleared and ends with a flush: a read
pass with AxCACHE forced to Device, which evicts every line basalt holds (a
dirty one drains to granite) and reads granite's copy -- so its CRC checks
that the drained data is right -- after which the bypass is selected again
and granite holds every byte. The bypass side then runs from that state.
Every pass, the flush included, runs on the row's ID mode.

What a pass is judged by. A write pass: every BRESP OKAY (chargen
ERRORS.wr_bresp_error 0). A read pass, by the row's ID mode:

  fixed    the read CRC (LFSR data). AXI orders one ID's reads, so the
           beats arrive in the writer's order and the arrival-order CRC
           (since memory-controllers ISSUE-011, 2026-12-05) is the writer's.
  counter  the per-beat compare in address-hash mode, 0 beats mismatched
           and no stray. basalt may return reads on different IDs out of
           order, as AXI allows, and on a flush it does almost always: the
           Device reads serialize through its read slot and its read table
           picks the lowest eligible entry, so a read that lands in a freed
           low entry overtakes older ones (basalt MAS 2.2). An arrival-order
           CRC cannot judge such a pass (the engine reports it invalid, rtl/amba
           BUG-043), so these rows write and read the address hash, whose
           per-beat expected word the read engine takes from the beat's own
           burst, found by RID. Until BUG-043's fix the engine tied R bursts
           to ARs by ordinal in hash mode too: on 16k_d8_counter 248 of 256
           flush bursts came back ahead of an older AR and 1,984 correct
           beats counted as wrong (basalt BUG-001).

The engines' sticky any-error latch is not what ends a wait: a read pass's
latch would fail the next write.

Per pass: the active cycles (first to last beat of the pass's direction, from
granite's harness timer), the exact mean / min / max read latency (AR to first
R, the read histogram), and the controller port's AR / AW counts. basalt's
side adds its sixteen counters, snapshotted after rd2 and after the flush.

When the driver keeps controller performance windows (GabbroCharDriver.perf:
gabbro's PERF_* counters, opened at timer_clear and closed at timer, so the
window is the pass), each pass also records that window's raw counters as
"mc_perf": commands, row hit / empty / conflict per read, AR stall, read
queue occupancy, read latency. A driver or bitstream without them records
nothing.

basalt's MonBus observer (USE_MONITOR=1) runs on basalt's side: when a
BasaltMon is passed, the tally window opens with basalt's counters (after the
side's selection) and closes, frozen, beside each counter snapshot -- after
rd2 and after the flush -- as "l2_mon": the bins per class, the drop report,
UNEXPECTED, the observer's drop count and the classes that were open. A row
fails if UNEXPECTED is not 0 (a key the profile does not bin).

Runs unchanged against the board and the cocotb sim (any bridge underneath).
"""

from __future__ import annotations

from typing import Dict, Optional

import ddr2_char as dc
import pumice_master as pm
from basalt_client import BasaltClient, CACHE_DEVICE, CACHE_WB_ALLOC
from basalt_mon import BasaltMon

LINE = 64


ID_MODES = {"fixed": dc.ID_MODE_FIXED, "counter": dc.ID_MODE_COUNTER}


def hash_seeds(seed: int) -> Dict[str, int]:
    """The address-hash seeds a row's writer and readers share (derived
    from the row seed, so a row is reproducible from its seed alone)."""
    return {"hash_seed0": seed & 0xFFFFFFFF,
            "hash_seed1": (seed ^ 0x9E3779B9) & 0xFFFFFFFF,
            "hash_seed2": (seed * 0x85EBCA6B + 1) & 0xFFFFFFFF}


def _pass(drv, kind: str, *, base: int, lines: int, seed: int, depth: int,
          timeout_s: float, id_mode: int = dc.ID_MODE_FIXED) -> Dict[str, object]:
    drv.clear_stats()
    drv.timer_clear()
    prog = drv.program_wr_engine if kind == "wr" else drv.program_rd_engine
    # several IDs: the address hash, order-free (see the module docstring)
    hashed = id_mode != dc.ID_MODE_FIXED
    prog(start_addr=base, burst_len=8, txn_count=lines, stride_0=LINE,
         lfsr_seed=seed, axi_size=dc.AXI_SIZE_8, max_outstanding=depth, id_mode=id_mode,
         data_mode=hashed, **(hash_seeds(seed) if hashed else {}))
    (drv.start_wr if kind == "wr" else drv.start_rd)()
    if not pm.wait_engine(drv, kind, timeout_s=timeout_s, ignore_error=True):
        raise RuntimeError(f"{kind} engine did not finish")
    perf = getattr(drv, "perf", None)       # the controller's PERF_* windows, if any
    n_win = len(perf.windows) if perf is not None else 0
    t = drv.timer()
    first, last = (t.w_first, t.w_last) if kind == "wr" else (t.r_first, t.r_last)
    out: Dict[str, object] = {"cycles": (last - first + 1) if last >= first else None}
    if perf is not None and len(perf.windows) > n_win:
        out["mc_perf"] = dict(perf.windows[-1].counters)
    if kind == "wr":
        out["bresp_ok"] = drv.chargen.field("ERRORS", "wr_bresp_error",
                                            drv.chargen.read("ERRORS")) == 0
    if kind == "rd":
        mism = drv.beats_mismatched()
        out["beats_mismatched"] = mism
        out["check"] = "hash" if hashed else "crc"
        if hashed:
            stray = drv.stray_beats()
            out["stray_beats"] = stray
            out["data_ok"] = (mism == 0) and (stray == 0)
        else:
            exp, act, match, valid = drv.crc()
            out["crc"] = f"0x{act:X}"
            out["data_ok"] = bool(match and valid)
        st = drv.perf_hist_stats(dc.HIST_BUS_RD, dc.HIST_METRIC_0)
        out.update(dc.lat_fields("rd", st))
    return out


def run_side(drv, client: BasaltClient, *, l2: bool, base: int, lines: int,
             seed: int, depth: int, timeout_s: float = 120.0,
             id_mode: int = dc.ID_MODE_FIXED,
             mon: Optional[BasaltMon] = None) -> Dict[str, object]:
    side: Dict[str, object] = {"l2": l2}
    client.set_cache(CACHE_WB_ALLOC)
    client.set_l2(l2)
    client.clear()
    if l2 and mon is not None:
        mon.start_window()
    for name, kind in (("wr", "wr"), ("rd1", "rd"), ("rd2", "rd")):
        before = client.mem_counts()
        p = _pass(drv, kind, base=base, lines=lines, seed=seed, depth=depth,
                  timeout_s=timeout_s, id_mode=id_mode)
        after = client.mem_counts()
        p["mem_rd"] = after["rd"] - before["rd"]
        p["mem_wr"] = after["wr"] - before["wr"]
        side[name] = p
    if l2:
        side["l2_counters"] = client.counters()
        if mon is not None:
            side["l2_mon"] = mon.snapshot()
        client.clear()
        client.set_cache(CACHE_DEVICE)
        flush = _pass(drv, "rd", base=base, lines=lines, seed=seed, depth=depth,
                      timeout_s=timeout_s, id_mode=id_mode)
        flush["l2_counters"] = client.counters()
        if mon is not None:
            flush["l2_mon"] = mon.snapshot()
        side["flush"] = flush
        client.set_cache(CACHE_WB_ALLOC)
        client.set_l2(False)
    return side


def run_row(drv, client: BasaltClient, *, name: str, base: int, lines: int,
            seed: int, depth: int, timeout_s: float = 120.0,
            id_mode: str = "fixed", order=("l2", "bypass"),
            mon: Optional[BasaltMon] = None) -> Dict[str, object]:
    row: Dict[str, object] = {"row": name, "base": f"0x{base:08X}", "lines": lines,
                              "bytes": lines * LINE, "depth": depth, "id_mode": id_mode,
                              "seed": f"0x{seed:08X}"}
    for side in order:
        row[side] = run_side(drv, client, l2=(side == "l2"), base=base, lines=lines,
                             seed=seed, depth=depth, timeout_s=timeout_s,
                             id_mode=ID_MODES[id_mode], mon=mon)
    if mon is not None:
        row["mon_classes"] = mon.classes_open()
    return row


def row_failures(row: Dict[str, object]) -> list:
    """Every check a row must pass: each read pass's data check (the
    flush's included; the CRC on one ID, the per-beat hash compare on
    several), and basalt's victim errors 0."""
    bad = []
    for side in ("l2", "bypass"):
        s: Optional[dict] = row.get(side)  # type: ignore[assignment]
        if not s:
            continue
        for p in ("rd1", "rd2", "flush"):
            if p in s and not s[p]["data_ok"]:
                what = ("CRC" if s[p]["check"] == "crc"
                        else f"{s[p]['beats_mismatched']} beats mismatched, "
                             f"{s[p].get('stray_beats', 0)} stray")
                bad.append(f"{side}.{p} {what}")
        if "wr" in s and not s["wr"]["bresp_ok"]:
            bad.append(f"{side}.wr BRESP error")
        for snap in ("l2_counters",):
            if snap in s and s[snap]["vict_err"]:
                bad.append(f"{side} vict_err {s[snap]['vict_err']}")
        if "flush" in s and s["flush"]["l2_counters"]["vict_err"]:
            bad.append(f"{side} flush vict_err")
        for where, snap in (("rd2", s.get("l2_mon")),
                            ("flush", s.get("flush", {}).get("l2_mon"))):
            if snap and snap["bins"]["unexpected"]:
                bad.append(f"{side}.{where} tally UNEXPECTED {snap['bins']['unexpected']}")
    return bad
