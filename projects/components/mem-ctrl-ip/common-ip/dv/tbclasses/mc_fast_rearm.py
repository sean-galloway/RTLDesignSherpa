# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""The fast-read release re-arm sweep (memory-controllers BUG-009), shared by
every controller's core bench.

The scheduler plane releases a command CMD_DELAY cycles after the pick (a
write's data must lead it); FAST_RD_RELEASE lets commands skip that while the
release is armed, and a write push disarms it. The sweep measures how soon it
re-arms behind a write phase, in the shape basalt TASK-005 found on gabbro:
single reads, open loop, a fixed AR period P.

Per period P:
  phase A  a write burst with the reads streaming from the same cycle, so the
           release must re-arm behind the last write;
  phase B  the same burst, a long idle (the release re-arms), then the reads.
Per phase: of the reads pushed after the last write push, the fraction
released fast, how many reads it took to re-arm, and AR-to-RD (the AR
handshake to the RD leaving the scheduler plane for the DFI), each read matched
to its RD by (bank, row, column).

The bench supplies the controller-specific parts (see `sweep`).
"""
from __future__ import annotations

import statistics
from typing import Awaitable, Callable, Dict, List, Optional, Tuple

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge
from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer

RD_OPS = (0x02, 0x03)      # OP_RD, OP_RDA (mc_common_pkg::dram_op_e)
WR_OPS = (0x04, 0x05)      # OP_WR, OP_WRA

Event = Tuple[str, int, object]


def _find(h, *paths):
    for p in paths:
        x = h
        try:
            for n in p.split("."):
                x = getattr(x, n)
            return x
        except AttributeError:
            continue
    return None


async def line_log(dut, sp, ev: List[Event]) -> None:
    """Per-cycle events on one counter: line pushes (op, zero-delay, address),
    pops to the DFI (op, address), and AR handshakes (address, sampled
    mid-cycle: after the rising edge the BFM has already dropped ARVALID)."""
    rel = getattr(sp, "u_cmd_release", sp)
    push = _find(rel, "w_cmd_push")
    fast = _find(rel, "w_fast_now")
    push_op = _find(rel, "push_op_i", "w_push_op")
    missing = [n for n, h in (("push", push), ("fast", fast), ("push_op", push_op)) if h is None]
    if missing:
        raise AttributeError(f"release-line signals not found: {missing}")
    cyc = 0
    while True:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        cyc += 1
        if int(push.value):
            ev.append(("PUSH", cyc, (int(push_op.value), int(fast.value),
                                     (int(sp.a_cmd_bank.value), int(sp.a_cmd_row.value),
                                      int(sp.a_cmd_col.value)))))
        if int(sp.cmd_valid_o.value) and int(sp.cmd_ready_i.value):
            ev.append(("POP", cyc, (int(sp.cmd_op_o.value),
                                    (int(sp.cmd_bank_o.value), int(sp.cmd_row_o.value),
                                     int(sp.cmd_col_o.value)))))
        await FallingEdge(dut.aclk)
        if int(dut.s_axi_arvalid.value) and int(dut.s_axi_arready.value):
            ev.append(("AR", cyc + 1, int(dut.s_axi_araddr.value)))


def phase_stats(ev: List[Event], c0: int, c1: int, n: int,
                addr_key: Callable[[int], Tuple[int, int, int]]) -> Dict:
    """Per read of the phase: AR handshake -> its RD push (fast or not) -> its
    RD pop to the DFI, matched by (bank, row, column)."""
    ars = [(c, addr_key(v)) for k, c, v in ev if k == "AR" and c0 <= c < c1]
    push_at: Dict = {}
    pop_at: Dict = {}
    for k, c, v in ev:
        if not (c0 <= c < c1):
            continue
        if k == "PUSH" and v[0] in RD_OPS:
            push_at.setdefault(v[2], (c, v[1]))
        elif k == "POP" and v[0] in RD_OPS:
            pop_at.setdefault(v[1], c)
    reads = [(ca, push_at[key], pop_at[key]) for ca, key in ars
             if key in push_at and key in pop_at][:n]
    m = len(reads)
    lat = [pc - ca for ca, _, pc in reads]
    fast = [f for _, (_, f), _ in reads]
    wr = [c for k, c, v in ev if k == "PUSH" and c0 <= c < c1 and v[0] in WR_OPS]
    w_last = max(wr, default=c0 - 1)
    after = [i for i in range(m) if reads[i][1][0] > w_last]
    first_fast = next((j for j, i in enumerate(after) if fast[i]), None)
    half = m // 2
    per = [b - a for (a, _), (b, _) in zip(ars, ars[1:])]
    return {
        "reads": m,
        "unmatched_ars": len(ars) - m,
        "writes": len(wr),
        "reads_after_writes": len(after),
        "fast_frac_after_writes": round(sum(fast[i] for i in after) / len(after), 3) if after else 0.0,
        "reads_to_rearm": first_fast,
        "ar_to_rd_med_after_writes": statistics.median([lat[i] for i in after]) if after else 0,
        "ar_period": statistics.median(per) if per else 0,
        "fast_frac_2nd_half": round(sum(fast[half:]) / (m - half), 3) if m - half else 0.0,
        "ar_to_rd_med_2nd_half": statistics.median(lat[half:]) if m - half else 0,
        "ar_to_rd": lat,
        "fast": fast,
    }


async def sweep(dut, *, sp, ar_channel, periods: List[int], n_reads: int,
                write_burst: Callable[[], Awaitable[None]],
                read_stream: Callable[[int], Awaitable[None]],
                addr_key: Callable[[int], Tuple[int, int, int]],
                idle_cycles: int = 400, log=None) -> Dict:
    """Run the A/B phases for every period.

    sp           the scheduler plane instance (u_sched_plane)
    ar_channel   the read master's AR channel (its randomizer paces the ARs)
    write_burst  a coroutine factory: the write phase (returns when its Bs are in)
    read_stream  a coroutine factory: read_stream(k) issues the k-th phase's
                 n_reads reads (distinct addresses per phase) and returns when
                 their data is in
    addr_key     AR address -> (bank, row, column) as the plane's command carries it
    """
    ev: List[Event] = []
    mon = cocotb.start_soon(line_log(dut, sp, ev))
    for _ in range(4):
        await RisingEdge(dut.aclk)

    def now() -> int:
        return max((c for _, c, _ in ev), default=0)

    out: Dict = {"periods": {}}
    k = 0
    for p in periods:
        res = {}
        for phase in ("A", "B"):
            c0 = now()
            if phase == "A":
                wtask = cocotb.start_soon(write_burst())
            else:
                await write_burst()
                for _ in range(idle_cycles):
                    await RisingEdge(dut.aclk)
                c0 = now()
            ar_channel.randomizer = FlexRandomizer({"valid_delay": ([(p - 1, p - 1)], [1])})
            await read_stream(k)
            if phase == "A":
                await wtask
            for _ in range(40):
                await RisingEdge(dut.aclk)
            res[phase] = phase_stats(ev, c0, now() + 1, n_reads, addr_key)
            k += 1
        out["periods"][p] = res
        if log is not None:
            a, b = res["A"], res["B"]
            log.info("FAST_REARM P=%d (AR period %s): behind writes %d reads, fast %.2f, re-arm after %s, "
                     "AR->RD %s | armed fast %.2f AR->RD %s", p, a["ar_period"], a["reads_after_writes"],
                     a["fast_frac_after_writes"], a["reads_to_rearm"], a["ar_to_rd_med_after_writes"],
                     b["fast_frac_2nd_half"], b["ar_to_rd_med_2nd_half"])
    ar_channel.randomizer = FlexRandomizer({"valid_delay": ([(0, 0)], [1])})
    assert not mon.done(), f"the line monitor stopped: {mon.exception() if mon.done() else ''}"
    mon.kill()
    rel = getattr(sp, "u_cmd_release", sp)
    smax = _find(rel, "g_cmd_delay.g_fast.r_smax")
    out["r_smax"] = int(smax.value) if smax is not None else None
    census: Dict[str, int] = {}
    for kind, _c, v in ev:
        key = kind if kind == "AR" else f"{kind}:{v[0]}"
        census[key] = census.get(key, 0) + 1
    out["event_census"] = census
    return out


def assert_rearm(out: Dict, pmin: int) -> None:
    """The span rule: from AR period pmin up, the release re-arms by the
    second read behind a write phase."""
    for p, res in out["periods"].items():
        if int(p) >= pmin:
            r = res["A"]["reads_to_rearm"]
            assert r is not None and r <= 1, (
                f"P={p}: the release did not re-arm behind the write phase (re-armed after {r} reads)")
