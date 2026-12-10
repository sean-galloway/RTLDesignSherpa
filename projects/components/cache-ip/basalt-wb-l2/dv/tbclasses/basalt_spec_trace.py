# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Speculative-read trace for basalt (basalt TASK-006, the cost side).

A passive observer on basalt_top. For every whole-line (LINE class) read
lookup it records the verdict (hit, miss, or wait for an owner / MSHR) and
whether the stale-data gate was open at that lookup's pick, two cycles
earlier: no victim entry busy and no memory write outstanding. A speculative
memory AR issued at the pick is only safe to adopt through that gate. It also
records whether an MSHR was free at the pick (a lookup that finds every MSHR
busy waits and is picked again, so a read sent for it would be wasted), and
splits the waits into MSHR full and the rest (an owner of the line, T5).

At the end it scores speculation policies against the recorded sequence. A
policy decides at each pick whether to send the line's AR early. A miss it
covers is a useful read; a hit, or a lookup that waits, is a wasted line
read. Only LINE class reads are candidates: PART and end-point reads pass
through to memory, and a Device read must never be speculated.

It checks nothing and changes nothing; it logs and returns the scores. In a
SPEC_EN build it also counts what the hardware did: speculative ARs (an MSHR
reserved, r_m_sp rising), the drops among them (r_m_drop rising) and the
adopted ones whose burst was skipped for a victim job (r_m_skip rising).
"""
from collections import deque
from dataclasses import dataclass

import cocotb
from cocotb.triggers import RisingEdge

K_RT = 0                 # basalt_ctrl lk_t: the read table's lookup kind
CL_LINE = 0              # basalt_pkg BASALT_CL_LINE
PICK_TO_VERDICT = 2      # pick, compare, verdict (basalt_ctrl r_lk_b, r_lk_c)


@dataclass(frozen=True)
class Lookup:
    cycle: int
    line: int
    verdict: str          # 'hit' | 'miss' | 'wait_mshr' | 'wait_other'
    gate_open: bool       # at the pick: no victim busy, no memory write outstanding
    mshr_free: bool       # at the pick: at least one MSHR not busy


def _policies():
    """name -> (decide(history) -> bool), history = verdicts so far ('hit'/'miss')."""
    def last_k(k):
        return lambda h: 'miss' in h[-k:]

    def sat2(h):
        c = 2
        for v in h:
            c = min(3, c + 1) if v == 'miss' else max(0, c - 1)
        return c >= 2

    return {
        'always': lambda h: True,
        'last1': last_k(1),
        'any_of_last4': last_k(4),
        'sat2': sat2,
    }


class BasaltSpecTrace:
    """Start with start(); read the scores with summary()."""

    def __init__(self, l2, clk, log):
        self.l2, self.clk, self.log = l2, clk, log
        self.lookups = []
        self._cycle = 0
        self.hw_spec = 0
        self.hw_drop = 0
        self.hw_skip = 0

    def start(self):
        cocotb.start_soon(self._run())

    async def _run(self):
        u = self.l2.u_ctrl
        gates = deque(maxlen=PICK_TO_VERDICT + 1)
        frees = deque(maxlen=PICK_TO_VERDICT + 1)
        m_all = (1 << len(u.r_m_busy)) - 1
        mem_wr_out = 0
        sp_prev = drop_prev = skip_prev = 0
        while True:
            await RisingEdge(self.clk)
            self._cycle += 1
            sp, drop, skip = int(u.r_m_sp.value), int(u.r_m_drop.value), int(u.r_m_skip.value)
            self.hw_spec += bin(sp & ~sp_prev).count('1')
            self.hw_drop += bin(drop & ~drop_prev).count('1')
            self.hw_skip += bin(skip & ~skip_prev).count('1')
            sp_prev, drop_prev, skip_prev = sp, drop, skip
            l2 = self.l2
            if int(l2.m_axi_awvalid.value) and int(l2.m_axi_awready.value):
                mem_wr_out += 1
            if int(l2.m_axi_bvalid.value) and int(l2.m_axi_bready.value):
                mem_wr_out -= 1
            gates.append(int(l2.vic_busy.value) == 0 and mem_wr_out == 0)
            frees.append(int(u.r_m_busy.value) != m_all)
            if not (int(u.r_lk_c.value) and int(u.r_lk_kind.value) == K_RT):
                continue
            if int(u.r_c_cls.value) != CL_LINE:
                continue
            if int(l2.ev_rd_hit.value):
                verdict = 'hit'
            elif int(l2.ev_rd_miss.value):
                verdict = 'miss'
            elif int(l2.ev_mshr_full.value):
                verdict = 'wait_mshr'
            else:
                verdict = 'wait_other'
            full = len(gates) == gates.maxlen
            self.lookups.append(Lookup(self._cycle, int(l2.ev_line.value), verdict,
                                       gates[0] if full else False,
                                       frees[0] if full else False))

    def summary(self) -> dict:
        lk = self.lookups
        misses = sum(1 for x in lk if x.verdict == 'miss')
        res = {
            'lookups': len(lk),
            'hits': sum(1 for x in lk if x.verdict == 'hit'),
            'misses': misses,
            'wait_mshr': sum(1 for x in lk if x.verdict == 'wait_mshr'),
            'wait_other': sum(1 for x in lk if x.verdict == 'wait_other'),
            'misses_gate_open': sum(1 for x in lk if x.verdict == 'miss' and x.gate_open),
            'hw_spec': self.hw_spec, 'hw_drop': self.hw_drop, 'hw_skip': self.hw_skip,
            'policies': {},
        }
        for name, decide in _policies().items():
            for gated, mfree in ((False, False), (True, False), (True, True)):
                hist, useful, wasted = [], 0, 0
                for x in lk:
                    ok = (x.gate_open or not gated) and (x.mshr_free or not mfree)
                    if decide(hist) and ok:
                        if x.verdict == 'miss':
                            useful += 1
                        else:
                            wasted += 1
                    if x.verdict in ('hit', 'miss'):
                        hist.append(x.verdict)
                tag = name + ('+gate' if gated else '') + ('+mshr' if mfree else '')
                res['policies'][tag] = {
                    'useful': useful, 'wasted': wasted,
                    'coverage': round(useful / misses, 3) if misses else None,
                    'waste_per_lookup': round(wasted / len(lk), 3) if lk else None,
                }
        return res

    def log_summary(self) -> dict:
        s = self.summary()
        self.log.info("SPEC lookups %d: hit %d miss %d wait (MSHR full) %d wait (other) %d; "
                      "misses with the gate open %d"
                      % (s['lookups'], s['hits'], s['misses'], s['wait_mshr'], s['wait_other'],
                         s['misses_gate_open']))
        if s['hw_spec']:
            used = s['hw_spec'] - s['hw_drop'] - s['hw_skip']
            self.log.info("SPEC hardware: %d speculative ARs, %d dropped, %d skipped (victim "
                          "job), %d used (%.3f of the misses)"
                          % (s['hw_spec'], s['hw_drop'], s['hw_skip'], used,
                             used / s['misses'] if s['misses'] else 0.0))
        for name, p in s['policies'].items():
            self.log.info("SPEC policy %-23s useful %6d wasted %6d coverage %s waste/lookup %s"
                          % (name, p['useful'], p['wasted'], p['coverage'], p['waste_per_lookup']))
        return s
