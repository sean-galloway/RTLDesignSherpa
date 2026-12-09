# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""onyx's pair rig with basalt on onyx's memory port (basalt TASK-001 step 5).

The rig is onyx's (two jet_prime caches, onyx_ccu, the shared sdpram) with
``L2_SEL = 1``: basalt_top sits between onyx's memory port and the sdpram.
Every scoreboard of OnyxPairRigTB runs unchanged -- the two-cache lockstep
model, the ACE compliance scoring, onyx's observer and counters.

The one thing that cannot stay unchanged is the TB's view of memory behind
the bus. The jet-prime pair-rig TB reads and writes the sdpram directly
(initial content, each drain's payload, scenario (a)'s poisoned line, the
quiescent audit), which assumes the sdpram is memory's point of coherence.
With basalt below onyx that point moves into basalt: a written line can sit
dirty in basalt's array or in a victim entry. So this class overrides the
two backdoor methods to see memory as the bus would:

- peek: a valid way in basalt's tag array; else a victim entry holding the
  line (its RAM once copied, the array before); else the sdpram. basalt's
  Micro Architect rules (T5, proven in step 4) keep the first two exclusive.
- poke: the sdpram, and any copy basalt holds (once its reset sweep is
  done; before that it holds nothing).

The basalt counters are read at the end and reported, so a cell shows how
much traffic basalt actually served.
"""
import os

from cocotb.triggers import RisingEdge

from projects.components.cache_ip.onyx_ace_ccu.dv.tbclasses.onyx_pair_rig_tb import (
    OnyxPairRigTB,
)

from .basalt_spec_trace import BasaltSpecTrace

BASALT_LINE = 64
BASALT_BEATS = 8          # 64-byte lines on a 64-bit bus (HAS Table 5.1)
BASALT_LINE_W = 26        # ADDR_WIDTH 32 - 6
BASALT_CNT = ('rd_hit', 'rd_miss', 'wr_alloc', 'wr_hit', 'wr_merge', 'pass_rd',
              'pass_wr', 'evict_dev', 'mem_rd', 'mem_wr', 'mshr_full', 'vict_full',
              'repl_fallback', 'vict_err')


class BasaltOnyxRigTB(OnyxPairRigTB):

    def __init__(self, dut, **kwargs):
        super().__init__(dut, **kwargs)
        self.l2_kb = int(os.environ['L2_CACHE_KB'])
        self.l2_ways = int(os.environ['L2_WAYS'])
        self.l2_victim = int(os.environ['L2_VICTIM'])
        self.l2_sets = self.l2_kb * 1024 // (BASALT_LINE * self.l2_ways)
        self.l2_set_w = (self.l2_sets - 1).bit_length()
        self.l2_tag_w = BASALT_LINE_W - self.l2_set_w
        self.l2 = dut.g_l2.u_l2
        self.l2_peeks = {'array': 0, 'victim': 0, 'memory': 0}
        self.l2_cnt = {}
        self.l2_spec = BasaltSpecTrace(self.l2, dut.clk, self.log)
        self.l2_spec_scores = {}

    # ------------------------------------------------------------------
    # basalt's state, read through the hierarchy
    # ------------------------------------------------------------------
    def _l2_live(self):
        return int(self.l2.u_ctrl.r_init_done.value) == 1

    def _l2_addr(self, line):
        ln = self._base_of(line) // BASALT_LINE
        return ln, ln % self.l2_sets, ln // self.l2_sets

    def _l2_way_of(self, line):
        """The way of basalt's tag array holding the line, or None."""
        _, s, tag = self._l2_addr(line)
        for w in range(self.l2_ways):
            ent = int(self.l2.u_tags.gen_way[w].mem[s].value)
            if (ent >> (self.l2_tag_w + 1)) & 1 and (ent & ((1 << self.l2_tag_w) - 1)) == tag:
                return w
        return None

    def _l2_victim_of(self, line):
        """The victim entry holding the line, or None."""
        ln, _, _ = self._l2_addr(line)
        busy = int(self.l2.u_victim.r_busy.value)
        for v in range(self.l2_victim):
            if (busy >> v) & 1 and int(self.l2.u_victim.r_line[v].value) == ln:
                return v
        return None

    def _l2_array_cells(self, s, w):
        mem = self.l2.u_data.g_way[w].mem
        return [mem[s * BASALT_BEATS + b] for b in range(BASALT_BEATS)]

    def _l2_vram_cells(self, v):
        vram = self.l2.u_victim.vram
        return [vram[v * BASALT_BEATS + b] for b in range(BASALT_BEATS)]

    @staticmethod
    def _cells_bytes(cells):
        out = bytearray()
        for c in cells:
            out += int(c.value).to_bytes(8, 'little')
        return bytes(out)

    def _cells_write(self, cells, data):
        for b, c in enumerate(cells):
            c.value = int.from_bytes(bytes(data[8 * b:8 * b + 8]), 'little')

    # ------------------------------------------------------------------
    # the backdoor, as the bus would see memory
    # ------------------------------------------------------------------
    def _mem_peek_line(self, line):
        if self._l2_live():
            w = self._l2_way_of(line)
            if w is not None:
                self.l2_peeks['array'] += 1
                return self._cells_bytes(self._l2_array_cells(self._l2_addr(line)[1], w))
            v = self._l2_victim_of(line)
            if v is not None:
                self.l2_peeks['victim'] += 1
                if (int(self.l2.u_victim.r_copied.value) >> v) & 1:
                    return self._cells_bytes(self._l2_vram_cells(v))
                return self._cells_bytes(self._l2_array_cells(
                    int(self.l2.u_victim.r_set[v].value), int(self.l2.u_victim.r_way[v].value)))
        self.l2_peeks['memory'] += 1
        return super()._mem_peek_line(line)

    def _mem_poke_line(self, line, data):
        super()._mem_poke_line(line, data)
        if not self._l2_live():
            return
        w = self._l2_way_of(line)
        if w is not None:
            self._cells_write(self._l2_array_cells(self._l2_addr(line)[1], w), data)
        v = self._l2_victim_of(line)
        if v is not None:
            self._cells_write(self._l2_vram_cells(v), data)
            if not (int(self.l2.u_victim.r_copied.value) >> v) & 1:
                self._cells_write(self._l2_array_cells(
                    int(self.l2.u_victim.r_set[v].value), int(self.l2.u_victim.r_way[v].value)), data)

    # ------------------------------------------------------------------
    async def setup_clocks_and_reset(self):
        await super().setup_clocks_and_reset()
        self.l2_spec.start()

    async def run(self):
        ok = await super().run()
        self.l2_spec_scores = self.l2_spec.log_summary()
        await RisingEdge(self.dut.clk)
        self.l2_cnt = {n: int(getattr(self.l2, f'cnt_{n}').value) for n in BASALT_CNT}
        self.log.info(f"basalt counters: {self.l2_cnt}; backdoor peeks: {self.l2_peeks}")
        return ok

    def get_test_report(self):
        rep = super().get_test_report()
        rep['basalt_cnt'] = dict(self.l2_cnt)
        rep['basalt_peeks'] = dict(self.l2_peeks)
        rep['basalt_spec'] = dict(self.l2_spec_scores)
        return rep
