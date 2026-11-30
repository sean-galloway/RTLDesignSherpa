# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: gyrfalcon_tb
# Purpose: cocotb TB class for gyrfalcon_core on gyrfalcon_tb_top.  It is
#          peregrine's TB (the same memory, pins and RVFI retire trace up to
#          the tohost store), with the one check an out-of-order core
#          changes: memory side effects.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-29

"""cocotb TB class for gyrfalcon_core.

PRD §5: peregrine's batteries carry over unchanged, so the battery runner
(``battery.py``) and the TB base class (``peregrine_tb.py``) are loaded
from peregrine's dv tree by path, not copied.  ``load_peregrine`` names
them ``peregrine_battery`` and ``peregrine_tb_base`` so they cannot collide
with this tree's ``tbclasses`` package.

What differs on an out-of-order core:

* A load may read memory on a wrong path and never retire, so peregrine's
  "every data request belongs to a retired access" does not hold for
  reads.  It must hold for writes: the store buffer writes memory only
  after a store commits.  ``check_mem_side_effects`` counts the write
  requests and requires exactly one per retired store.
* Each retire beat also carries ``rob_idx``, ``iss_seq`` and ``dsp_lat``
  (G19), and ``slot``: the core retires up to two a cycle (RVFI NRET = 2,
  stage 3), sampled here oldest first so the trace stays in program order.
"""

import importlib.util
import sys
from pathlib import Path

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly

_PEREGRINE_DV = Path(__file__).resolve().parents[4] / "peregrine-rv32im" / "dv" / "tbclasses" / "peregrine"


def load_peregrine(module: str):
    """Import one of peregrine's TB modules by path (``battery``, ``peregrine_tb``)."""
    name = {"battery": "peregrine_battery", "peregrine_tb": "peregrine_tb_base"}[module]
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, _PEREGRINE_DV / f"{module}.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def peregrine_package():
    """Make peregrine's TB package importable as ``tbclasses.peregrine``.

    Its modules import each other by package (``.mdu_tb``,
    ``tbclasses.peregrine.battery``), and ``tbclasses`` here is gyrfalcon's
    own package, so the package is registered under that name by path.  The
    M-unit stress generator and the trap-CSR shadow come in this way,
    unchanged (PRD section 5).
    """
    name = "tbclasses.peregrine"
    if name in sys.modules:
        return sys.modules[name]
    import tbclasses   # noqa: F401  (gyrfalcon's package, the parent)
    spec = importlib.util.spec_from_file_location(
        name, _PEREGRINE_DV / "__init__.py", submodule_search_locations=[str(_PEREGRINE_DV)])
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


PeregrineTB = load_peregrine("peregrine_tb").PeregrineTB


class GyrfalconTB(PeregrineTB):
    """Drive gyrfalcon_tb_top and capture the core's RVFI retire trace."""

    def __init__(self, dut, reset_addr: int = 0) -> None:
        super().__init__(dut, reset_addr)
        self.mem_writes = 0
        self.sb_pending = 0
        self._write_monitor = None

    async def ensure_clock(self) -> None:
        await super().ensure_clock()
        if self._write_monitor is None:
            self._write_monitor = cocotb.start_soon(self._count_writes())

    async def _count_writes(self) -> None:
        dut = self.dut
        while True:
            # After the falling-edge drives (mem_wait), as the base TB samples:
            # the values the next rising edge acts on.  dmem_req is gated by
            # mem_wait inside the core, so high means taken.
            await FallingEdge(dut.clk)
            await ReadOnly()
            if not int(dut.rst_n.value):
                continue
            write = int(dut.dmem_req.value) and int(dut.dmem_wstrb.value)
            if write:
                self.mem_writes += 1
            # Committed stores not yet in memory once this cycle's edge
            # lands: the buffer's committed span, plus the stores
            # committing now (already in the trace this cycle), less the
            # one draining now (already counted above).
            lsu = dut.u_gyrfalcon_core.u_lsu
            span = 1 << len(lsu.r_sq_cmt)
            committed = (int(lsu.r_sq_cmt.value) - int(lsu.r_sq_head.value)) % span
            self.sb_pending = committed + int(lsu.sq_commit.value) - (1 if write else 0)

    async def run_to_tohost(self, tohost: int, **kwargs) -> int:
        self.mem_writes = 0
        self.sb_pending = 0
        return await super().run_to_tohost(tohost, **kwargs)

    # RVFI fields and their per-slot widths (NRET slots packed, slot 0 in
    # the low bits).
    _FIELDS = (("order", "rvfi_order", 64), ("pc", "rvfi_pc_rdata", 32),
               ("insn", "rvfi_insn", 32), ("trap", "rvfi_trap", 1),
               ("trap_cause", "rvfi_trap_cause", 32), ("rs1_rdata", "rvfi_rs1_rdata", 32),
               ("rs2_rdata", "rvfi_rs2_rdata", 32), ("rd_addr", "rvfi_rd_addr", 5),
               ("rd_wdata", "rvfi_rd_wdata", 32), ("pc_wdata", "rvfi_pc_wdata", 32),
               ("mem_addr", "rvfi_mem_addr", 32), ("mem_rmask", "rvfi_mem_rmask", 4),
               ("mem_wmask", "rvfi_mem_wmask", 4), ("bp_pred_taken", "rvfi_bp_pred_taken", 1),
               ("bp_pred_target", "rvfi_bp_pred_target", 32),
               ("bp_mispredict", "rvfi_bp_mispredict", 1),
               ("iss_seq", "rvfi_iss_seq", 16), ("dsp_lat", "rvfi_dsp_lat", 16))

    def _sample_beats(self, cycle: int) -> list:
        """Up to NRET retirements this cycle, slot 0 (older) first."""
        d = self.dut
        valid = int(d.rvfi_valid.value)
        if not valid:
            return []
        nret = len(d.rvfi_valid)
        rw = len(d.rvfi_rob_idx) // nret
        raw = {sig: int(getattr(d, sig).value) for _, sig, _ in self._FIELDS}
        rob = int(d.rvfi_rob_idx.value)
        beats = []
        for k in range(nret):
            if not (valid >> k) & 1:
                continue
            beat = {key: (raw[sig] >> (w * k)) & ((1 << w) - 1) for key, sig, w in self._FIELDS}
            beat["rob_idx"] = (rob >> (rw * k)) & ((1 << rw) - 1)
            beat["slot"] = k
            beat["cycle"] = cycle
            beats.append(beat)
        return beats

    def check_mem_side_effects(self) -> None:
        """Every retired store is in memory exactly once or still waiting in
        the store buffer: no squashed store (wrong path, or younger than a
        trap) reached memory, and no committed one was dropped or written
        twice.

        Sampled at the run's stop, a few cycles after the tohost store was
        written.  The riscv-tests spin after it keeps storing to tohost,
        and two stores can commit in a cycle while the buffer drains one,
        so a store retired in the last cycles may not have drained yet:
        ``sb_pending`` is that backlog, read from the buffer's pointers in
        the same cycle the trace and the write count were sampled.
        """
        stores = sum(1 for b in self.trace if b["mem_wmask"])
        assert self.sb_pending >= 0, f"store buffer backlog {self.sb_pending} < 0"
        assert self.mem_writes + self.sb_pending == stores, \
            (f"{self.mem_writes} data-memory writes + {self.sb_pending} committed in the "
             f"buffer, {stores} retired stores")
