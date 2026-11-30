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
* Each retire beat also carries ``rob_idx`` (G19).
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
            if int(dut.rst_n.value) and int(dut.dmem_req.value) and int(dut.dmem_wstrb.value):
                self.mem_writes += 1

    async def run_to_tohost(self, tohost: int, **kwargs) -> int:
        self.mem_writes = 0
        return await super().run_to_tohost(tohost, **kwargs)

    def _sample_beat(self, cycle: int) -> dict:
        beat = super()._sample_beat(cycle)
        beat["rob_idx"] = int(self.dut.rvfi_rob_idx.value)
        return beat

    def check_mem_side_effects(self) -> None:
        """Exactly one memory write per retired store: no squashed store
        (wrong path, or younger than a trap) reached memory, and no
        committed one was dropped or written twice.

        Sampled at the run's stop, a few cycles after the tohost store was
        written: the buffer drains in order, so every store older than it
        has drained, and the spin after it has no stores.
        """
        stores = sum(1 for b in self.trace if b["mem_wmask"])
        assert self.mem_writes == stores, \
            f"{self.mem_writes} data-memory writes, {stores} retired stores"
