"""BasaltGraniteTB -- basalt TASK-001 rig (b) in simulation.

basalt_granite_tb_top: granite's char harness (SKU defaults, the board's DFI
shape, EXT_AXI on) with granite_ext_client (basalt and its bypass) between
its engines and its controller. The DFI bus goes to the framework's
DFISlavePHY with a DDR2 state model, as granite's own UART sim builds it.
The host is the board's code over the sim UART: DDR2CharDriver for granite,
BasaltClient for the client's registers.
"""

from __future__ import annotations

import os
import sys

import cocotb
from cocotb.triggers import ClockCycles

_REPO = os.environ["REPO_ROOT"]
_BIN = os.path.join(_REPO, "projects/fpga-systems/NexysA7/cache-ip/basalt/bin")
if _BIN not in sys.path:
    sys.path.insert(0, _BIN)
import basalt_env  # noqa: E402,F401  (path setup)

from TBClasses.harness.harness import UartSimHarness  # noqa: E402
from CocoTBFramework.components.dfi.dfi_signals import DFIVersion, MemoryType  # noqa: E402
from CocoTBFramework.components.dfi.dfi_slave_phy import DFISlavePHY  # noqa: E402
from CocoTBFramework.components.dfi.dfi_base import DFIBase  # noqa: E402
from CocoTBFramework.components.dfi.dram_state import (  # noqa: E402
    AddressMapping, DramStateModel, ViolationPolicy,
)
from CocoTBFramework.components.dfi.jedec_timings import builtin_timings  # noqa: E402
from CocoTBFramework.components.shared.memory_model import MemoryModel  # noqa: E402

import ddr2_char as dc  # noqa: E402
from basalt_client import BasaltClient  # noqa: E402

# the board's DFI shape (granite_char_top's 75 MHz build)
ROW_W, COL_W, NUM_BANKS = 13, 10, 8
DRAM_BL, DFI_RATE = 4, 2
DRAM_BEAT_BYTES, DRAM_DEVICE_BYTES = 4, 2
CLKS_PER_BIT = 4


class BasaltGraniteTB:
    def __init__(self, dut):
        self.dut = dut
        self.h = UartSimHarness(dut, clks_per_bit=CLKS_PER_BIT,
                                idle_inputs={"phy_dfi_init_complete": 0,
                                             "phy_dfi_ctrlupd_ack": 0,
                                             "phy_dfi_phyupd_req": 0,
                                             "phy_dfi_phyupd_type": 0})
        self.chan = None
        self.dfi = None
        self.granite = None
        self.client = None

    # ---- the three mandatory methods --------------------------------------
    async def setup_clocks_and_reset(self):
        """Clock, reset, idle inputs and the UART channel (UartSimHarness),
        then the DRAM model and DFI init_complete 20 clocks later."""
        self.chan = await self.h.start()
        self._build_dfi()
        cocotb.start_soon(self._init_complete(20))
        bridge = self.h.make_bridge()
        self.granite = dc.DDR2CharDriver(bridge=bridge, controller="granite")
        self.client = BasaltClient(bridge)

    async def assert_reset(self):
        self.dut.aresetn.value = 0

    async def deassert_reset(self):
        self.dut.aresetn.value = 1

    # ---- internals ----------------------------------------------------------
    async def _init_complete(self, delay):
        await ClockCycles(self.dut.aclk, delay)
        self.dut.phy_dfi_init_complete.value = 1

    def _build_dfi(self):
        num_lines = NUM_BANKS * (1 << ROW_W) * (1 << COL_W)
        memory = MemoryModel(num_lines=num_lines, bytes_per_line=DRAM_DEVICE_BYTES,
                             log=self.dut._log)
        mapping = AddressMapping(num_ranks=1, num_banks=NUM_BANKS,
                                 num_rows=1 << ROW_W, num_cols=1 << COL_W,
                                 mapping="row|bank|col")
        base = DFIBase(dfi_version=DFIVersion.V2_1, memory_type=MemoryType.DDR2,
                       timings=builtin_timings("ddr2-650-mt47h64m16hr"),
                       mapping=mapping, beats_per_burst=DRAM_BL)
        self.dfi = DFISlavePHY(self.dut, self.dut.aclk, base=base, memory=memory,
                               strict_write_timing=False, write_latency=0,
                               strict_read_timing=False, read_latency=8,
                               dfi_phase_bytes=DRAM_BEAT_BYTES)
        # JEDEC violations counted, not fatal: this checks data, not timing
        self.dfi.dram = DramStateModel(timings=base.timings, num_banks=NUM_BANKS,
                                       policy=ViolationPolicy(hard=frozenset()),
                                       log=self.dut._log)
