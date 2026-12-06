"""BasaltGabbroTB -- basalt TASK-002 (the Genesys2 rig) in simulation.

basalt_gabbro_tb_top: gabbro's char harness as the board builds it under
GABBRO_EXT_CLIENT (EXT_AXI on, 64-bit engines, gabbro_top_geared gearing
64 -> 256) with gabbro_ext_client (basalt and its bypass) between the engines
and the controller. The DFI bus goes to the framework DFISlavePHY with the
LiteDRAM k7ddrphy's DFI contract at the 100 MHz board point -- the model
gabbro's own gate builds (gabbro/dv/tests/test_gabbro_char_uart.py
_k7ddrphy_bfm), loaded from that file so the contract has one source. The host
is the board's code over the sim UART: GabbroCharDriver for gabbro,
BasaltClient (rig (b)'s) for the client's registers.
"""

from __future__ import annotations

import importlib.util
import os
import sys

_REPO = os.environ["REPO_ROOT"]
_BIN = os.path.join(_REPO, "projects/fpga-systems/Genesys2/cache-ip/basalt/bin")
if _BIN not in sys.path:
    sys.path.insert(0, _BIN)
import basalt_env  # noqa: E402  (path setup)

from TBClasses.harness.harness import UartSimHarness  # noqa: E402

from gabbro_char import GabbroCharDriver  # noqa: E402
from basalt_client import BasaltClient  # noqa: E402

MC_NS = 10.0            # gabbro's 100 MHz board point
CLKS_PER_BIT = 4        # sim UART only


def _gabbro_gate():
    """gabbro's gate module, for its k7ddrphy DFI model (by reference)."""
    path = os.path.join(basalt_env.gabbro_area(), "dv", "tests", "test_gabbro_char_uart.py")
    spec = importlib.util.spec_from_file_location("gabbro_gate_k7ddrphy", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class BasaltGabbroTB:
    def __init__(self, dut):
        self.dut = dut
        self.h = UartSimHarness(dut, clk_period_ns=MC_NS, clks_per_bit=CLKS_PER_BIT,
                                idle_inputs={"phy_dfi_init_complete": 0,
                                             "phy_dfi_ctrlupd_ack": 0,
                                             "phy_dfi_phyupd_req": 0,
                                             "phy_dfi_phyupd_type": 0})
        self.chan = None
        self.dfi = None
        self.gabbro = None
        self.client = None

    # ---- the three mandatory methods --------------------------------------
    async def setup_clocks_and_reset(self):
        """Clock, reset, idle inputs and the UART channel (UartSimHarness),
        then the k7ddrphy DFI model and the drivers on the sim bridge."""
        self.chan = await self.h.start()
        self.dfi, _mem = _gabbro_gate()._k7ddrphy_bfm(self.dut, self.dut._log)
        bridge = self.h.make_bridge()
        self.gabbro = GabbroCharDriver(bridge=bridge, board=None, env={})
        self.client = BasaltClient(bridge)

    async def assert_reset(self):
        self.dut.aresetn.value = 0

    async def deassert_reset(self):
        self.dut.aresetn.value = 1
