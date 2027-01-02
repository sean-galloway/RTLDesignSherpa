# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""Testbench for `andesite_top` (register block + andesite_core).

Configuration goes ONLY through the CSR port (PeakRDL passthrough cpuif), and
every register is found BY NAME in the generated regmap
(regs/generated/andesite_csr_regmap.py), never by a hard offset.

Two DUT shapes use this class:
  * `andesite_top` itself (register / gear checks): no PHY, no traffic;
  * `andesite_top_tb` (dv/tb/andesite_top_tb.sv), which aliases the DFI 4.0
    bus onto the `phy_dfi_*` nets the DFI slave PHY binds: `start_traffic()`
    builds the AXI masters and the DDR4 slave PHY with its backing memory.
"""

from __future__ import annotations

import importlib.util
import os
import sys
from typing import Dict, Optional, Tuple

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, RisingEdge

from TBClasses.shared.tbbase import TBBase

_DV = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if _DV not in sys.path:
    sys.path.insert(0, _DV)
from tbclasses.andesite_dram_configs import dram_config, jedec_ns  # noqa: E402

REGMAP_PATH = os.path.abspath(os.path.join(
    os.path.dirname(__file__), "..", "..", "regs", "generated", "andesite_csr_regmap.py"))

_IDLE_INPUTS = ("s_cpuif_req", "s_cpuif_req_is_wr", "s_cpuif_addr", "s_cpuif_wr_data",
                "s_cpuif_wr_biten", "refi_reload_i")
_AXI_IDLE = ("s_axi_awvalid", "s_axi_wvalid", "s_axi_bready", "s_axi_arvalid", "s_axi_rready")


def load_regmap(path: str = REGMAP_PATH) -> dict:
    spec = importlib.util.spec_from_file_location("andesite_csr_regmap", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.top_block


def live_fields(reg: dict) -> Dict[str, Tuple[int, int, int]]:
    """{field: (lsb, width, reset)} of a regmap register, less the reserved fields."""
    out = {}
    for name, node in reg.items():
        if isinstance(node, dict) and node.get("type") == "field" and not name.startswith("RSVD"):
            hi, _, lo = str(node["offset"]).partition(":")
            lo_i = int(lo or hi)
            out[name] = (lo_i, int(hi) - lo_i + 1, int(str(node["default"]), 0))
    return out


class AndesiteTopTB(TBBase):
    """CSR access by name, clocks and reset, and (on andesite_top_tb) traffic."""

    def __init__(self, dut, *, period_ns: Optional[float] = None, config=None,
                 row_width: int = 14, col_width: int = 10, num_banks: int = 16,
                 num_bg: int = 4, num_ranks: int = 1, axi_id_width: int = 8,
                 axi_addr_width: int = 32, dram_beat_width: int = 64,
                 dram_device_width: int = 64, cl: int = 11, cwl: int = 9):
        super().__init__(dut)
        self.regs = load_regmap()
        self.config = config
        self.spacing, self.prog, self.meta = dram_config(config, cl=cl, cwl=cwl)
        self.period_ns = period_ns if period_ns is not None else self.meta["mc_ns"]
        self.row_width, self.col_width = row_width, col_width
        self.num_banks, self.num_bg, self.num_ranks = num_banks, num_bg, num_ranks
        self.axi_id_width, self.axi_addr_width = axi_id_width, axi_addr_width
        self.dram_beat_width, self.dram_device_width = dram_beat_width, dram_device_width
        self.cl, self.cwl = cl, cwl
        self.dfi_rate = self.meta["dfi_rate"]
        self.dram_bl = self.meta["dram_bl"]
        self.axi_data_width = dram_beat_width * self.dfi_rate
        self.axi_wr = None
        self.axi_rd = None
        self.dfi_slave = None
        self.memory = None
        self.mapping = None

    # ---- the three mandatory methods ------------------------------------
    async def setup_clocks_and_reset(self):
        cocotb.start_soon(Clock(self.dut.aclk, self.period_ns, units="ns").start())
        cocotb.start_soon(Clock(self.dut.dfi_clk, self.period_ns, units="ns").start())
        for name in _IDLE_INPUTS + (_AXI_IDLE if hasattr(self.dut, "s_axi_awvalid") else ()):
            getattr(self.dut, name).value = 0
        for name, val in (("dfi_phylvl_ack_cs_n_i", (1 << self.num_ranks) - 1),
                          ("dfi_phylvl_req_cs_n_i", (1 << self.num_ranks) - 1),
                          ("dfi_prime_dq_i", 0), ("mpr_pattern_i", 0),
                          ("ca_sample_i", 0), ("wdq_sample_i", 0)):
            if hasattr(self.dut, name):
                getattr(self.dut, name).value = val
        await self.assert_reset()
        await ClockCycles(self.dut.aclk, 10)
        await self.deassert_reset()
        await ClockCycles(self.dut.aclk, 8)

    async def assert_reset(self):
        self.dut.aresetn.value = 0
        self.dut.dfi_rstn.value = 0
        await RisingEdge(self.dut.aclk)

    async def deassert_reset(self):
        self.dut.aresetn.value = 1
        self.dut.dfi_rstn.value = 1
        await RisingEdge(self.dut.aclk)

    # ---- CSR access ------------------------------------------------------
    def addr(self, reg: str) -> int:
        return int(self.regs[reg]["address"], 16)

    def reset_word(self, reg: str) -> int:
        return int(str(self.regs[reg]["default"]), 0)

    def fields(self, reg: str) -> Dict[str, Tuple[int, int, int]]:
        return live_fields(self.regs[reg])

    async def _csr(self, addr: int, wr: bool, val: int = 0) -> int:
        d = self.dut
        ack = d.s_cpuif_wr_ack if wr else d.s_cpuif_rd_ack
        err = d.s_cpuif_wr_err if wr else d.s_cpuif_rd_err
        d.s_cpuif_req.value = 1
        d.s_cpuif_req_is_wr.value = int(wr)
        d.s_cpuif_addr.value = addr
        d.s_cpuif_wr_data.value = val
        d.s_cpuif_wr_biten.value = 0xFFFFFFFF
        for _ in range(100):
            await RisingEdge(d.aclk)
            if int(ack.value) or int(err.value):
                break
        else:
            raise AssertionError(f"CSR {'write' if wr else 'read'} {addr:#x} never acked")
        failed = int(err.value)
        got = 0 if wr else int(d.s_cpuif_rd_data.value)
        d.s_cpuif_req.value = 0
        d.s_cpuif_req_is_wr.value = 0
        await RisingEdge(d.aclk)
        assert not failed, f"CSR {'write' if wr else 'read'} {addr:#x} answered with an error"
        return got

    async def csr_wr(self, addr: int, val: int) -> None:
        await self._csr(addr, True, val)

    async def csr_rd(self, addr: int) -> int:
        return await self._csr(addr, False)

    async def write_fields(self, reg: str, **values: int) -> int:
        """Read-modify-write the named fields of a register; returns the word written."""
        flds = self.fields(reg)
        word = await self.csr_rd(self.addr(reg))
        for name, v in values.items():
            lo, w, _ = flds[name]
            assert 0 <= v < (1 << w), f"{reg}.{name} = {v} does not fit {w} bits"
            word = (word & ~(((1 << w) - 1) << lo)) | (v << lo)
        await self.csr_wr(self.addr(reg), word)
        return word

    async def read_field(self, reg: str, name: str) -> int:
        lo, w, _ = self.fields(reg)[name]
        return (await self.csr_rd(self.addr(reg)) >> lo) & ((1 << w) - 1)

    # ---- traffic (andesite_top_tb only) ----------------------------------
    async def program_timings(self) -> None:
        """The design point's JEDEC windows, by register name (prog = MC cycles)."""
        p = self.prog
        await self.write_fields("TIMINGS_RC_RCD_RP_RAS", tRC=p["tRC"], tRCD=p["tRCD"],
                                tRP=p["tRP"], tRAS=p["tRAS"])
        await self.write_fields("TIMINGS_RFC_REFI", tRFC=p["tRFC"], tREFI=p["tREFI"])
        await self.write_fields("TIMINGS_RRD_FAW_WTR_CCD", tRRD=p["tRRD"], tFAW=p["tFAW"],
                                tWTR=p["tWTR"], tCCD=p["tCCD"])
        await self.write_fields("TIMINGS_CL_CWL_WR", tWR=p["tWR"])
        await self.write_fields("TIMINGS_RTP_RTW", tRTP=p["tRTP"], tRTW=p["tRTW"])
        await self.write_fields("TIMINGS_RP_AP", tRP_AP_RD=p["tRP"], tRP_AP_WR=p["tRP"])
        await self.write_fields("ADDR_MAP", bank_lsb=self.col_width)

    async def wait_init(self, max_cycles: int) -> bool:
        for _ in range(max_cycles):
            await RisingEdge(self.dut.aclk)
            if int(self.dut.init_done_o.value):
                return True
        return False

    def start_traffic(self, *, strict_violations: bool = False) -> None:
        from CocoTBFramework.components.axi4.axi4_interfaces import (
            AXI4MasterRead, AXI4MasterWrite,
        )
        from CocoTBFramework.components.dfi.dfi_base import DFIBase
        from CocoTBFramework.components.dfi.dfi_signals import DFIVersion, MemoryType
        from CocoTBFramework.components.dfi.dram_state import (
            AddressMapping, DramStateModel, ViolationPolicy,
        )
        from CocoTBFramework.components.dfi.jedec_timings import timings_from_params
        from CocoTBFramework.components.shared.memory_model import MemoryModel
        from tbclasses.andesite_core_tb import AndesiteDFISlavePHY

        dev_bytes = self.dram_device_width // 8
        self.mapping = AddressMapping(
            num_ranks=self.num_ranks, num_banks=16,   # the DEVICE: 4 BG x 4 BA, by the pins
            num_rows=1 << self.row_width, num_cols=1 << self.col_width,
            mapping=("rank|row|bank|col" if self.num_ranks > 1 else "row|bank|col"))
        self.memory = MemoryModel(
            num_lines=(self.num_ranks * 16 * (1 << self.row_width)
                       * (1 << self.col_width)),
            bytes_per_line=dev_bytes, log=self.log)
        base = DFIBase(dfi_version=DFIVersion.V4_0, memory_type=MemoryType.DDR4,
                       timings=timings_from_params(**jedec_ns(self.config, cl=self.cl,
                                                              cwl=self.cwl)),
                       mapping=self.mapping, beats_per_burst=self.dram_bl)
        self.axi_wr = AXI4MasterWrite(self.dut, self.dut.aclk, prefix="s_axi",
                                      data_width=self.axi_data_width,
                                      id_width=self.axi_id_width,
                                      addr_width=self.axi_addr_width, log=self.log)
        self.axi_rd = AXI4MasterRead(self.dut, self.dut.aclk, prefix="s_axi",
                                     data_width=self.axi_data_width,
                                     id_width=self.axi_id_width,
                                     addr_width=self.axi_addr_width, log=self.log)
        self.dfi_slave = AndesiteDFISlavePHY(self.dut, self.dut.dfi_clk, base=base,
                                             memory=self.memory,
                                             dfi_phase_bytes=self.dram_beat_width // 8,
                                             log=self.log)
        if not strict_violations:
            self.dfi_slave.dram = DramStateModel(timings=base.timings,
                                                 num_banks=self.mapping.num_banks,
                                                 banks_per_group=self.mapping.num_banks // 4,
                                                 policy=ViolationPolicy(hard=frozenset()))
        self.dfi_slave.set_init_complete(1)

    def decode(self, byte_addr: int):
        word = byte_addr // (self.dram_device_width // 8)
        col = word & ((1 << self.col_width) - 1)
        # ROW_MAJOR [row | flat bank {BG, BA} | col]: the bank group is the
        # flat bank's upper bits, there is no separate bank-group field
        # (andesite_core header; HAS_BG = 0).
        bank_width = max(1, (self.num_banks - 1).bit_length())
        bank = (word >> self.col_width) & ((1 << bank_width) - 1)
        row = word >> (self.col_width + bank_width)
        return (0, bank, row & ((1 << self.row_width) - 1), col)

    def peek_memory(self, byte_addr: int, length: int) -> bytes:
        step = self.dram_device_width // 8
        out = bytearray()
        for off in range(0, length, step):
            rank, bank, row, col = self.decode(byte_addr + off)
            flat = self.mapping.tuple_to_flat(rank, bank, row, col)
            out += bytes(self.memory.read(flat * step, step))
        return bytes(out[:length])
