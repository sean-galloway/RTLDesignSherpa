# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""Testbench for `diorite_top_geared`: the core's TB, configured through the CSR.

`DioriteCoreTB` drives diorite_core's config ports directly. At the top those
ports do not exist: every one is a field of the PeakRDL `diorite_csr` block.
So this subclass replaces `_drive_config` with CSR programming, BY NAME,
through the generated regmap (regs/generated/diorite_csr_regmap.py). No offset
appears in this file: the regmap owns them (registers-by-name rule).

Bring-up differs from gabbro_top_tb. mc_xddr4_init_sequencer does not wait for
dfi_init_complete (memory-controllers MC-066), so the first init runs from
reset on the RDL reset values before software can write anything. The
sequencer latches each wait on state entry and takes a restart only from
READY or ERROR. So the host's order, and this TB's, is: let the reset-value
init finish, program by name, then pulse CTRL.init_force_restart (at idle:
diorite has no restart quiesce, MC-066) and run traffic after the second init.
"""

from __future__ import annotations

import importlib.util
import os
from typing import Dict, List, Optional, Tuple

from cocotb.triggers import RisingEdge

from TBClasses.apb.register_map import RegisterMap

from tbclasses.diorite_core_tb import DioriteCoreTB

_REGMAP = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "..", "..", "regs",
    "generated", "diorite_csr_regmap.py")

# Registers / fields that read a CONSTANT in hardware (sw=r, hw=na). The
# regmap does not carry the hw attribute, so status fields (hw=w) and
# constants look alike there; these are the constants, checked at reset
# besides every software-writable bit and every RSVD field.
CONST_FIELDS = (
    ("ID", "version"), ("ID", "memtype"), ("ID", "n_phases"),
    ("ID", "module_id"), ("BUILD", "VAL"),
    ("SCHED_WR_WM", "wr_batch_max"),
)

# The TIMINGS_* resets that must BE diorite_core's T_* defaults (the core
# suite's JEDEC audit is built from the T_* parse). TIMINGS_RTP_RTW.tRTW is
# in the table since memory-controllers BUG-030: the register reset 8 while
# diorite_core's T_RTW is the JEDEC term 2, and the entry had been left out
# to let them differ.
RESET_EQ_CORE_T = {
    ("TIMINGS_RC_RCD_RP_RAS", "tRC"): "T_RC",
    ("TIMINGS_RC_RCD_RP_RAS", "tRCD"): "T_RCD",
    ("TIMINGS_RC_RCD_RP_RAS", "tRP"): "T_RP",
    ("TIMINGS_RC_RCD_RP_RAS", "tRAS"): "T_RAS",
    ("TIMINGS_RFC_REFI", "tRFC"): "T_RFC",
    ("TIMINGS_RFC_REFI", "tREFI"): "T_REFI",
    ("TIMINGS_RRD_FAW_WTR_CCD", "tRRD"): "T_RRD",
    ("TIMINGS_RRD_FAW_WTR_CCD", "tFAW"): "T_FAW",
    ("TIMINGS_RRD_FAW_WTR_CCD", "tWTR"): "T_WTR",
    ("TIMINGS_RRD_FAW_WTR_CCD", "tCCD"): "T_CCD",
    ("TIMINGS_CL_CWL_WR", "tWR"): "T_WR",
    ("TIMINGS_RTP_RTW", "tRTP"): "T_RTP",
    ("TIMINGS_RTP_RTW", "tRTW"): "T_RTW",
    ("TIMINGS_RP_AP", "tRP_AP_RD"): "T_RP",
    ("TIMINGS_RP_AP", "tRP_AP_WR"): "T_RP",
    ("TIMINGS_RFC_FGR", "tRFC_2x"): "T_RFC_2X",
    ("TIMINGS_RFC_FGR", "tRFC_4x"): "T_RFC_4X",
    ("TIMINGS_BG_LS", "tCCD_L"): "T_CCD_L",
    ("TIMINGS_BG_LS", "tCCD_S"): "T_CCD",
    ("TIMINGS_BG_LS", "tRRD_L"): "T_RRD_L",
    ("TIMINGS_BG_LS", "tRRD_S"): "T_RRD",
}


def load_regmap() -> Dict[str, dict]:
    spec = importlib.util.spec_from_file_location("diorite_csr_regmap", _REGMAP)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.top_block


def _lo_width(field: dict) -> Tuple[int, int]:
    off = str(field["offset"])
    if ":" in off:
        hi, lo = (int(x) for x in off.split(":"))
    else:
        hi = lo = int(off)
    return lo, hi - lo + 1


class DioriteCsr:
    """The diorite_csr cpuif, addressed by register and field NAME."""

    def __init__(self, dut, clk, log):
        self.dut, self.clk, self.log = dut, clk, log
        self.regs = load_regmap()
        self.accesses = 0

    # ---- names -> geometry -------------------------------------------------
    def addr(self, reg: str) -> int:
        return RegisterMap.reg_address(self.regs[reg])

    def default(self, reg: str) -> int:
        return RegisterMap.reg_default(self.regs[reg])

    def field(self, reg: str, name: str) -> Tuple[int, int]:
        return _lo_width(self.regs[reg][name])

    def field_default(self, reg: str, name: str) -> int:
        return int(str(self.regs[reg][name]["default"]), 0)

    def fields(self, reg: str) -> Dict[str, dict]:
        return {k: v for k, v in self.regs[reg].items()
                if isinstance(v, dict) and v.get("type") == "field"}

    # ---- bus ---------------------------------------------------------------
    async def _access(self, addr: int, wr: bool, data: int = 0) -> int:
        d = self.dut
        d.s_cpuif_addr.value = addr
        d.s_cpuif_wr_data.value = data
        d.s_cpuif_wr_biten.value = 0xFFFF_FFFF
        d.s_cpuif_req_is_wr.value = int(wr)
        d.s_cpuif_req.value = 1
        ack_sig = d.s_cpuif_wr_ack if wr else d.s_cpuif_rd_ack
        err_sig = d.s_cpuif_wr_err if wr else d.s_cpuif_rd_err
        val = 0
        for _ in range(100):
            await RisingEdge(self.clk)
            if int(ack_sig.value):
                if int(err_sig.value):
                    raise AssertionError(f"CSR {'write' if wr else 'read'} "
                                         f"0x{addr:03X} returned an error")
                val = int(d.s_cpuif_rd_data.value) if not wr else 0
                break
        else:
            raise AssertionError(f"CSR access 0x{addr:03X} never acked")
        d.s_cpuif_req.value = 0
        d.s_cpuif_req_is_wr.value = 0
        await RisingEdge(self.clk)
        self.accesses += 1
        return val

    async def read(self, reg: str) -> int:
        return await self._access(self.addr(reg), False)

    async def read_field(self, reg: str, name: str) -> int:
        lo, w = self.field(reg, name)
        return (await self.read(reg) >> lo) & ((1 << w) - 1)

    async def write(self, reg: str, **fields: int) -> int:
        """Write the named fields; every other field keeps its RESET value
        (default-seeded, not read-modify-write)."""
        word = self.default(reg)
        for name, val in fields.items():
            lo, w = self.field(reg, name)
            mask = ((1 << w) - 1) << lo
            if int(val) >> w:
                raise ValueError(f"{reg}.{name} = {val} does not fit {w} bits")
            word = (word & ~mask) | (int(val) << lo)
        await self._access(self.addr(reg), True, word)
        return word

    # ---- reset-value readback ----------------------------------------------
    async def check_reset_values(self) -> Tuple[List[str], int, int]:
        """Read every register; compare its software-writable bits (minus the
        single-pulse ones, which read 0), its RSVD fields and its constant
        fields with the RDL defaults. Returns (fails, registers, bits)."""
        fails, bits = [], 0
        const: Dict[str, int] = {}
        for reg, fld in CONST_FIELDS:
            lo, w = self.field(reg, fld)
            const[reg] = const.get(reg, 0) | (((1 << w) - 1) << lo)
        for name in sorted(self.regs, key=self.addr):
            reg = self.regs[name]
            mask = RegisterMap.sw_writable_mask(reg)
            mask &= ~RegisterMap.nonlatching_mask(reg) & 0xFFFF_FFFF
            for fname, f in self.fields(name).items():
                if fname.startswith("RSVD"):
                    lo, w = _lo_width(f)
                    mask |= ((1 << w) - 1) << lo
            mask |= const.get(name, 0)
            got = await self.read(name)
            want = self.default(name)
            bits += bin(mask).count("1")
            if (got & mask) != (want & mask):
                fails.append(f"{name} @ 0x{self.addr(name):03X}: reset "
                             f"0x{got & mask:08X} != RDL default "
                             f"0x{want & mask:08X} (mask 0x{mask:08X})")
        return fails, len(self.regs), bits


class DioriteTopTB(DioriteCoreTB):
    """DioriteCoreTB with the host AXI at `host_width` and config via the CSR."""

    def __init__(self, dut, *, host_width: int, **kw):
        super().__init__(dut, **kw)
        self.axi_data_width = host_width
        self.bytes_per_beat = host_width // 8
        self.csr: Optional[DioriteCsr] = None
        self.beats_per_word = 1

    def make_addresses(self, rng, n: int, rows_per_bank: int = 4):
        """Every DFI word touched is touched by ALL of its host beats
        (gabbro_top_tb's rule): with the host narrower than the DFI word each
        beat is a partial-strobe write, and the masks only matter when another
        beat of the same word holds different data."""
        word_bytes = self.dram_beat_bytes * self.dfi_rate
        ratio = max(1, word_bytes // self.bytes_per_beat)
        host_bytes = self.bytes_per_beat
        self.bytes_per_beat = host_bytes * ratio
        try:
            base = super().make_addresses(rng, -(-n // ratio), rows_per_bank)
        finally:
            self.bytes_per_beat = host_bytes
        self.beats_per_word = ratio
        return [b + i * host_bytes for b in base for i in range(ratio)][:n]

    def _drive_config(self):
        """Only the top's non-CSR inputs. The config arrives by CSR."""
        d = self.dut
        d.s_cpuif_req.value = 0
        d.s_cpuif_req_is_wr.value = 0
        d.s_cpuif_addr.value = 0
        d.s_cpuif_wr_data.value = 0
        d.s_cpuif_wr_biten.value = 0
        d.refi_reload_i.value = 0
        d.dfi_prime_dq_i.value = 0
        d.dfi_phylvl_ack_cs_n_i.value = 1

    def attach_csr(self) -> DioriteCsr:
        self.csr = DioriteCsr(self.dut, self.dut.aclk, self.log)
        return self.csr

    async def audit_from_csr(self):
        """Hold the wire to what the CSRs now say (the timings stay at their
        resets, so only tRTW differs from the core TB's T_* audit)."""
        c = self.csr
        self.jedec["tRTW"] = await c.read_field("TIMINGS_RTP_RTW", "tRTW")
        self.jedec["tZQCS"] = await c.read_field("ZQ_CFG", "t_zqcs")

    async def program_csrs(self, mr: Dict[int, int]):
        """The core TB's configuration, as named CSR fields: scaled init
        waits, the BFM's PHY latency point, the cell's knobs and the mode
        registers. Timings, paging and the scheduler stay at their resets."""
        c, k, w = self.csr, self.knobs, self.wait
        await c.write("INIT_TIMING0", t_init_wait=w["t_init"], t_dll_wait=w["t_dll"])
        await c.write("INIT_TIMING1", t_mrd_wait=w["t_mrd"])
        await c.write("INIT_TIMING2", t_zqinit_wait=w["t_zqinit"])
        await c.write("INIT_TIMING3", t_cke_wait=w["t_cke"], t_mod_wait=w["t_mod"])
        # The DFI slave BFM's latency point (diorite_core_tb drives 0 / 0 / 0).
        await c.write("PHY_TIMING", t_phy_wrlat=0, t_rddata_en=0, t_phy_wrdata=0,
                      refresh_burst=1)
        if "t_refi" in k:
            await c.write("TIMINGS_RFC_REFI", tRFC=self.t["T_RFC"], tREFI=int(k["t_refi"]))
        if k.get("zq_en"):
            await c.write("ZQ_INTERVAL", zq_interval=int(k.get("zq_interval", 0)))
            await c.write("ZQ_CFG", zq_enable=1, t_zqcs=self.t_zqcs)
        for i in range(7):
            await c.write(f"MR{i}", VAL=mr[i])
        self.mr = dict(mr)
