# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""Testbench for `gabbro_top_geared`: the core's TB, configured through the CSR.

`GabbroCoreTB` drives gabbro_core's config ports directly. At the top those
ports do not exist -- every one is a field of the PeakRDL `gabbro_csr` block --
so this subclass replaces `_drive_config` with CSR programming, BY NAME,
through the generated regmap (regs/generated/gabbro_csr_regmap.py). No offset
appears in this file: the regmap owns them (registers-by-name rule).

Everything else -- the framework BFMs (AXI4 masters, DFISlavePHY + DDR3 state
model + the on-the-wire JEDEC audit), the traffic generator, the placement
check -- is the core TB's, at the host AXI width instead of the 256-bit DFI
word. A narrower host beat is a partial-strobe write into a DFI word, so two
addresses of one word exercise the converters and the write mask together.
"""

from __future__ import annotations

import importlib.util
import os
from typing import Dict, List, Optional, Tuple

from cocotb.triggers import RisingEdge

from TBClasses.apb.register_map import RegisterMap

from tbclasses.gabbro_core_tb import GabbroCoreTB

_REGMAP = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "..", "..", "regs",
    "generated", "gabbro_csr_regmap.py")

# Registers / fields that read a CONSTANT in hardware (sw=r, hw=na). The
# regmap does not carry the hw attribute, so status fields (hw=w) and
# constants look alike there; these are the constants, checked at reset
# besides every software-writable bit and every RSVD field.
CONST_FIELDS = (
    ("ID", "version"), ("ID", "memtype"), ("ID", "n_phases"),
    ("ID", "module_id"), ("BUILD", "VAL"),
    ("SCHED_WR_WM", "wr_batch_max"),
    ("PHY_TIMING", "memtype"),
)
# DFI_PHASE.gear_ratio is not in that list since 2026-12-28: it is sw=r, hw=w,
# driven from the build's GEAR_RATIO (the pumice / granite form), so it has no
# RDL default to compare; the test checks it against log2(DFI_RATE).

# The TIMINGS_* reset values must BE gabbro_core's T_* defaults: the RDL
# claims so, and the JEDEC audit is built from the T_* parse.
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
}


def load_regmap() -> Dict[str, dict]:
    spec = importlib.util.spec_from_file_location("gabbro_csr_regmap", _REGMAP)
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


class GabbroCsr:
    """The gabbro_csr cpuif, addressed by register and field NAME."""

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
        (default-seeded, not read-modify-write: a write is a full word whose
        unnamed fields are documented, not whatever the bus last returned)."""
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
        const = {}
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


class GabbroTopTB(GabbroCoreTB):
    """GabbroCoreTB with the host AXI at `host_width` and config via the CSR."""

    # Read-enable window in DFI cycles at the Genesys2 geometry:
    # ceil(BL_PUMICE / DFI_RATE) = 1 (gabbro_top_geared RD_EN_CYC_TOP).
    RD_EN_CYC = 1

    def __init__(self, dut, *, host_width: int, **kw):
        super().__init__(dut, **kw)
        self.axi_data_width = host_width
        self.bytes_per_beat = host_width // 8
        self.csr: Optional[GabbroCsr] = None
        # PHY latencies the cell programs (PHY_TIMING): the BFM's point is
        # 0 / 0 unless a cell moves t_rddata_en (with rd_strict_lat so reads
        # still land in the window).
        self.t_phy_wrlat = int(self.knobs.get("t_phy_wrlat", 0))
        self.t_rddata_en = int(self.knobs.get("t_rddata_en", 0))
        # The tRTW the WIRE must show: gabbro_top_geared floors TIMINGS_RTP_RTW
        # .tRTW at the PHY read window, so with a long t_rddata_en the floor,
        # not the CSR, is the spacing the audit holds the controller to.
        self.trtw_floor = max(0, self.t_rddata_en + self.RD_EN_CYC
                              - self.t_phy_wrlat)
        self.jedec["tRTW"] = max(self.t["T_RTW"], self.trtw_floor)

    def make_addresses(self, rng, n: int, rows_per_bank: int = 4):
        """Every DFI word touched is touched by ALL of its host beats.

        With the host narrower than the DFI word each beat is a partial-strobe
        write, and the masks only matter when another beat of the same word
        holds different data -- which random beat addresses hit rarely (about
        one shared word in a 96-address cell). So pick n / ratio DFI-word
        addresses with the core TB's generator and expand each into its
        `ratio` host beats, adjacent, so siblings share a write batch (written
        concurrently on different ids) and the mixed phase reads one beat of a
        word while overwriting another."""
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
        """Only the top's non-CSR inputs. The config arrives by CSR, after
        reset, in program_csrs()."""
        d = self.dut
        d.s_cpuif_req.value = 0
        d.s_cpuif_req_is_wr.value = 0
        d.s_cpuif_addr.value = 0
        d.s_cpuif_wr_data.value = 0
        d.s_cpuif_wr_biten.value = 0
        d.refi_reload_i.value = 0
        d.dfi_prime_dq_i.value = 0
        d.dfi_phylvl_ack_cs_n_i.value = 1

    def attach_csr(self):
        self.csr = GabbroCsr(self.dut, self.dut.aclk, self.log)
        return self.csr

    async def program_csrs(self, mr: Dict[int, int]):
        """The core TB's configuration, as named CSR fields.

        Fields whose reset already IS the value wanted are left at reset (the
        timings: their resets are the core's T_* defaults, which the test
        checks against RESET_EQ_CORE_T), so this programs only what differs:
        scaled init waits, the BFM's PHY latencies, the cell's knobs, and the
        mode registers."""
        c, k, w = self.csr, self.knobs, self.wait
        await c.write("INIT_TIMING0", t_init_wait=w["t_init"], t_dll_wait=w["t_dll"])
        await c.write("INIT_TIMING1", t_mrd_wait=w["t_mrd"])
        await c.write("INIT_TIMING2", t_xpr_wait=w["t_xpr"], t_zqinit_wait=w["t_zqinit"])
        # The DFI slave BFM's latency point (gabbro_core_tb drives 0 / 0).
        await c.write("PHY_TIMING", t_phy_wrlat=self.t_phy_wrlat,
                      t_rddata_en=self.t_rddata_en, refresh_burst=1)
        # Scheduler / page policy / address map stay at their resets: the
        # product's defaults (hybrid paging, ROW_MAJOR bank_lsb = COL_WIDTH).
        if "t_refi" in k:
            await c.write("TIMINGS_RFC_REFI", tRFC=self.t["T_RFC"], tREFI=int(k["t_refi"]))
        if "page_mode" in k:
            await c.write("PAGE_POLICY_CFG", policy_mode=int(k["page_mode"]))
        if k.get("zq_en"):
            await c.write("ZQ_INTERVAL", zq_interval=int(k.get("zq_interval", 0)))
            await c.write("ZQ_CFG", zq_enable=1, t_zqcs=self.t_zqcs)
        # The row lane (gabbro TASK-001): DFI_PHASE.row_phase beside the
        # column phases, then SCHED_POLICY.dual_issue -- what the host does.
        if any(x in k for x in ("rd_phase", "wr_phase", "row_phase")):
            await c.write("DFI_PHASE", rd_phase=int(k.get("rd_phase", 0)),
                          wr_phase=int(k.get("wr_phase", 0)),
                          row_phase=int(k.get("row_phase", 0)))
        # dual_issue resets to 1 (MC-063, granite's reset) and is inert while
        # the three phases are equal, as they are at reset. A cell that moves
        # the phases gets the lane only if it asks for it.
        if "dual_issue" in k or any(x in k for x in ("rd_phase", "wr_phase", "row_phase")):
            await c.write("SCHED_POLICY", dual_issue=1 if k.get("dual_issue") else 0)
        for i in range(4):
            await c.write(f"MR{i}", VAL=mr[i])
        self.mr = dict(mr)
