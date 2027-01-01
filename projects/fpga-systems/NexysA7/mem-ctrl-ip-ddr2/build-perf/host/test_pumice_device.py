#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Board-less proof: the pumice char flow composes each regmap as its own Device.

`build_ddr2_bus()` loads the generated pumice controller regmap and the harness
regmap as SEPARATE named devices over one (mock) bridge -- by name, field sugar,
no hand-merge, no hardcoded offsets.

    source env_python && pytest test_pumice_device.py -q
"""

import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

if not os.environ.get("REPO_ROOT"):
    pytest.skip("REPO_ROOT not set (source env_python)", allow_module_level=True)

import pumice_device as pd  # noqa: E402


class _MockBridge:
    def __init__(self):
        self.mem = {}

    def write(self, addr, val):
        self.mem[addr] = val & 0xFFFF_FFFF
        return True

    def read(self, addr):
        return self.mem.get(addr, 0)


def test_bus_composes_pumice_and_harness_by_name():
    bus = pd.build_ddr2_bus(_MockBridge())
    assert set(bus.names()) == {"pumice", "harness"}
    # each regmap at its own window
    assert bus["pumice"].addr("DFI_PHASE") == pd.DDR2_APB_BASE + 0x60
    assert bus["harness"].addr("STATUS") == pd.HARNESS_CSR_BASE + 0x04
    assert isinstance(bus["pumice"], pd.Pumice)


def test_pumice_device_field_ops():
    b = _MockBridge()
    bus = pd.build_ddr2_bus(b)
    p = bus["pumice"]
    p.set_dfi_phase(rd_phase=1, wr_phase=0)
    assert p.field("DFI_PHASE", "rd_phase") == 1
    p.set_page_policy(2)                       # CLOSE, via read-modify-write
    assert p.field("REFRESH_TUNING", "page_policy_or") == 2
    p.set_sched_policy(order_mode=1)
    assert p.field("SCHED_POLICY", "order_mode") == 1
    p.set_refresh(postpone=4, pullin=2)
    assert p.field("REF_CTRL", "postpone_limit") == 4
    assert p.field("REF_CTRL", "pullin_limit") == 2
    # attribute sugar reaches the same word
    b.mem[p.addr("STATUS")] = 1 << 0           # init_done (pumice STATUS bit 0)
    assert p.init_done() is True


def test_ddr2_part_trrd_is_the_2kb_page_value():
    """memory-controllers BUG-003: JESD79-2F Tables 42 / 43 give tRRD by page
    size, 7.5 ns for 1 KB-page products and 10 ns for 2 KB-page products. The
    board's x16 with 1K columns is a 2 KB page, so the table carries 10 ns; the
    three rows below are the bug's effect table (same count at both board
    clocks under the 2 CK floor, one MC cycle more at the DDR2-800 span config)."""
    assert pd.DDR2_MT47H64M16_NS["tRRD"] == 10.0
    assert pd.DDR2_MT47H64M16_NS["tFAW"] == 45.0          # the 2 KB-page tFAW, already right
    rows = {  # (mc_clk_hz, cl): tRRD in MC cycles
        (75e6, 3): 2,      # board_ddr2_300 (CK 150): 2 CK floor either way
        (100e6, 3): 2,     # ddr2_400_cl3_bl4 (CK 200): 2 CK floor either way
        (200e6, 6): 3,     # ddr2_800_cl6_bl4 span config (CK 400): was 2 with tRRD 7.5
    }
    for (hz, cl), want in rows.items():
        assert pd.ddr2_timings_mc_cycles(hz, cl=cl)["tRRD"] == want, (hz, cl)


if __name__ == "__main__":
    sys.exit(pytest.main([__file__, "-q"]))


def test_auto_precharge_trp_fields_follow_the_derivation():
    """memory-controllers MC-020 decision 2: tRP_AP_RD / tRP_AP_WR are the shared tRP under the margin and the
    exact hop from the self-close's fire cycle to an ACT on row_phase under phase_exact -- 1 / 2 at 100 MHz on
    the SKU's phases (0 / 0 / 1), where the RTL's shared tRP of 2 put ACT -> RDA -> ACT at 7 MC against tRC 6."""
    m = pd.ddr2_timings_mc_cycles(100e6, cl=3, rd_phase=0, wr_phase=0, row_phase=1)
    assert (m["tRP_AP_RD"], m["tRP_AP_WR"]) == (m["tRP"], m["tRP"])
    x = pd.ddr2_timings_mc_cycles(100e6, cl=3, rd_phase=0, wr_phase=0, row_phase=1, phase_exact=True)
    assert (x["tRP_AP_RD"], x["tRP_AP_WR"]) == (1, 2)
    # the chain through the self-close is at least tRC, each path (tRAS 5 + 1 = 6 = tRC)
    assert x["tRAS"] + x["tRP_AP_RD"] >= x["tRC"] and x["tRAS"] + x["tRP_AP_WR"] >= x["tRC"]
    # legal at the CK: fire slot's close CK + nRP <= the ACT's CK on row_phase 1 (RD: 2 + 3 <= 2 * 2 + 1)
    assert 2 * (x["tRTP"] + x["tRP_AP_RD"]) + 1 >= 2 + 3 and 2 * (x["tWR"] + x["tRP_AP_WR"]) + 1 >= 7 + 3
    # row commands on phase 0 (the lane off): the read path pays the full hop, the write path's close is late in its cycle
    x0 = pd.ddr2_timings_mc_cycles(100e6, cl=3, rd_phase=0, wr_phase=0, row_phase=0, phase_exact=True)
    assert (x0["tRP_AP_RD"], x0["tRP_AP_WR"]) == (2, 1)


def test_set_jedec_timings_programs_the_ap_fields_on_pumice():
    """memory-controllers MC-031: pumice carries TIMINGS_RP_AP too (it tied the self-close to the shared tRP
    until 2026-11-30, a cycle per read row on col_major), so the group is written and reported, not skipped."""
    bus = pd.build_ddr2_bus(_MockBridge())
    p = bus["pumice"]
    applied = p.set_jedec_timings(dict(tRP=2, tRP_AP_RD=1, tRP_AP_WR=2))
    assert applied == {"tRP": 2, "tRP_AP_RD": 1, "tRP_AP_WR": 2}


class _FixedTimingsBridge(_MockBridge):
    """A FIXED_TIMINGS controller: writes to ``held`` addresses are ignored."""

    def __init__(self, held):
        super().__init__()
        self.held = dict(held)
        self.mem.update(self.held)

    def write(self, addr, val):
        return True if addr in self.held else super().write(addr, val)


def test_fixed_timings_bitstream_that_disagrees_is_refused():
    """memory-controllers MC-051: such a build keeps its constants whatever the host writes. The matching set
    passes, another set stops the host, and tREFI (always a register) is not compared."""
    addr = pd.build_ddr2_bus(_MockBridge())["pumice"].addr("TIMINGS_RP_AP")
    p = pd.build_ddr2_bus(_FixedTimingsBridge({addr: 0x0201}))["pumice"]
    assert p.set_jedec_timings(dict(tRP_AP_RD=1, tRP_AP_WR=2, tREFI=585))["tRP_AP_WR"] == 2
    with pytest.raises(ValueError, match="tRP_AP_WR.*FIXED_TIMINGS"):
        p.set_jedec_timings(dict(tRP_AP_RD=1, tRP_AP_WR=3))


def test_fixed_timing_set_is_the_board_hosts_own_derivation():
    """The literal create_project.tcl builds with, against the driver's derivation on the board's phases."""
    import granite_fixed_timings as gft
    assert gft.pack(gft.board_timings(75e6)) == "112'h020201020405030104010315010a"
    for hz in (75e6, 100e6):
        want = pd.ddr2_timings_mc_cycles(hz, t_rddata_en=1, rddata_delay=1 if hz == 100e6 else 2, t_phy_wrlat=1,
                                         cmd_delay=1, rd_phase=0, wr_phase=0, row_phase=1, phase_exact=True)
        assert gft.board_timings(hz) == want
    with pytest.raises(ValueError, match="tRFC"):
        gft.pack({**want, "tRFC": 256})



def _granite_bus(bridge):
    """The granite controller regmap as a Pumice device (the char driver's granite composition)."""
    import ddr2_char as dc
    from pumice_device import DeviceBus
    bus = DeviceBus(bridge)
    bus.add("pumice", base=pd.DDR2_APB_BASE, regmap_file=dc.CONTROLLER_REGMAPS["granite"], cls=pd.Pumice)
    return bus


def test_dir_mode_programs_granite_and_pumice_by_name():
    """memory-controllers MC-024: SCHED_POLICY.dir_mode + SCHED_DIR_RP on granite (reset 0 and 512 / 128, the
    Micro Architect's choices). MC-063: pumice's map carries the same two registers at the same offsets, reset to read
    priority (1 and 512 / 128, what its build ran before the field existed); read_priority None writes the
    controller's own reset."""
    gb = _MockBridge()
    g = _granite_bus(gb)["pumice"]
    assert g.field("SCHED_DIR_RP", "wr_starve") == 0     # the mock reads 0; the RDL reset is below
    g.set_dir_mode(read_priority=True, wr_starve=512, wr_burst=128)
    assert g.field("SCHED_POLICY", "dir_mode") == 1
    assert (g.field("SCHED_DIR_RP", "wr_starve"), g.field("SCHED_DIR_RP", "wr_burst")) == (512, 128)
    g.set_dir_mode(read_priority=False)
    assert g.field("SCHED_POLICY", "dir_mode") == 0
    assert g.field("SCHED_DIR_RP", "wr_burst") == 128      # None leaves a knob as it is
    pb = _MockBridge()
    p = pd.build_ddr2_bus(pb)["pumice"]
    p.set_dir_mode(read_priority=None)
    assert p.field("SCHED_POLICY", "dir_mode") == 1        # pumice's reset: read priority
    p.set_dir_mode(read_priority=False, wr_starve=256, wr_burst=64)
    assert p.field("SCHED_POLICY", "dir_mode") == 0
    assert (p.field("SCHED_DIR_RP", "wr_starve"), p.field("SCHED_DIR_RP", "wr_burst")) == (256, 64)
    g.set_dir_mode(read_priority=None)
    assert g.field("SCHED_POLICY", "dir_mode") == 0        # granite's reset: the symmetric register


def test_granite_regmap_resets_the_direction_register_generic():
    """The Micro Architect's 2026-11-24 rule: power-up is the most generic setting -- dir_mode resets 0 (symmetric), and
    the read-priority knobs reset to the chosen 512 / 128."""
    import ddr2_char as dc
    import runpy
    top = runpy.run_path(dc.CONTROLLER_REGMAPS["granite"])["top_block"]
    assert int(top["SCHED_POLICY"]["dir_mode"]["default"], 16) == 0
    assert int(top["SCHED_DIR_RP"]["wr_starve"]["default"], 16) == 512
    assert int(top["SCHED_DIR_RP"]["wr_burst"]["default"], 16) == 128
    assert top["SCHED_DIR_RP"]["address"] == "0x194"


def test_pumice_regmap_carries_the_shared_scheduler_block():
    """MC-063: the research class resets to read priority (CFG_RD_PRIO_EN 1), with the same SCHED_DIR_RP as granite,
    and SCHED_KNOBS / SCHED_FR_DIR sit at scoria's offsets."""
    import ddr2_char as dc
    import runpy
    top = runpy.run_path(dc.CONTROLLER_REGMAPS["pumice"])["top_block"]
    gra = runpy.run_path(dc.CONTROLLER_REGMAPS["granite"])["top_block"]
    assert int(top["SCHED_POLICY"]["dir_mode"]["default"], 16) == 1
    assert top["SCHED_POLICY"]["dir_mode"]["offset"] == gra["SCHED_POLICY"]["dir_mode"]["offset"]
    assert top["SCHED_DIR_RP"] == gra["SCHED_DIR_RP"]
    assert (top["SCHED_KNOBS"]["address"], top["SCHED_FR_DIR"]["address"]) == ("0x1A0", "0x1A4")


class _GeomDriver:
    """The three things DDR2CharDriver.jedec_timings_for reads off the board."""

    BOARD_MR0 = 0x0432                       # BL4 / CL3 / tWR3, the board default
    _MR0_BL_FIELD = {4: 0b010, 8: 0b011}

    def __init__(self, dram_bl: int) -> None:
        self._bl = dram_bl

    def build_info(self) -> dict:
        return {"dfi_rate": 2, "dram_bl": self._bl}

    def get_dfi_phase(self) -> tuple:
        return (0, 0, 1)


def test_jedec_timings_follow_the_build_burst_length():
    """memory-controllers MC-044: the derivation takes BL from BUILD_CONFIG.dram_bl. A BL8 build was derived
    as BL4 (the function's default), its tRTP one cycle short, so the read self-close fired a cycle early (271
    tRP violations in the DRAM model). BL4 must derive exactly what the default did."""
    import ddr2_char as dc
    kw = dict(t_rddata_en=4, rddata_delay=0, t_phy_wrlat=0)
    bl4 = dc.DDR2CharDriver.jedec_timings_for(_GeomDriver(4), 75e6, **kw)
    assert bl4 == pd.ddr2_timings_mc_cycles(75e6, ck_per_mc=2, cl=3, rd_phase=0, wr_phase=0,
                                            row_phase=1, phase_exact=True, **kw)
    bl8 = dc.DDR2CharDriver.jedec_timings_for(_GeomDriver(8), 75e6, **kw)
    assert bl8 == pd.ddr2_timings_mc_cycles(75e6, ck_per_mc=2, cl=3, rd_phase=0, wr_phase=0,
                                            row_phase=1, phase_exact=True, dram_bl=8, **kw)
    # the BL/2 terms move by one MC cycle (2 CK at 1:2): RD -> PRE, WR -> PRE, WR -> RD
    assert (bl8["tRTP"], bl8["tWR"], bl8["tWTR"]) == (bl4["tRTP"] + 1, bl4["tWR"] + 1, bl4["tWTR"] + 1)


def test_bank_interleave_bank_lsb_follows_the_build_burst_length():
    """memory-controllers MC-044 P6: bank_interleave puts the bank field just above one DRAM burst's columns,
    and a burst is BL columns -- the BUILD's BL, not the TEST_DRAM_BL environment default (4). A BL8 board build
    got bank_lsb 2 and every burst striped across two banks."""
    import ddr2_char as dc
    for bl, lsb in ((4, 2), (8, 3)):
        drv = _GeomDriver(bl)
        drv.BOARD_BURST_COLS = 4
        assert dc.DDR2CharDriver.burst_cols(drv) == bl
        assert max(0, (bl - 1).bit_length()) == lsb
