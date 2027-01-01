# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Board-less checks of the gabbro char host: the DDR3 timing derivation, the
k7ddrphy alignment at the board clocks, the geometry pumice_char's profiles
run on, and the gabbro-vs-granite comparison. No simulator, no board.

The derivation is held to gabbro's own RDL resets: the margin rule
(phase_exact=False) must reproduce every TIMINGS_* / init-wait reset that the
RDL derives for the clock it names, so the host and the RTL cannot drift.
"""
from __future__ import annotations

import csv
import os
import sys

import pytest

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)

from gabbro_device import (  # noqa: E402
    GABBRO_REGMAP, Gabbro, ddr3_aux_timings, ddr3_timings_mc_cycles,
    k7ddrphy_alignment, k7ddrphy_rtw_floor)
import gabbro_char_profiles as gcp  # noqa: E402
import half_burst_family as hbf  # noqa: E402  (pumice_char's, on the path via gcp)

pc = gcp.pc
_RESULTS = os.path.join(os.path.dirname(_HERE), "results")
sys.path.insert(0, _RESULTS)
import compare_gabbro_granite as cgg  # noqa: E402

#: gabbro's geometry as gabbro_char_profiles.gabbro_geometry builds it from the
#: bitstream (beat_bytes = the 32-byte DRAM burst: see that module's doc)
GEOM = pc.Geometry(col_width=10, bank_width=3, row_width=15, byte_offset=2,
                   beat_bytes=32)


def _ctrl() -> Gabbro:
    return Gabbro(None, "gabbro", regs_base=0, regmap_file=GABBRO_REGMAP)


def _derive(hz, exact):
    a = k7ddrphy_alignment(hz)
    return a, ddr3_timings_mc_cycles(hz, cl=a.cl, cwl=a.cwl, rd_phase=a.rd_phase,
                                     wr_phase=a.wr_phase, phase_exact=exact,
                                     rtw_floor=k7ddrphy_rtw_floor(a))


def test_margin_rule_reproduces_the_rdl_resets_at_the_rdl_clock():
    c = _ctrl()
    hz = 100_000_000 if c.field_default("INIT_TIMING0", "t_init_wait") == 50000 else 80_000_000
    _, t = _derive(hz, exact=False)
    regs = {"TIMINGS_RC_RCD_RP_RAS": ("tRC", "tRCD", "tRP", "tRAS"),
            "TIMINGS_RFC_REFI": ("tRFC",),
            "TIMINGS_RRD_FAW_WTR_CCD": ("tRRD", "tFAW", "tWTR", "tCCD"),
            "TIMINGS_CL_CWL_WR": ("tWR",), "TIMINGS_RTP_RTW": ("tRTP",),
            "TIMINGS_RP_AP": ("tRP_AP_RD", "tRP_AP_WR")}
    got = {k: t[k] for ks in regs.values() for k in ks}
    want = {k: c.field_default(r, k) for r, ks in regs.items() for k in ks}
    assert got == want, f"at {hz / 1e6} MHz"
    aux = ddr3_aux_timings(hz)
    for reg, f in (("INIT_TIMING0", "t_init_wait"), ("INIT_TIMING0", "t_dll_wait"),
                   ("INIT_TIMING1", "t_mrd_wait"), ("INIT_TIMING2", "t_xpr_wait"),
                   ("INIT_TIMING2", "t_zqinit_wait"), ("ZQ_CFG", "t_zqcs")):
        assert aux[f] == c.field_default(reg, f), f


def test_phase_exact_at_100mhz_is_the_jedec_ck_count():
    a, t = _derive(100e6, exact=True)
    assert (a.cl, a.cwl, a.rd_phase, a.wr_phase) == (6, 5, 2, 3)
    assert t == dict(tRCD=1, tRP=2, tRAS=4, tRC=5, tWR=5, tRP_AP_RD=1, tRP_AP_WR=1,
                     tRTP=2, tRRD=1, tFAW=5, tRFC=26, tREFI=780, tCCD=1, tWTR=4,
                     tRTW=7)
    # ACT (phase 0) -> RD (phase 2) one cycle on is 6 CK >= tRCD 13.75 ns
    assert 4 * t["tRCD"] + 2 >= 13.75 / 2.5
    # WR (phase 3) -> RD (phase 2): CWL 5 + BL/2 4 + tWTR 4 CK = 13
    assert 4 * t["tWTR"] - 1 >= 13


def test_k7ddrphy_alignment_carries_the_controller_side_knobs():
    for hz in (80e6, 100e6):
        a = k7ddrphy_alignment(hz)
        assert (a.phy_read_latency, a.phy_write_latency) == (8, 1)
        assert (a.t_phy_wrdata, a.odt_static) == (1, 1)
        assert (a.t_rddata_en, a.t_phy_wrlat, a.cmd_delay, a.rddata_delay) == (0, 0, 0, 0)


def _scenarios(profile, beat=32):
    """The scenarios gabbro_run_profile hands run_matrix for a profile on a
    `beat`-byte port (32 = the 256-bit board build)."""
    from dataclasses import replace
    p = pc.RUN_PROFILES[profile]
    over = gcp.gabbro_sc_over(profile, dict(p.get("sc_over") or {}), beat, 32)
    return [replace(sc, **over) for sc in pc.build_suite(p["level"], families=p["families"])]


def test_profiles_run_full_32_byte_beats_on_the_256_bit_board():
    every = _scenarios("every")
    assert {s.axi_size for s in every} == {5}                    # one beat = one DFI word
    assert {s.burst_len for s in every} == {4, 8, 16}            # granite's burst lengths
    half = _scenarios("half_burst")
    assert {(s.axi_size, s.burst_len) for s in half} == {(4, 1)}  # a narrow 16 B half of 32 B
    win = _scenarios("windows")
    # 8-byte-beat builders: 8 full beats in 8 B beats, the driver issues 8 x 32 B
    assert {(s.axi_size, s.burst_len, s.threads) for s in win} == {(3, 32, 4)}
    assert [s.name for s in win] == ["mixed_bl8", "row_thrash_bl8", "random_bl8"]


def test_profiles_on_a_128_bit_build():
    assert {s.axi_size for s in _scenarios("every", 16)} == {4}
    assert {(s.axi_size, s.burst_len) for s in _scenarios("half_burst", 16)} == {(4, 1)}
    assert {s.burst_len for s in _scenarios("windows", 16)} == {16}
    with pytest.raises(ValueError):        # half a 32 B burst does not fit an 8 B port
        _scenarios("half_burst", 8)


class _Bus:
    def __init__(self):
        self.mem = {}

    def read(self, a):
        return self.mem.get(a, 0)

    def write(self, a, v):
        self.mem[a] = v
        return True


def _drv(beat=32, env=None):
    from gabbro_char import GabbroCharDriver
    d = GabbroCharDriver(bridge=_Bus(), board=None, env=dict(env or {}))
    d.num_gen = 4
    d._beat_bytes_cache = beat     # BUILD_DATA_CFG.axi_data_width / 8 of the bitstream
    return d


def test_driver_issues_8_byte_programs_as_full_beats():
    d = _drv()
    # what pumice_char.measure_half_burst reads: one DRAM burst = 4 x 8 B = 32 B
    assert d.burst_len_multiple * 8 == 32
    d.program_wr_engine(start_addr=0x1000, burst_len=32, txn_count=5, stride_0=256,
                        axi_size=pc.dc.AXI_SIZE_8, data_mode=True, gen=1)
    f = d.chargen.field
    assert f("WR_GEN1_BLEN_TXN", "burst_len") == 8
    assert f("WR_GEN1_AXI_ATTR", "axi_size") == 5
    assert d.chargen.read("WR_GEN1_STRIDE_0") == 256
    with pytest.raises(ValueError):          # ragged: not whole 32-byte beats
        d.program_rd_engine(start_addr=0, burst_len=6, txn_count=1, axi_size=3, gen=0)
    with pytest.raises(ValueError):          # misaligned to the 32-byte beat
        d.program_rd_engine(start_addr=0x10, burst_len=8, txn_count=1, axi_size=3, gen=0)
    with pytest.raises(ValueError):          # wider than the port
        d.program_rd_engine(start_addr=0, burst_len=1, txn_count=1, axi_size=6, gen=0)
    d.program_rd_engine(start_addr=0, burst_len=4, txn_count=1, gen=2)   # default: full beat
    assert f("RD_GEN2_AXI_ATTR", "axi_size") == 5
    d16 = _drv(16)                           # a 128-bit build: halves, 16-byte beats
    d16.program_wr_engine(start_addr=0x1000, burst_len=16, txn_count=5, stride_0=128,
                          axi_size=pc.dc.AXI_SIZE_8, gen=1)
    assert (d16.chargen.field("WR_GEN1_BLEN_TXN", "burst_len"),
            d16.chargen.field("WR_GEN1_AXI_ATTR", "axi_size")) == (8, 4)
    d.program_rd_engine(start_addr=0, burst_len=1, txn_count=1, axi_size=4,
                        idx1_bit=True, idx1_shift=3, gap_sweep=True, gen=0)
    assert (f("RD_GEN0_BLEN_TXN", "burst_len"), f("RD_GEN0_AXI_ATTR", "idx1_shift"),
            f("RD_GEN0_AXI_ATTR", "idx1_bit"), f("RD_GEN0_AXI_ATTR", "gap_sweep")) == (1, 3, 1, 1)


def test_driver_refuses_ddr2_only_knobs():
    d = _drv()
    with pytest.raises(ValueError):
        d.set_refresh(mode=2)


def _lane_drv(env=None):
    """A driver whose bitstream facts (BUILD_CLK_HZ, dfi_rate) are fixed, not
    read over a bus: the board's 100 MHz / nphases 4. `env` = the run's
    TEST_* knobs, handed in explicitly."""
    d = _drv(env=env)
    d.alignment = k7ddrphy_alignment(100e6)
    d._build_cache = {"dfi_rate": 4, "dram_bl": 8}
    return d


def test_row_lane_fields_exist_where_granite_has_them():
    c = _ctrl()
    # granite's names; dual_issue at granite's bit, row_phase at granite's
    # [15:13] (3 bits since the 2026-12-28 register convergence)
    # reset 1 since MC-063 (granite's, CFG_DUAL_ISSUE); the lane stays inert
    # at reset because all three DFI_PHASE phases reset equal
    assert c.field_default("SCHED_POLICY", "dual_issue") == 1
    assert c.field_default("DFI_PHASE", "rd_phase") == c.field_default("DFI_PHASE", "wr_phase") == 0
    assert c.field_default("DFI_PHASE", "row_phase") == 0
    rm = c.regs
    assert tuple(rm._field_lo_width("SCHED_POLICY", "dual_issue"))[:2] == (12, 1)
    assert tuple(rm._field_lo_width("DFI_PHASE", "row_phase"))[:2] == (13, 3)
    assert tuple(rm._field_lo_width("DFI_PHASE", "rd_phase"))[:2] == (0, 3)
    assert tuple(rm._field_lo_width("DFI_PHASE", "wr_phase"))[:2] == (4, 3)


def test_row_lane_is_the_gabbro_sku():
    """pumice_char's ControllerConfig.apply with no TEST_DUAL_ISSUE /
    TEST_ROW_PHASE: it passes row_phase None and dual_issue None for a
    controller its SKU table does not know; gabbro programs the lane ON with
    every row command on phase 0, clear of the k7ddrphy's rd 2 / wr 3."""
    d = _lane_drv()                        # no TEST_* knobs
    d.set_dfi_phase(0, 0, row_phase=None)
    d.set_sched_policy(order_mode=0, dual_issue=None, fast_rd_release=True)
    f = d.ctrl.regs.field
    assert (f("SCHED_POLICY", "dual_issue"), f("DFI_PHASE", "row_phase")) == (1, 0)
    # pumice_char's DDR2 default row phase (1) is not gabbro's
    d.set_dfi_phase(0, 0, row_phase=1)
    assert f("DFI_PHASE", "row_phase") == 0
    # the k7ddrphy alignment written by set_controller_cfg survives the row write
    d.ctrl.set_phy_alignment(d.alignment)
    d.set_dfi_phase(0, 0, row_phase=None)
    assert (f("DFI_PHASE", "rd_phase"), f("DFI_PHASE", "wr_phase"),
            f("DFI_PHASE", "row_phase")) == (2, 3, 0)
    # TEST_DUAL_ISSUE=0 arrives as an explicit False
    d.set_sched_policy(dual_issue=False)
    assert f("SCHED_POLICY", "dual_issue") == 0


def test_row_phase_override_and_refusals():
    d = _lane_drv(env={"TEST_ROW_PHASE": "1"})
    d.set_dfi_phase(0, 0, row_phase=None)
    assert d.ctrl.regs.field("DFI_PHASE", "row_phase") == 1 and d.row_phase == 1
    # the derivation is phase-exact on the programmed row phase
    t1 = d.jedec_timings_for(100e6)
    assert t1 == ddr3_timings_mc_cycles(100e6, cl=6, cwl=5, rd_phase=2, wr_phase=3,
                                        row_phase=1, wr_ap_ck=d.ctrl.mr0_write_recovery_ck(),
                                        rtw_floor=k7ddrphy_rtw_floor(d.alignment))
    d.set_row_phase(0)
    t0 = d.jedec_timings_for(100e6)
    assert t0 == ddr3_timings_mc_cycles(100e6, cl=6, cwl=5, rd_phase=2, wr_phase=3,
                                        row_phase=0, wr_ap_ck=d.ctrl.mr0_write_recovery_ck(),
                                        rtw_floor=k7ddrphy_rtw_floor(d.alignment))
    for bad in (2, 3):                        # the k7ddrphy column phases
        with pytest.raises(ValueError):
            _lane_drv(env={"TEST_ROW_PHASE": str(bad)}).set_dfi_phase(0, 0)
    with pytest.raises(ValueError):
        d.set_row_phase(4)                    # four phases on the board
    # a lane on a column phase is refused (the RTL gate would hold it off)
    d.row_phase = 2
    with pytest.raises(ValueError):
        d.set_sched_policy(dual_issue=True)


def test_geometry_and_strides():
    assert GEOM.device_bytes == 1 << 30 and GEOM.page_bytes == 4096
    assert GEOM.row_stride_same_bank == 32768
    sc = pc.Scenario(name="x", family=pc.FAM_INCREMENTAL, burst_len=8, axi_size=4)
    assert pc.strides_for(sc, GEOM) == (128, 0)


def test_half_burst_programs_cover_every_byte_once():
    prog = hbf.programs(hbf.FAM_HALF_PAIR, 8, GEOM, pc.dc, burst_bytes=32, threads=1)
    p = prog[0]
    assert (p["stride_0"], p["stride_1"], p["axi_size"], p["burst_len"]) == (32, 16, 4, 1)
    addrs = sorted(p["start_addr"] + (i >> 1) * 32 + (i & 1) * 16
                   for i in range(p["txn_count"]))
    assert addrs == list(range(0, 8 * 32, 16))


def _write(path, rows):
    cols = ["config", "scenario", "family", "burst_len", "txn_count", "gap", "id_mode",
            "ok", "mismatched", "bytes_moved", "clk_mhz", "wr_cycles", "wr_util",
            "wr_bw_mb_s", "rd_cycles", "rd_util", "rd_bw_mb_s"]
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=cols, restval="0")
        w.writeheader()
        for r in rows:
            w.writerow(r)


def test_compare_ratios_and_fraction_of_peak(tmp_path):
    g, b = tmp_path / "g", tmp_path / "b"
    g.mkdir()
    b.mkdir()
    base = dict(ok=1, mismatched=0, clk_mhz=100.0)
    _write(g / "char_granite_t_every_d.csv",
           [dict(base, config="defaults", scenario="s1", wr_bw_mb_s=400, rd_bw_mb_s=800),
            dict(base, config="defaults", scenario="s2", wr_bw_mb_s=200, rd_bw_mb_s=400),
            dict(base, config="open_page", scenario="s1", wr_bw_mb_s=1, rd_bw_mb_s=1)])
    _write(b / "char_gabbro_u_every_d.csv",
           [dict(base, config="defaults", scenario="s1", wr_bw_mb_s=800, rd_bw_mb_s=1600),
            dict(base, config="defaults", scenario="s2", wr_bw_mb_s=800, rd_bw_mb_s=400,
                 mismatched=3, ok=0)])
    out = tmp_path / "c.md"
    cgg.main(["--gabbro-tag", "u", "--gabbro-date", "d", "--granite-tag", "t",
              "--granite-date", "d", "--profiles", "every", "--gabbro-dir", str(b),
              "--granite-dir", str(g), "--out", str(out), "--gabbro-beat", "16"])
    text = out.read_text()
    # wr ratios 2 and 4 -> geomean 2.83; rd 2 and 1 -> 1.41; granite s1 wr 400/800 = 0.5,
    # gabbro s1 rd 1600/1600 = 1.0; the gabbro integrity counts reach the summary
    assert "| every | 2 | 2.83 | 1.41 |" in text
    assert "| defaults | s1 | 400.0 | 800.0 | 0.500 | 1.000 | 800.0 | 1600.0 | 0.500 | 1.000 | 2.00 | 2.00 |" in text
    assert "| 0 / 0 | 3 / 1 |" in text
    assert "open_page" not in text.split("## Summary")[1].split("### every")[1]


if __name__ == "__main__":
    sys.exit(pytest.main([__file__, "-q"]))


# ---- PERF_* counters (gabbro_perf) ------------------------------------------
import gabbro_perf as gp  # noqa: E402


def test_perf_registers_are_in_the_regmap():
    """Every counter the host reads exists by name, at the shared 0x300 block."""
    c = _ctrl()
    for lo, hi in gp.PERF_REGS.values():
        assert c.has(lo) and (hi is None or c.has(hi))
    assert c.has("PERF_CTRL") and c.has("PERF_INFO")
    assert c.addr("PERF_CTRL") == 0x300
    # the pool-age / queue-depth counters (MC-058), at granite's offsets
    for reg in gp.AGE_REGS.values():
        assert c.has(reg), reg
    assert c.addr("PERF_AGE_RET") == 0x350 and c.addr("PERF_QDEPTH_CFG") == 0x374
    assert c.addr("PERF_QDEPTH_RD_OVER") == 0x384


def test_perf_derived_figures():
    c = {k: 0 for k in gp.PERF_REGS}
    c.update(cycles=1000, cmd_rd=40, cmd_wr=40, cmd_act=10, cmd_pre=10,
             row_hit=30, row_empty=6, row_conflict=4, rd_lat_sum=800,
             rd_lat_cnt=20, rdq_occ_sum=2500)
    d = gp.derived(c, span=500)     # depth over the engine span, not cycles
    assert d["row_hit_pct"] == pytest.approx(75.0)
    assert d["row_conflict_pct"] == pytest.approx(10.0)
    assert d["rd_lat_avg_cyc"] == pytest.approx(40.0)
    assert d["rdq_depth_avg"] == pytest.approx(5.0)
    assert d["act_per_col"] == pytest.approx(10 / 80)
    assert d["mix_rd_pct"] == pytest.approx(40.0)
    empty = gp.derived({k: 0 for k in gp.PERF_REGS})
    assert empty["rd_lat_avg_cyc"] is None and empty["row_hit_pct"] is None
    assert empty["rdq_depth_avg"] is None            # no span given
    assert gp.fmt(empty["row_hit_pct"]) == "N/A" and gp.fmt(75.0) == "75.0"


class _FakeCtrl:
    def __init__(self, built: int):
        self.built, self.writes = built, []

    def has(self, reg):
        return True

    def field(self, reg, name):
        return self.built if reg == "PERF_INFO" else 7

    def write(self, reg, **kw):
        self.writes.append((reg, kw))


def test_perf_tracker_windows_and_no_op_without_counters():
    t = gp.PerfTracker(_FakeCtrl(built=1))
    t.cell, t.phase = 3, "rd"
    t.open()
    w = t.close()
    assert w is not None and (w.cell, w.phase) == (3, "rd")
    assert w.counters["cycles"] == 7 | (7 << 32)
    assert t.ctrl.writes == [("PERF_CTRL", {"snap": 1})] * 2
    assert t.close() is None            # a close with no open window
    off = gp.PerfTracker(_FakeCtrl(built=0))
    off.open()
    assert off.close() is None and off.ctrl.writes == []


def test_fixed_timing_set_is_the_hosts_own_derivation():
    """memory-controllers MC-051: the literal create_project.tcl builds with is what jedec_timings_for() programs,
    MR0's write recovery and the row phase included."""
    import gabbro_char as gc
    import gabbro_fixed_timings as gft
    c = _ctrl()
    code = (c.field_default("MR0", "VAL") >> 9) & 0x7
    assert gft.BOARD_MR0_WR_CK == {0: 16, 1: 5, 2: 6, 3: 7, 4: 8, 5: 10, 6: 12, 7: 14}[code]
    assert gft.BOARD_ROW_PHASE == gc.GABBRO_ROW_PHASE
    assert gft.board_timings(100e6) == _derive(100e6, exact=True)[1]
    assert gft.pack(gft.board_timings(100e6)) == "112'h010201010405050205010407011a"
    assert gft.pack(gft.board_timings(80e6)) == "112'h0102020203040502040104070115"
