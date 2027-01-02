"""DDR4 device-timing checks against JESD79-4 for the diorite model (memory-controllers MC-066).

The class under test is the overlay's DDR4_X32 (upstream DDR4 on a 32-bit channel). Each test pins one constraint to the
JEDEC value it comes from, through the probe / issue harness: the gate must open exactly at the JEDEC cycle, a cycle
early is blocked. DDR4-1600K (11-11-11, tCK 1.25 ns) is the diorite point; DDR4-2400R is the second bin.
"""
import pytest

import ramulator
import tests.device_timings.harness as device_timings


pytestmark = pytest.mark.device_timings


def make_dut(timing_preset="DDR4_1600K", org_preset="DDR4_4Gb_x8_w32", cls=None, **overrides):
    dram_cls = cls or ramulator.dram.DDR4_X32
    return device_timings.DeviceUnderTest(dram_cls(org_preset=org_preset, timing_preset=timing_preset, **overrides))


def bk(dut, group, bank, row=0, col=0):
    return dut.addr_vec(Rank=0, BankGroup=group, Bank=bank, Row=row, Column=col)


# ---- presets: the JEDEC numbers themselves -----------------------------------

def test_1600k_bin_resolves_the_jedec_values_for_a_1kb_page():
    t = make_dut("DDR4_1600K").timings
    # 11-11-11 at 1.25 ns: tRCD / tRP 13.75 ns, tRAS 35 ns, tRC 48.75 ns, tWR 15 ns, tRTP 7.5 ns, CWL 9
    assert (t["nCL"], t["nRCD"], t["nRP"], t["nRAS"], t["nRC"]) == (11, 11, 11, 28, 39)
    assert (t["nWR"], t["nRTP"], t["nCWL"], t["nBL"]) == (12, 6, 9, 4)
    # tCCD_S 4 nCK, tCCD_L max(5 nCK, 6.25 ns) = 5; tWTR_S max(2 nCK, 2.5 ns) = 2, tWTR_L max(4 nCK, 7.5 ns) = 6
    assert (t["nCCDS"], t["nCCDL"], t["nWTRS"], t["nWTRL"]) == (4, 5, 2, 6)
    # x8 = 1 KB page: tRRD_S max(4 nCK, 5 ns) = 4, tRRD_L max(4 nCK, 6 ns) = 5, tFAW 25 ns = 20
    assert (t["nRRDS"], t["nRRDL"], t["nFAW"]) == (4, 5, 20)
    # tRFC(4 Gb) 260 ns = 208 nCK, tREFI 7.8 us = 6240 nCK
    assert (t["nRFC"], t["nREFI"]) == (208, 6240)


def test_1600j_and_1600l_bins_move_only_the_cl_trcd_trp_trio():
    j, k, l = (make_dut(b).timings for b in ("DDR4_1600J", "DDR4_1600K", "DDR4_1600L"))
    assert [(x["nCL"], x["nRCD"], x["nRP"]) for x in (j, k, l)] == [(10, 10, 10), (11, 11, 11), (12, 12, 12)]
    assert [x["nRC"] for x in (j, k, l)] == [38, 39, 40]
    for key in ("nRAS", "nWR", "nRTP", "nCWL", "nCCDS", "nCCDL", "nRRDS", "nRRDL", "nFAW", "nWTRS", "nWTRL"):
        assert j[key] == k[key] == l[key], key


def test_2400r_bin_second_preset():
    t = make_dut("DDR4_2400R").timings
    # 16-16-16 at 0.833 ns: tRAS 32 ns -> 39, tRC 46.16 ns -> 55; tCCD_L 5 ns = 6; tWTR_L 7.5 ns = 9; CWL 12
    assert (t["nCL"], t["nRCD"], t["nRP"], t["nRAS"], t["nRC"], t["nCWL"]) == (16, 16, 16, 39, 55, 12)
    assert (t["nCCDS"], t["nCCDL"], t["nWTRL"], t["nRTP"], t["nWR"]) == (4, 6, 9, 9, 18)
    # 1 KB page: tRRD_S 4, tRRD_L 6 (4.9 ns), tFAW 21 ns = 26 (the 1 KB column of Table 108 at 2400)
    assert (t["nRRDS"], t["nRRDL"], t["nFAW"]) == (4, 6, 26)


def test_the_x32_channel_is_one_32_byte_burst_per_bl8_and_16_banks():
    dram = ramulator.dram.DDR4_X32(org_preset="DDR4_4Gb_x8_w32", timing_preset="DDR4_1600K")
    org, _ = dram.resolve()
    assert ramulator.dram.DDR4_X32.internal_prefetch_size == 8
    assert org["channel_width"] == 32 and org["dq"] == 8
    assert 8 * org["channel_width"] // 8 == 32                      # one BL8 burst = 32 B = one 256-bit AXI beat
    assert org["bankgroup"] * org["bank"] == 16


def test_x32_class_resolves_the_same_timings_as_upstream_ddr4_x8():
    mine = make_dut("DDR4_1600K").timings
    up = ramulator.dram.DDR4(org_preset="DDR4_4Gb_x8", timing_preset="DDR4_1600K").resolve()[1]
    for key in ("nCL", "nRCD", "nRP", "nRAS", "nRC", "nWR", "nRTP", "nCWL", "nCCDS", "nCCDL", "nRRDS", "nRRDL", "nFAW",
                "nWTRS", "nWTRL", "nRFC", "nREFI"):
        assert mine[key] == up[key], key


def test_a_2kb_page_x16_part_takes_the_2kb_trrd_tfaw_column():
    # the contrast that shows tRRD / tFAW follow the device page, not the channel width (upstream x16, 2 KB page)
    t = ramulator.dram.DDR4(org_preset="DDR4_4Gb_x16", timing_preset="DDR4_1600K").resolve()[1]
    assert (t["nRRDS"], t["nRRDL"], t["nFAW"]) == (5, 6, 28)


# ---- command gates ------------------------------------------------------------

def test_act_to_rd_is_trcd_and_act_to_prepb_is_tras():
    dut = make_dut()
    t = dut.timings
    a = bk(dut, 0, 0, row=7)
    dut.issue("ACT", a, clk=0)
    dut.assert_earliest_ready_at("RD", a, t["nRCD"])
    dut.assert_earliest_ready_at("PREpb", a, t["nRAS"])


def test_act_to_act_same_bank_is_trc():
    dut = make_dut()
    t = dut.timings
    a = bk(dut, 0, 0, row=7)
    dut.issue("ACT", a, clk=0)
    dut.issue("PREpb", a, clk=t["nRAS"])
    dut.assert_earliest_ready_at("ACT", a, max(t["nRC"], t["nRAS"] + t["nRP"]))


def test_act_to_act_is_trrd_l_in_the_same_group_and_trrd_s_across_groups():
    dut = make_dut()
    t = dut.timings
    dut.issue("ACT", bk(dut, 0, 0, row=1), clk=0)
    dut.assert_earliest_ready_at("ACT", bk(dut, 0, 1, row=1), t["nRRDL"])
    dut.assert_earliest_ready_at("ACT", bk(dut, 1, 0, row=1), t["nRRDS"])


def test_fifth_act_waits_for_tfaw():
    dut = make_dut()
    t = dut.timings
    for g in range(4):
        dut.issue("ACT", bk(dut, g, 0, row=1), clk=g * t["nRRDS"])
    # four ACTs spaced tRRD_S; the fifth (another bank of group 0) is gated by tFAW from the first, not by tRRD
    assert 4 * t["nRRDS"] < t["nFAW"]
    dut.assert_earliest_ready_at("ACT", bk(dut, 0, 1, row=1), t["nFAW"])


def test_rd_to_rd_is_tccd_l_in_the_same_group_and_tccd_s_across_groups():
    dut = make_dut()
    t = dut.timings
    a, b, c = bk(dut, 0, 0, row=1), bk(dut, 0, 1, row=1), bk(dut, 1, 0, row=1)
    for i, x in enumerate((a, b, c)):
        dut.issue("ACT", x, clk=i * t["nRRDL"])
    start = 2 * t["nRRDL"] + t["nRCD"]
    dut.issue("RD", a, clk=start)
    dut.assert_earliest_ready_at("RD", b, start + t["nCCDL"])
    dut.assert_earliest_ready_at("RD", c, start + t["nCCDS"])


def test_wr_to_rd_is_cwl_bl_twtr_l_same_group_and_twtr_s_across_groups():
    dut = make_dut()
    t = dut.timings
    a, b, c = bk(dut, 0, 0, row=1), bk(dut, 0, 1, row=1), bk(dut, 1, 0, row=1)
    for i, x in enumerate((a, b, c)):
        dut.issue("ACT", x, clk=i * t["nRRDL"])
    start = 2 * t["nRRDL"] + t["nRCD"]
    dut.issue("WR", a, clk=start)
    dut.assert_earliest_ready_at("RD", b, start + t["nCWL"] + t["nBL"] + t["nWTRL"])
    dut.assert_earliest_ready_at("RD", c, start + t["nCWL"] + t["nBL"] + t["nWTRS"])


def test_rd_to_wr_is_cl_bl_plus_2_minus_cwl():
    dut = make_dut()
    t = dut.timings
    a, c = bk(dut, 0, 0, row=1), bk(dut, 1, 0, row=1)
    dut.issue("ACT", a, clk=0)
    dut.issue("ACT", c, clk=t["nRRDS"])
    start = t["nRRDS"] + t["nRCD"]
    dut.issue("RD", a, clk=start)
    dut.assert_earliest_ready_at("WR", c, start + t["nCL"] + t["nBL"] + 2 - t["nCWL"])


def test_rd_to_prepb_is_plain_trtp_not_the_ddr2_burst_form():
    # DDR4 counts tRTP from the RD command: RD -> PRE = tRTP (6 CK), under tRAS from the ACT. The DDR2 form
    # (nBL + nRTP - 2) would be 8.
    dut = make_dut()
    t = dut.timings
    a = bk(dut, 0, 0, row=1)
    dut.issue("ACT", a, clk=0)
    start = t["nRCD"]
    dut.issue("RD", a, clk=start)
    assert t["nRTP"] == 6
    dut.assert_earliest_ready_at("PREpb", a, max(start + t["nRTP"], t["nRAS"]))
    # past tRAS the RD term alone decides
    dut = make_dut()
    dut.issue("ACT", a, clk=0)
    late = t["nRAS"] + 10
    dut.issue("RD", a, clk=late)
    dut.assert_earliest_ready_at("PREpb", a, late + t["nRTP"])


def test_wr_to_prepb_is_cwl_bl_twr():
    dut = make_dut()
    t = dut.timings
    a = bk(dut, 0, 0, row=1)
    dut.issue("ACT", a, clk=0)
    late = t["nRAS"] + 10
    dut.issue("WR", a, clk=late)
    dut.assert_earliest_ready_at("PREpb", a, late + t["nCWL"] + t["nBL"] + t["nWR"])


def test_prepb_to_act_is_trp():
    dut = make_dut()
    t = dut.timings
    a = bk(dut, 0, 0, row=1)
    dut.issue("ACT", a, clk=0)
    dut.issue("PREpb", a, clk=t["nRAS"])
    dut.assert_earliest_ready_at("ACT", a, t["nRAS"] + t["nRP"])


def test_2400r_same_group_gates_follow_the_slower_bin():
    dut = make_dut("DDR4_2400R")
    t = dut.timings
    dut.issue("ACT", bk(dut, 0, 0, row=1), clk=0)
    dut.assert_earliest_ready_at("ACT", bk(dut, 0, 1, row=1), t["nRRDL"])
    dut.assert_earliest_ready_at("ACT", bk(dut, 2, 0, row=1), t["nRRDS"])
