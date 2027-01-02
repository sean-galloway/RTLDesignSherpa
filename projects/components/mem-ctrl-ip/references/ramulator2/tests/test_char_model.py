"""char_model.py builds the board's request streams: check it against the board
host's own stride table and the trace contract the frontend enforces.

Run from the repo root: `pytest projects/components/mem-ctrl-ip/references/ramulator2/tests -q`
"""
import importlib.util
import os
import sys

import re
import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(HERE, *[".."] * 6))
HOST = os.path.join(REPO_ROOT, "projects", "fpga-systems", "NexysA7", "mem-ctrl-ip-ddr2", "build-perf", "host")


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod          # dataclasses resolve annotations through sys.modules
    spec.loader.exec_module(mod)
    return mod


cm = _load("char_model", os.path.join(HERE, "..", "bin", "char_model.py"))

# The counters the board ran under before 2026-11-22 (the one-CK phase margin, DDR2_GRANITE_SKU100). The SKU's
# default is the phase-exact set since then (MC-020); a test that reproduces a board or proxy number recorded
# before that date pins the preset the number was made at.
MARGIN = "DDR2_GRANITE_SKU100"
# ... and the self-close reloading the shared tRP, as the margin's host programmed it (MC-020 decision 2)
MARGIN_AP = dict(t_rp_ap_rd=2, t_rp_ap_wr=2)



@pytest.fixture(scope="module")
def pumice_char():
    if HOST not in sys.path:
        sys.path.insert(0, HOST)
    return pytest.importorskip("pumice_char")


def test_geometry_matches_the_board_host(pumice_char):
    g = pumice_char.DEFAULT_GEOM
    assert (cm.GEOM.page_bytes, cm.GEOM.bank_stride, cm.GEOM.row_stride_same_bank, cm.GEOM.device_bytes) == (
        g.page_bytes, g.bank_stride, g.row_stride_same_bank, g.device_bytes)


@pytest.mark.parametrize("family", ["incremental", "row_major", "col_major", "col_major_interleaved"])
@pytest.mark.parametrize("bl", [4, 8, 16])
def test_stride_families_reproduce_strides_for(pumice_char, family, bl):
    sc_host = pumice_char.Scenario(f"{family}_bl{bl}", family, burst_len=bl, txn_count=300)
    stride, wrap = pumice_char.strides_for(sc_host, pumice_char.DEFAULT_GEOM)
    expect = [(i * stride) & wrap if wrap else i * stride for i in range(300)]
    walks, rwalks = cm.injector_walks(cm.Scenario(sc_host.name, family, burst_len=bl, txn_count=300))
    assert walks == [expect] and rwalks is walks


def test_row_thrash_alternates_two_rows_of_one_bank_per_injector():
    sc = cm.Scenario("row_thrash_bl8", "row_thrash", burst_len=8, txn_count=64, threads=4)
    walks, _ = cm.injector_walks(sc)
    assert len(walks) == 4
    for g, w in enumerate(walks):
        rows = {(a // cm.GEOM.row_stride_same_bank) for a in w}
        banks = {(a // cm.GEOM.bank_stride) % 8 for a in w}
        assert rows == {cm.ROW_THRASH_ROW, cm.ROW_THRASH_ROW + 1}
        assert banks == {g}
        # consecutive bursts land on different rows (a PRE + ACT per burst)
        assert all((w[i] // cm.GEOM.row_stride_same_bank) != (w[i + 1] // cm.GEOM.row_stride_same_bank)
                   for i in range(len(w) - 1))


def test_random_stays_in_its_two_row_region_and_touches_every_bank():
    sc = cm.Scenario("random_bl8", "random", burst_len=8, txn_count=4000, threads=4)
    walks, _ = cm.injector_walks(sc)
    region = cm.RANDOM_ROWS * cm.GEOM.row_stride_same_bank
    for g, w in enumerate(walks):
        assert all(g * region <= a < (g + 1) * region for a in w)
        assert len({(a // cm.GEOM.bank_stride) % 8 for a in w}) == 8
        assert all(a % sc.burst_bytes == 0 for a in w)


def test_lfsr16_is_maximal():
    lf = cm._lfsr16(0xACE1)
    seen = set()
    for _ in range(65535):
        seen.add(next(lf))
    assert len(seen) == 65535


def test_mixed_places_writers_and_readers_rows_apart_in_shared_banks():
    sc = cm.Scenario("mixed_bl8", "mixed", burst_len=8, txn_count=100, threads=4)
    w, r = cm.injector_walks(sc)
    assert len(w) == 4 and len(r) == 4
    for ww, rr in zip(w, r):
        wb, rb = (ww[0] // cm.GEOM.bank_stride) % 8, (rr[0] // cm.GEOM.bank_stride) % 8
        assert wb == rb
        assert rr[0] // cm.GEOM.row_stride_same_bank - ww[0] // cm.GEOM.row_stride_same_bank == cm.REGION_ROWS


def test_trace_is_one_beat_per_tick_and_expands_every_burst(tmp_path):
    sc = cm.Scenario("row_thrash_bl8", "row_thrash", burst_len=8, txn_count=16, threads=4)
    w, _ = cm.injector_walks(sc)
    path = tmp_path / "t.trace"
    n = cm.write_trace(str(path), [cm.interleave_bursts(w, 8, "ST")])
    lines = [ln.split() for ln in path.read_text().splitlines()]
    assert n == len(lines) == 4 * 16 * 8
    assert [int(ln[0]) for ln in lines] == list(range(n))
    assert all(ln[1] == "ST" for ln in lines)
    # the first burst's eight beats are contiguous 8-byte steps, then the next injector's burst
    first = [int(ln[2]) for ln in lines[:8]]
    assert first == [w[0][0] + 8 * i for i in range(8)]
    assert int(lines[8][2]) == w[1][0]


def test_mixed_trace_interleaves_the_two_directions_beat_by_beat(tmp_path):
    sc = cm.Scenario("mixed_bl8", "mixed", burst_len=8, txn_count=4, threads=2)
    w, r = cm.injector_walks(sc)
    path = tmp_path / "m.trace"
    cm.write_trace(str(path), [cm.interleave_bursts(w, 8, "ST"), cm.interleave_bursts(r, 8, "LD")])
    ops = [ln.split()[1] for ln in path.read_text().splitlines()]
    assert ops[:4] == ["ST", "LD", "ST", "LD"] and len(ops) == 2 * 2 * 4 * 8


def test_bandwidth_is_the_board_definition():
    # bytes over cycles times the MC clock in MHz == MB/s
    assert cm._bw(4194240, 543066) == pytest.approx(772.33, abs=0.01)


# ---- MC-013: the policy axes and the captured-trace path ---------------------

def test_mc013_configs_carry_their_axes():
    assert cm.CONFIGS["open32_wm05_25"].wr_low_wm == 0.05 and cm.CONFIGS["open32_wm05_25"].wr_high_wm == 0.25
    assert cm.CONFIGS["open8_wm70_95"].read_buffer == 8
    assert cm.CONFIGS["open32_scatter"].scatter_interval == 195
    assert cm.CONFIGS["open32_bankrr"].scheduler == "BankFIFO-RR" and not cm.CONFIGS["open32_bankrr"].column_first
    assert cm.CONFIGS["open32_bankrr_col"].column_first
    assert cm.CONFIGS["open32_bankrr_col"].peek_depth == 1          # the strict FIFO, MC-013's column
    # MC-016: the two-head store, the four-deep peek and the whole-queue bound, each with column_first
    assert cm.CONFIGS["open32_bankrr_2h"].peek_depth == 2 and cm.CONFIGS["open32_bankrr_2h"].column_first
    assert cm.CONFIGS["open8_bankrr_4h"].peek_depth == 4 and cm.CONFIGS["open8_bankrr_4h"].read_buffer == 8
    assert cm.CONFIGS["open16_bankrr_allh"].peek_depth == 16 and cm.CONFIGS["open16_bankrr_allh"].write_buffer == 16
    assert cm.CONFIGS["open16_rowhit"].scheduler == "FRFCFS-RowHit" and cm.CONFIGS["open16_rowhit"].read_buffer == 16
    for name, c in cm.CONFIGS.items():
        assert c.name == name and c.note, name


def test_wm_naming_is_percent_pairs():
    assert cm._wm("open32", 0.4, 0.9).name == "open32_wm40_90"
    assert cm._wm("open8", 0.03, 0.97).name == "open8_wm03_97"


def test_trace_bytes_counts_one_transaction_per_line(tmp_path):
    p = tmp_path / "t.trace"
    p.write_text("0 ST 0\n1 ST 8\n2 LD 16\n\n# not a line\n")
    assert cm.trace_bytes(str(p)) == (2 * cm.TX_BYTES, 1 * cm.TX_BYTES)


def test_run_trace_files_needs_both_or_a_pair():
    with pytest.raises(ValueError):
        cm.run_trace_files(cm.CONFIGS["open32"], "x", wr="only_one.trace")


def test_axi_trace_exporter_writes_the_frontend_contract(tmp_path):
    """perf_axi_trace.py (the cocotb side) emits what TimedLoadStoreTrace reads: a beat per line,
    ticks consecutive in acceptance order, ST / LD, byte addresses stepping by 1 << AxSIZE."""
    cocotb = pytest.importorskip("cocotb")  # noqa: F841  (the exporter imports its trigger)
    pat = _load("perf_axi_trace", os.path.join(
        REPO_ROOT, "projects", "fpga-systems", "NexysA7", "mem-ctrl-ip-ddr2", "ddr2_char_framework",
        "dv", "tests", "perf_axi_trace.py"))
    exp = pat.AxiTraceExporter(None, awvalid=None, awready=None, awaddr=None, awlen=None, awsize=None,
                               arvalid=None, arready=None, araddr=None, arlen=None, arsize=None)
    path = str(tmp_path / "fam_wr.trace")
    assert exp._burst("ST", 0x1000, 7, 3) is None and exp.end() == {}     # no bracket: nothing captured
    exp.begin(path)
    exp._cycle = 100
    exp._burst("ST", 0x1000, 7, 3)
    exp._cycle = 109
    exp._burst("LD", 0x2000, 1, 3)
    info = exp.end()
    lines = [ln.split() for ln in open(path).read().splitlines()]
    assert [int(l[0]) for l in lines] == list(range(10))
    assert [l[1] for l in lines] == ["ST"] * 8 + ["LD"] * 2
    assert [int(l[2]) for l in lines[:8]] == [0x1000 + 8 * i for i in range(8)]
    assert int(lines[8][2]) == 0x2000 and int(lines[9][2]) == 0x2008
    assert info["st_beats"] == 8 and info["ld_beats"] == 2 and info["st_bursts"] == 1 and info["ld_bursts"] == 1
    assert info["first_cycle"] == 100 and info["last_cycle"] == 109
    assert cm.trace_bytes(path) == (8 * cm.TX_BYTES, 2 * cm.TX_BYTES)
    assert os.path.exists(path + ".meta.json")


# ---- MC-018: the SKU configuration, its timing preset, the address maps and the new patterns ----

def test_sku_preset_is_the_host_mc_cycle_derivation(pumice_char):
    """Every constraint of DDR2_GRANITE_SKU100, measured between two main-slot commands (even CK), must
    round to the host's MC-cycle count at 100 MHz (pumice_device.ddr2_timings_mc_cycles, row_phase 1)."""
    import math
    import ramulator
    pd = pytest.importorskip("pumice_device")
    host = pd.ddr2_timings_mc_cycles(100e6, cl=3, row_phase=1)
    _, t = ramulator.dram.DDR2(org_preset="DDR2_1Gb_x16", timing_preset="DDR2_GRANITE_SKU100").resolve()
    mc = lambda ck: math.ceil(ck / 2)                                           # noqa: E731
    assert mc(t["nRCD"]) == host["tRCD"] and mc(t["nRP"]) == host["tRP"]
    assert mc(t["nRAS"]) == host["tRAS"] and mc(t["nRC"]) == host["tRC"]
    assert mc(t["nRRD"]) == host["tRRD"] and mc(t["nFAW"]) == host["tFAW"] and mc(t["nRFC"]) == host["tRFC"]
    assert mc(t["nCCD"]) == host["tCCD"] and t["nREFI"] // 2 == host["tREFI"]
    assert mc(t["nBL"] + t["nRTP"] - 2) == host["tRTP"]                          # RD -> PRE
    assert mc(t["nCWL"] + t["nBL"] + t["nWR"]) == host["tWR"]                    # WR -> PRE
    assert mc(t["nCWL"] + t["nBL"] + t["nWTR"]) == host["tWTR"]                  # WR -> RD
    assert mc(t["nRTW"]) == host["tRTW"]                                         # RD -> WR (the PHY window)
    # the RTL sequences WRA -> ACT as tWR then tRP; the model's sum must round to the same count
    assert mc(t["nCWL"] + t["nBL"] + t["nWR"] + t["nRP"]) == host["tWR"] + host["tRP"]
    assert mc(t["nBL"] + t["nRTP"] - 2 + t["nRP"]) == host["tRTP"] + host["tRP"]


def test_px_preset_is_the_phase_exact_host_derivation(pumice_char):
    """MC-020: DDR2_GRANITE_SKU100_PX is what ddr2_timings_mc_cycles(phase_exact=True) programs at 100 MHz with the
    SKU's fixed DFI phases (RD / WR on 0, row commands on 1): the worst-phase margin replaced by the phase offset."""
    import math
    import ramulator
    pd = pytest.importorskip("pumice_device")
    host = pd.ddr2_timings_mc_cycles(100e6, cl=3, rd_phase=0, wr_phase=0, row_phase=1, phase_exact=True)
    base = pd.ddr2_timings_mc_cycles(100e6, cl=3, rd_phase=0, wr_phase=0, row_phase=1)
    # (tRP_AP_RD since MC-020 decision 2: the read path's self-close reloads 1 where the margin's shared tRP is 2)
    assert {k for k in host if host[k] != base[k]} == {"tRC", "tWR", "tWTR", "tRRD", "tRFC", "tRP_AP_RD"}, (host, base)
    assert (host["tRC"], host["tWR"], host["tWTR"], host["tRRD"], host["tRFC"]) == (6, 3, 3, 1, 13)
    assert all(host[k] <= base[k] for k in host)                                 # exact is never longer
    _, t = ramulator.dram.DDR2(org_preset="DDR2_1Gb_x16", timing_preset="DDR2_GRANITE_SKU100_PX").resolve()
    mc = lambda ck: math.ceil(ck / 2)                                           # noqa: E731
    assert mc(t["nRCD"]) == host["tRCD"] and mc(t["nRP"]) == host["tRP"]
    assert mc(t["nRAS"]) == host["tRAS"] and mc(t["nRC"]) == host["tRC"]
    assert mc(t["nRRD"]) == host["tRRD"] and mc(t["nFAW"]) == host["tFAW"] and mc(t["nRFC"]) == host["tRFC"]
    assert mc(t["nBL"] + t["nRTP"] - 2) == host["tRTP"]
    # WR -> explicit PRE: the RTL's PRE sits on phase 1, so its 7 CK are 3 MC + 1; the model fires its main-slot
    # PRE on the even tick and takes 4 -- one cycle conservative on that one hop (the lane's odd-tick PRE sees 7)
    assert mc(t["nCWL"] + t["nBL"] + t["nWR"]) == host["tWR"] + 1
    assert mc(t["nCWL"] + t["nBL"] + t["nWTR"]) == host["tWTR"]
    # WRA -> ACT, the hop col_major's write chain pays: the same count in both
    assert mc(t["nCWL"] + t["nBL"] + t["nWR"] + t["nRP"]) == host["tWR"] + host["tRP"]
    # MC-020 decision 2: the self-close's own tRP per path -- the ACT on row_phase 1 after the DRAM's internal close
    # (RD + BL/2 + tRTP - 2 = 2 CK, WR + WL + BL/2 + tWR = 7 CK, or ACT + tRAS), less the counter that fired
    assert (host["tRP_AP_RD"], host["tRP_AP_WR"]) == (1, 2)
    assert (base["tRP_AP_RD"], base["tRP_AP_WR"]) == (base["tRP"], base["tRP"])      # the margin: the shared tRP
    assert 2 * (host["tRTP"] + host["tRP_AP_RD"]) + 1 >= t["nBL"] + t["nRTP"] - 2 + t["nRP"]   # RDA -> ACT legal
    assert 2 * (host["tWR"] + host["tRP_AP_WR"]) + 1 >= t["nCWL"] + t["nBL"] + t["nWR"] + t["nRP"]   # WRA -> ACT legal
    assert host["tRAS"] + host["tRP_AP_RD"] >= host["tRC"] and host["tRAS"] + host["tRP_AP_WR"] >= host["tRC"]
    # every count is a legal JEDEC distance on the SKU's phases: 2 m + (b - a) CK >= the CK minimum
    ck = {k: max(math.ceil(v / 5.0), pd.DDR2_CK_MIN.get(k, 1)) for k, v in pd.DDR2_MT47H64M16_NS.items()}
    assert 2 * host["tRCD"] - 1 >= ck["tRCD"] and 2 * host["tRP"] >= ck["tRP"] and 2 * host["tRAS"] >= ck["tRAS"]
    assert 2 * host["tRC"] >= ck["tRC"] and 2 * host["tRRD"] >= ck["tRRD"] and 2 * host["tFAW"] >= ck["tFAW"]
    assert 2 * host["tRFC"] >= ck["tRFC"] and 2 * host["tWR"] + 1 >= 2 + 2 + ck["tWR"]
    assert 2 * host["tWTR"] >= 2 + 2 + ck["tWTR"]


def test_sku75_px_preset_is_the_host_derivation(pumice_char):
    """DDR2_GRANITE_SKU75_PX is what ddr2_timings_mc_cycles(phase_exact=True) programs at the 75 MHz board point
    on the SKU's phases, by the same CK -> MC rounding as the 100 MHz preset."""
    import math
    import ramulator
    pd = pytest.importorskip("pumice_device")
    host = pd.ddr2_timings_mc_cycles(75e6, cl=3, rd_phase=0, wr_phase=0, row_phase=1, phase_exact=True,
                                     t_phy_wrlat=0, t_rddata_en=6, rddata_delay=8, cmd_delay=1)
    _, t = ramulator.dram.DDR2(org_preset="DDR2_1Gb_x16", timing_preset="DDR2_GRANITE_SKU75_PX").resolve()
    mc = lambda ck: math.ceil(ck / 2)                                           # noqa: E731
    assert mc(t["nRCD"]) == host["tRCD"] and mc(t["nRP"]) == host["tRP"]
    assert mc(t["nRAS"]) == host["tRAS"] and mc(t["nRC"]) == host["tRC"]
    assert mc(t["nRRD"]) == host["tRRD"] and mc(t["nFAW"]) == host["tFAW"] and mc(t["nRFC"]) == host["tRFC"]
    assert mc(t["nBL"] + t["nRTP"] - 2) == host["tRTP"]
    assert mc(t["nCWL"] + t["nBL"] + t["nWR"]) == host["tWR"] + 1
    assert mc(t["nCWL"] + t["nBL"] + t["nWTR"]) == host["tWTR"]
    assert mc(t["nCWL"] + t["nBL"] + t["nWR"] + t["nRP"]) == host["tWR"] + host["tRP"]
    assert mc(t["nRTW"]) == host["tRTW"]
    assert mc(t["nREFI"]) == host["tREFI"]


def test_t_rp_ap_fields_are_the_host_derivation(pumice_char):
    """MC-020 decision 2: the SKU config's t_rp_ap_rd / t_rp_ap_wr are what the host programs into TIMINGS_RP_AP at
    100 MHz on the SKU's phases, and sku_margin's are the margin host's (the shared tRP)."""
    pd = pytest.importorskip("pumice_device")
    host = pd.ddr2_timings_mc_cycles(100e6, cl=3, rd_phase=0, wr_phase=0, row_phase=1, phase_exact=True)
    c = cm.CONFIGS["granite_sku100"]
    assert (c.t_rp_ap_rd, c.t_rp_ap_wr) == (host["tRP_AP_RD"], host["tRP_AP_WR"])
    base = pd.ddr2_timings_mc_cycles(100e6, cl=3, rd_phase=0, wr_phase=0, row_phase=1)
    m = cm.CONFIGS["sku_margin"]
    assert (m.t_rp_ap_rd, m.t_rp_ap_wr) == (base["tRP_AP_RD"], base["tRP_AP_WR"]) == (base["tRP"], base["tRP"])


def test_sku_param_overrides_parse_ints_and_bools(monkeypatch):
    monkeypatch.setenv("GRANITE_SKU_PARAMS", "t_rp_ap_rd=2, t_rp_ap_wr=0x2,ap_seq=false")
    assert cm._sku_param_overrides() == {"t_rp_ap_rd": 2, "t_rp_ap_wr": 2, "ap_seq": False}
    monkeypatch.delenv("GRANITE_SKU_PARAMS")
    assert cm._sku_param_overrides() == {}


def test_sku_config_is_the_shipped_point():
    c = cm.CONFIGS["granite_sku100"]
    # MC-020: the phase-exact counters, the host's default since 2026-11-22 (the margin set is `sku_margin`)
    assert (c.controller, c.timing_preset) == ("GraniteSKU", "DDR2_GRANITE_SKU100_PX")
    assert cm.CONFIGS["sku_margin"].timing_preset == "DDR2_GRANITE_SKU100"
    assert (c.read_buffer, c.write_buffer, c.bank_cap_mixed, c.dir_batch_max, c.dir_hold_idle) == (16, 16, 6, 255, 8)
    assert c.dir_owns_rows and c.lane == 3 and c.close_on_drain and c.slot_ticks == 2 and not c.page_close
    # ISSUE-006: the page policy is the board's `defaults` -- the hybrid (mode 4) with the RDL's idle timeout 2
    assert (c.page_mode, c.tr_init) == (4, 2)
    assert cm.CONFIGS["granite_sku100_open"].page_mode == 0      # the board's open_page preset: policy_mode 0
    # ISSUE-004: the decode's request is bank-timed and the rank-level terms hold the fire; the mixed cap is checked
    # at every push; an accepted beat is a head record three MC cycles later (push -> bank FIFO -> head record; the
    # fourth cycle ISSUE-004 measured to the request is the pick pipeline's request register, MC-021)
    assert c.req_bank_timing and c.cap_per_beat
    # MC-021 step 7: the admission's three terms -- pool gate 2 + landing 1 (= the 3 ISSUE-004 measured), cap gate 1 + landing 1
    assert (c.admit_lag, c.pool_gate_lag, c.cap_gate_lag) == (1, 2, 1)
    # MC-021: the pick pipeline as measured -- lookahead / hint reach 2 slots, the ACT's rank ok registered one slot,
    # the two RTL questions (arming the same-row ACT after an auto-precharge, masking the closed column's pair) off
    assert (c.pick_la, c.rank_ok_lag, c.ap_act_la, c.ap_stale) == (2, 0, False, False)
    # MC-021 step 4: the record's hit flag -- a bank's heads read as row hits two slots after its ACT (the registered
    # row image, the record, the request register), so the column request shows at ACT + 3, the hinted column at + 2
    assert c.hit_lag == 2 and c.ap_fire_stale   # the step-4 RTL: the fired auto-precharging column's pair masked the slot after
    # MC-021 step 6: the store's write record waits for the entry's fill and the fill-done register (two slots a read's does not)
    assert c.wr_fill_lag == 2
    # MC-021 step 8: the record's hit flag on the way down -- a head whose row a PRE closed requests its ACT two slots later
    assert c.close_lag == 2
    # MC-020 decision 2: the self-close sequenced as the bank timer does, reloading the host's per-path tRP (1 / 2 at
    # 100 MHz on phases 0 / 0 / 1); sku_rpshared is the RTL before the fields, sku_margin's host programs tRP for both
    assert c.ap_seq and (c.t_rp_ap_rd, c.t_rp_ap_wr) == (1, 2)
    assert (cm.CONFIGS["sku_rpshared"].t_rp_ap_rd, cm.CONFIGS["sku_rpshared"].t_rp_ap_wr) == (2, 2)
    assert (cm.CONFIGS["sku_margin"].t_rp_ap_rd, cm.CONFIGS["sku_margin"].t_rp_ap_wr) == (2, 2)
    assert not cm.CONFIGS["sku_noapseq"].ap_seq
    # every variant changes ONE term against the SKU
    from dataclasses import fields
    for name in cm.SKU_VARIANTS:
        v = cm.CONFIGS[name]
        diff = [f.name for f in fields(v) if f.name not in ("name", "note") and getattr(v, f.name) != getattr(c, f.name)]
        if name in ("sku_peek16_pool32",):
            assert sorted(diff) == ["peek_depth", "read_buffer", "write_buffer"], (name, diff)
        elif name == "sku_admit3":
            # one term, the admission, in its three fields: the single three-slot stage of the model before step 7
            assert sorted(diff) == ["admit_lag", "cap_gate_lag", "pool_gate_lag"], (name, diff)
        elif name == "sku_margin":
            # one term, the host's derivation: the preset and the self-close field it programs as tRP (the write
            # path's 2 is the shared tRP already; sku_rpshared differs on the read path's field alone)
            assert sorted(diff) == ["t_rp_ap_rd", "timing_preset"], (name, diff)
        elif name == "sku_norefdrain":
            # one term, the refresh episode the RTL runs: its per-bank drain and the behind-the-head record (MC-023
            # item 4: neither alone holds the hybrid)
            assert sorted(diff) == ["behind_lag", "ref_drain_pb"], (name, diff)
        elif name.startswith("sku_pool"):
            assert sorted(diff) == ["read_buffer", "write_buffer"], (name, diff)
        elif name == "sku_ideal16":
            assert sorted(diff) == ["controller", "scheduler"], (name, diff)
        else:
            assert len(diff) == 1, (name, diff)


def test_hit_lag_is_the_record_path_not_the_live_row_image():
    """MC-021 step 4: a bank's heads read as row hits two slots after its ACT (the registered row image, the record's
    hit flag, the request register), so a column whose hint a hold discarded lands at ACT + 5 as the proxy measured,
    not at ACT + 3; under the four-bank close-page interleave that costs the bank its tRC slot (the proxy's 2.17
    cycles per beat against the 2.0 floor the live-read model settled into). The term is on by default. It binds
    only where a hold discards the hint, which the step-4 RTL change (ap_fire_stale) removes on this cell, so the
    test runs the RTL the lag was measured on (ap_fire_stale off) and the counters the board ran then (the margin
    set; at the phase-exact counters the bl4 read side is 520 with either lag -- tRC 6 leaves no slot for the hold to
    cost)."""
    import tempfile
    from dataclasses import replace
    sc = replace([s for s in cm.SUITES["all"] if s.name == "col_major_bl4"][0], txn_count=4096)
    bw = {}
    for hl in (1, 2):
        cfg = replace(cm.CONFIGS["granite_sku100_bi"], name=f"hl{hl}", hit_lag=hl, ap_fire_stale=False,
                      timing_preset=MARGIN, **MARGIN_AP)
        with tempfile.TemporaryDirectory() as t:
            r = cm.run_scenario(cfg, sc, t)
        bw[hl] = (float(r["wr_bw_mb_s"]), float(r["rd_bw_mb_s"]))
    assert cm.CONFIGS["granite_sku100_bi"].hit_lag == 2
    # the read side pays most (0.91 at the board's counts: 389 -> 355 against the board's 351); the write side's
    # recovery hop already hid the lag (283 -> 258, the board's 258). The shipped write side is the board's 258 with
    # or without the step-6 fill lag; the hit_lag-1 counterfactual's write side is 283 without it and 321 with it
    # (the fill lag spaces the write ACTs the live-read model then exploits), so the write band is the wider one.
    assert 0.85 < bw[2][1] / bw[1][1] < 0.97, bw
    assert 0.78 < bw[2][0] / bw[1][0] < 0.97, bw


def test_wr_fill_lag_is_the_write_records_fill_gate():
    """MC-021 step 6: the store's write head record is `has0 && r_wr_fdone` -- the entry's data fill and the fill-done
    register ahead of the record -- where the read record is `has0` alone, so a write beat entering an EMPTY bank
    queue is the pick's request three cycles after it lands and a read beat one (the proxy's probe, both passes of
    the close-page interleaved cell). Under close page every burst's first beat enters an empty queue, and the two
    slots set the new bank's phase against the banks already cycling: in phase, its ACT and theirs collide under
    tRRD, the hold discards the next-op hint and the column lands at ACT + 5. The write side of close_page
    col_major_interleaved_bl8 / bl16 fell from 287 / 208 to 251 / 172 against the board's 250 / 171; the read side
    does not move (the term is the write record's)."""
    import tempfile
    from dataclasses import replace
    sc = replace([s for s in cm.SUITES["all"] if s.name == "col_major_interleaved_bl8"][0], txn_count=4096)
    bw = {}
    for lag in (0, 2):
        cfg = replace(cm.CONFIGS["granite_sku100_close"], name=f"wf{lag}", wr_fill_lag=lag)
        with tempfile.TemporaryDirectory() as t:
            r = cm.run_scenario(cfg, sc, t)
        bw[lag] = (float(r["wr_bw_mb_s"]), float(r["rd_bw_mb_s"]))
    assert cm.CONFIGS["granite_sku100_close"].wr_fill_lag == 2
    assert 0.78 < bw[2][0] / bw[0][0] < 0.95, bw     # the write side pays (0.87 at the board's counts)
    assert 0.98 < bw[2][1] / bw[0][1] < 1.02, bw     # the read record has no fill gate


def test_admission_gates_decide_the_mixed_close_page_turns():
    """MC-021 step 7: under close page with four writers and four readers on two banks, the direction register turns
    every 16 columns on the RTL (the holder's other bank drains behind the in-order hold's capped request, the
    waiting direction's lane-opened row then costs the holder its idle hold) and the two directions share the
    window almost equally (the proxy 56.3 / 57.0, the board 56 / 59). The model held to the 255-column cap
    instead -- its write turn's first ACT came one slot late, the reads took the bus back -- because its one
    three-slot admission stage was the pool path's; the bank-cap path is one slot shorter (a pop shows in the
    count the cap reads one slot later, the beat lands one slot after acceptance). With the gates the model's
    windows are the proxy's within a percent; with the old single stage the read window is 0.55 of the write one.
    The proxy's windows were measured at the margin counters, so the test runs them."""
    import tempfile
    from dataclasses import replace
    sc = replace([s for s in cm.SUITES["all"] if s.name == "mixed_bl8"][0], txn_count=512)
    res = {}
    for name, kw in (("gates", {}), ("admit3", dict(admit_lag=3, pool_gate_lag=0, cap_gate_lag=0))):
        cfg = replace(cm.CONFIGS["granite_sku100_close"], name=name, timing_preset=MARGIN, **MARGIN_AP, **kw)
        with tempfile.TemporaryDirectory() as t:
            r = cm.run_scenario(cfg, sc, t)
        res[name] = (int(r["wr_cycles"]), int(r["rd_cycles"]))
    wr, rd = res["gates"]
    assert 0.95 < rd / wr < 1.05, res                  # both directions span the whole window (the proxy 232852 / 229896)
    assert abs(wr - 232852) / 232852 < 0.05, res        # the proxy's write window at these counts
    wr3, rd3 = res["admit3"]
    assert rd3 / wr3 < 0.7, res                         # the single-stage model: the reads finish first


def test_board_presets_are_what_the_host_programs(pumice_char):
    """The model's `_bi` / `_close` configs stand for the host's ControllerConfig presets, page policy included.
    The board's `bank_interleave` is SCHEME_BANK_INTERLEAVE with PAGE_POLICY_CLOSE; until 2026-11-17 the model ran
    it open page and ISSUE-002's factor of three was that error (memory-controllers ISSUE-002)."""
    dc = pumice_char.dc
    bi, close = pumice_char.CONFIGS["bank_interleave"], pumice_char.CONFIGS["close_page"]
    assert (bi.scheme, bi.page_policy) == (dc.SCHEME_BANK_INTERLEAVE, dc.PAGE_POLICY_CLOSE)
    assert (close.scheme, close.page_policy) == (dc.SCHEME_ROW_MAJOR, dc.PAGE_POLICY_CLOSE)
    m_bi, m_close = cm.CONFIGS["granite_sku100_bi"], cm.CONFIGS["granite_sku100_close"]
    assert (m_bi.addr_map, m_bi.page_close) == ("bank_interleave", True)
    assert (m_close.addr_map, m_close.page_close) == ("row_major", True)
    assert cm.BOARD_PRESET_OF["granite_sku100_bi"] == ("bank_interleave",)


def test_bank_interleave_remap_is_the_rtl_map(pumice_char):
    """bank_lsb 2 in device words: [col_lo(2) | bank(3) | col_hi(8) | row(13)]; consecutive 8-byte beats
    land in consecutive banks of the same row, and the map is a bijection on the device."""
    g = cm.GEOM
    beats = [cm.remap_bank_interleave(i * 8) for i in range(16)]
    banks = [(a // g.bank_stride) % 8 for a in beats]
    rows = [a // g.row_stride_same_bank for a in beats]
    assert banks == [0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]
    assert rows == [0] * 16
    # the ninth beat is the second burst of bank 0: column 4 (one BL4 burst on)
    assert (beats[8] % g.bank_stride) // 8 == 1
    # bijection on a sample, and byte-in-word preserved
    sample = [i * 8 for i in range(0, 1 << 16, 7)]
    out = {cm.remap_bank_interleave(a) for a in sample}
    assert len(out) == len(sample)
    assert cm.remap_bank_interleave(5) % 2 == 1


def test_rw_mix_stream_has_the_requested_write_fraction():
    sc = cm.Scenario("rw70_bl8", "rw_mix", burst_len=8, txn_count=2000, threads=4, param=0.7)
    w, _ = cm.injector_walks(sc)
    ops = [op for op, _ in cm.interleave_mixed_bursts(w, 8, 0.7)]
    assert len(ops) == 4 * 2000 * 8
    frac = ops.count("ST") / len(ops)
    assert 0.67 < frac < 0.73
    # a burst is all one direction
    assert all(len(set(ops[i:i + 8])) == 1 for i in range(0, len(ops), 8))


@pytest.mark.parametrize("h", [0.1, 0.5, 0.9])
def test_locality_walk_hits_at_about_the_requested_rate(h):
    sc = cm.Scenario(f"locality_h{int(h*100):02d}_bl8", "locality", burst_len=8, txn_count=4000, threads=4, param=h)
    w, _ = cm.injector_walks(sc)
    g = cm.GEOM
    for gi, walk in enumerate(w):
        assert len({(a // g.bank_stride) % 8 for a in walk}) == 1          # one bank per injector
        rows = [a // g.row_stride_same_bank for a in walk]
        assert len(set(rows)) <= cm.REGION_ROWS
        same = sum(1 for i in range(1, len(rows)) if rows[i] == rows[i - 1]) / (len(rows) - 1)
        assert abs(same - h) < 0.05, (gi, same)


def test_bank_step_touches_only_every_nth_bank():
    g = cm.GEOM
    for step in (2, 4):
        sc = cm.Scenario(f"col_ilv_s{step}_bl8", "bank_step", burst_len=8, txn_count=64, param=step)
        w, _ = cm.injector_walks(sc)
        banks = {(a // g.bank_stride) % 8 for a in w[0]}
        assert banks == set(range(0, 8, step))
        # every burst is a row miss: consecutive bursts to one bank are a row apart
        per_bank = {}
        for a in w[0]:
            per_bank.setdefault((a // g.bank_stride) % 8, []).append(a // g.row_stride_same_bank)
        assert all(r[i] != r[i + 1] for r in per_bank.values() for i in range(len(r) - 1))


def test_split_trace_stamps_the_two_streams_with_shared_ticks(tmp_path):
    sc = cm.Scenario("mixed_bl8", "mixed", burst_len=8, txn_count=2, threads=2, split=True)
    w, r = cm.injector_walks(sc)
    path = tmp_path / "m.trace"
    cm.write_trace(str(path), [cm.interleave_bursts(w, 8, "ST"), cm.interleave_bursts(r, 8, "LD")], split=True)
    lines = [ln.split() for ln in path.read_text().splitlines()]
    ticks = [int(ln[0]) for ln in lines]
    assert ticks[:4] == [0, 0, 1, 1] and ticks[-1] == 2 * 2 * 8 - 1
    assert [ln[1] for ln in lines[:4]] == ["ST", "LD", "ST", "LD"]


def test_write_trace_applies_the_address_map(tmp_path):
    path = tmp_path / "bi.trace"
    cm.write_trace(str(path), [iter([("LD", 8), ("LD", 16)])], addr_map="bank_interleave")
    addrs = [int(ln.split()[2]) for ln in path.read_text().splitlines()]
    assert addrs == [cm.remap_bank_interleave(8), cm.remap_bank_interleave(16)]
    assert (addrs[0] // cm.GEOM.bank_stride) % 8 == 1


def test_close_lag_gives_the_open_page_mixed_cell_its_second_mode():
    """MC-021 step 8: the board's open_page mixed_bl8 cell runs in two modes (311 / 522 three runs of five, 272 / 272
    two), the proxy reproduces both when the refresh phase at GO is swept (tREFI 770 and 773 fast, 771 / 772 / 774 /
    776 / 780 slow), and the model reproduces both when ITS GO is swept against its refresh phase (GRANITE_GO_OFFSET,
    the frontend's start_tick) -- but only with the close lag: the record's hit flag is classified against the
    registered row image on the way down too, so a head whose row a PRE just closed requests its ACT two slots
    later, and at a cap flip the holder's hinted re-ACT reaches the contested bank before the waiter's. Without it
    every phase gives the slow mode. The fast mode is the register ping-ponging on zero-column write turns until the
    reads finish; the slow mode the 255 / 255 cap alternation."""
    import os
    import tempfile
    from dataclasses import replace
    sc = replace([s for s in cm.SUITES["all"] if s.name == "mixed_bl8"][0], txn_count=512)
    # the bimodal board cell is the open_page preset's (policy_mode 0, the flat close-on-drain): granite_sku100_open
    # since ISSUE-006; the board's `defaults` (the hybrid, granite_sku100) showed the slow mode on five of five runs.
    # The modes' numbers (272 / 522 on the board) are the margin counters', so the test runs them.
    # rfc_block=False: the model this was measured on (MC-023 item 4, 2026-11-24). With the tRFC demand block
    # the margin cell reads ~307 at both phases, the intermediate mode the phase-exact open_page cell shows; the
    # close lag's two-mode claim is pinned on the model it was made with.
    base = replace(cm.CONFIGS["granite_sku100_open"], timing_preset=MARGIN, rfc_block=False, **MARGIN_AP)
    rd = {}
    try:
        for lag in (2, 0):
            for off in (0, 480):
                os.environ["GRANITE_GO_OFFSET"] = str(off)
                with tempfile.TemporaryDirectory() as t:
                    r = cm.run_scenario(replace(base, name=f"cl{lag}o{off}", close_lag=lag), sc, t)
                rd[(lag, off)] = float(r["rd_bw_mb_s"])
        os.environ["GRANITE_GO_OFFSET"] = "480"
        with tempfile.TemporaryDirectory() as t:
            hyb = float(cm.run_scenario(replace(cm.CONFIGS["granite_sku100"], name="hyb_margin", rfc_block=False,
                                                timing_preset=MARGIN, **MARGIN_AP), sc, t)["rd_bw_mb_s"])
    finally:
        os.environ.pop("GRANITE_GO_OFFSET", None)
    assert cm.CONFIGS["granite_sku100"].close_lag == 2
    assert rd[(2, 0)] < 300 < 380 < rd[(2, 480)], rd       # both modes under the shipped terms
    assert rd[(0, 0)] < 300 and rd[(0, 480)] < 300, rd       # one mode without the close lag
    assert hyb < 300, hyb                                    # the hybrid (the board's defaults) stays in the slow mode at the fast phase


def test_board_compare_reads_a_bimodal_cell_by_mode(tmp_path):
    """MC-021 close-out: the board's open_page mixed_bl8 cell has two modes (311 / 522 and 272 / 272, the refresh
    phase at GO), so one board number per cell cannot judge the model. `board-compare` groups a cell's board runs
    (`--board-also` = the reruns) into modes within the tolerance of each other; every board mode needs a model run
    (one `--model` CSV per GO phase, labelled by the `GO offset` note) within tolerance, and a model run in a mode the
    board never showed is OUT. A cell with one run each keeps the one-run row exactly, so the earlier compares read
    the same."""
    import csv

    def write(path, fields, rows):
        with open(path, "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=fields)
            w.writeheader()
            w.writerows(rows)
        return str(path)

    bf = ["config", "scenario", "wr_bw_mb_s", "rd_bw_mb_s", "notes"]
    mf = ["config", "scenario", "wr_bw_mb_s", "rd_bw_mb_s", "bytes_moved", "wr_cycles", "rd_cycles", "notes"]
    b_fast = dict(config="open_page", scenario="mixed_bl8", wr_bw_mb_s=311, rd_bw_mb_s=522, notes="union 622.0 MB/s over 1 cycles")
    b_slow = dict(config="open_page", scenario="mixed_bl8", wr_bw_mb_s=272, rd_bw_mb_s=272, notes="union 545.0 MB/s over 1 cycles")
    b_plain = dict(config="open_page", scenario="random_bl8", wr_bw_mb_s=728, rd_bw_mb_s=757, notes="")
    write(tmp_path / "char_granite_t_every_2026-01-01.csv", bf, [b_fast, b_plain])
    rerun_slow = write(tmp_path / "rerun1.csv", bf, [b_slow])
    rerun_fast = write(tmp_path / "rerun2.csv", bf, [b_fast])
    # the test's board rows are the open_page preset, which BOARD_PRESET_OF maps to granite_sku100_open (ISSUE-006)
    m_slow = dict(config="granite_sku100_open", scenario="mixed_bl8", wr_bw_mb_s=274, rd_bw_mb_s=274,
                  bytes_moved=8192000, wr_cycles=2994444, rd_cycles=2992711, notes="")           # union 547
    m_fast = dict(config="granite_sku100_open", scenario="mixed_bl8", wr_bw_mb_s=309, rd_bw_mb_s=568,
                  bytes_moved=8192000, wr_cycles=2652660, rd_cycles=1441000,
                  notes="GO offset 480 ticks against the refresh phase")                           # union 618
    m_plain = dict(config="granite_sku100_open", scenario="random_bl8", wr_bw_mb_s=730, rd_bw_mb_s=752,
                   bytes_moved=1, wr_cycles=1, rd_cycles=1, notes="")
    model_slow = write(tmp_path / "model_slow.csv", mf, [m_slow, m_plain])
    model_fast = write(tmp_path / "model_fast.csv", mf, [m_fast])

    def compare(models, also):
        out = tmp_path / "out.md"
        rc = cm.main(["board-compare", "--model", *models, "--measured", str(tmp_path), "--granite", "t_2026-01-01",
                      "--board-also", *also, "--out", str(out), "--strict"])
        return rc, out.read_text()

    rc, text = compare([model_slow, model_fast], [rerun_slow, rerun_fast])
    assert rc == 0 and "2 cells in tolerance, 0 out" in text, text
    mixed = [ln for ln in text.splitlines() if "| mixed_bl8 |" in ln][0]
    assert "311 / 522 (union 622) x2; 272 / 272 (union 545) x1" in mixed, mixed
    assert "309 / 568 (union 618) [GO 480]" in mixed and "(union, by mode)" in mixed and mixed.endswith("| IN |"), mixed
    plain = [ln for ln in text.splitlines() if "| random_bl8 |" in ln][0]
    assert plain == "| open_page | random_bl8 | 728 / 757 | 730 / 752 | +0.3 / -0.7 % | 5 % | IN |", plain
    rc, text = compare([model_slow], [rerun_slow, rerun_fast])                 # the board's fast mode has no model run
    assert rc == 1 and "1 cells in tolerance, 1 out" in text, text
    rc, text = compare([model_slow, model_fast], [])                           # the model's slow run is a mode the board never showed
    assert rc == 1 and "1 cells in tolerance, 1 out" in text, text


def test_hybrid_page_policy_issues_the_demand_pres_the_boards_defaults_do():
    """ISSUE-006 (2026-11-20): the board's `defaults` preset is the hybrid page policy -- the drain auto-precharge
    only on a known conflict or where the bank's history arms it, otherwise the row stays open until the idle
    timeout (tr_init 2) or the next row's demand PRE closes it. The model's one policy before was the flat
    close-on-drain (the board's open_page preset, policy_mode 0), which never issues a demand PRE; MC-019's proxy
    counted ~700 per col_ilv run under the hybrid, 424 of them on the lane. The hybrid in the model issues demand
    PREs on the lane and background closes on that cell; mode 0 issues neither."""
    import tempfile
    from dataclasses import replace
    sc = replace([s for s in cm.SUITES["all"] if s.name == "col_major_interleaved_bl8"][0], txn_count=512)
    with tempfile.TemporaryDirectory() as t:
        hyb = cm.run_scenario(cm.CONFIGS["granite_sku100"], sc, t)
        flat = cm.run_scenario(cm.CONFIGS["granite_sku100_open"], sc, t)
    assert int(hyb["lane_pre"]) > 10 and int(hyb["to_pre"]) > 0, (hyb["lane_pre"], hyb["to_pre"])   # 40 and 4 at txn 512
    assert int(flat["lane_pre"]) == 0 and int(flat["to_pre"]) == 0, (flat["lane_pre"], flat["to_pre"])
    # both are the same stream through the same store and pick: the policy moves the cell by a few percent at most
    for k in ("wr_bw_mb_s", "rd_bw_mb_s"):
        assert 0.9 < float(hyb[k]) / float(flat[k]) < 1.1, (k, hyb[k], flat[k])


def test_rfc_block_is_the_sku_default_and_moves_the_first_act_after_a_refresh():
    """MC-023 item 4 (proxy probe 2026-11-24, tREFI 779, open_page mixed): the RTL grants REF, loads its tRFC
    counter (13 at the SKU's point) the cycle after, blocks every demand request and fire while it is non-zero, and
    fires the first ACT at grant + 16. The model with rfc_block fires it there; without, at the device's tRFC
    (grant + 13). The term is the SKU default and the mixed cells are the cells it moves (defaults 309 / 571 ->
    278 / 278 at GO 0, the board's 277 / 276 on ten of ten runs)."""
    assert cm.CONFIGS["granite_sku100"].rfc_block is True
    assert cm.CONFIGS["sku_norfcblock"].rfc_block is False



def test_ap_row_lag_puts_the_same_row_act_at_the_self_close_plus_four():
    """MC-023 item 1 (proxy 2026-11-25, close_page incremental, one generator): the RTL's per-bank read chain is ACT,
    RD + AP at + 2, the self-close at ACT + tRAS 5, the next ACT at + 9 MC -- fire -> ACT 4, the head of the closed
    row reading as a hit until the row image clears and the record re-classifies it. The model had fire -> ACT 3 (8 MC
    a chain) and every close_page read side 10 .. 12.5 percent high (incremental 104 against the board's 93).
    ap_row_lag 2 is the SKU default; the writes, whose tWR hides the slot, do not move."""
    import tempfile
    from dataclasses import replace
    assert cm.CONFIGS["granite_sku100_close"].ap_row_lag == 2
    assert cm.CONFIGS["sku_noaprowlag"].ap_row_lag == 0
    sc = replace([s for s in cm.SUITES["all"] if s.name == "incremental_bl8"][0], txn_count=256)
    with tempfile.TemporaryDirectory() as t:
        now = cm.run_scenario(cm.CONFIGS["granite_sku100_close"], sc, t)
        old = cm.run_scenario(replace(cm.CONFIGS["granite_sku100_close"], name="close_noaprowlag", ap_row_lag=0), sc, t)
    ratio = float(old["rd_bw_mb_s"]) / float(now["rd_bw_mb_s"])
    assert abs(ratio - 9 / 8) < 0.02, (old["rd_bw_mb_s"], now["rd_bw_mb_s"])      # 9 MC a chain against 8
    assert abs(float(old["wr_bw_mb_s"]) / float(now["wr_bw_mb_s"]) - 1) < 0.005, (old["wr_bw_mb_s"], now["wr_bw_mb_s"])

def test_behind_lag_with_the_refresh_drain_holds_the_hybrid_mixed_cell_in_the_slow_mode(monkeypatch):
    """MC-023 item 4 (proxy 2026-11-25, `defaults` mixed_bl8, the SKU build at REF_ALIGN 0): the RTL holds the
    symmetric register's slow mode, every direction run exactly 256 columns. With the RTL's refresh drain alone the
    model leaves it: on the first burst after a refresh the column ahead of a just-landed entry auto-precharged (the
    model saw the entry behind the head the slot it landed; the store's behind_empty counts it a slot later), the
    reopened bank's next ACT came early, and a later refresh landed on a batch cap. At the GO phase aligned to the
    proxy's refreshes, behind_lag 1 keeps the slow mode (280 / 280); the drain alone reads well above it."""
    import tempfile
    from dataclasses import replace
    # both terms are the SKU default since 2026-11-26; sku_norefdrain is the model before them
    assert cm.CONFIGS["granite_sku100"].behind_lag == 1 and cm.CONFIGS["granite_sku100"].ref_drain_pb
    assert cm.CONFIGS["sku_norefdrain"].behind_lag == 0 and not cm.CONFIGS["sku_norefdrain"].ref_drain_pb
    sc = replace([s for s in cm.SUITES["all"] if s.name == "mixed_bl8"][0], txn_count=4000)
    monkeypatch.setenv("GRANITE_GO_OFFSET", "1554")
    with tempfile.TemporaryDirectory() as t:
        both = cm.run_scenario(cm.CONFIGS["granite_sku100"], sc, t)
        drain = cm.run_scenario(replace(cm.CONFIGS["granite_sku100"], name="sku_drainonly", behind_lag=0), sc, t)
    wr, rd = float(both["wr_bw_mb_s"]), float(both["rd_bw_mb_s"])
    assert abs(wr - 280) < 3 and abs(rd - 280) < 3, (wr, rd)
    assert float(drain["rd_bw_mb_s"]) > 330, drain["rd_bw_mb_s"]


def test_read_priority_register_makes_the_mixed_cell_one_mode_and_bounds_the_writes():
    """MC-024 (priced 2026-11-24): the read-priority direction register (dir_mode 1) takes the board's fast shape
    as the rule. On the mixed cell under both open-page presets it is ONE mode at two GO phases a refresh period
    apart (the symmetric register is a race the refresh phase places, ISSUE-005), the reads and the union are
    above the symmetric register's, the reads' mean latency falls, and no write head waits much past
    wr_starve. At the CSR reset 512 / 128 (decision 1): ~455 MB/s reads, union ~599 against 555 / 581."""
    import os
    import tempfile
    from dataclasses import replace
    sc = replace([s for s in cm.SUITES["all"] if s.name == "mixed_bl8"][0], txn_count=4000)
    out = {}
    try:
        for cfg in ("granite_sku100", "granite_sku100_open"):
            for mode in (0, 1):
                for off in (0, 780):
                    os.environ["GRANITE_GO_OFFSET"] = str(off)
                    with tempfile.TemporaryDirectory() as t:
                        out[(cfg, mode, off)] = cm.run_scenario(
                            replace(cm.CONFIGS[cfg], name=f"rp{mode}o{off}", dir_mode=mode), sc, t)
    finally:
        os.environ.pop("GRANITE_GO_OFFSET", None)
    for cfg in ("granite_sku100", "granite_sku100_open"):
        rp = [out[(cfg, 1, off)] for off in (0, 780)]
        # the symmetric register's slow mode: the phase whose reads are lower (with the refresh drain and
        # behind_lag, the SKU default since 2026-11-26, open_page at phase 0 is in the race's fast mode)
        sym = min((out[(cfg, 0, off)] for off in (0, 780)), key=lambda r: float(r["rd_bw_mb_s"]))
        rds = [float(r["rd_bw_mb_s"]) for r in rp]
        assert abs(rds[0] - rds[1]) / rds[0] < 0.02, (cfg, rds)                      # one mode
        assert min(rds) > 1.2 * float(sym["rd_bw_mb_s"]), (cfg, rds, sym["rd_bw_mb_s"])
        un = lambda r: float(re.search(r"union ([0-9.]+)", r["notes"])[1])
        assert min(un(r) for r in rp) > 1.02 * un(sym), (cfg, [un(r) for r in rp], un(sym))
        assert float(rp[0]["rd_avg_latency_cyc"]) < 0.95 * float(sym["rd_avg_latency_cyc"]), cfg   # open_page 13.5 vs 14.9 with the RTL-timed flag
        assert all(float(r["wr_wait_max"]) < cm.CONFIGS[cfg].wr_starve + 128 for r in rp), cfg
    assert cm.CONFIGS["granite_sku100"].dir_mode == 0 and cm.CONFIGS["sku_rdprio"].dir_mode == 1



def test_contended_write_rate_is_measured_while_the_reads_hold_the_bus():
    """MC-024 correction (2026-11-24): wr_bw_mb_s is the write window, which under read priority includes the
    writes-only tail after the reads end (124 MB/s on mixed_rd4 at 512 / 16, of which ~23 is the share while
    the reads run). wr_bw_rd_live_mb_s counts only the writes done by the last read completion. It is the
    write window itself when the writes finish first (the symmetric register), it is the same steady value at
    reads x4 and x16, and the two knobs move it: a long write burst at a short starvation bound lifts it past
    the symmetric register's."""
    import tempfile
    from dataclasses import replace
    base = [s for s in cm.SUITES["sustained"] if s.name == "mixed_rd4_bl8"][0]
    def run(p, **kw):
        sc = replace(base, name=f"mixed_rd{p}_bl8", param=p, txn_count=2000)
        with tempfile.TemporaryDirectory() as t:
            return cm.run_scenario(replace(cm.CONFIGS["granite_sku100"], name="live", **kw), sc, t)
    sym = run(4, dir_mode=0)
    assert float(sym["wr_bw_rd_live_mb_s"]) == float(sym["wr_bw_mb_s"])            # writes finished first
    rp4, rp16 = run(4, dir_mode=1, wr_burst=16), run(16, dir_mode=1, wr_burst=16)
    live4, live16 = float(rp4["wr_bw_rd_live_mb_s"]), float(rp16["wr_bw_rd_live_mb_s"])
    assert live4 < 0.4 * float(rp4["wr_bw_mb_s"]), (live4, rp4["wr_bw_mb_s"])      # the tail inflates the window
    assert abs(live4 - live16) / live16 < 0.1 and live16 < 40, (live4, live16)      # a steady floor
    wide = run(16, dir_mode=1, wr_starve=256, wr_burst=255)
    # the CSR reset (512 / 128, MC-024 decision 1): ~140 MB/s of writes under sustained reads
    reset = run(16, dir_mode=1)
    assert (cm.CONFIGS["granite_sku100"].wr_starve, cm.CONFIGS["granite_sku100"].wr_burst) == (512, 128)
    assert 120 < float(reset["wr_bw_rd_live_mb_s"]) < 160, reset["wr_bw_rd_live_mb_s"]
    assert float(wide["wr_bw_rd_live_mb_s"]) > float(sym["wr_bw_mb_s"]), wide["wr_bw_rd_live_mb_s"]


def test_cell_tuned_follows_the_host_table():
    """The model runs a board cell under the setting the board host programs for it (cell_tuning, the Micro
    Architect 2026-12-20): read priority on the window mixed cells, the reset register everywhere else."""
    mixed = next(s for s in cm.WINDOWS if s.name == "mixed_bl8")
    inc = next(s for s in cm.EVERY if s.family == "incremental")
    for name in ("granite_sku75_sibhold", "granite_sku75_open_sibhold", "granite_sku75_close_sibhold"):
        cfg, tune = cm.cell_tuned(cm.CONFIGS[name], mixed)
        assert tune is not None and (cfg.dir_mode, cfg.wr_burst, cfg.wr_starve) == (1, 32, 1024)
        assert cfg.name == name
        assert cm.cell_tuned(cm.CONFIGS[name], inc) == (cm.CONFIGS[name], None)
    # bank_interleave has no window cells on the board: no entry
    assert cm.cell_tuned(cm.CONFIGS["granite_sku75_bi_sibhold"], mixed)[1] is None


# ---- MC-054: ADDR_MAP.hash_en, the evict family, seeded thread placement ----------------------------


def _rbc(addr):
    """(row, bank, col) of a ROW_MAJOR byte address on the model's geometry."""
    g = cm.GEOM
    word = addr >> g.byte_offset
    return word >> (g.col_width + g.bank_width), (word >> g.col_width) & ((1 << g.bank_width) - 1), \
        word & ((1 << g.col_width) - 1)


@pytest.mark.parametrize("seed", [0, 5, 0xFF])
def test_hash_bank_is_the_rtl_fold_and_moves_only_the_bank(seed):
    """mc_addr_mapper g_hash: bank[i] ^= row[i] ^ row[i + BW] ^ seed[i] (BW 3, RW 13: no clamp)."""
    for row, bank, col in [(0, 0, 0), (0b1010110, 3, 0x155), (0x1FFF, 7, 0x3FF), (0x0808, 5, 1)]:
        addr = ((((row << 3) | bank) << 10) | col) << 1
        r2, b2, c2 = _rbc(cm.hash_bank(addr, seed))
        want = bank
        for i in range(3):
            want ^= (((row >> i) ^ (row >> (i + 3)) ^ (seed >> i)) & 1) << i
        assert (r2, b2, c2) == (row, want, col)
        assert cm.hash_bank(cm.hash_bank(addr, seed), seed) == addr    # an XOR: its own inverse


def test_write_trace_hash_off_is_the_trace_before(tmp_path):
    sc = cm.Scenario("row_thrash_bl8", "row_thrash", burst_len=8, txn_count=8, threads=4)
    w, _ = cm.injector_walks(sc)
    a, b, h = tmp_path / "a", tmp_path / "b", tmp_path / "h"
    cm.write_trace(str(a), [cm.interleave_bursts(w, 8, "ST")])
    cm.write_trace(str(b), [cm.interleave_bursts(w, 8, "ST")], hash_seed=None)
    cm.write_trace(str(h), [cm.interleave_bursts(w, 8, "ST")], hash_seed=0)
    assert a.read_text() == b.read_text() != h.read_text()


def test_evict_stream_pairs_a_refill_with_its_victim_in_the_same_bank_and_gaps(tmp_path):
    sc = cm.Scenario("e", "evict", burst_len=8, txn_count=3, param=1.0, victim_off=128 * 1024, gap=24)
    items = list(cm.evict_stream(sc))
    assert [op for op, _ in items] == (["LD"] * 8 + ["ST"] * 8 + ["GAP"]) * 3
    fill, victim = items[0][1], items[8][1]
    (rf, bf, cf), (rv, bv, cv) = _rbc(fill), _rbc(victim)
    assert bf == bv and rf != rv and cf == cv                 # same bank, another row: the conflict basalt sees
    assert _rbc(cm.hash_bank(victim, 0))[1] != _rbc(cm.hash_bank(fill, 0))[1]   # the hash moves it
    path = tmp_path / "e.trace"
    n = cm.write_trace(str(path), [cm.evict_stream(sc)])
    ticks = [int(ln.split()[0]) for ln in path.read_text().splitlines()]
    assert n == 3 * 16 and ticks[16] - ticks[15] == 1 + 24   # the gap: idle ticks after each miss
    clean = list(cm.evict_stream(cm.Scenario("c", "evict", burst_len=8, txn_count=64, param=0.0)))
    assert {op for op, _ in clean} == {"LD"}


def test_placed_cells_keep_the_walk_and_move_the_base():
    hand = next(s for s in cm.WINDOWS if s.name == "row_thrash_bl8")
    w0, _ = cm.injector_walks(hand)
    assert cm.injector_walks(cm.Scenario(**{**hand.__dict__, "place_seed": 0}))[0] == w0
    p1 = next(s for s in cm.PLACED if s.name == "row_thrash_bl8_p1")
    w1, r1 = cm.injector_walks(p1)
    assert w1 == r1 and w1 == cm.injector_walks(p1)[0]       # deterministic, shared walk stays shared
    for a, b in zip(w0, w1):
        delta = (b[0] - a[0]) % cm.GEOM.device_bytes
        assert delta % cm.GEOM.page_bytes == 0                # page-aligned: the in-page walk is kept
        assert all((y - x) % cm.GEOM.device_bytes == delta for x, y in zip(a, b))
    assert len({_rbc(b[0])[1] for b in w1}) > 1               # not all in one bank
    mixed = next(s for s in cm.PLACED if s.name == "mixed_bl8_p1")
    mw, mr = cm.injector_walks(mixed)
    assert [x[0] for x in mw] != [x[0] for x in mr]           # each direction's injectors placed on their own


def test_with_hash_names_and_orders_the_variants():
    base = cm.CONFIGS["granite_sku100"]
    off, on = cm.with_hash(base, "both", 5)
    assert off is base and (on.name, on.hash_en, on.hash_seed) == ("granite_sku100_h5", True, 5)
    assert cm.with_hash(base, "off", 0) == [base]


# ---- MC-053 step 2: the AXI identity in the trace, and rhyolite's record FIFO store ----

def test_write_trace_ids_give_one_serial_per_burst_per_stream(tmp_path):
    """Two interleaved streams (the mixed family): each beat carries its injector's id, its burst's serial and the
    burst length; a burst keeps its serial while the other stream's beats interleave with it."""
    w = [[0, 4096], [8192]]
    r = [[1 << 20]]
    path = tmp_path / "ids.trace"
    n = cm.write_trace(str(path), [cm.interleave_bursts(w, 8, "ST", ids=True),
                                   cm.interleave_bursts(r, 8, "LD", ids=True)])
    rows = [ln.split() for ln in path.read_text().splitlines()]
    assert n == len(rows) == 4 * 8 and all(len(x) == 6 for x in rows)
    by_txn = {}
    for _, op, addr, axi_id, txn, beats in rows:
        by_txn.setdefault(int(txn), []).append((op, int(addr), int(axi_id), int(beats)))
    assert sorted(by_txn) == [0, 1, 2, 3]
    for beats in by_txn.values():
        assert len(beats) == 8 and len({b[0] for b in beats}) == 1 and len({b[2] for b in beats}) == 1
        assert {b[3] for b in beats} == {8}
        assert [b[1] for b in beats] == [beats[0][1] + 8 * i for i in range(8)]
    ids = {by_txn[t][0][1]: by_txn[t][0][2] for t in by_txn}
    assert ids == {0: 0, 8192: 1, 4096: 0, 1 << 20: 0}          # the injector index is the id, per direction
    assert cm.trace_bytes(str(path)) == (24 * cm.TX_BYTES, 8 * cm.TX_BYTES)


def test_write_trace_without_ids_is_the_trace_before(tmp_path):
    w = [[0, 64], [4096]]
    a, b = tmp_path / "a", tmp_path / "b"
    cm.write_trace(str(a), [cm.interleave_bursts(w, 8, "ST")])
    cm.write_trace(str(b), [cm.interleave_bursts(w, 8, "ST", ids=False)])
    assert a.read_text() == b.read_text() and all(len(ln.split()) == 3 for ln in a.read_text().splitlines())


def test_granite_ignores_the_ids(tmp_path):
    """The bank-FIFO store reads no AXI identity: the same cell with and without it is the same run."""
    import tempfile
    from dataclasses import replace
    for name in ("mixed_bl8", "random_bl8"):
        sc = replace(next(s for s in cm.SUITES["everything"] if s.name == name), txn_count=200)
        with tempfile.TemporaryDirectory() as t:
            a = cm.run_scenario(cm.CONFIGS["granite_sku75_sibhold"], sc, t)
            b = cm.run_scenario(replace(cm.CONFIGS["granite_sku75_sibhold"], axi_ids=True), sc, t)
        a.pop("elapsed_s"), b.pop("elapsed_s")
        assert a == b


def test_rhyolite_runs_every_family_to_completion():
    """Each family drains (the store's stall watchdog throws on a deadlock) and moves its bytes, guard off and on;
    random_bl8 at 300 bursts is the cell that deadlocked the column-issue same-id gate."""
    import tempfile
    from dataclasses import replace
    names = ("random_bl8", "mixed_bl8", "row_major_bl16", "col_major_interleaved_bl4", "rw70_bl8", "locality_h50_bl8")
    for cfg in ("rhy_pare_sku75_sibhold", "rhy_ms_sku75_sibhold"):
        for name in names:
            sc = replace(next(s for s in cm.SUITES["everything"] if s.name == name), txn_count=300)
            with tempfile.TemporaryDirectory() as t:
                r = cm.run_scenario(cm.CONFIGS[cfg], sc, t)
            assert float(r["wr_bw_mb_s"]) > 50 and float(r["rd_bw_mb_s"]) > 50, (cfg, name, r)


def test_rhyolite_needs_the_ids(tmp_path):
    from dataclasses import replace
    sc = replace(next(s for s in cm.SUITES["everything"] if s.name == "row_major_bl8"), txn_count=16)
    with pytest.raises(RuntimeError, match="AXI identity"):
        cm.run_scenario(replace(cm.CONFIGS["rhy_pare_sku75"], axi_ids=False), sc, str(tmp_path))


def test_rhyolite_same_id_gate_serialises_one_injector():
    """sid_gate keeps a younger same-id read record out of its pair until the older retires: on a one-injector
    bank-interleaved read walk (one id, every burst another bank) it costs bandwidth, and with it off the model
    is at least as fast."""
    import tempfile
    from dataclasses import replace
    sc = replace(next(s for s in cm.SUITES["everything"] if s.name == "col_major_interleaved_bl8"), txn_count=400)
    with tempfile.TemporaryDirectory() as t:
        on = cm.run_scenario(cm.CONFIGS["rhy_pare_sku75"], sc, t)
        off = cm.run_scenario(replace(cm.CONFIGS["rhy_pare_sku75"], name="nosid", sid_gate=False), sc, t)
    assert float(off["rd_bw_mb_s"]) >= float(on["rd_bw_mb_s"])
    assert float(on["wr_bw_mb_s"]) == pytest.approx(float(off["wr_bw_mb_s"]), rel=1e-9)   # writes carry no gate



def test_return_path_bounds_reads_in_flight():
    """The core's read return path (ret_mode, MC-053 2026-12-22): a ticket per read burst in flight, so a
    shallow path throttles a read stream that the board-depth one (64) does not, and every mode drains."""
    import tempfile
    from dataclasses import replace
    sc = replace(next(s for s in cm.SUITES["everything"] if s.name == "row_major_bl8"), txn_count=300)
    base = cm.CONFIGS["granite_sku75_sibhold"]
    assert base.ret_mode == 1 and base.ret_depth == cm.BOARD_RET_DEPTH
    rd = {}
    with tempfile.TemporaryDirectory() as t:
        for mode in (0, 1, 2, 3):
            for depth in (8, cm.BOARD_RET_DEPTH):   # 8 = one BL8 burst's sub-reads
                r = cm.run_scenario(replace(base, ret_mode=mode, ret_depth=depth, axi_ids=mode == 2), sc, t)
                rd[mode, depth] = float(r["rd_bw_mb_s"])
    for mode in (1, 2, 3):
        assert rd[mode, 8] < 0.8 * rd[mode, cm.BOARD_RET_DEPTH], (mode, rd)
        assert rd[mode, cm.BOARD_RET_DEPTH] == pytest.approx(rd[0, cm.BOARD_RET_DEPTH], rel=0.02), (mode, rd)


def test_rhyolite_return_flavors():
    """rhyolite's three return paths: the record plane's issue FIFO keeps the same-id gate; the rings take
    tickets at admission and run without it. Each drains every family it is given (the store's stall
    watchdog throws on a deadlock), and on the one-id bank walk the gate serialises, a ring recovers it."""
    import tempfile
    from dataclasses import replace
    fifo, ar, idr = (cm.CONFIGS[n] for n in ("rhy_pare_sku75", "rhy_pare_arring_sku75", "rhy_pare_idring_sku75"))
    assert (fifo.ret_mode, fifo.sid_gate) == (3, True)
    assert (ar.ret_mode, ar.sid_gate, idr.ret_mode, idr.sid_gate) == (1, False, 2, False)
    walk = replace(next(s for s in cm.SUITES["everything"] if s.name == "col_major_interleaved_bl8"), txn_count=400)
    with tempfile.TemporaryDirectory() as t:
        gate = float(cm.run_scenario(fifo, walk, t)["rd_bw_mb_s"])
        for cfg in (ar, idr):
            assert float(cm.run_scenario(cfg, walk, t)["rd_bw_mb_s"]) >= 1.3 * gate, cfg.name
        for name in ("random_bl8", "mixed_bl8_t8", "rw70_bl8"):
            sc = replace(next(s for s in cm.SUITES["everything"] if s.name == name), txn_count=300)
            for n in ("rhy_ms_arring_sku75_bi", "rhy_ms_idring_sku75_bi", "rhy_ms_sku75_bi"):
                assert float(cm.run_scenario(cm.CONFIGS[n], sc, t)["rd_bw_mb_s"]) > 50, (n, name)


def test_aplite_configs_and_pool_floor():
    """aplite (MC-053 step 3): the four variants at each pool carry their lane and lookahead, granite has a twin
    at every pool, and the smallest pool drains every direction mix without a stall (the core's watchdog throws
    on a deadlock); the lane-off variants issue nothing on the lane."""
    import tempfile
    from dataclasses import replace
    for n in cm.APL_POOLS:
        b = cm.CONFIGS[f"apl_sku75_bi_sibhold_p{n}"]
        assert (b.controller, b.lane, b.lookahead, b.read_buffer, b.write_buffer) == ("Aplite", 0, 0, n, n)
        la = cm.CONFIGS[f"apl_lane_la_sku75_bi_sibhold_p{n}"]
        assert (la.lane, la.lookahead) == (3, cm.APL_LA)
        g = cm.CONFIGS["granite_sku75_bi_sibhold" + ("" if n == 16 else f"_p{n}")]
        assert (g.controller, g.read_buffer) == ("GraniteSKU", n)
    with tempfile.TemporaryDirectory() as t:
        for name in ("random_bl8", "mixed_bl8_t8", "rw70_bl8"):
            sc = replace(next(s for s in cm.SUITES["everything"] if s.name == name), txn_count=300)
            for v in ("apl", "apl_lane_la"):
                row = cm.run_scenario(cm.CONFIGS[f"{v}_sku75_bi_sibhold_p2"], sc, t)
                assert float(row["rd_bw_mb_s"]) > 20, (v, name)
                if v == "apl":
                    assert int(row["lane_act"]) == 0 and int(row["lane_pre"]) == 0, name


def test_aplite_bank_prepare_timing():
    """aplite's bank-prepare (MC-053 step 3, measured 2026-12-22): with 8-beat bursts a 4-beat lookahead shows the
    next burst's bank only over the head burst's last four beats, and that just-in-time ACT on the row lane is
    worth 1.38x the baseline on random_bl8 (534 / 386 MB/s). Arming it from the burst's start (an 8-beat window, or
    one register over 16) opens the row early and the idle timeout closes it first (447). At pool 4 the
    single queue beats granite's per-bank queues at the same pool (415 / 258)."""
    import tempfile
    from dataclasses import replace
    sc = replace(next(s for s in cm.SUITES["everything"] if s.name == "random_bl8"), txn_count=400)
    with tempfile.TemporaryDirectory() as t:
        rd = {c: float(cm.run_scenario(cm.CONFIGS[c], sc, t)["rd_bw_mb_s"]) for c in (
            "apl_sku75_sibhold_p16", "apl_lane_la_sku75_sibhold_p16", "apl_lane_la8_sku75_sibhold_p16",
            "apl_lane_next_sku75_sibhold_p16", "apl_lane_la_sku75_sibhold_p4", "granite_sku75_sibhold_p4")}
    assert rd["apl_lane_la_sku75_sibhold_p16"] >= 1.25 * rd["apl_sku75_sibhold_p16"], rd
    for early in ("apl_lane_la8_sku75_sibhold_p16", "apl_lane_next_sku75_sibhold_p16"):
        assert rd["apl_lane_la_sku75_sibhold_p16"] >= 1.1 * rd[early], (early, rd)
    assert rd["apl_lane_la_sku75_sibhold_p4"] >= 1.4 * rd["granite_sku75_sibhold_p4"], rd


def test_aplite_prepare_register_variants():
    """MC-051 step 1 (2026-12-22): the proposal prices one bank-prepare register per direction (la_max 1) beside
    the 4-beat window (la_max 0). They tie on row-major presets; on bank interleave the window prepares several
    banks at once and the register cannot (full run: 398 / 232 MB/s read on row_major_bl8). A register that skips
    beats whose row is already open (la_skip_open) reaches a bank further ahead, opens it early and loses more
    (213): the window's gain is several banks at the right moment, not the register's turn rule."""
    import tempfile
    from dataclasses import replace
    for n in cm.APL_POOLS:
        reg, skip = cm.CONFIGS[f"apl_lane_reg_sku75_bi_sibhold_p{n}"], cm.CONFIGS[f"apl_lane_regskip_sku75_bi_sibhold_p{n}"]
        assert (reg.lane, reg.lookahead, reg.la_max, reg.la_skip_open) == (3, cm.APL_LA, 1, 0)
        assert (skip.la_max, skip.la_skip_open) == (1, 1)
    sc = replace(next(s for s in cm.SUITES["everything"] if s.name == "row_major_bl8"), txn_count=400)
    with tempfile.TemporaryDirectory() as t:
        rd = {v: float(cm.run_scenario(cm.CONFIGS[f"{v}_sku75_bi_sibhold_p16"], sc, t)["rd_bw_mb_s"])
              for v in ("apl_lane_la", "apl_lane_reg", "apl_lane_regskip")}
    assert rd["apl_lane_la"] >= 1.3 * rd["apl_lane_reg"], rd
    assert rd["apl_lane_reg"] > rd["apl_lane_regskip"], rd


def test_rhyolite_column_gate():
    """The Micro Architect 2026-12-22 (the 2026-12-10 ruling): same-id order is the scheduler's, R returns tagged in
    issue order. rhyolite's gate at the column (pumice's COLOK, rows free) with pairs entered in id order drains
    the families the pair-entry gate and the column gate without that order deadlocked on, and on the one-id bank
    walk it keeps the bank parallelism the pair-entry gate serialised (measured 341 / 98 MB/s, 2026-12-22)."""
    import tempfile
    from dataclasses import replace
    col, entry = cm.CONFIGS["rhy_ms_colgate_sku75_bi"], cm.CONFIGS["rhy_ms_sku75_bi"]
    assert (col.ret_mode, col.sid_gate, col.sid_col) == (3, True, True)
    assert (entry.sid_gate, entry.sid_col) == (True, False)
    with tempfile.TemporaryDirectory() as t:
        for name in ("random_bl8", "mixed_bl8_t8", "rw70_bl8", "mixed_bl8"):
            sc = replace(next(s for s in cm.SUITES["everything"] if s.name == name), txn_count=300)
            assert float(cm.run_scenario(col, sc, t)["rd_bw_mb_s"]) > 50, name
        walk = replace(next(s for s in cm.SUITES["everything"] if s.name == "col_major_interleaved_bl8"), txn_count=400)
        c, e = (float(cm.run_scenario(x, walk, t)["rd_bw_mb_s"]) for x in (col, entry))
        assert c >= 2.5 * e, (c, e)


def test_pumice_configs_carry_the_core_knobs():
    """MC-053 step 4: pumice_core forces BP_AP_SIBLING_HOLD, BP_AP_DRAIN_ARMED, BP_DRAIN_CLOSE_ARMED and
    BP_ROW_FIRE_STALE whatever its parameters say (PP_OPEN_DRAIN_ARM 1), and its page policy resets to mode 3 with
    tr_init 0; the four pumice configs are those, on the board's four presets."""
    assert set(cm.PUMICE_CONFIGS) == {"pumice_sku75", "pumice_sku75_open", "pumice_sku75_close", "pumice_sku75_bi"}
    for name in cm.PUMICE_CONFIGS:
        c = cm.CONFIGS[name]
        assert c.controller == "Pumice" and c.rec_lock and c.gsoon and c.ret_mode == 3, name
        assert (c.ap_sibling_hold, c.ap_drain_armed, c.drain_close_armed, c.open_drain_arm, c.row_fire_stale) == \
            (True,) * 5, name
    assert (cm.CONFIGS["pumice_sku75"].page_mode, cm.CONFIGS["pumice_sku75"].tr_init) == (3, 0)
    assert cm.CONFIGS["pumice_sku75_close"].page_close and cm.CONFIGS["pumice_sku75_bi"].addr_map == "bank_interleave"


def _pumice_rd_wr(cfg, name, txn):
    import tempfile
    from dataclasses import replace
    sc = replace(next(s for s in cm.SUITES["everything"] if s.name == name), txn_count=txn)
    with tempfile.TemporaryDirectory() as t:
        row = cm.run_scenario(cfg, sc, t)
    return float(row["wr_bw_mb_s"]), float(row["rd_bw_mb_s"])


def test_pumice_close_page_holds_the_row_for_a_sibling():
    """Close page on a row-major walk: the sibling hold keeps the row open for the younger same-row record, so the
    stream runs at the bus rate as the board does (sku75b21 578 / 580); without it every record pays AP + ACT
    (measured 293 / 334 MB/s at the board's counts, 2026-12-22)."""
    from dataclasses import replace
    cfg = cm.CONFIGS["pumice_sku75_close"]
    wr, rd = _pumice_rd_wr(cfg, "row_major_bl8", 2000)
    wr0, rd0 = _pumice_rd_wr(replace(cfg, ap_sibling_hold=False), "row_major_bl8", 2000)
    assert wr > 540 and rd > 540, (wr, rd)
    assert wr > 1.4 * wr0 and rd > 1.3 * rd0, (wr, rd, wr0, rd0)


def test_pumice_gate_soon_keeps_one_id_reads_at_the_bus_rate():
    """Bank interleave puts each beat in the next bank, so one id's reads are a chain of one-burst records behind
    the same-id column gate. The read CAM's gate-soon request lets each follow its predecessor at tCCD (board 572
    MB/s); without it every record pays the gate -> decode -> fire pipe, three slots a burst (190 MB/s)."""
    from dataclasses import replace
    cfg = cm.CONFIGS["pumice_sku75_bi"]
    _, rd = _pumice_rd_wr(cfg, "incremental_bl4", 2000)
    _, rd0 = _pumice_rd_wr(replace(cfg, gsoon=False), "incremental_bl4", 2000)
    assert rd > 500 and rd > 2.0 * rd0, (rd, rd0)


def test_pumice_row_fire_stale_lets_the_lane_fire_every_slot():
    """ROW_FIRE_STALE (mc_cmd_arb_bank): on an ACT-per-column stream (bank interleave, AxLEN 8) the row lane loaded
    the main lane's just-fired pair, failed it and re-picked, firing every other slot -- 0.75 of the bus. With the
    mask the model matches the board (578 / 578)."""
    from dataclasses import replace
    cfg = cm.CONFIGS["pumice_sku75_bi"]
    wr, rd = _pumice_rd_wr(cfg, "col_major_bl8", 2000)
    wr0, _ = _pumice_rd_wr(replace(cfg, row_fire_stale=False), "col_major_bl8", 2000)
    assert wr > 540 and rd > 540 and wr > 1.15 * wr0, (wr, rd, wr0)


# ---- MC-066 (2026-12-31): the DDR4 family, diorite -------------------------------------------------------------
# Priced, not board-calibrated: these pin the model's wiring (geometry, bank-group map, config against the RTL's
# defaults, the JEDEC constraints on the commands it issues), not a DDR4 number the board confirmed.
DIORITE = os.path.join(REPO_ROOT, "projects", "components", "mem-ctrl-ip", "perf-efficient-ip", "diorite-ddr4-lpddr4", "rtl")
ddr4_check = _load("ddr4_cmd_check", os.path.join(HERE, "..", "bin", "ddr4_cmd_check.py"))


def _rtl_int(path, name):
    """`parameter int NAME = N` / `localparam int NAME = N` of an RTL file."""
    m = re.search(rf"\b{name}\s*=\s*(\d+)", open(os.path.join(DIORITE, path)).read())
    assert m, (path, name)
    return int(m.group(1))


def _ddr4_cell(cfg, name, txn, **kw):
    import tempfile
    from dataclasses import replace
    sc = replace(next(s for s in cm.SUITES["everything"] if s.name == name), txn_count=txn)
    with tempfile.TemporaryDirectory() as t:
        return cm.run_scenario(replace(cfg, **kw), sc, t)


def _ram_decode(addr):
    """Ramulator's RoBaRaCoCh on the 32-byte-burst DDR4_X32 channel: tx 5 bits, column 7, bank group 2, bank 2, row 15."""
    word = addr >> 5
    return dict(col=word & 0x7F, group=(word >> 7) & 3, bank=(word >> 9) & 3, row=word >> 11)


def test_ddr2_is_the_default_family_and_the_module_constants_are_its_own():
    assert cm._geom() is cm.GEOM and cm._tx_bytes() == cm.TX_BYTES == 8 and cm._ck_per_mc() == 2
    assert cm.FAMILIES["DDR2"].geom is cm.GEOM and cm.ModelConfig("x").dram == "DDR2"
    assert cm.CONFIGS["granite_sku100"].dram == "DDR2" and cm.CONFIGS["granite_sku100"].bank_depth == 0


def test_ddr4_geometry_is_diorites_32_byte_burst_on_16_banks():
    f = cm.FAMILIES["DDR4"]
    g = f.geom
    assert (g.page_bytes, g.bank_stride, g.row_stride_same_bank, g.beat_bytes) == (4096, 4096, 65536, 32)
    assert f.tx_bytes == g.beat_bytes == 32 and (1 << g.bank_width) == 16 and f.ck_per_mc == 4 and f.mc_clk_mhz == 200.0
    # against the RTL package: 16 banks (4 BG x 4 BA), 15 row bits, 1K columns, a 32-bit device bus, BL8, DFI 1:4
    assert _rtl_int("includes/diorite_pkg.sv", "DIORITE_NUM_BANKS") == 1 << g.bank_width
    assert _rtl_int("includes/diorite_pkg.sv", "DIORITE_ROW_WIDTH") == g.row_width
    assert _rtl_int("includes/diorite_pkg.sv", "DIORITE_COL_WIDTH") == g.col_width
    assert _rtl_int("includes/diorite_pkg.sv", "DIORITE_DRAM_DEVICE_WIDTH") // 8 == 1 << g.byte_offset
    assert _rtl_int("includes/diorite_pkg.sv", "DIORITE_DRAM_BL") * (_rtl_int("includes/diorite_pkg.sv", "DIORITE_DRAM_DEVICE_WIDTH") // 8) == f.tx_bytes
    assert _rtl_int("includes/diorite_pkg.sv", "DIORITE_DFI_RATE") == f.ck_per_mc
    assert _rtl_int("includes/diorite_pkg.sv", "DIORITE_DFI_MHZ") == f.mc_clk_mhz * f.ck_per_mc


def test_family_context_moves_the_walks_to_32_byte_beats_and_restores_ddr2():
    sc = cm.Scenario("incremental_bl8", "incremental", burst_len=8, txn_count=4)
    before = cm.injector_walks(sc)[0]
    with cm._family_of(cm.CONFIGS["diorite_1600k_defaults_lane3"]):
        inside = cm.injector_walks(sc)[0]
        assert sc.burst_bytes == 256 and cm._ck_per_mc() == 4
    assert before == [[0, 64, 128, 192]] and inside == [[0, 256, 512, 768]]
    assert sc.burst_bytes == 64 and cm._geom() is cm.GEOM


def test_consecutive_banks_alternate_bank_groups_in_the_default_order():
    # the stream names a bank by its flat index; walking banks one page apart must alternate the four groups
    with cm._family_of(cm.CONFIGS["diorite_1600k_defaults_lane3"]):
        dec = [_ram_decode(b * cm._geom().bank_stride) for b in range(8)]
    assert [d["group"] for d in dec] == [0, 1, 2, 3, 0, 1, 2, 3]
    assert [d["bank"] for d in dec] == [0, 0, 0, 0, 1, 1, 1, 1] and all(d["row"] == 0 and d["col"] == 0 for d in dec)


def test_bg_high_is_the_rtl_mapper_order_the_bank_within_the_group_first():
    # mc_addr_mapper (HAS_BG 1): [ bank | bg ] -- flat banks 0..3 are one group, so a stride of four pages changes the group
    with cm._family_of(cm.CONFIGS["diorite_1600k_defaults_lane3"]):
        dec = [_ram_decode(cm.bank_group_high(b * cm._geom().bank_stride)) for b in range(8)]
        assert cm.bank_group_high(0x12345678 & ~0x1F) == cm.bank_group_high(cm.bank_group_high(cm.bank_group_high(0x12345678 & ~0x1F)))
    assert [d["group"] for d in dec] == [0, 0, 0, 0, 1, 1, 1, 1] and [d["bank"] for d in dec] == [0, 1, 2, 3, 0, 1, 2, 3]
    # DDR2 has no groups: the swap is the identity
    assert cm.bank_group_high(0x5A5A5A) == 0x5A5A5A


def test_bank_interleave_on_ddr4_gives_one_burst_per_bank_alternating_groups():
    with cm._family_of(cm.CONFIGS["diorite_1600k_bi_lane3"]):
        dec = [_ram_decode(cm.remap_bank_interleave(i * 32)) for i in range(16)]
    assert [(d["group"], d["bank"]) for d in dec[:8]] == [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (3, 1)]
    assert all(d["col"] == 0 and d["row"] == 0 for d in dec)     # one burst per bank, the next burst of a bank is the next column
    assert {(d["group"], d["bank"]) for d in dec} == {(g, b) for g in range(4) for b in range(4)}


def test_diorite_configs_carry_the_rtl_defaults():
    cfg = "includes/diorite_sched_cfg.svh"
    for lane in range(4):
        c = cm.CONFIGS[f"diorite_1600k_defaults_lane{lane}"]
        assert c.dram == "DDR4" and c.read_buffer == c.write_buffer == _rtl_int(cfg, "CFG_NUM_ENTRIES") == 16
        assert c.bank_depth == _rtl_int("top/diorite_core.sv", "BANK_FIFO_DEPTH") == 8
        assert c.slot_ticks == _rtl_int("includes/diorite_pkg.sv", "DIORITE_DFI_RATE") == 4
        assert c.mc_clk_mhz == _rtl_int("includes/diorite_pkg.sv", "DIORITE_ACLK_MHZ") == 200.0
        assert c.ret_depth == _rtl_int("top/diorite_core.sv", "RD_RET_DEPTH") == 32 and c.ret_mode == 1 and c.ret_drain == 1
        assert c.tune_as == "" and c.ap_sibling_hold and c.has_age and c.page_mode == 4
    # CFG_DUAL_ISSUE 0 is the build: the row lane off is the baseline the lanes are priced against
    assert re.search(r"CFG_DUAL_ISSUE\s*=\s*1'b0", open(os.path.join(DIORITE, cfg)).read())
    assert [cm.CONFIGS[f"diorite_1600k_defaults_lane{n}"].lane for n in range(4)] == [0, 1, 2, 3]
    assert cm.CONFIGS["diorite_1600k_defaults_lane3idle"].lane_idle == 1


def test_ddr4_a_sequential_stream_stays_under_tccd_l_and_the_pin_rate():
    """One bank, one open row: every column follows the last in the same bank group, so tCCD_L (5 CK, two 4-CK MC slots)
    is the pace -- half the 6400 MB/s pin rate of a 32-bit BL8 channel at 200 MHz, minus refresh."""
    r = _ddr4_cell(cm.CONFIGS["diorite_1600k_defaults_lane0"], "row_major_bl8", 4000)
    for k in ("wr_bw_mb_s", "rd_bw_mb_s"):
        assert 2600 < float(r[k]) <= 3200, (k, r[k])
    assert int(r["col_diff_group"]) == 0 and int(r["col_same_group"]) > 7000
    assert r["rd_avg_latency_cyc"] != "" and float(r["rd_avg_latency_cyc"]) > 0


def test_ddr4_read_return_is_one_burst_per_mc_cycle_not_the_ddr2_two():
    """ret_drain: the plane's default holds R for nBL / 2 MC cycles, the DDR2 board's one 64-bit beat per cycle, which is two
    for a DDR4 burst; diorite's burst is one beat of the 256-bit port. The row lane's ACT-per-column read stream (bank
    interleave, close page) shows it: the default caps reads at one burst per two cycles."""
    from dataclasses import replace
    cfg = replace(cm.CONFIGS["diorite_1600k_bi_lane3"], name="d_default_drain", ret_drain=0)
    slow = float(_ddr4_cell(cfg, "incremental_bl8", 4000)["rd_bw_mb_s"])
    fast = float(_ddr4_cell(cm.CONFIGS["diorite_1600k_bi_lane3"], "incremental_bl8", 4000)["rd_bw_mb_s"])
    assert slow < 3300 < fast <= 6400, (slow, fast)


def test_ddr4_bank_interleave_alternates_groups_and_the_lane_carries_the_acts():
    """The sequential walk striped over the 16 banks one burst each alternates groups (column pairs of another group
    outnumber same-group ones); with close page every column is an ACT, and the lane takes them off the main slot."""
    off = _ddr4_cell(cm.CONFIGS["diorite_1600k_bi_lane0"], "incremental_bl8", 4000)
    on = _ddr4_cell(cm.CONFIGS["diorite_1600k_bi_lane3"], "incremental_bl8", 4000)
    assert int(off["col_diff_group"]) > 3 * int(off["col_same_group"]) and int(off["lane_act"]) == 0
    assert int(on["lane_act"]) > 10000 and float(on["wr_bw_mb_s"]) > float(off["wr_bw_mb_s"])


def test_bank_depth_refuses_the_ninth_entry_of_one_bank_queue():
    base = cm.CONFIGS["diorite_1600k_defaults_lane0"]
    deep = _ddr4_cell(base, "row_major_bl8", 4000, bank_depth=0)
    shallow = _ddr4_cell(base, "row_major_bl8", 4000, bank_depth=2)
    assert int(deep["cap_refused"]) == 0 and int(shallow["cap_refused"]) > 0, (deep["cap_refused"], shallow["cap_refused"])


@pytest.mark.parametrize("cell", ["rw70_bl8", "col_ilv_s4_bl8"])
@pytest.mark.parametrize("bin_", ["1600K", "1600J", "2400R"])
def test_ddr4_lane_off_commands_meet_the_jedec_constraints(bin_, cell, tmp_path):
    """MC-066: with the lane off every command the plane issues obeys tRRD_S/L, tFAW, tCCD_S/L, tRCD, tRAS, tRP, tRTP,
    tWR and the write/read turnarounds, checked by a second implementation of them (ddr4_cmd_check.py) on the log of
    a read-write mix (write drain turnarounds, row misses, refresh) and on a stride of four banks, which is one bank group
    (every burst a row miss: tRRD_L, tFAW and tRC bind)."""
    log = tmp_path / "cmds.log"
    cfg = cm.CONFIGS[f"diorite_{bin_.lower()}_defaults_lane0"]
    _ddr4_cell(cfg, cell, 3000, cmd_log=str(log))
    cmds = ddr4_check.parse(str(log))
    assert len(cmds) > 1000 and {c[2] for c in cmds} >= {"ACT", "RD"}, len(cmds)
    t = ddr4_check.timings_of(cfg.timing_preset)
    assert ddr4_check.check(cmds, t, "phys") == [], ddr4_check.summarize(ddr4_check.check(cmds, t, "phys"))


@pytest.mark.parametrize("bin_", ["1600K", "2400R"])
def test_ddr4_lane_on_commands_meet_the_jedec_constraints_on_the_pins(bin_, tmp_path):
    """MC-066: the row lane's command goes out one CK after the slot tick it was chosen on. The default DDR4 configs tell the
    device that physical CK (lane_phys), so every constraint holds on the pins, lane commands included."""
    log = tmp_path / "cmds.log"
    cfg = cm.CONFIGS[f"diorite_{bin_.lower()}_defaults_lane3"]
    r = _ddr4_cell(cfg, "locality_h50_bl8", 4000, cmd_log=str(log))
    assert int(r["lane_act"]) > 100
    cmds = ddr4_check.parse(str(log))
    t = ddr4_check.timings_of(cfg.timing_preset)
    assert ddr4_check.check(cmds, t, "phys") == [], ddr4_check.summarize(ddr4_check.check(cmds, t, "phys"))


def test_ddr4_lane_told_the_slot_tick_is_one_ck_short_on_the_pins_at_ddr4_2400(tmp_path):
    """The DDR2 convention (the lane's command counted from the slot tick, `lane3s`) is the optimistic bound: at the slot
    tick the device keeps every constraint, but a lane ACT is on the pins one CK later, so a tRCD that is an exact slot
    multiple (DDR4-2400R: 16 CK = four slots) is one CK short between a lane ACT and its column."""
    log = tmp_path / "cmds.log"
    cfg = cm.CONFIGS["diorite_2400r_defaults_lane3s"]
    r = _ddr4_cell(cfg, "locality_h50_bl8", 4000, cmd_log=str(log))
    assert int(r["lane_act"]) > 100 and not cfg.lane_phys
    cmds = ddr4_check.parse(str(log))
    t = ddr4_check.timings_of(cfg.timing_preset)
    assert ddr4_check.check(cmds, t, "dev") == []
    assert ddr4_check.summarize(ddr4_check.check(cmds, t, "phys")).get("tRCD", 0) > 100


def test_ddr4_lane_phys_costs_the_lane_a_slot_not_its_whole_gain():
    """lane_phys counts the lane's ACT from its true CK: never faster than the slot-tick convention, and on a lane-bound
    cell (an ACT per column) it still keeps most of the gain over lane 0."""
    off = float(_ddr4_cell(cm.CONFIGS["diorite_1600k_defaults_lane0"], "col_major_interleaved_bl8", 4000)["wr_bw_mb_s"])
    phys = float(_ddr4_cell(cm.CONFIGS["diorite_1600k_defaults_lane3"], "col_major_interleaved_bl8", 4000)["wr_bw_mb_s"])
    slot = float(_ddr4_cell(cm.CONFIGS["diorite_1600k_defaults_lane3s"], "col_major_interleaved_bl8", 4000)["wr_bw_mb_s"])
    assert off < phys <= slot * 1.001, (off, phys, slot)


def test_the_jedec_checker_is_not_vacuous(tmp_path):
    """A checker that passes everything proves nothing: the lane-off logs of the test above (a read-write mix; a stride of
    four banks, one group), against timings tightened by a few CK, must show the constraints it was written to catch."""
    cfg = cm.CONFIGS["diorite_1600k_defaults_lane0"]
    t = ddr4_check.timings_of(cfg.timing_preset)
    seen = set()
    for cell in ("rw70_bl8", "col_ilv_s4_bl8"):
        log = tmp_path / f"{cell}.log"
        _ddr4_cell(cfg, cell, 3000, cmd_log=str(log))
        cmds = ddr4_check.parse(str(log))
        for key in ("nRRDL", "nCCDL", "nRCD", "nFAW", "nRAS", "nRP", "nWR"):
            tight = dict(t, **{key: t[key] + (60 if key == "nFAW" else 6)})   # tFAW never binds: the pick never has 4 ACTs inside 20 CK
            seen |= set(ddr4_check.summarize(ddr4_check.check(cmds, tight, "phys")))
    assert {"tRRD_L", "tCCD_L", "tRCD", "tFAW", "tRAS", "tRP", "WL+BL+tWR"} <= seen, seen


@pytest.mark.parametrize("cell", ["incremental_bl4", "col_major_interleaved_bl4", "mixed_bl8", "random_bl8"])
def test_eight_any_bank_queues_are_granites_store(cell, tmp_path):
    """MC-051 (2026-12-31): with a queue for every bank, "join the bank's queue, else the shortest" gives each bank its
    own queue, so q_any must equal the one-queue-per-bank store cycle for cycle; with one queue it must not."""
    base = cm.CONFIGS["aplq8_ring_sku75_bi_sibhold_p8"]
    sc = cm.replace(next(s for s in cm.SUITES["everything"] if s.name == cell), txn_count=1500)
    keys = ("wr_cycles", "rd_cycles", "dir_flips", "rd_lat_max")
    got = [[cm.run_scenario(cfg, sc, str(tmp_path))[k] for k in keys]
           for cfg in (base, cm.replace(base, q_any=True), cm.replace(base, q_any=True, num_queues=1))]
    assert got[1] == got[0]
    assert got[2] != got[0]
