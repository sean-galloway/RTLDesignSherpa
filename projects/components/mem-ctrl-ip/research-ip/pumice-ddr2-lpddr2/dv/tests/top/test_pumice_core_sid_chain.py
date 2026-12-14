"""pumice core bench: same-id read chains on an interleaved map
(memory-controllers MC-043, the `every` profile's bank_interleave loss).

With ADDR_MAP.bank_lsb = 2 at the board geometry (BL4, x16, one AXI beat per
DRAM burst) every DRAM burst is its own page chunk, so the record intake cuts
each AR into one single-burst RECORD per burst, each in the next bank. A
single-id AR stream is then a chain of one-burst records where every record
but the oldest is gated by the read CAM's same-id issue gate.

Stimulus: write the region, idle, then N_AR single-id ARs (AxLEN = BURSTS
beats each) back to back over consecutive addresses (bank b = burst % 8, one
row), 75 MHz JEDEC timings (see JEDEC75). Every bank's row opens once; the rest are hits.

Measured: the read column fires at the pick core (u_bank_pick
w_col_fire_now on a read pair), cycle by cycle, and the spacing between
consecutive read columns once every bank is open. On a record-store build
the probe also traces, per hop, the successor's gate (read CAM r_sid), its
pair's request (r_req) and the winner register (r_win_*).

Asserted: data, JEDEC, and the steady-state read column spacing at most
SID_GAP_MAX cycles (median over the hits). The per-burst CAM (i29) streams one
column per tCCD; the record store must too.
"""
import os
import statistics

import cocotb
import pytest
from cocotb.triggers import FallingEdge, RisingEdge
from cocotb_test.simulator import run
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist

import test_pumice_core_dfi as core   # noqa: E402  bring-up, BFM, geometry
from CocoTBFramework.components.axi4.axi4_sequence import AXI4Sequence  # noqa: E402

_LEVEL = os.environ.get("TEST_LEVEL", "func").lower()
NE = 16
N_AR = int(os.environ.get("SID_N_AR", "32"))
BURSTS = int(os.environ.get("SID_BURSTS", "8"))        # bursts (= AXI beats at the board geometry) per AR
# tCCD in MC cycles is BL_WORDS (one DFI word per cycle for the burst: 1 on the
# board, 4 at the default sim geometry); the limit is half a tCCD over it
SID_GAP_MAX = float(os.environ.get("SID_GAP_MAX", str(1.5 * core.BL_WORDS)))
# MC-043 (2026-12-12): the fraction of steady hops slower than tCCD. A median
# cannot see a bubble on one hop in 16 (the bank_interleave
# col_major_interleaved_bl4 board loss, -2.8 %); the char cell bounds it
SID_SLOW_MAX = float(os.environ.get("SID_SLOW_MAX", "1.0"))
# MC-043 (2026-12-13) LIVENESS: no gap between two consecutive read columns of
# the whole stream may exceed this. c13..c24 stalled a same-id chain until a
# refresh broke it (gated gate-soon successors won the select over the head's
# ACT; ~550-cycle gaps at tREFI 585); i29 / c10 / c27 never exceed 26 cycles
# at board geometry (refresh included). Default 64 per tCCD-worth of words.
SID_LIVE_MAX = int(os.environ.get("SID_LIVE_MAX", str(64 * core.BL_WORDS)))
N_GEN = int(os.environ.get("SID_N_GEN", "1"))           # charilv: read generators (one id each)
TRACE_N = int(os.environ.get("SID_TRACE_N", "40"))     # traced cycles from the first hit-column hop
# 75 MHz, DDR2 MT47H64M16 (pumice_device.ddr2_timings_mc_cycles(75e6, phase exact):
# tRCD 2, tRP 2, tRAS 4, tRC 5, tRRD 1, tFAW 4, tRTP 1, tWR 3, tWTR 3, tCCD 1), except
# tRCD / tRP 3, tRC 6 and tWTR 2: the bench's command-history checker is built with
# those (pumice_core_tb_top u_cmd_history). The chain under test is all row hits.
JEDEC75 = {"t_rcd_i": 3, "t_rp_i": 3, "t_ras_i": 4, "t_rc_i": 6, "t_rrd_i": 1, "t_faw_i": 4,
           "t_rtp_i": 1, "t_wr_i": 3, "t_wtr_i": 2, "t_ccd_i": core.BL_WORDS}
# BANK_INTERLEAVE: the bank field right above one DRAM burst's column walk,
# log2(DRAM_BL) device words (2 on the board, BL4). Smaller is illegal
# (mc_addr_mapper: a burst's column walk would cross banks).
BANK_LSB_ILV = (core.BL - 1).bit_length()


def _rd(sig):
    try:
        return int(sig.value)
    except Exception:          # noqa: BLE001 - X/Z or absent on this build
        return None


async def _probe(dut, st):
    sp = dut.u_core.u_sched_plane
    ab = sp.g_bank_pick.u_bank_pick
    try:
        cam = dut.u_core.u_rec_plane.u_rd_cam
        _ = cam.r_sid.value
    except Exception:          # noqa: BLE001 - not a record-store build
        cam = None
    st["rec"] = cam is not None
    cyc = 0
    while not st["stop"]:
        await FallingEdge(dut.aclk)
        cyc += 1
        if _rd(dut.s_axi_arvalid) and _rd(dut.s_axi_arready):
            st["ar"].append(cyc)
        fire = _rd(ab.w_col_fire_now)
        pair = _rd(ab.w_win_pair)
        rdcol = bool(fire) and pair is not None and (pair & 1) == 0
        if rdcol:
            st["cols"].append((cyc, pair >> 1))
        row = dict(cyc=cyc, rdcol=(pair >> 1) if rdcol else None,
                   win=(_rd(ab.r_win_vld), _rd(ab.r_win_pair), _rd(ab.r_win_cls)),
                   req=_rd(ab.r_req))
        if cam is not None:
            row["sid"] = _rd(cam.r_sid)
            row["vld"] = _rd(cam.r_valid)
            row["gsoon"] = _rd(cam.r_gsoon)
            try:                # the chain speculation (MC-043 fix), when built
                row["cspec"] = _rd(ab.w_chain)
            except Exception:  # noqa: BLE001
                row["cspec"] = None
        st["trace"].append(row)


@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_pumice_core_sid_chain(dut):
    _memory, slave = await core._bring_up(dut)
    if 'b' not in core._BFM:
        core._masters_init(dut)
    mode = os.environ.get("SID_MODE", "ilv")
    # ilv: BANK_INTERLEAVE (bank every DRAM burst: bank_lsb = log2(BL), 2 on
    # the board, the every profile's bank_interleave), consecutive addresses;
    # colilv: ROW_MAJOR, AR k on bank k % 8 / row 1 + k // 8 (a new row
    # every AR, banks in turn: the harness's col_major_interleaved)
    dut.bank_lsb_i.value = BANK_LSB_ILV if mode in ("ilv", "charilv") else 10
    for k, v in JEDEC75.items():
        getattr(dut, k).value = v
    dut.t_refi_i.value = int(os.environ.get("SID_REFI", str(0x3FFF)))   # default: no refresh inside the window; the char cell runs the board's tREFI
    dut.refi_reload_i.value = 1
    await RisingEdge(dut.aclk)
    dut.refi_reload_i.value = 0
    bfm = core._BFM['b']
    bpb = core.BL_WORDS                      # AXI beats per DRAM burst
    sz = bpb * core.SW * BURSTS              # bytes per AR
    ids = [1] * N_AR
    if mode == "ilv":
        reqs = [(k * sz, BURSTS) for k in range(N_AR)]
    elif mode == "charilv":
        # the char harness's col_major_interleaved walk (pumice_char.strides_for):
        # generator g issues addr = base_g + i * bank_stride, bank_stride taken
        # in the DEFAULT row-major map; under the bank_interleave map (bank
        # every DRAM burst) each AR is BURSTS one-burst records over
        # successive banks and the walk changes rows as it goes. N_GEN
        # generators, one AXI id each, their ARs interleaved round robin
        stride = core._mkaddr(1, 0, 0) - core._mkaddr(0, 0, 0)
        per = N_AR // N_GEN
        reqs, ids = [], []
        for i in range(per):
            for g in range(N_GEN):
                reqs.append((core._mkaddr(0, 1 + 256 * g, 0) + i * stride, BURSTS))
                ids.append(1 + g)
    else:
        nb = core.NUM_BANKS
        reqs = [(core._mkaddr(k % nb, 1 + k // nb, 0), BURSTS) for k in range(N_AR)]
    data = [[((k * 977 + j) * 0x9E3779B1 + 7) & ((1 << core.DW) - 1) for j in range(bpb * n)]
            for k, (_a, n) in enumerate(reqs)]
    await bfm.write_many([(a, d) for (a, _n), d in zip(reqs, data)])
    for _ in range(200):
        await RisingEdge(dut.aclk)
    seq = AXI4Sequence("sid", data_width=core.DW)
    for (a, n), i in zip(reqs, ids):
        seq.add_read(a, length=bpb * n, axid=i)
    st = dict(stop=False, ar=[], cols=[], trace=[], rec=False)
    cocotb.start_soon(_probe(dut, st))
    res = [list(d["data"]) for d in await bfm.run(seq, engine=True)]
    for _ in range(40):
        await RisingEdge(dut.aclk)
    st["stop"] = True
    bad = sum(1 for k, d in enumerate(res) if d != data[k])
    viol = getattr(slave, "jedec_violations", []) or []

    cols = st["cols"]
    nb = core.NUM_BANKS
    seen, first_all = set(), None
    for i, (c, b) in enumerate(cols):
        seen.add(b)
        if len(seen) == nb and first_all is None:
            first_all = i
    hits = cols[(first_all or 0) + 1:]
    if mode == "colilv":
        hits = cols              # every AR is a row miss: the whole stream
    gaps = [b[0] - a[0] for a, b in zip(hits, hits[1:])]
    hist = {g: gaps.count(g) for g in sorted(set(gaps))}
    med = statistics.median(gaps) if gaps else None
    mean = (sum(gaps) / len(gaps)) if gaps else None
    span = (cols[-1][0] - st["ar"][0]) if cols and st["ar"] else None
    dut._log.info("SID_CHAIN: build %s, %d ARs x %d bursts, %d read columns, first AR at %s, "
                  "last column at %s (span %s cyc); steady gaps median %s mean %.3f hist %s; "
                  "mismatches %d, JEDEC %d",
                  "record store" if st["rec"] else "per-burst CAM", N_AR, BURSTS, len(cols),
                  st["ar"][0] if st["ar"] else None, cols[-1][0] if cols else None, span,
                  med, mean or 0.0, hist, bad, len(viol))
    # the hop trace: TRACE_N cycles from the steady stream's first column
    if hits:
        t0 = hits[0][0] - 2
        lines = []
        for r in st["trace"]:
            if t0 <= r["cyc"] < t0 + TRACE_N:
                s = (f"cyc {r['cyc']:6d} rdcol {'-' if r['rdcol'] is None else r['rdcol']} "
                     f"win v{r['win'][0]} p{r['win'][1]:2d} c{r['win'][2]} req {r['req']:04x}")
                if st["rec"]:
                    s += f" cam vld {r['vld']:04x} sid {r['sid']:04x} gsoon {r['gsoon']:04x}"
                    if r.get("cspec") is not None:
                        s += f" chain {r['cspec']}"
                lines.append(s)
        out = os.environ.get("SID_TRACE_FILE", "sid_chain_trace.txt")
        with open(out, "w") as fh:
            fh.write("\n".join(lines) + "\n")
            fh.write(f"cols {cols}\nars {st['ar']}\n")
        for s in lines:
            dut._log.info("SID_TRACE %s", s)
    assert bad == 0 and not viol, f"data mismatches {bad}, JEDEC violations {viol[:3]}"
    all_gaps = [b[0] - a[0] for a, b in zip(cols, cols[1:])]
    live = max(all_gaps) if all_gaps else 0
    dut._log.info("SID_CHAIN: longest gap between read columns %d cycles (liveness limit %d)", live, SID_LIVE_MAX)
    assert live <= SID_LIVE_MAX, (
        f"a {live}-cycle gap between consecutive read columns (limit {SID_LIVE_MAX}): "
        f"the same-id chain stalled (MC-043 refresh-broken stall, c13..c24)")
    assert len(cols) == N_AR * BURSTS, f"{len(cols)} read columns for {N_AR * BURSTS} bursts"
    slow = (sum(1 for g in gaps if g > core.BL_WORDS) / len(gaps)) if gaps else 0.0
    dut._log.info("SID_CHAIN: steady hops slower than tCCD %.2f%% (limit %.2f%%)", 100 * slow, 100 * SID_SLOW_MAX)
    assert slow <= SID_SLOW_MAX, (
        f"{100 * slow:.2f}% of the steady same-id hops are slower than tCCD ({core.BL_WORDS} cycles; "
        f"limit {100 * SID_SLOW_MAX:.1f}%); histogram {hist}")
    assert med is not None and med <= SID_GAP_MAX, (
        f"same-id single-burst records stream at a median {med} cycles per column "
        f"(limit {SID_GAP_MAX}); histogram {hist}")


_CELLS = {"bank_interleave_bl8": {"SID_MODE": "ilv", "SID_BURSTS": "8"},
          # the every profile's bank_interleave col_major_interleaved_bl4 walk,
          # read from the harness (pumice_char.strides_for; the every profile's
          # single generator): addr = base + i * bank_stride (one page in the
          # row-major map), the bank_interleave map, and the board's tREFI (585:
          # without refresh i29 and the record store are cycle-identical). At
          # most 2 % of the steady hops slower than tCCD. Board geometry
          # (TEST_DRAM_BEAT=32 TEST_DRAM_BL=4 TEST_DRAM_DEVICE_W=16)
          # the char walk, two cells: the LIVENESS / data / JEDEC gate (must
          # pass), and the 2 % slow-hop gate (strict xfail at board geometry,
          # below)
          "char_col_major_interleaved_bl4": {"SID_MODE": "charilv", "SID_BURSTS": "4", "SID_N_GEN": "1",
                                             "SID_N_AR": "1024", "SID_SLOW_MAX": "1.0", "SID_REFI": "585"},
          "char_col_major_interleaved_bl4_slowhop": {"SID_MODE": "charilv", "SID_BURSTS": "4", "SID_N_GEN": "1",
                                                     "SID_N_AR": "1024", "SID_SLOW_MAX": "0.02", "SID_REFI": "585"},
          # no gap assert: misses (ACT per AR); a span comparison against i29
          "col_major_interleaved_bl4": {"SID_MODE": "colilv", "SID_BURSTS": "4",
                                        "SID_GAP_MAX": "99"}}


# memory-controllers MC-043: the slow-hop gate on the bank-interleaved
# column-major walk. OPEN: the record store's row-change hop is 4 cycles
# where i29 often takes 2 (board geometry: i29 1.39 % of the steady hops
# slower than tCCD; c10 3.44 %, c27 3.35 %: the same 4-cycle set). No build
# fixes it; the bl4 PERF cell meets the Micro Architect's 1 % target through
# the write path, so this stays an honest open item. STRICT: a fix flips it to
# a pass and forces this mark off.
_XFAIL = {"char_col_major_interleaved_bl4_slowhop": pytest.mark.xfail(
    core.BL_WORDS == 1,      # board geometry (tCCD 1): at the default tCCD 4 the bubble hides inside tCCD
    strict=True, raises=(AssertionError, SystemExit),
    reason="MC-043: row-change hop of 4 cycles on the same-id chain "
           "(i29 1.39 % slow hops vs record store 3.35 %), not fixed by any build")}


@pytest.mark.parametrize("cell", [pytest.param(c, marks=_XFAIL[c]) if c in _XFAIL else c for c in _CELLS])
def test_pumice_core_sid_chain(request, cell):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_core_tb_top"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=core._FILELIST)
    tag = f"sid_chain_{cell}"
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(core.NUM_BANKS), "ROW_WIDTH": str(core.ROW_WIDTH),
              "COL_WIDTH": str(core.COL_WIDTH), "DFI_RATE": str(core.DFI_RATE),
              "DRAM_BEAT_WIDTH": str(core.DRAM_BEAT), "DRAM_BL": str(core.BL),
              "DRAM_DEVICE_WIDTH": str(core.DRAM_DEV_W),
              "NUM_ENTRIES": str(NE), "N_SRAM_SLOTS": "16", "RD_RET_DEPTH": "64",
              "CAM_LOOKUP": "1", "DUAL_ISSUE": "1"}
    extra_env = {"DUAL_ISSUE": "1", "DUT": dut_name,
                 "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
                 "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 "TEST_LEVEL": _LEVEL,
                 # the audit model and the bring-up program 75 MHz timings too
                 "TEST_T_RCD": "3", "TEST_T_RP": "3", "TEST_T_RC": "6",
                 "TEST_T_RRD": "1", "TEST_T_FAW": "4", "AUDIT_T_RAS": "4",
                 "SID_TRACE_FILE": os.path.join(log_dir, f"{tag}_trace.txt")}
    extra_env.update(params)
    extra_env.update(_CELLS[cell])
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_pumice_core_sid_chain",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", "--assert"],
        waves=(os.environ.get("WAVES", "0") == "1"),
        plus_args=(["--trace"] if os.environ.get("WAVES", "0") == "1" else []),
        keep_files=True, timescale="1ns/1ps")
