"""pumice core bench: the read same-id issue gate against the streak batch and
the row-hit lane (memory-controllers MC-043, record store review findings).

Both cells are directed reproductions (RED on the RTL they were written
against); each asserts that its scenario actually formed before it judges.

batch_escape (finding 1). MC-037's streak cap batches the WAITING records --
valid, another id than the stream's, not on the streaming (bank, row) -- and
blocks everything else until every batch member has left the CAM. A
same-id-gated read record is valid, so it joins the batch; the older record
of its id that gates it sits on the streaming row, so it is left out of the
batch and blocked. The gated member cannot issue a column until the blocked
one retires, so the batch can only end on FAIR_ESCAPE (r_esc == 0x3FF).
  A (id 1): 40 one-burst records on bank 0 / row 0x31 (the stream; MC-043:
            the cap counts serviced records under the record lock, so the
            streak reaches 32 at A's 32nd record -- one long record no
            longer forms it).
  P (id 2): 32 bursts on bank 0 / row 0x31 (older X record, streaming row).
  G (id 2): 1 burst on bank 3 / row 0x52 (gated behind P).
Formed: the streak at or over fair_cap with a same-id-gated read of another
id live off the streaming (bank, row) -- the trigger the unfixed RTL took
(it then held G in the batch and blocked P) -- or that batch itself. With
the fix (a gated read is no batch member, mc_scheduler_plane g_streak_cap)
the first still forms and the batch does not. Asserted: no window over
STALL_MAX cycles where an ungated record is live and no column fires;
FAIR_ESCAPE is never reached.

lane_hidden (finding 2). The arbiter takes the row-hit lookup lane only when
the bank's head record is not a hit; a head that is a hit but same-id gated
requests nothing (w_cok), so the bank's read pair is idle behind it.
  AR1 (id 2): 64 bursts on bank 0 / row 0x31; bank 0 is left open on row
             0x10 (a last write there), so AR1 needs PRE + ACT first.
  AR2 (id 2): 8 bursts on bank 1 / row 0x40 (bank 1's head, gated by AR1).
  AR3 (id 3): 8 bursts on bank 1 / row 0x40 (ungated row hit behind AR2).
The lane cells program tRP = tRCD = LANE_TRP (DUT and JEDEC audit alike), so
the column bus is free for about 2 x LANE_TRP cycles while AR1 opens its row.
Once AR1 streams, its record lock takes every tCCD slot (the column bus is
saturated; MC-043 package 4: another pair waits at most min(AR1's remaining
run, fair_cap) columns), so only that free window tells a visible lane from
a hidden one. Formed: cycles with AR2 gated, AR3 ungated, both live in bank
1 and bank 1's open row = 0x40. Asserted: AR3's first column within
LANE_MAX cycles of its AR handshake. LANE_MAX = 48 MC cycles: the AR intake
+ record insert (~3) and the bank pick pipe (~3) land inside AR1's PRE + ACT
window (2 x 12); the hidden lane waits all of AR1's stream (cap_off, ~290)
or about fair_cap of its bursts (reset_cap32, ~130).
"""
import os

import cocotb
import pytest
from cocotb.triggers import FallingEdge, RisingEdge
from cocotb_test.simulator import run
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist

import test_pumice_core_dfi as core   # noqa: E402  bring-up, address builder, BFM, geometry
from CocoTBFramework.components.axi4.axi4_sequence import AXI4Sequence  # noqa: E402

_LEVEL = os.environ.get("TEST_LEVEL", "func").lower()
NE = 16
STALL_MAX = 200      # finding 1: batch-active window with an ungated record and no column
LANE_MAX = 48        # finding 2: AR3 AR handshake -> first column (see header)
LANE_TRP = 12        # finding 2: tRP = tRCD in the lane cells (AR1's PRE + ACT window)
ESC = 0x3FF


def _bits(v, n=NE):
    return [(v >> i) & 1 for i in range(n)]


class _Cam:
    """Read-only view of the read record CAM and the plane's streak state."""

    def __init__(self, dut):
        self.cam = dut.u_core.u_rec_plane.u_rd_cam
        self.sp = dut.u_core.u_sched_plane
        self.sc = dut.u_core.u_sched_plane.g_streak_cap
        self.core = dut.u_core

    def snap(self):
        c = self.cam
        valid = _bits(int(c.r_valid.value))
        sid = _bits(int(c.r_sid.value))
        bank = [int(c.r_bank[i].value) if valid[i] else -1 for i in range(NE)]
        row = [int(c.r_row[i].value) if valid[i] else -1 for i in range(NE)]
        rid = [int(c.r_id[i].value) if valid[i] else -1 for i in range(NE)]
        return valid, sid, bank, row, rid

    def rd_fire_slot(self):
        sp = self.sp
        if int(sp.rd_issue_valid_o.value) and int(sp.rd_issue_ready_i.value):
            return int(sp.rd_issue_slot_o.value)
        return None

    def col_fire(self):
        return int(self.sc.w_fire.value)

    def open_row(self, b):
        act = int(self.core.w_bank_row_active.value)
        if not (act >> b) & 1:
            return None
        rows = int(self.core.w_bank_open_row.value)
        return (rows >> (b * core.ROW_WIDTH)) & ((1 << core.ROW_WIDTH) - 1)


async def _prep(dut, fair_en, fair_cap):
    _memory, slave = await core._bring_up(dut)
    if 'b' not in core._BFM:
        core._masters_init(dut)
    dut.page_mode_i.value = 3          # fixed_open, idle timeout off
    dut.page_tr_init_i.value = 0
    dut.fair_en_i.value = fair_en      # read only with FAIR_PIN=1
    dut.fair_cap_i.value = fair_cap
    dut.t_refi_i.value = 0x3FFF
    dut.refi_reload_i.value = 1
    await RisingEdge(dut.aclk)
    dut.refi_reload_i.value = 0
    return slave


def _wdata(n_bursts, salt):
    beats = core.BL_WORDS * n_bursts
    return [((k + salt) * 0x9E3779B1 + 7) & ((1 << core.DW) - 1) for k in range(beats)]


async def _load_and_read(dut, reqs, last_write=None):
    """reqs: [(addr, n_bursts, axid)]. Writes every region (then last_write,
    an address, one burst: the row it leaves open), idles, then issues every
    AR back to back (engine runner) and returns the read data check."""
    bfm = core._BFM['b']
    data = [_wdata(n, k * 1000) for k, (_a, n, _i) in enumerate(reqs)]
    await bfm.write_many([(a, d) for (a, _n, _i), d in zip(reqs, data)])
    if last_write is not None:
        await bfm.write_many([(last_write, _wdata(1, 99999))])
    for _ in range(200):
        await RisingEdge(dut.aclk)
    seq = AXI4Sequence("rg", data_width=core.DW)
    for a, n, i in reqs:
        seq.add_read(a, length=core.BL_WORDS * n, axid=i)
    return seq, data


# ---------------------------------------------------------------------------
# finding 1: streak batch holding a gated read -> FAIR_ESCAPE
# ---------------------------------------------------------------------------
async def _batch_probe(dut, st, cap):
    v = _Cam(dut)
    run_len = 0
    while not st["stop"]:
        await FallingEdge(dut.aclk)
        st["cyc"] += 1
        act = int(v.sc.r_act.value)
        valid, sid, bnk, row, rid = v.snap()
        # the hazard's precondition: the streak is at the cap and a gated
        # read of another id waits off the streaming (bank, row)
        if (not act and int(v.sc.r_lvld.value) and int(v.sc.r_streak.value) >= cap
                and any(valid[i] and sid[i] and rid[i] != int(v.sc.r_sid.value)
                        and (bnk[i], row[i]) != (int(v.sc.r_lbank.value), int(v.sc.r_lrow.value))
                        for i in range(NE))):
            st["pre"] += 1
            if st["formed_at"] is None:
                st["formed_at"] = st["cyc"]
                st["sid_at_trig"] = int(v.sc.r_sid.value)
        ungated_live = any(valid[i] and not sid[i] for i in range(NE))
        if not act:
            if ungated_live and not v.col_fire():
                run_len += 1
                st["max_stall"] = max(st["max_stall"], run_len)
            else:
                run_len = 0
            continue
        st["act_cycles"] += 1
        esc = int(v.sc.r_esc.value)
        if esc == ESC and st["escape_at"] is None:
            st["escape_at"] = st["cyc"]
        bat = _bits(int(v.sc.r_bat_rd.value))
        blk = _bits(int(v.sp.rd_sch_blk_o.value))
        gated_member = any(bat[i] and valid[i] and sid[i] for i in range(NE))
        ungated_blocked = any(valid[i] and not sid[i] and blk[i] for i in range(NE))
        if gated_member and ungated_blocked:
            st["formed"] += 1
        if ungated_live and not v.col_fire():
            run_len += 1
            st["max_stall"] = max(st["max_stall"], run_len)
        else:
            run_len = 0


@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_pumice_core_rec_gate_batch(dut):
    cap = int(os.environ.get("TEST_FAIR_CAP", "32"))
    slave = await _prep(dut, 1, cap)
    ID_A, ID_X = 1, 2
    reqs = [(core._mkaddr(0, 0x31, 8 * k), 1, ID_A) for k in range(40)]   # A: the stream, 40 records
    reqs += [
            (core._mkaddr(0, 0x31, 512), 32, ID_X),      # P: older X, streaming row
            (core._mkaddr(3, 0x52, 0), 1, ID_X)]         # G: gated behind P
    seq, data = await _load_and_read(dut, reqs)
    st = dict(stop=False, cyc=0, act_cycles=0, pre=0, formed=0, formed_at=None, sid_at_trig=None,
              escape_at=None, max_stall=0)
    cocotb.start_soon(_batch_probe(dut, st, cap))
    res = [list(d["data"]) for d in await core._BFM['b'].run(seq, engine=True)]
    for _ in range(40):
        await RisingEdge(dut.aclk)
    st["stop"] = True
    bad = sum(1 for k, d in enumerate(res) if d != data[k])
    viol = getattr(slave, "jedec_violations", []) or []
    dut._log.info("REC_GATE_BATCH: precondition %d cyc (first at %s, stream id %s), batch with a gated "
                  "member %d cyc, batch active %d cyc, "
                  "max stall %d cyc, FAIR_ESCAPE at %s; mismatches %d, JEDEC %d",
                  st["pre"], st["formed_at"], st["sid_at_trig"], st["formed"], st["act_cycles"],
                  st["max_stall"], st["escape_at"], bad, len(viol))
    assert bad == 0 and not viol, f"data mismatches {bad}, JEDEC violations {viol[:3]}"
    # not vacuous: the batch held a gated member while an ungated record was blocked
    assert st["pre"] + st["formed"] > 0, (
        "scenario did not form: the streak never reached the cap with a gated read of "
        "another id waiting off the streaming row")
    assert st["escape_at"] is None and st["max_stall"] <= STALL_MAX, (
        f"streak batch held a same-id-gated read: {st['max_stall']} cycles with an ungated record "
        f"live and no column (limit {STALL_MAX}); FAIR_ESCAPE reached at cycle {st['escape_at']}")


# ---------------------------------------------------------------------------
# finding 2: gated row-hit head hides the row-hit lane
# ---------------------------------------------------------------------------
async def _lane_probe(dut, st, id_x, id_y):
    v = _Cam(dut)
    while not st["stop"]:
        await FallingEdge(dut.aclk)
        st["cyc"] += 1
        if (int(dut.s_axi_arvalid.value) and int(dut.s_axi_arready.value)
                and int(dut.s_axi_arid.value) == id_y and st["ar3_at"] is None):
            st["ar3_at"] = st["cyc"]
        valid, sid, bank, row, rid = v.snap()
        slot = v.rd_fire_slot()
        if slot is not None and valid[slot] and rid[slot] == id_y and st["col3_at"] is None:
            st["col3_at"] = st["cyc"]
        g = any(valid[i] and sid[i] and bank[i] == 1 and rid[i] == id_x for i in range(NE))
        y = any(valid[i] and not sid[i] and bank[i] == 1 and rid[i] == id_y for i in range(NE))
        if g and y and v.open_row(1) == 0x40 and st["col3_at"] is None:
            st["formed"] += 1
            ab = dut.u_core.u_sched_plane.g_bank_pick.u_bank_pick
            if (int(ab.r_req.value) >> 2) & 1:       # bank 1's read pair requests
                st["dbg_req"] += 1


@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_pumice_core_rec_gate_lane(dut):
    slave = await _prep(dut, int(os.environ.get("TEST_FAIR_EN", "1")),
                        int(os.environ.get("TEST_FAIR_CAP", "32")))
    ID_X, ID_Y = 2, 3
    reqs = [(core._mkaddr(0, 0x31, 0), 64, ID_X),        # AR1
            (core._mkaddr(1, 0x40, 0), 8, ID_X),         # AR2: gated, bank 1 head
            (core._mkaddr(1, 0x40, 512), 8, ID_Y)]       # AR3: ungated hit behind it
    # bank 0 left open on row 0x10: AR1 pays PRE + ACT before it streams
    seq, data = await _load_and_read(dut, reqs, last_write=core._mkaddr(0, 0x10, 0))
    st = dict(stop=False, cyc=0, ar3_at=None, col3_at=None, formed=0, dbg_req=0)
    cocotb.start_soon(_lane_probe(dut, st, ID_X, ID_Y))
    res = [list(d["data"]) for d in await core._BFM['b'].run(seq, engine=True)]
    for _ in range(40):
        await RisingEdge(dut.aclk)
    st["stop"] = True
    bad = sum(1 for k, d in enumerate(res) if d != data[k])
    viol = getattr(slave, "jedec_violations", []) or []
    wait = (st["col3_at"] - st["ar3_at"]) if (st["col3_at"] and st["ar3_at"]) else None
    dut._log.info("REC_GATE_LANE: AR3 AR at %s, first column at %s (wait %s cyc, limit %d); "
                  "formed %d cyc (AR2 gated hit head, AR3 ungated, bank 1 row 0x40 open); "
                  "bank 1 read pair requesting %d of them; mismatches %d, JEDEC %d",
                  st["ar3_at"], st["col3_at"], wait, LANE_MAX, st["formed"], st["dbg_req"], bad, len(viol))
    assert bad == 0 and not viol, f"data mismatches {bad}, JEDEC violations {viol[:3]}"
    assert wait is not None, f"AR3 never handshaken or never issued: {st}"
    assert st["formed"] > 0, "scenario did not form: AR2 gated + AR3 ungated on open row 0x40 never seen"
    assert wait <= LANE_MAX, (
        f"AR3 (ungated row hit on bank 1) waited {wait} cycles behind AR2's gated hit head "
        f"(limit {LANE_MAX}): the row-hit lane is hidden while the gated head is a hit")


# cell: (testcase, FAIR_PIN, TEST_FAIR_EN, TEST_FAIR_CAP)
_CELLS = {
    "batch_reset_cap32": ("cocotb_test_pumice_core_rec_gate_batch", "0", "1", "32"),
    "lane_cap_off":      ("cocotb_test_pumice_core_rec_gate_lane", "1", "0", "32"),
    "lane_reset_cap32":  ("cocotb_test_pumice_core_rec_gate_lane", "0", "1", "32"),
}


@pytest.mark.parametrize("cell", list(_CELLS))
def test_pumice_core_rec_gate(request, cell):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_core_tb_top"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=core._FILELIST)
    testcase, fair_pin, fair_en, fair_cap = _CELLS[cell]
    tag = f"rec_gate_{cell}"
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(core.NUM_BANKS), "ROW_WIDTH": str(core.ROW_WIDTH),
              "COL_WIDTH": str(core.COL_WIDTH), "DFI_RATE": str(core.DFI_RATE),
              "DRAM_BEAT_WIDTH": str(core.DRAM_BEAT), "DRAM_BL": str(core.BL),
              "DRAM_DEVICE_WIDTH": str(core.DRAM_DEV_W),
              "NUM_ENTRIES": str(NE), "N_SRAM_SLOTS": "16", "RD_RET_DEPTH": "64",
              "CAM_LOOKUP": "1", "FAIR_PIN": fair_pin}
    extra_env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
                 "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 "TEST_LEVEL": _LEVEL, "TEST_FAIR_EN": fair_en, "TEST_FAIR_CAP": fair_cap}
    if testcase.endswith("_lane"):
        extra_env.update({"TEST_T_RP": str(LANE_TRP), "TEST_T_RCD": str(LANE_TRP),
                          "TEST_T_RC": str(LANE_TRP + 4)})
    extra_env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase=testcase,
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", "--assert"],
        waves=(os.environ.get("WAVES", "0") == "1"),
        plus_args=(["--trace"] if os.environ.get("WAVES", "0") == "1" else []),
        keep_files=True, timescale="1ns/1ps")
