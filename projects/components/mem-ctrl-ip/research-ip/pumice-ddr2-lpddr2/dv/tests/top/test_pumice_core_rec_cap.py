"""pumice core bench: the record length cap (memory-controllers MC-043, the
Micro Architect's width ruling 2026-12-11).

REC_MAX_BURSTS caps a record at that many DRAM bursts; the intakes cut a
longer AXI burst into more records (mc_rec_page_split MAX_BURSTS), on top of
the page / chunk split. Correctness must not depend on the cap: every legal
AXI burst still works.

Stimulus (row-major map, one row per bank, page-aligned starts):
  * two AWs then two ARs of id 1, each 256 beats (the AXI maximum), to
    consecutive pages of one bank, then one 256-beat AR of id 2 between them
    on another bank: the id-1 ARs must return in AR order across the splits
    (same-id order), the id-2 AR may interleave.
  * at the board geometry (one AXI beat per DRAM burst) a page is 256 bursts,
    so the default cap (255) cuts each page-aligned 256-beat burst into 255 + 1;
    the cap4 cell (REC_MAX_BURSTS 4) cuts it into 64 records at both
    geometries.
Checked:
  * data of every AR (per transaction: a same-id reorder across the split
    returns the other AR's data and fails);
  * every live record's left <= the cap in both CAMs, every cycle (the
    bench's view of the formal CAP property);
  * the cut actually happened: more read records than the page split alone
    makes.
"""
import os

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
CAP = int(os.environ.get("REC_CAP", "255"))
BEATS = 256                       # AXI maximum


def _valid(sig, n=NE):
    """r_valid as a list of bits: a packed vector or an unpacked array."""
    try:
        v = int(sig.value)
        return [(v >> i) & 1 for i in range(n)]
    except TypeError:
        return [int(sig[i].value) for i in range(n)]


async def _probe(dut, st):
    rd = dut.u_core.u_rec_plane.u_rd_cam
    wr = dut.u_core.u_rec_plane.u_wr_cam
    while not st["stop"]:
        await FallingEdge(dut.aclk)
        for cam, key in ((rd, "rd"), (wr, "wr")):
            v = _valid(cam.r_valid)
            for i in range(NE):
                if v[i]:
                    lf = int(cam.r_left[i].value)
                    st["max_" + key] = max(st["max_" + key], lf)
        if int(rd.ins_valid_i.value) and int(rd.ins_ready_o.value):
            st["rd_ins"] += 1


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_pumice_core_rec_cap(dut):
    _memory, slave = await core._bring_up(dut)
    if 'b' not in core._BFM:
        core._masters_init(dut)
    bfm = core._BFM['b']
    page_bytes = (1 << core.COL_WIDTH) << core.BYTE_OFFSET
    bytes_per_beat = core.SW
    xfer = BEATS * bytes_per_beat
    # id 1: two transfers covering consecutive bytes of bank 0, row 2
    # (page-aligned); id 2: bank 3, row 5
    a1 = core._mkaddr(0, 2, 0)
    reqs = [(a1, 1), (a1 + xfer, 1), (core._mkaddr(3, 5, 0), 2)]
    data = [[((k * 7919 + j) * 0x9E3779B1 + 11) & ((1 << core.DW) - 1) for j in range(BEATS)]
            for k in range(len(reqs))]
    st = dict(stop=False, max_rd=0, max_wr=0, rd_ins=0)
    cocotb.start_soon(_probe(dut, st))
    await bfm.write_many([(a, d) for (a, _i), d in zip(reqs, data)])
    for _ in range(200):
        await RisingEdge(dut.aclk)
    ins0 = st["rd_ins"]
    seq = AXI4Sequence("cap", data_width=core.DW)
    # id 1 AR, id 2 AR, id 1 AR: same-id order 0 then 1 across the cuts
    for k in (0, 2, 1):
        seq.add_read(reqs[k][0], length=BEATS, axid=reqs[k][1])
    res = [list(d["data"]) for d in await bfm.run(seq, engine=True)]
    for _ in range(40):
        await RisingEdge(dut.aclk)
    st["stop"] = True
    exp = [data[0], data[2], data[1]]
    bad = sum(1 for k, d in enumerate(res) if d != exp[k])
    viol = getattr(slave, "jedec_violations", []) or []
    bursts_per_xfer = max(1, BEATS // core.BL_WORDS)
    page_bursts = max(1, page_bytes // (core.BL_WORDS * bytes_per_beat))
    # records the page split alone makes for the 3 ARs (each starts page-aligned)
    page_only = 3 * max(1, -(-bursts_per_xfer // page_bursts))
    rd_records = st["rd_ins"] - ins0
    dut._log.info("REC_CAP: cap %d, %d bursts per AR, page %d bursts; read records %d "
                  "(page split alone %d); max live left rd %d wr %d; mismatches %d, JEDEC %d",
                  CAP, bursts_per_xfer, page_bursts, rd_records, page_only,
                  st["max_rd"], st["max_wr"], bad, len(viol))
    assert bad == 0 and not viol, f"data mismatches {bad} (same-id order across the cut), JEDEC {viol[:3]}"
    assert st["max_rd"] <= CAP and st["max_wr"] <= CAP, (
        f"a record over the cap: rd {st['max_rd']} wr {st['max_wr']} > {CAP}")
    if bursts_per_xfer > CAP:
        assert rd_records > page_only, (
            f"the cap never cut a record: {rd_records} read records, page split alone {page_only}")


_CELLS = {"cap_default": "255", "cap4": "4"}


@pytest.mark.parametrize("cell", list(_CELLS))
def test_pumice_core_rec_cap(request, cell):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_core_tb_top"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=core._FILELIST)
    tag = f"rec_cap_{cell}"
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(core.NUM_BANKS), "ROW_WIDTH": str(core.ROW_WIDTH),
              "COL_WIDTH": str(core.COL_WIDTH), "DFI_RATE": str(core.DFI_RATE),
              "DRAM_BEAT_WIDTH": str(core.DRAM_BEAT), "DRAM_BL": str(core.BL),
              "DRAM_DEVICE_WIDTH": str(core.DRAM_DEV_W),
              "NUM_ENTRIES": str(NE), "N_SRAM_SLOTS": "16", "RD_RET_DEPTH": "64",
              "CAM_LOOKUP": "1", "REC_MAX_BURSTS": _CELLS[cell]}
    extra_env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
                 "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
                 "TEST_LEVEL": _LEVEL, "REC_CAP": _CELLS[cell]}
    extra_env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_pumice_core_rec_cap",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", "--assert"],
        waves=(os.environ.get("WAVES", "0") == "1"),
        plus_args=(["--trace"] if os.environ.get("WAVES", "0") == "1" else []),
        keep_files=True, timescale="1ns/1ps")
