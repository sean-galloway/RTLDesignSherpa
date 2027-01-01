"""gabbro core bench: the fast-read release re-arm (memory-controllers BUG-009).

basalt TASK-005 found it here: gabbro builds FAST_RD_RELEASE with the enable
tied on, and its release re-arms behind a write only after the command line
has idled the largest timing CSR (tRFC-class) + CMD_DELAY, so a single-read
stream spaced closer than that stays on the full delay for the whole read
phase. The span rule (core parameter FAST_REARM_SPAN, gabbro's default since
2026-12-08, the Micro Architect) re-arms it as soon as the spacings the
earlier delayed commands started have expired. The sweep is shared with
pumice and granite (common-ip/dv/tbclasses/mc_fast_rearm.py).

The bench's own DDR3 timings and JEDEC-timed DFI slave (GabbroCoreTB) are
used as they are; the wire audit must stay clean under both rules.

Knobs (environment):
  TEST_PERIODS   comma list of AR periods (default 16..64 step 4)
  TEST_NREADS    reads per phase (default 24)
  TEST_LABEL     output label (<label>.json beside the build)
The pytest cell builds both: fast_rearm[default] (the parameter not passed:
gabbro's default, the span rule -- the re-arm is asserted) and
fast_rearm[idle] (FAST_REARM_SPAN = 0, the old rule, measured).
"""
import json
import os
import sys

import cocotb
import pytest
from cocotb.triggers import RisingEdge
from cocotb_test.simulator import run
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from CocoTBFramework.components.axi4.axi4_sequence import AXI4Sequence, run_axi4_sequence_engine

import test_gabbro_core as gab   # noqa: E402  geometry, the GabbroCoreTB import

_COMMON_TB = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", "..", "..",
                                          "common-ip", "dv", "tbclasses"))
if _COMMON_TB not in sys.path:
    sys.path.insert(0, _COMMON_TB)
import mc_fast_rearm   # noqa: E402

_LEVEL = os.environ.get("TEST_LEVEL", "func").lower()
_DEV_BYTES = gab.DRAM_DEVICE_WIDTH // 8
_BANK_W = (gab.NUM_BANKS - 1).bit_length()


def _addr(bank, row, col):
    """GabbroCoreTB.make_addresses' map: ((row|bank) << COL_WIDTH | col) x device bytes."""
    return ((((row << _BANK_W) | bank) << gab.COL_WIDTH) | col) * _DEV_BYTES


def _addr_key(addr):
    a = addr // _DEV_BYTES
    return ((a >> gab.COL_WIDTH) & (gab.NUM_BANKS - 1), a >> (gab.COL_WIDTH + _BANK_W),
            a & ((1 << gab.COL_WIDTH) - 1))


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_gabbro_core_fast_rearm(dut):
    label = os.environ.get("TEST_LABEL", "fast_rearm")
    periods = [int(x) for x in os.environ.get(
        "TEST_PERIODS", ",".join(str(p) for p in range(16, 68, 4))).split(",")]
    n_reads = int(os.environ.get("TEST_NREADS", "24"))
    tb = gab.GabbroCoreTB(dut, row_width=gab.ROW_WIDTH, col_width=gab.COL_WIDTH,
                          num_banks=gab.NUM_BANKS, dram_beat_width=gab.DRAM_BEAT_WIDTH,
                          dram_device_width=gab.DRAM_DEVICE_WIDTH, dfi_rate=gab.DFI_RATE,
                          dram_bl=gab.DRAM_BL, overrides={})
    await tb.start()
    tb.start_wire_trace()
    assert await tb.complete_init(), "init never completed"
    for _ in range(100):
        await RisingEdge(dut.aclk)
    dw = tb.axi_data_width
    step = dw // gab.DRAM_DEVICE_WIDTH          # device words per AXI beat = one column command
    wdata = [(0x9E3779B97F4A7C15 * 3 + 1) & ((1 << dw) - 1)]
    rows = [0x10 + i for i in range(2 * len(periods))]

    async def run_seq(seq):
        await run_axi4_sequence_engine(seq, master_wr=tb.axi_wr, master_rd=tb.axi_rd, log=tb.log)

    async def write_burst():
        seq = AXI4Sequence("wN", data_width=dw)
        for k in range(8):
            seq.add_write(_addr(1, 0x20, step * k), wdata, axid=k & 0xF)
        await run_seq(seq)

    async def read_stream(k):
        seq = AXI4Sequence("rN", data_width=dw)
        for j in range(n_reads):
            seq.add_read(_addr(0, rows[k], step * j), length=1, axid=j & 0xF)
        await run_seq(seq)

    # pre-fill the rows the reads touch, so every read returns written data
    seq = AXI4Sequence("fill", data_width=dw)
    for i, r in enumerate(rows):
        for j in range(n_reads):
            seq.add_write(_addr(0, r, step * j), wdata, axid=(i + j) & 0xF)
    await run_seq(seq)
    for _ in range(100):
        await RisingEdge(dut.aclk)

    out = await mc_fast_rearm.sweep(dut, sp=dut.u_core.u_sched_plane, ar_channel=tb.axi_rd.ar_channel,
                                    periods=periods, n_reads=n_reads, write_burst=write_burst,
                                    read_stream=read_stream, addr_key=_addr_key, log=dut._log)
    viol = list(getattr(tb.dfi_slave, "jedec_violations", []) or [])
    out.update({"label": label, "n_reads": n_reads, "jedec_violations": len(viol),
                "t_rfc": int(dut.u_core.u_sched_plane.t_rfc_i.value)})
    with open(f"{label}.json", "w") as fh:
        json.dump(out, fh, indent=1)
    dut._log.info("FAST_REARM r_smax %s, JEDEC violations on the wire: %d", out["r_smax"], len(viol))
    assert not viol, f"JEDEC violations on the DFI: {viol[:5]}"
    if os.environ.get("FAST_REARM_RULE", "default") == "default":
        mc_fast_rearm.assert_rearm(out, int(os.environ.get("TEST_REARM_MIN_P", "40")))


@pytest.mark.parametrize("rule", ["default", "idle"])
def test_gabbro_core_fast_rearm(request, rule):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "gabbro_core_tb"
    label = os.environ.get("TEST_LABEL", "fast_rearm") + "_" + rule
    test_name = f"gabbro_fast_rearm_{label}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/perf-efficient-ip/"
                       "gabbro-ddr3-lpddr3/dv/filelists/gabbro_core_tb.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"ROW_WIDTH": str(gab.ROW_WIDTH), "COL_WIDTH": str(gab.COL_WIDTH),
              "NUM_BANKS": str(gab.NUM_BANKS), "DRAM_BEAT_WIDTH": str(gab.DRAM_BEAT_WIDTH),
              "DRAM_DEVICE_WIDTH": str(gab.DRAM_DEVICE_WIDTH), "DFI_RATE": str(gab.DFI_RATE),
              "DRAM_BL": str(gab.DRAM_BL),
              "FIXED_TIMINGS": os.environ.get("GABBRO_FIXED_TIMINGS", "0"),
              # the default cell passes nothing: it runs gabbro's own default
              **({"FAST_REARM_SPAN": "0"} if rule == "idle" else {})}
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_gabbro_core_fast_rearm",
        sim_build=sim_build, simulator="verilator", parameters=params,
        extra_env={"DUT": dut_name, "TEST_LEVEL": _LEVEL, "COCOTB_LOG_LEVEL": "INFO",
                   "TEST_LABEL": label, "FAST_REARM_RULE": rule,
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--assert", "--public-flat-rw"],
        keep_files=True, timescale="1ns/1ps")
