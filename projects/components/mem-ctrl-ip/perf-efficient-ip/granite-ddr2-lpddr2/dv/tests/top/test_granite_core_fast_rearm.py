"""granite core bench: the fast-read release re-arm (memory-controllers BUG-009).

granite builds FAST_RD_RELEASE; SCHED_POLICY enables it (reset on). The release re-arms
behind a write by the idle-run rule (the default) or, with the core parameter
FAST_REARM_SPAN = 1 (granite's default since 2026-12-09, the Micro
Architect), by the span rule. The sweep is shared with pumice and gabbro
(common-ip/dv/tbclasses/mc_fast_rearm.py): single reads, open loop, a fixed AR
period, behind a write phase and after an idle.

Knobs (environment):
  TEST_PERIODS   comma list of AR periods (default 16..56 step 4)
  TEST_NREADS    reads per phase (default 24)
  TEST_T_RFC     tRFC after bring-up (default: the bench's 8)
  TEST_LABEL     output label (<label>.json beside the build)
The pytest cell builds both: fast_rearm[default] (the parameter not passed:
the span rule, re-arm asserted) and fast_rearm[idle] (FAST_REARM_SPAN = 0).
"""
import json
import os
import sys

import cocotb
import pytest
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge
from cocotb_test.simulator import run
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import level_env

import test_granite_core as granite   # noqa: E402  bring-up, DFI model, BFM, core parameters

_COMMON_TB = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", "..", "..",
                                          "common-ip", "dv", "tbclasses"))
if _COMMON_TB not in sys.path:
    sys.path.insert(0, _COMMON_TB)
import mc_fast_rearm   # noqa: E402

# bank_lsb 10 counts 8-byte DRAM words, row major: col = word[9:0],
# bank = word[12:10], row = word >> 13 (see test_granite_core page_mode)
_WORD_SHIFT, _COL_W, _BANK_W = 3, 10, 3


def _addr(bank, row, col):
    return ((row << (_COL_W + _BANK_W)) | (bank << _COL_W) | col) << _WORD_SHIFT


def _addr_key(addr):
    a = addr >> _WORD_SHIFT
    return ((a >> _COL_W) & ((1 << _BANK_W) - 1), a >> (_COL_W + _BANK_W), a & ((1 << _COL_W) - 1))


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_granite_core_fast_rearm(dut):
    label = os.environ.get("TEST_LABEL", "fast_rearm")
    periods = [int(x) for x in os.environ.get(
        "TEST_PERIODS", ",".join(str(p) for p in range(16, 60, 4))).split(",")]
    n_reads = int(os.environ.get("TEST_NREADS", "24"))
    cocotb.start_soon(Clock(dut.aclk, granite._ACLK_NS, units='ns').start())
    cocotb.start_soon(Clock(dut.dfi_clk, granite._DFI_NS, units='ns').start())
    granite._idle(dut)
    dut.page_mode_i.value = 3          # fixed_open: the reads are row hits
    dut.page_tr_init_i.value = 0
    dut.aresetn.value = 0
    dut.dfi_rstn.value = 0
    for _ in range(10):
        await RisingEdge(dut.aclk)
    dut.aresetn.value = 1
    dut.dfi_rstn.value = 1
    for _ in range(6):
        await RisingEdge(dut.aclk)
    bfm = granite._init_masters(dut)
    captured = []
    cocotb.start_soon(granite._dfi_model(dut, captured))
    for _ in range(400):
        await RisingEdge(dut.aclk)
        if int(dut.init_done_o.value):
            break
    assert int(dut.init_done_o.value) == 1, "init never completed"
    if os.environ.get("TEST_T_RFC"):
        dut.t_rfc_i.value = int(os.environ["TEST_T_RFC"])
    for _ in range(40):
        await RisingEdge(dut.aclk)

    beats = granite.BL_WORDS
    wdata = [(k * 0x9E3779B1 + 1) & ((1 << granite.DW) - 1) for k in range(beats)]
    rows = [0x10 + i for i in range(2 * len(periods))]

    async def write_burst():
        await bfm.write_many([(_addr(1, 0x20, 8 * k), wdata) for k in range(8)])

    async def read_stream(k):
        await bfm.read_many([_addr(0, rows[k], 8 * j) for j in range(n_reads)], length=beats)

    out = await mc_fast_rearm.sweep(dut, sp=dut.u_sched_plane, ar_channel=bfm.rd.ar_channel,
                                    periods=periods, n_reads=n_reads, write_burst=write_burst,
                                    read_stream=read_stream, addr_key=_addr_key, log=dut._log)
    out.update({"label": label, "n_reads": n_reads, "t_rfc": int(dut.t_rfc_i.value)})
    with open(f"{label}.json", "w") as fh:
        json.dump(out, fh, indent=1)
    dut._log.info("FAST_REARM r_smax %s", out["r_smax"])
    if os.environ.get("FAST_REARM_RULE", "default") == "default":
        mc_fast_rearm.assert_rearm(out, int(os.environ.get("TEST_REARM_MIN_P", "32")))


@pytest.mark.parametrize("rule", ["default", "idle"])
def test_granite_core_fast_rearm(request, rule):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "granite_core"
    label = os.environ.get("TEST_LABEL", "fast_rearm") + "_" + rule
    test_name = f"granite_fast_rearm_{label}"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=granite._FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = dict(granite._core_params())
    if rule == "idle":          # the default cell passes nothing: granite's own default
        params["FAST_REARM_SPAN"] = "0"
    extra_env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{test_name}.log"),
                 "COCOTB_LOG_LEVEL": "INFO", "TEST_LABEL": label, "FAST_REARM_RULE": rule,
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml"),
                 **level_env("func")}
    extra_env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_granite_core_fast_rearm",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", "--assert"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
