# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""scoria_top: DFI_PHASE.gear_ratio is read-only and is the build's DFI gear.

Register convergence of 2026-12-28: the field was read / write with reset 2
and drove scoria_core's gear_i. It is now sw = r, hw = w, driven from
scoria_top's GEAR_RATIO = log2(DFI_RATE), the constant gear_i takes (the
pumice / granite form). At DFI_RATE 2, the default of scoria_top, the old
reset 2 made the DFI plane's active rate 0 and masked both data enables off
until software wrote the field.

The DUT is scoria_top (regblock + scoria_core), driven on its CSR port only.
Per DFI_RATE cell, with the register and fields found by name in the regmap:

  * gear_ratio reads log2(DFI_RATE) out of reset, and scoria_core's gear_i
    carries the same value;
  * a write of every other gear value changes neither the field nor gear_i;
  * that write still lands in the writable fields of the register (the phase
    fields are 3 bits at [2:0] / [6:4] / [15:13]).
"""

import importlib.util
import os
import random

import cocotb
import pytest
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_REGMAP = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", "regs",
                                       "generated", "scoria_csr_regmap.py"))
_FILELIST = ("projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/"
             "rtl/filelists/top/scoria_top.f")
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
PHASE_FIELDS = {"rd_phase": (0, 3), "wr_phase": (4, 3), "row_phase": (13, 3)}


def _regmap():
    spec = importlib.util.spec_from_file_location("scoria_csr_regmap", _REGMAP)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.top_block


def _lo_width(node):
    hi, _, lo = str(node["offset"]).partition(":")
    lo = int(lo or hi)
    return lo, int(hi) - lo + 1


async def _csr(dut, addr, wr, val=0):
    ack = dut.s_cpuif_wr_ack if wr else dut.s_cpuif_rd_ack
    err = dut.s_cpuif_wr_err if wr else dut.s_cpuif_rd_err
    dut.s_cpuif_req.value = 1
    dut.s_cpuif_req_is_wr.value = int(wr)
    dut.s_cpuif_addr.value = addr
    dut.s_cpuif_wr_data.value = val
    dut.s_cpuif_wr_biten.value = 0xFFFFFFFF
    for _ in range(100):
        await RisingEdge(dut.aclk)
        if int(ack.value) or int(err.value):
            break
    else:
        raise AssertionError(f"CSR access {addr:#x} never acked")
    assert not int(err.value), f"CSR access {addr:#x} answered with an error"
    got = 0 if wr else int(dut.s_cpuif_rd_data.value)
    dut.s_cpuif_req.value = 0
    dut.s_cpuif_req_is_wr.value = 0
    await RisingEdge(dut.aclk)
    return got


@cocotb.test(timeout_time=5, timeout_unit="ms")
async def cocotb_test_scoria_top_dfi_gear(dut):
    dfi_rate = int(os.environ["DFI_RATE"])
    gear = dfi_rate.bit_length() - 1
    cocotb.start_soon(Clock(dut.aclk, 10, units="ns").start())
    cocotb.start_soon(Clock(dut.dfi_clk, 10, units="ns").start())
    for name in ("s_cpuif_req", "s_cpuif_req_is_wr", "s_cpuif_addr", "s_cpuif_wr_data",
                 "s_cpuif_wr_biten", "refi_reload_i"):
        getattr(dut, name).value = 0
    dut.aresetn.value = 0
    dut.dfi_rstn.value = 0
    await ClockCycles(dut.aclk, 10)
    dut.aresetn.value = 1
    dut.dfi_rstn.value = 1
    await ClockCycles(dut.aclk, 8)

    reg = _regmap()["DFI_PHASE"]
    addr = int(reg["address"], 16)
    lo, w = _lo_width(reg["gear_ratio"])
    assert (lo, w) == (7, 2) and reg["gear_ratio"]["sw"] == "r", \
        f"DFI_PHASE.gear_ratio is [{lo + w - 1}:{lo}] sw={reg['gear_ratio']['sw']}, want [8:7] read-only"
    for f, want in PHASE_FIELDS.items():
        assert _lo_width(reg[f]) == want, f"DFI_PHASE.{f} is {_lo_width(reg[f])}, want {want}"

    word = await _csr(dut, addr, False)
    assert (word >> lo) & 3 == gear, \
        f"DFI_PHASE.gear_ratio reads {(word >> lo) & 3} at reset, log2(DFI_RATE {dfi_rate}) = {gear}"
    assert int(dut.u_core.gear_i.value) == gear, \
        f"scoria_core gear_i = {int(dut.u_core.gear_i.value)}, want {gear}"

    checked = 0
    for other in range(4):
        if other == gear:
            continue
        # the highest phase the build has, in each phase field, beside the gear write
        ph = dfi_rate - 1
        want = (word & ~(3 << lo)) | (other << lo)
        for plo, pw in PHASE_FIELDS.values():
            want = (want & ~(((1 << pw) - 1) << plo)) | (ph << plo)
        await _csr(dut, addr, True, want)
        got = await _csr(dut, addr, False)
        assert (got >> lo) & 3 == gear, \
            f"wrote gear_ratio {other}: the field reads {(got >> lo) & 3}, want {gear} (read-only)"
        assert int(dut.u_core.gear_i.value) == gear, \
            f"wrote gear_ratio {other}: scoria_core gear_i = {int(dut.u_core.gear_i.value)}"
        assert got == (want & ~(3 << lo)) | (gear << lo), \
            f"wrote {want:#x}: read back {got:#x}; the writable fields did not take the write"
        for f, port in (("rd_phase", "rd_phase_i"), ("wr_phase", "wr_phase_i"),
                        ("row_phase", "row_phase_i")):
            assert int(getattr(dut.u_core, port).value) == ph, \
                f"DFI_PHASE.{f} = {ph}: scoria_core {port} = {int(getattr(dut.u_core, port).value)}"
        checked += 1
    assert checked == 3, f"only {checked} other gear values written"
    dut._log.info("PASS: DFI_RATE %d: DFI_PHASE.gear_ratio reads %d, read-only over %d writes; "
                  "gear_i %d", dfi_rate, gear, checked, gear)


@pytest.mark.parametrize("dfi_rate", [2, 4])
def test_scoria_top_dfi_gear(request, dfi_rate):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "scoria_top"
    test_name = f"test_scoria_top_dfi_gear_r{dfi_rate}"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_scoria_top_dfi_gear",
        parameters={"DFI_RATE": str(dfi_rate)},
        sim_build=sim_build, simulator="verilator",
        extra_env={"DUT": dut_name, "TEST_LEVEL": _TEST_LEVEL, "COCOTB_LOG_LEVEL": "INFO",
                   "DFI_RATE": str(dfi_rate),
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT],
        keep_files=True, timescale="1ns/1ps")
