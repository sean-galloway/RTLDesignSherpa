# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""andesite_top: DFI_PHASE.gear_ratio is read-only and is the build's DFI gear.

The register convergence of 2026-12-28 (every controller): the field is
sw = r, hw = w, driven from the top's GEAR_RATIO = log2(DFI_RATE), the same
constant andesite_core's gear_i takes, so the gear software reads and the gear
the DFI plane runs cannot disagree.

The DUT is andesite_top (regblock + andesite_core), driven on its CSR port
only. Per DFI_RATE cell, with the register and fields found by name:

  * gear_ratio reads log2(DFI_RATE) out of reset, and andesite_core's gear_i
    carries the same value;
  * a write of every other gear value changes neither the field nor gear_i;
  * that write still lands in the writable phase fields (rd_phase [2:0],
    wr_phase [6:4]; andesite has no row_phase: no row lane, MC-066), and
    andesite_core's phase ports take the value.
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)
from tbclasses.andesite_top_tb import AndesiteTopTB  # noqa: E402

_FILELIST = ("projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/"
             "rtl/filelists/top/andesite_top.f")
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
PHASE_FIELDS = {"rd_phase": (0, 3, "rd_phase_i"), "wr_phase": (4, 3, "wr_phase_i")}


@cocotb.test(timeout_time=5, timeout_unit="ms")
async def cocotb_test_andesite_top_dfi_gear(dut):
    dfi_rate = int(os.environ["DFI_RATE"])
    gear = dfi_rate.bit_length() - 1
    tb = AndesiteTopTB(dut, period_ns=10)
    await tb.setup_clocks_and_reset()

    reg = tb.regs["DFI_PHASE"]
    fields = tb.fields("DFI_PHASE")
    addr = tb.addr("DFI_PHASE")
    lo, w, _ = fields["gear_ratio"]
    assert (lo, w) == (7, 2) and reg["gear_ratio"]["sw"] == "r", \
        f"DFI_PHASE.gear_ratio is [{lo + w - 1}:{lo}] sw={reg['gear_ratio']['sw']}, want [8:7] read-only"
    assert "row_phase" not in fields, "DFI_PHASE.row_phase exists: andesite has no row lane"
    for f, (plo, pw, _) in PHASE_FIELDS.items():
        assert fields[f][:2] == (plo, pw), f"DFI_PHASE.{f} is {fields[f][:2]}, want {(plo, pw)}"

    word = await tb.csr_rd(addr)
    assert (word >> lo) & 3 == gear, \
        f"DFI_PHASE.gear_ratio reads {(word >> lo) & 3} at reset, log2(DFI_RATE {dfi_rate}) = {gear}"
    assert int(dut.u_core.gear_i.value) == gear, \
        f"andesite_core gear_i = {int(dut.u_core.gear_i.value)}, want {gear}"

    checked = 0
    for other in range(4):
        if other == gear:
            continue
        ph = dfi_rate - 1     # the highest phase the build has
        want = (word & ~(3 << lo)) | (other << lo)
        for plo, pw, _ in PHASE_FIELDS.values():
            want = (want & ~(((1 << pw) - 1) << plo)) | (ph << plo)
        await tb.csr_wr(addr, want)
        got = await tb.csr_rd(addr)
        assert (got >> lo) & 3 == gear, \
            f"wrote gear_ratio {other}: the field reads {(got >> lo) & 3}, want {gear} (read-only)"
        assert int(dut.u_core.gear_i.value) == gear, \
            f"wrote gear_ratio {other}: andesite_core gear_i = {int(dut.u_core.gear_i.value)}"
        assert got == (want & ~(3 << lo)) | (gear << lo), \
            f"wrote {want:#x}: read back {got:#x}; the writable fields did not take the write"
        for f, (_, _, port) in PHASE_FIELDS.items():
            assert int(getattr(dut.u_core, port).value) == ph, \
                f"DFI_PHASE.{f} = {ph}: andesite_core {port} = {int(getattr(dut.u_core, port).value)}"
        checked += 1
    assert checked == 3, f"only {checked} other gear values written"
    dut._log.info("PASS: DFI_RATE %d: DFI_PHASE.gear_ratio reads %d, read-only over %d writes; "
                  "gear_i %d", dfi_rate, gear, checked, gear)


@pytest.mark.parametrize("dfi_rate", [2, 4])
def test_andesite_top_dfi_gear(request, dfi_rate):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "andesite_top"
    test_name = f"test_andesite_top_dfi_gear_r{dfi_rate}"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_andesite_top_dfi_gear",
        parameters={"DFI_RATE": str(dfi_rate)},
        sim_build=sim_build, simulator="verilator",
        extra_env={"DUT": dut_name, "TEST_LEVEL": _TEST_LEVEL, "COCOTB_LOG_LEVEL": "INFO",
                   "DFI_RATE": str(dfi_rate),
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "LOG_PATH": os.path.join(log_dir, f"{test_name}.log"),
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT],
        keep_files=True, timescale="1ns/1ps")
