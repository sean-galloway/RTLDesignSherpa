# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway

"""Unit test for `mc_xddr4_dfi_cmd_formatter` -- the DDR4 truth table at the pins.

The authority is the JESD79-4 command truth table (in-repo digest:
research-ip/andesite-ddr4-lpddr4/docs/simplified_ddr4/ch03_commands/
01_truth_tables.md): ACT_n low is ACTIVATE and nothing else; every other
command has ACT_n high and the classic RAS_n/CAS_n/WE_n code. Every command
the formatter encodes is driven and the DFI 4.0 pins are checked: ACT_n/RAS_n/
CAS_n/WE_n encodings, the activate's BG+row packing, A10 as the address-input
variant select (PREA/ZQCL/RDA/WRA share pins with PRE/ZQCS/RD/WR -- AP is an
input, not a pin), and the parity qualifier.

Until memory-controllers BUG-024 this test asserted MRS = 0000 and REF = 0001
(ACT_n low), copied from the old andesite MAS table; both rows there
contradict JESD79-4 (a device decodes them as ACTIVATE). LPDDR4 behavior is P1-out-of-scope: only the DDR4-idle
posture is checked for a non-DDR4 memtype.
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path

_TB_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "tbclasses"))
if _TB_DIR not in sys.path:
    sys.path.insert(0, _TB_DIR)

from mc_xddr4_dfi_cmd_formatter_tb import (  # noqa: E402
    McXddr4DfiCmdFormatterTB, OP_NOP, OP_ACT, OP_RD, OP_RDA, OP_WR, OP_WRA,
    OP_PRE, OP_PREA, OP_REF, OP_REFPB, OP_MRS, OP_ZQCS, OP_ZQCL,
)
from mc_xddr4_dfi_decode import (  # noqa: E402
    check_act_row, ddr4_act_pins, ddr4_act_row, ddr4_ca_parity,
)


@cocotb.test(timeout_time=5, timeout_unit="ms")
async def cocotb_test_mc_xddr4_dfi_cmd_formatter(dut):
    tb = McXddr4DfiCmdFormatterTB(dut)
    await tb.setup_clock()
    await tb.reset()

    # Anchored encodings: (op, bank, bg, row, col) -> (cs, act, ras, cas, we, bank, bg, address)
    # Expected values: JESD79-4 command truth table (see the module docstring).
    cases = [
        # Idle is DESELECT: CS_n high (JESD79-4: DES fills every gap of the
        # init sequence and is the only filler with CA parity on; NOP, CS_n
        # low, is for gear-down / MPSM exit only). memory-controllers BUG-025.
        (OP_NOP, 1, 2, 0x1234, 0x55, (1, 1, 1, 1, 1, 1, 2, 0x55)),
        # ACT: ACT_n low, {RAS_n, CAS_n, WE_n} = row A16/A15/A14, full row on
        # address, bg on dfi_bg (BUG-025). A 15-bit row (A0..A14, the andesite
        # and diorite build point) with A14 = 0, then with A14 = 1:
        (OP_ACT, 1, 2, 0x0155, 0x0, (0, 0, 0, 0, 0, 1, 2, 0x0155)),
        (OP_ACT, 1, 2, 0x2AAA, 0x0, (0, 0, 0, 0, 0, 1, 2, 0x2AAA)),
        (OP_ACT, 1, 2, 0x6AAA, 0x0, (0, 0, 0, 0, 1, 1, 2, 0x6AAA)),
        (OP_ACT, 1, 2, 0x4000, 0x0, (0, 0, 0, 0, 1, 1, 2, 0x4000)),
        # A15, A16 one at a time, all three, and A17 (an address pin of its
        # own: it must NOT move a command pin).
        (OP_ACT, 1, 2, 0x8000, 0x0, (0, 0, 0, 1, 0, 1, 2, 0x8000)),
        (OP_ACT, 1, 2, 0x10000, 0x0, (0, 0, 1, 0, 0, 1, 2, 0x10000)),
        (OP_ACT, 1, 2, 0x1C155, 0x0, (0, 0, 1, 1, 1, 1, 2, 0x1C155)),
        (OP_ACT, 1, 2, 0x20155, 0x0, (0, 0, 0, 0, 0, 1, 2, 0x20155)),
        # RD: 1 1 0 1, col on address
        (OP_RD, 3, 1, 0x0, 0x2AA, (0, 1, 1, 0, 1, 3, 1, 0x2AA)),
        # A row left on row_i must not leak onto the pins of a non-ACT command.
        (OP_RD, 3, 1, 0x1FFFF, 0x2AA, (0, 1, 1, 0, 1, 3, 1, 0x2AA)),
        # WR: 1 1 0 0
        (OP_WR, 3, 1, 0x0, 0x2AA, (0, 1, 1, 0, 0, 3, 1, 0x2AA)),
        # RDA == RD pins, A10 set -- AP is an address input, not a pin
        (OP_RDA, 3, 1, 0x0, 0x401, (0, 1, 1, 0, 1, 3, 1, 0x401)),
        # WRA == WR pins, A10 set
        (OP_WRA, 3, 1, 0x0, 0x401, (0, 1, 1, 0, 0, 3, 1, 0x401)),
        # MRS: 1 0 0 0 (ACT_n HIGH); MR index in bank_i, data in col_i -> address
        (OP_MRS, 3, 0, 0x0, 0x14, (0, 1, 0, 0, 0, 3, 0, 0x14)),
        # REF: 1 0 0 1 (ACT_n HIGH)
        (OP_REF, 0, 0, 0x0, 0x0, (0, 1, 0, 0, 1, 0, 0, 0x0)),
        # PRE: 1 0 1 0; PREA same pins, col[10]=1
        (OP_PRE, 2, 0, 0x0, 0x0, (0, 1, 0, 1, 0, 2, 0, 0x0)),
        (OP_PREA, 2, 0, 0x0, 0x400, (0, 1, 0, 1, 0, 2, 0, 0x400)),
        # ZQ: 1 1 1 0; ZQCL with A10=1
        (OP_ZQCS, 0, 0, 0x0, 0x0, (0, 1, 1, 1, 0, 0, 0, 0x0)),
        (OP_ZQCL, 0, 0, 0x0, 0x400, (0, 1, 1, 1, 0, 0, 0, 0x400)),
        # An op with no DDR4 encoding (REFpb is LPDDR-only) is a DESELECT.
        (OP_REFPB, 0, 0, 0x0, 0x0, (1, 1, 1, 1, 1, 0, 0, 0x0)),
    ]
    dut.parity_en_i.value = 1
    for op, bank, bg, row, col, exp in cases:
        got = await tb.issue(op, bank=bank, bg=bg, row=row, col=col)
        assert got == exp, \
            f"op {op:#x} row {row:#x}: pins {got} != expected {exp}"
        # JESD79-4: ACT_n low on the wire is an ACTIVATE, whatever else rides
        # with it. No other op may ever drive it low.
        assert (got[1] == 0) == (op == OP_ACT), \
            f"op {op:#x}: dfi_act_n {got[1]} (low is ACTIVATE only, JESD79-4)"
        if op == OP_ACT:
            # The row a device opens, rebuilt from the pins the JESD79-4 way,
            # is the row that was asked for (and dfi_address agrees with it).
            assert got[2:5] == ddr4_act_pins(row), \
                f"ACT row {row:#x}: (RAS_n, CAS_n, WE_n) {got[2:5]} != " \
                f"(A16, A15, A14) {ddr4_act_pins(row)}"
            assert check_act_row(got[7], *got[2:5]) == row, \
                f"ACT row {row:#x}: the pins open row " \
                f"{ddr4_act_row(got[7], *got[2:5]):#x}"
        if got[0] == 0:
            # CA parity is even over every pin once: ACT_n, RAS_n/A16,
            # CAS_n/A15, WE_n/A14, BG, BA, A17, A13..A0 (JESD79-4). The copy
            # of A16..A14 on dfi_address is not a pin and must not count.
            want = ddr4_ca_parity(got[1], got[2], got[3], got[4], got[5],
                                  got[6], got[7])
            assert int(dut.dfi_parity_in.value) == want, \
                f"op {op:#x} row {row:#x}: dfi_parity_in " \
                f"{int(dut.dfi_parity_in.value)} != JESD79-4 parity {want}"

    # Parity qualification: disabled -> constant 0; enabled -> one address bit
    # flip changes the parity bit, INCLUDING a flip of A14 (which moves WE_n
    # and dfi_address[14] together: counted twice it would cancel).
    dut.parity_en_i.value = 0
    await tb.issue(OP_ACT, bank=1, bg=0, row=0x100, col=0)
    assert int(dut.dfi_parity_in.value) == 0, "parity must be 0 when disabled"
    dut.parity_en_i.value = 1
    await tb.issue(OP_ACT, bank=1, bg=0, row=0x100, col=0)
    p0 = int(dut.dfi_parity_in.value)
    await tb.issue(OP_ACT, bank=1, bg=0, row=0x101, col=0)
    p1 = int(dut.dfi_parity_in.value)
    assert p0 != p1, "parity must change when one address bit flips"
    await tb.issue(OP_ACT, bank=1, bg=0, row=0x4100, col=0)
    p14 = int(dut.dfi_parity_in.value)
    assert p0 != p14, "parity must change when row bit A14 (WE_n) flips"

    # Non-DDR4 memtype: DDR4 pins held at the idle posture (LPDDR4 breadth is
    # a follow-on; the check pins P1's no-half-built-branches rule).
    dut.memtype_i.value = 0x6      # MEMTYPE_LPDDR4
    got = await tb.issue(OP_ACT, bank=1, bg=1, row=0x55, col=0)
    assert got[0:5] == (1, 1, 1, 1, 1), \
        f"non-DDR4 memtype must idle the DDR4 pins, got {got[0:5]}"


@pytest.mark.parametrize("seed", [None])
def test_mc_xddr4_dfi_cmd_formatter(seed):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_xddr4_dfi_cmd_formatter"
    test_name = "test_mc_xddr4_dfi_cmd_formatter"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/common-ip/"
                       "rtl/filelists/fub/mc_xddr4_dfi_cmd_formatter.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_mc_xddr4_dfi_cmd_formatter",
        sim_build=sim_build, simulator="verilator",
        extra_env={"DUT": dut_name,
                   "COCOTB_LOG_LEVEL": "INFO",
                   "SEED": os.environ.get('SEED', str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE":
                       os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET"],
        keep_files=True, timescale="1ns/1ps")
