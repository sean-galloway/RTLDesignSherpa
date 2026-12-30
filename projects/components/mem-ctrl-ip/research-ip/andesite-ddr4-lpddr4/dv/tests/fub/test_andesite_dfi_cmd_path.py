# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""`andesite_dfi_cmd_path` — the DFI command formatter wrapper, composed.

The P1 formatter's own suite proves the pin encoding; this suite proves what
the WRAPPER adds: the widened {ap,col,row,bg,bank,rank,op} container, the
valid/ready accept with structural holds (aligner / staged write data) that
never insert an idle cycle, fire strobes registered to align with the
registered pins, and the MRS/ZQCL payload convention (stream ROW field ->
formatter col_i, the scoria-documented quirk the arbiter's init forwarding
relies on).
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb.triggers import RisingEdge, Timer
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.andesite_dfi_cmd_path_tb import (  # noqa: E402
    AndesiteDfiCmdPathTB, GOLDEN, GOLDEN_ACT_ROW15,
    Ddr4ActRowError, check_act_row, ddr4_ca_parity,
    OP_NOP, OP_ACT, OP_RD, OP_RDA, OP_WR, OP_WRA, OP_PRE, OP_PREA, OP_REF,
    OP_MRS, OP_ZQCS, OP_ZQCL,
)


@cocotb.test(timeout_time=30, timeout_unit="ms")
async def cocotb_test_andesite_dfi_cmd_path(dut):
    tt = os.environ.get("TEST_TYPE", "golden_matches_formatter_table")
    tb = AndesiteDfiCmdPathTB(dut)
    await tb.setup()
    fails = []

    def chk(c, m):
        if not c:
            fails.append(m); tb.log.error(m)

    if tt == "golden_matches_formatter_table":
        # The 11-vector JESD79-4 table (the formatter suite's vectors),
        # issued through the wrapper: the registered pin vector must be the
        # JESD79-4 encoding, one cycle later, with bg carried through the
        # widened container.
        for op, bank, bg, row, col, exp in GOLDEN:
            if op in (OP_MRS, OP_ZQCL):
                # Formatter-style operands put the payload in col; the wrapper
                # contract routes init payloads from the stream ROW field
                # instead. Those two ops are pinned, operands and all, by
                # mrs_zqcl_payload_rides_row.
                continue
            # The wrapper's column field is COL_WIDTH bits with AP as a
            # separate carried bit (stream shape): split the formatter-style
            # 0x4xx operands into (col, ap) the way the scheduler sends them.
            ap = (col >> 10) & 1
            col &= (1 << tb.COL_WIDTH) - 1
            got, _, _ = await tb.issue(op, bank=bank, bg=bg, row=row, col=col,
                                       ap=ap)
            chk(got == exp,
                f"op {op:#x}: pins {got} != expected {exp} "
                f"(the wrapper must put the JESD79-4 encoding on the pins)")

    elif tt == "act_row_rides_the_command_pins":
        # memory-controllers BUG-025, at the 15-bit-row geometry (the cell is
        # built with ROW_WIDTH 15): an ACTIVATE puts A16/A15/A14 on
        # RAS_n/CAS_n/WE_n. Rows that differ only in A14 must differ on WE_n,
        # and the row rebuilt from the pins the JESD79-4 way is the row sent.
        chk(tb.ROW_WIDTH == 15,
            f"this cell needs the 15-bit-row build, got ROW_WIDTH {tb.ROW_WIDTH}")
        tb.dut.parity_en_i.value = 1
        for bank, bg, row, exp in GOLDEN_ACT_ROW15:
            got, _, par = await tb.issue(OP_ACT, bank=bank, bg=bg, row=row)
            chk(got == exp, f"ACT row {row:#x}: pins {got} != expected {exp}")
            try:
                opened = check_act_row(got[7], got[2], got[3], got[4])
            except Ddr4ActRowError as e:
                chk(False, str(e))
            else:
                chk(opened == row,
                    f"ACT row {row:#x}: a device opens row {opened:#x}")
            want = ddr4_ca_parity(got[1], got[2], got[3], got[4], got[5],
                                  got[6], got[7])
            chk(par == want,
                f"ACT row {row:#x}: dfi_parity_in {par} != JESD79-4 parity {want}")
        tb.dut.parity_en_i.value = 0
        # The cycle after a command is a DESELECT: CS_n high. tb.issue
        # returns on the edge that registers it; settle before reading.
        await Timer(1, 'ps')
        chk(tb.read_pins()[0] == 1,
            f"idle cycle has dfi_cs_o {tb.read_pins()[0]}: idle must be DES")

    elif tt == "mrs_zqcl_payload_rides_row":
        # The arbiter's init-forwarding path puts the payload on the stream
        # ROW field; the wrapper must route it to the formatter's col_i for
        # MRS/ZQCL (scoria's formatter documented the identical convention).
        # Here row carries 0x14 (an MR image) with col = 0: address must show
        # 0x14, not 0. ZQCL: row bit 10 set (18'h000400 -> low bits 0x400).
        got, _, _ = await tb.issue(OP_MRS, bank=3, bg=0, row=0x14, col=0)
        chk(got[7] == 0x14,
            f"MRS address {got[7]:#x} != 0x14 -- the MR image must come from "
            f"the stream ROW field, got pins {got}")
        # JESD79-4: MRS is ACT_n H, RAS_n L, CAS_n L, WE_n L. ACT_n low here
        # would be an ACTIVATE on the wire (memory-controllers BUG-024).
        chk(got[0:5] == (0, 1, 0, 0, 0),
            f"MRS pins (cs, act, ras, cas, we) {got[0:5]} != (0, 1, 0, 0, 0)")
        got, _, _ = await tb.issue(OP_ZQCL, bank=0, bg=0, row=0x400, col=0)
        chk(got[7] == 0x400,
            f"ZQCL address {got[7]:#x} != 0x400 -- A10 (the long-calibration "
            f"select) must survive from the row field, got pins {got}")
        chk(got[0:5] == (0, 1, 1, 1, 0),
            f"ZQCL pins (cs, act, ras, cas, we) {got[0:5]} != (0, 1, 1, 1, 0)")
        # And a plain RD keeps the ordinary col routing (regression guard).
        got, _, _ = await tb.issue(OP_RD, bank=1, bg=2, row=0x7FFF, col=0x2AA)
        chk(got[7] == 0x2AA,
            f"RD address {got[7]:#x} != col 0x2AA -- non-init ops must keep "
            f"their column routing, got pins {got}")

    elif tt == "never_inserts_an_idle_cycle":
        # Mixed stream, both ready outs high: every cycle must accept, and
        # the registered pins must show a new command each cycle (scoria
        # TASK-007's contract, carried).
        ops = [OP_ACT, OP_RD, OP_WR, OP_PRE, OP_RD, OP_WR, OP_ACT, OP_REF]
        d = tb.dut
        d.cmd_valid_i.value = 1
        for i, op in enumerate(ops):
            d.cmd_data_i.value = tb.pack(op, bank=i % 4, bg=i % 3, row=0x100 + i,
                                         col=0x20 + i)
            await RisingEdge(d.dfi_clk)
            chk(int(d.cmd_ready_o.value) == 1,
                f"cycle {i}: ready low with both hold inputs high -- the "
                f"wrapper inserted a stall")
        d.cmd_valid_i.value = 0
        # every beat above was accepted on its own cycle; the pipeline owes
        # us exactly one more registered update (the last command).

    elif tt == "read_holds_only_for_the_aligner":
        d = tb.dut
        d.rd_op_ready_i.value = 0
        d.cmd_valid_i.value = 1
        d.cmd_data_i.value = tb.pack(OP_RD, bank=1, bg=0, col=0x10)
        await RisingEdge(d.dfi_clk)
        chk(int(d.cmd_ready_o.value) == 0,
            "RD accepted while rd_op_ready_i=0 (aligner has no slot)")
        d.cmd_data_i.value = tb.pack(OP_ACT, bank=1, bg=0, row=0x55)
        await RisingEdge(d.dfi_clk)
        chk(int(d.cmd_ready_o.value) == 1,
            "ACT stalled by the read hold -- holds must be op-class exact")
        d.cmd_valid_i.value = 0
        d.rd_op_ready_i.value = 1

    elif tt == "write_holds_only_for_staged_data":
        d = tb.dut
        d.wr_op_ready_i.value = 0
        d.cmd_valid_i.value = 1
        d.cmd_data_i.value = tb.pack(OP_WR, bank=2, bg=1, col=0x20)
        await RisingEdge(d.dfi_clk)
        chk(int(d.cmd_ready_o.value) == 0,
            "WR accepted while wr_op_ready_i=0 (data token not staged)")
        chk(int(d.wr_accept_o.value) == 0,
            "wr_accept_o high while the write is held")
        d.cmd_data_i.value = tb.pack(OP_PRE, bank=2, bg=1)
        await RisingEdge(d.dfi_clk)
        chk(int(d.cmd_ready_o.value) == 1,
            "PRE stalled by the write hold -- holds must be op-class exact")
        d.cmd_valid_i.value = 0
        d.wr_op_ready_i.value = 1

    elif tt == "fire_strobes_follow_the_op":
        d = tb.dut
        # RD then WR then ACT, spaced by issue(): each fire strobe must pulse
        # exactly once, aligned with the registered pins, and clear by the
        # cycle issue() returns (valid deasserted -> NOP re-registered).
        _, (wr, rd), _ = await tb.issue(OP_RD, bank=1, bg=0, col=0x10)
        chk(rd == 1 and wr == 0,
            "rd_fire_o must pulse (and wr_fire_o stay low) with the RD pins")
        _, (wr, rd), _ = await tb.issue(OP_WR, bank=1, bg=0, col=0x20)
        chk(wr == 1 and rd == 0,
            "wr_fire_o must pulse (and rd_fire_o stay low) with the WR pins")
        _, (wr, rd), _ = await tb.issue(OP_ACT, bank=1, bg=0, row=0x100)
        chk(wr == 0 and rd == 0,
            "ACT must raise neither fire strobe")
        # Single-cycle shape: with valid idle, both strobes read low.
        await RisingEdge(d.dfi_clk)
        await Timer(1, 'ps')
        chk(int(d.rd_fire_o.value) == 0 and int(d.wr_fire_o.value) == 0,
            "fire strobes must not linger once accepts stop")
        # Held-valid shape: a continuously accepted RD raises rd_fire every
        # cycle (one registered pulse per accept -- the aligner's contract).
        d.cmd_valid_i.value = 1
        d.cmd_data_i.value = tb.pack(OP_RD, bank=1, bg=0, col=0x10)
        for _ in range(3):
            await RisingEdge(d.dfi_clk)
            await Timer(1, 'ps')
            chk(int(d.rd_fire_o.value) == 1,
                "held-valid RD must raise rd_fire every cycle (per-accept pulse)")
        d.cmd_valid_i.value = 0
        d.cmd_data_i.value = 0

    elif tt == "parity_is_qualifed_by_parity_en":
        _, _, p = await tb.issue(OP_ACT, bank=1, bg=0, row=0x100)
        chk(p == 0, "parity must be 0 when parity_en_i is low")
        d = tb.dut
        d.parity_en_i.value = 1
        _, _, p1 = await tb.issue(OP_ACT, bank=1, bg=0, row=0x101)
        _, _, p2 = await tb.issue(OP_ACT, bank=1, bg=0, row=0x100)
        chk(p1 != p2,
            f"parity {p1} vs {p2}: one address bit flip must flip the parity bit")
        d.parity_en_i.value = 0

    elif tt == "random_soak":
        rng = random.Random(int(os.environ.get('SEED', '97')))
        d = tb.dut
        issued = 0
        for i in range(300):
            op = rng.choice([OP_ACT, OP_RD, OP_RDA, OP_WR, OP_WRA, OP_PRE,
                             OP_PREA, OP_REF])
            d.rd_op_ready_i.value = 1 if rng.random() < 0.8 else 0
            d.wr_op_ready_i.value = 1 if rng.random() < 0.8 else 0
            d.cmd_valid_i.value = 1
            d.cmd_data_i.value = tb.pack(op, bank=rng.randrange(4),
                                         bg=rng.randrange(4),
                                         row=rng.randrange(1 << 8),
                                         col=rng.randrange(1 << 8))
            await RisingEdge(d.dfi_clk)
            ready = int(d.cmd_ready_o.value)
            is_rd = op in (OP_RD, OP_RDA)
            is_wr = op in (OP_WR, OP_WRA)
            want = not (is_rd and not int(d.rd_op_ready_i.value)) \
                   and not (is_wr and not int(d.wr_op_ready_i.value))
            chk(ready == (1 if want else 0),
                f"beat {i} op {op:#x}: ready {ready} but hold math says {want}")
            issued += ready
        d.cmd_valid_i.value = 0
        chk(issued > 150, f"only {issued}/300 beats accepted -- the holds wedged")

    else:
        raise ValueError(f"Unknown TEST_TYPE: {tt}")

    await tb.wait_clocks('dfi_clk', 3)
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails)


_FUNC = ["golden_matches_formatter_table", "mrs_zqcl_payload_rides_row",
         "act_row_rides_the_command_pins",
         "never_inserts_an_idle_cycle", "read_holds_only_for_the_aligner",
         "write_holds_only_for_staged_data", "fire_strobes_follow_the_op",
         "parity_is_qualifed_by_parity_en", "random_soak"]
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
               or "FUNC").upper()
# Cells that need a geometry of their own; every other cell takes the env /
# default geometry.
_CELL_GEOMETRY = {"act_row_rides_the_command_pins": {"ROW_WIDTH": "15"}}
_PARAMS = {"GATE": _FUNC[:3], "FUNC": _FUNC, "FULL": _FUNC}.get(_TEST_LEVEL,
                                                                _FUNC)


@pytest.mark.parametrize("test_type", _PARAMS)
def test_andesite_dfi_cmd_path(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_dfi_4p0_cmd_path"
    test_name = f"test_andesite_dfi_cmd_path_{test_type}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/common-ip/rtl/"
                       "filelists/fub/mc_dfi_4p0_cmd_path.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True); os.makedirs(log_dir, exist_ok=True)
    geo = {"NUM_BANKS": os.environ.get('NUM_BANKS', '16'),
           "ROW_WIDTH": os.environ.get('ROW_WIDTH', '14'),
           "COL_WIDTH": os.environ.get('COL_WIDTH', '10'),
           **_CELL_GEOMETRY.get(test_type, {})}
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_andesite_dfi_cmd_path",
        sim_build=sim_build, simulator="verilator",
        parameters=dict(geo),
        extra_env={"DUT": dut_name, "TEST_TYPE": test_type, **geo,
                   "SEED": os.environ.get('SEED', str(random.randint(0, 99999))),
                   "COCOTB_LOG_LEVEL": "INFO",
                   "COCOTB_RESULTS_FILE":
                       os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET"],
        keep_files=True, timescale="1ns/1ps")
