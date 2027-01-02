# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""andesite_top: bring-up and data through the register block, by name.

The DUT is andesite_top_tb (andesite_top with the DFI 4.0 bus aliased for the
DDR4 slave PHY model). Configuration reaches the controller only through the
CSR port, every register found by name in the generated regmap.

  reset_values_init_round_trip
      The DDR4 init runs from the register resets alone (out of reset, no
      software). STATUS.init_done sets, STATUS.init_error does not, ID.module_id
      is andesite's. RESET# high to CKE high is at least tINIT3 = 2 x
      INIT_TIMING0.t_init_wait (100000 MC cycles at the reset 50000: 500 us at
      200 MHz, memory-controllers BUG-032). Then the design point's timings are written by name and a
      write / read pair returns the data; SCHED_STATS_ACT and PAGE_STATS_HIT,
      read through the CSR, show the DRAM was activated and two column
      commands issued; the DRAM model holds the bytes where the address map
      puts them.
  restart_takes_new_init_timings
      After the first init, INIT_TIMING0 / INIT_TIMING2 are written short and
      CTRL.init_force_restart pulsed: STATUS.init_done falls, and comes back
      within a bound only the NEW waits meet (the reset tINIT1 alone is 50000
      cycles); then a round trip in another bank.
  odt_static_from_phy_timing
      memory-controllers BUG-031: PHY_TIMING.odt_static resets 1 (diorite's
      map), so dfi_odt_o is high on every rank after the reset-value init,
      through a write's dfi_wrdata_en; written 0 it is low, through a write
      too; written 1 it is high again.
  lpddr4_memtype_is_an_init_error
      PHY_TIMING.memtype = 1 (LPDDR4) and a restart: the sequencer builds the
      DDR4 branch only, so STATUS.init_error sets and init_done stays low.
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb.triggers import ClockCycles, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)
from tbclasses.andesite_top_tb import AndesiteTopTB  # noqa: E402
from tbclasses.andesite_core_tb import (  # noqa: E402
    ddr4_init_image_errors, ddr4_init_mrs_errors, odt_over_writes,
    watch_power_up_pins,
)

# 16 flat banks {BG, BA} = 4 bank groups x 4 banks: the only geometry
# andesite_core builds (g_bad_geo; memory-controllers BUG-026)
ROW_WIDTH, COL_WIDTH, NUM_BANKS, NUM_BG = 14, 10, 16, 4
DRAM_BEAT_WIDTH = DRAM_DEVICE_WIDTH = 64
DFI_RATE, DRAM_BL = 4, 8      # 1:4 at 200 MHz, the HAS design point
BEAT_BYTES = (DRAM_BEAT_WIDTH * DFI_RATE) // 8
MODULE_ID_ANDESITE = 0xD5
# the reset-value init: tINIT1 50000 + tINIT3 100000 (2 x t_init_wait,
# BUG-032) + tXPR 54 + 7 MRS gaps + the longer of tDLLK 150 / tZQinit 256,
# with margin
RESET_INIT_CYCLES = 152000
# CKE reaches the pins through mc_dfi_4p0_plane's command crossing, RESET#
# straight from the sequencer: the slack above tINIT3
CKE_PATH_SLACK = 16
# ODT reaches the pins through a 3-flop dfi_clk synchronizer; a CSR write
# lands a few aclk cycles after its cpuif request
ODT_SETTLE = 16


def _pattern(seed, nbytes=BEAT_BYTES):
    rng = random.Random(seed)
    return int.from_bytes(bytes(rng.randrange(256) for _ in range(nbytes)), "little")


async def _round_trip(tb, chk, addr, seed):
    data = _pattern(seed)
    await tb.axi_wr.single_write(addr, data)
    got = await tb.axi_rd.single_read(addr)
    chk(got == data, f"round trip at 0x{addr:X}: wrote 0x{data:032X}, read 0x{got:032X}")
    want = data.to_bytes(BEAT_BYTES, "little")
    held = tb.peek_memory(addr, BEAT_BYTES)
    _, bank, row, col = tb.decode(addr)
    chk(held == want, f"0x{addr:X} (bank {bank} row 0x{row:X} col 0x{col:X}): the DRAM model "
                      f"holds {held.hex()}, the write was {want.hex()}")


async def _restart(tb):
    await tb.write_fields("CTRL", init_force_restart=1)
    await tb.write_fields("CTRL", init_force_restart=0)


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_andesite_top(dut):
    tt = os.environ.get("TEST_TYPE", "reset_values_init_round_trip")
    tb = AndesiteTopTB(dut, row_width=ROW_WIDTH, col_width=COL_WIDTH, num_banks=NUM_BANKS,
                       num_bg=NUM_BG, dram_beat_width=DRAM_BEAT_WIDTH,
                       dram_device_width=DRAM_DEVICE_WIDTH)
    await tb.setup_clocks_and_reset()
    tb.start_traffic()
    pins = cocotb.start_soon(watch_power_up_pins(dut, dut.aclk,
                                                 max_cycles=RESET_INIT_CYCLES + 200))
    fails = []

    def chk(c, m):
        if not c:
            fails.append(m)
            tb.log.error(m)

    ok = await tb.wait_init(RESET_INIT_CYCLES)
    chk(ok, f"init from the register resets did not complete in {RESET_INIT_CYCLES} cycles")
    if not ok:
        assert not fails, "\n  ".join(fails)
    chk(await tb.read_field("STATUS", "init_done") == 1, "STATUS.init_done reads 0 after init")
    chk(await tb.read_field("STATUS", "init_error") == 0, "STATUS.init_error set on DDR4")
    chk(await tb.read_field("ID", "module_id") == MODULE_ID_ANDESITE,
        "ID.module_id is not andesite's")
    # Every cell: the init MRS stream as a DDR4 device decodes it ({BG0, BA1,
    # BA0} selects the register, BG1 = 0); memory-controllers BUG-026.
    mrs_wire = getattr(tb.dfi_slave, "mrs_wire", [])
    for e in ddr4_init_mrs_errors(mrs_wire):
        chk(False, e)
    # ... and the VALUES: the MRx registers read BY NAME are what went out,
    # MR0 with DLL reset, MR5 with the data mask on (the controller pads with
    # zero-strobe beats: BUG-027) and no DBI (not implemented: BUG-028).
    images = {i: await tb.read_field(f"MR{i}", "VAL") for i in range(7)}
    for e in ddr4_init_image_errors(mrs_wire, images):
        chk(False, e)
    await tb.program_timings()

    if tt == "reset_values_init_round_trip":
        # tINIT3 from the register resets (BUG-032): RESET# high to CKE high
        ev = await pins
        tinit3 = 2 * await tb.read_field("INIT_TIMING0", "t_init_wait")
        rr, cr = ev.get("reset_n_rise"), ev.get("cke_rise")
        chk(rr is not None and cr is not None and
            tinit3 <= cr - rr <= tinit3 + CKE_PATH_SLACK,
            f"RESET# rose at {rr}, CKE at {cr}: the reset tINIT3 is 2 x "
            f"INIT_TIMING0.t_init_wait = {tinit3} MC cycles (500 us at 200 MHz)")
        acts0 = await tb.read_field("SCHED_STATS_ACT", "VAL")
        cols0 = await tb.read_field("PAGE_STATS_HIT", "VAL")
        await _round_trip(tb, chk, 0x0001_0000, 1)
        acts = await tb.read_field("SCHED_STATS_ACT", "VAL") - acts0
        cols = await tb.read_field("PAGE_STATS_HIT", "VAL") - cols0
        chk(acts >= 1, f"SCHED_STATS_ACT moved by {acts}: the DRAM was never activated")
        chk(cols >= 2, f"PAGE_STATS_HIT moved by {cols}, expected at least 2 column commands")

    elif tt == "restart_takes_new_init_timings":
        await tb.write_fields("INIT_TIMING0", t_init_wait=40, t_dll_wait=8)
        await tb.write_fields("INIT_TIMING2", t_zqinit_wait=8)
        # ... and MR5 with BOTH DBI bits set (A12 read, A11 write) beside the
        # data mask: DBI is not implemented, so the restart must send them as
        # 0, MR_DECODE must read 0 and the DFI plane's enables must stay 0
        # (memory-controllers BUG-028).
        mr5_dbi = 0x1C00
        await tb.write_fields("MR5", VAL=mr5_dbi)
        n_mrs = len(tb.dfi_slave.mrs_wire)
        await _restart(tb)
        fell = False
        for _ in range(50):
            await RisingEdge(dut.aclk)
            if not int(dut.init_done_o.value):
                fell = True
                break
        chk(fell, "CTRL.init_force_restart did not take init_done down")
        ok = await tb.wait_init(2000)
        chk(ok, "init after the restart did not complete in 2000 cycles: the new "
                "INIT_TIMING0 / INIT_TIMING2 values were not taken")
        if ok:
            wire2 = tb.dfi_slave.mrs_wire
            chk(len(wire2) - n_mrs == 7,
                f"the restart sent {len(wire2) - n_mrs} MRS, an init sends 7")
            images[5] = await tb.read_field("MR5", "VAL")
            chk(images[5] == mr5_dbi, f"MR5.VAL reads 0x{images[5]:04X}, wrote 0x{mr5_dbi:04X}")
            for e in ddr4_init_mrs_errors(wire2) + ddr4_init_image_errors(wire2, images):
                chk(False, f"restart with MR5.VAL 0x{mr5_dbi:04X}: {e}")
            dec = (await tb.read_field("MR_DECODE", "rd_dbi_en"),
                   await tb.read_field("MR_DECODE", "wr_dbi_en"))
            chk(dec == (0, 0), f"MR_DECODE (rd_dbi_en, wr_dbi_en) = {dec} with MR5.VAL "
                               f"0x{mr5_dbi:04X}: DBI is not supported, both read 0")
            plane = dut.u_top.u_core.u_dfi_plane
            dbi_in = (int(plane.rd_dbi_en_i.value), int(plane.wr_dbi_en_i.value))
            chk(dbi_in == (0, 0),
                f"mc_dfi_4p0_plane (rd_dbi_en_i, wr_dbi_en_i) = {dbi_in} with MR5.VAL "
                f"0x{mr5_dbi:04X}: DBI is not implemented, the enables must be 0")
            await _round_trip(tb, chk, (3 << COL_WIDTH) * (DRAM_BEAT_WIDTH // 8), 2)

    elif tt == "odt_static_from_phy_timing":
        nr = len(dut.phy_dfi_odt)
        ev = await pins
        chk(ev["odt_before_init_done"] == 0,
            f"DFI ODT was high on {ev['odt_before_init_done']} cycles before init_done")
        chk(await tb.read_field("PHY_TIMING", "odt_static") == 1,
            "PHY_TIMING.odt_static does not reset to 1 (diorite's reset)")

        async def wr(a, seed):
            await tb.axi_wr.single_write(a, _pattern(seed))
        on = await odt_over_writes(dut, dut.dfi_clk, lambda: wr(0x0001_0000, 5), want=1)
        tb.log.info(f"PHY_TIMING.odt_static 1: {on}")
        chk(on["wrdata_en"] > 0 and on["odt_wrong_any"] == 0,
            f"odt_static 1 (reset): DFI ODT not high on all {nr} rank(s) on "
            f"{on['odt_wrong_any']} cycles, {on['odt_wrong']} of {on['wrdata_en']} "
            f"write-data cycles among them")
        await tb.write_fields("PHY_TIMING", odt_static=0)
        await ClockCycles(dut.dfi_clk, ODT_SETTLE)
        off = await odt_over_writes(dut, dut.dfi_clk, lambda: wr(0x0001_0040, 6), want=0)
        tb.log.info(f"PHY_TIMING.odt_static 0: {off}")
        chk(off["wrdata_en"] > 0 and off["odt_wrong_any"] == 0,
            f"odt_static 0: DFI ODT high on {off['odt_wrong_any']} cycles, "
            f"{off['odt_wrong']} of {off['wrdata_en']} write-data cycles among them")
        await tb.write_fields("PHY_TIMING", odt_static=1)
        await ClockCycles(dut.dfi_clk, ODT_SETTLE)
        chk(int(dut.phy_dfi_odt.value) == (1 << nr) - 1,
            f"odt_static back to 1: DFI ODT reads {int(dut.phy_dfi_odt.value):b}")
        await _round_trip(tb, chk, 0x0001_0080, 7)

    elif tt == "lpddr4_memtype_is_an_init_error":
        await tb.write_fields("PHY_TIMING", memtype=1)
        await _restart(tb)
        await ClockCycles(dut.aclk, 50)
        chk(await tb.read_field("STATUS", "init_error") == 1,
            "PHY_TIMING.memtype = LPDDR4: STATUS.init_error did not set")
        chk(await tb.read_field("STATUS", "init_done") == 0,
            "PHY_TIMING.memtype = LPDDR4: STATUS.init_done still set")

    else:
        raise AssertionError(f"unknown TEST_TYPE {tt}")

    assert not fails, f"{len(fails)} failures:\n  " + "\n  ".join(fails)


_GATE = ["reset_values_init_round_trip"]
_FUNC = _GATE + ["restart_takes_new_init_timings", "odt_static_from_phy_timing",
                 "lpddr4_memtype_is_an_init_error"]
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_TEST_LEVEL, _FUNC)


@pytest.mark.parametrize("test_type", _PARAMS)
def test_andesite_top(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "andesite_top_tb"
    test_name = f"test_andesite_top_{test_type}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/"
                       "dv/filelists/andesite_top_tb.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_andesite_top",
        sim_build=sim_build, simulator="verilator",
        parameters={"ROW_WIDTH": str(ROW_WIDTH), "COL_WIDTH": str(COL_WIDTH),
                    "NUM_BANKS": str(NUM_BANKS), "NUM_BG": str(NUM_BG), "ADDR_WIDTH": "18",
                    "DRAM_BEAT_WIDTH": str(DRAM_BEAT_WIDTH),
                    "DRAM_DEVICE_WIDTH": str(DRAM_DEVICE_WIDTH),
                    "DFI_RATE": str(DFI_RATE), "DRAM_BL": str(DRAM_BL)},
        extra_env={"DUT": dut_name, "TEST_TYPE": test_type, "TEST_LEVEL": _TEST_LEVEL,
                   "COCOTB_LOG_LEVEL": "INFO",
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "LOG_PATH": os.path.join(log_dir, f"{test_name}.log"),
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--assert", "--public-flat-rw",
                      FIELD_COMBO_VLT],
        keep_files=True, timescale="1ns/1ps")
