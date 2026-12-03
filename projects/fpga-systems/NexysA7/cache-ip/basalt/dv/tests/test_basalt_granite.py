"""basalt TASK-001 rig (b) cosim: the board's own sequences against the sim.

basalt_granite_tb_top is build-granite minus the clocking and a7ddrphy:
granite's char harness (SKU defaults, EXT_AXI on) with granite_ext_client
(basalt and its bypass) in the path. The transport is the shared sim UART
(UartSimHarness -> make_uart_channel -> UARTAxiBridge(channel=)), and the
program is the board's: the same SequenceRunner over granite's sequences and
this area's, in the board's order -- basalt_regs (the client's ID and register
walk), init, write_read, basalt_ab ([[uart-harness]], [[sequences]]).

Sim deviations from the board, each with its reason:
  - granite's bring-up is its own UART cosim's (soft reset, controller config
    t_phy_wrlat 0 / t_rddata_en 4, DFI phase rate 2 / BL4; rddata_delay 0), run
    as a sim-only `init` step, not granite's board `init`. granite has no
    sequence cosim: its board `init` programs the JEDEC set derived from
    BUILD_CLK_HZ and the DFI model then sees write data off its cycle ("stray
    data beat", measured 2026-12-03), so granite's sim configures the controller
    directly and this one does the same. Everything after it is the board's:
    basalt_regs, granite's write_read, basalt_ab, through the same runner;
  - FPGA_CLK_HZ 100 MHz and UART at 4 clocks per bit: granite's UART sim
    harness runs there (only the divisor and BUILD_CLK_HZ see it);
  - smaller regions and fewer rows (transfer lengths only).

Checks, beyond what basalt_ab itself fails a row for (every read pass's CRC,
the flush's included; no victim errors): in a region that fits basalt the
second read through basalt reaches the controller 0 times and the flush evicts
every line; through the bypass every read pass reaches it once per line.
Levels: gate 16 KB at read depths 1 and 8; func adds a 192 KB region (larger
than basalt); full doubles the fitting region and runs both depths over it.
"""

from __future__ import annotations

import json
import os
import sys

import cocotb
from cocotb._bridge import bridge
from cocotb_test.simulator import run

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_REPO = os.environ["REPO_ROOT"]
_TBC = os.path.join(_REPO, "projects/fpga-systems/NexysA7/cache-ip/basalt/dv/tbclasses")
if _TBC not in sys.path:
    sys.path.insert(0, _TBC)

from basalt_granite_tb import BasaltGraniteTB  # noqa: E402
import basalt_env  # noqa: E402
from sequence import Sequence, SequenceContext, SequenceRunner  # noqa: E402
import ddr2_char as dc  # noqa: E402
import pumice_master as pm  # noqa: E402
from seq_write_read import WriteRead  # noqa: E402  (granite's board sequence)

ORDER = ["basalt_regs", "init", "write_read", "basalt_ab"]

# granite's UART cosim pair (test_granite_char_uart.py): the DFI model writes at
# latency 0 and returns reads 8 cycles after rddata_en
SIM_T_PHY_WRLAT, SIM_T_RDDATA_EN, SIM_RDDATA_DELAY = 0, 4, 0


class SimInit(Sequence):
    """granite's UART-cosim bring-up in place of its board `init` (see the
    module docstring); returns the SimpleTest write_read runs, as init does."""
    name = "init"
    description = "sim: granite's UART-cosim controller setup (no JEDEC set, no leveling)"

    def run(self, ctx):
        g = ctx.bus
        g.soft_reset()
        g.set_dfi_cmd_delay(0)
        g.set_controller_cfg(memtype=dc.MEMTYPE_DDR2, t_phy_wrlat=SIM_T_PHY_WRLAT,
                             t_rddata_en=SIM_T_RDDATA_EN, rd_in_order=True)
        g.set_dfi_rddata_delay(SIM_RDDATA_DELAY)
        g.set_dfi_phase(rd_phase=0, wr_phase=0, gear_ratio=1, bl=4)
        test = pm.SimpleTest(g, base_addr=0, t_phy_wrlat=SIM_T_PHY_WRLAT,
                             t_rddata_en=SIM_T_RDDATA_EN, rddata_delay=SIM_RDDATA_DELAY)
        ctx.say(f"[init] sim: granite BUILD_ID 0x{g.build_id():08X}, cosim pair "
                f"{SIM_T_PHY_WRLAT}/{SIM_T_RDDATA_EN}/{SIM_RDDATA_DELAY}")
        return {"test": test}
LEVELS = {
    "gate": {"regions": [("16k", 256)], "depths": [1, 8]},
    "func": {"regions": [("16k", 256), ("192k", 3072)], "depths": [1, 8]},
    "full": {"regions": [("32k", 512), ("192k", 3072)], "depths": [1, 8]},
}
BASALT_BYTES = 128 * 1024        # basalt_top's default geometry (the PRD default)


def _sim_row_checks(row):
    bad = []
    l2, by, n = row["l2"], row["bypass"], row["lines"]
    for p in ("rd1", "rd2"):
        if by[p]["mem_rd"] != n:
            bad.append(f"bypass.{p}: {by[p]['mem_rd']} controller reads for {n} lines")
    if row["bytes"] <= BASALT_BYTES:
        if l2["rd2"]["mem_rd"] != 0:
            bad.append(f"l2.rd2: {l2['rd2']['mem_rd']} controller reads in a region that fits")
        ev = l2["flush"]["l2_counters"]["evict_dev"]
        if ev != n:
            bad.append(f"flush evicted {ev} of {n} lines")
    return bad


@cocotb.test(timeout_time=20000, timeout_unit="ms")
async def cocotb_test_basalt_granite(dut):
    level = os.environ.get("TEST_LEVEL", "gate")
    cfg = LEVELS[level]
    tb = BasaltGraniteTB(dut)
    await tb.setup_clocks_and_reset()
    rows: list = []

    def prog():
        ctx = SequenceContext(
            bus=tb.granite,
            board=None,                       # sim: no board, the same sequences
            params={
                "burst_len": 8,
                "txn_count": 8,
                "regions": cfg["regions"],
                "depths": cfg["depths"],
                "timeout_s": 600.0,
                "row_checks": _sim_row_checks,
                "sink": rows,
            },
            log=dut._log.info,
        )
        runner = (SequenceRunner(ctx=ctx)
                  .add(SimInit)
                  .add(WriteRead)
                  .discover(basalt_env.area_bin()))
        return runner.run(ORDER)

    report = await bridge(prog)()
    dut._log.info("sequence run:\n%s", report.summary())
    path = os.environ.get("RESULT_JSON")
    if path:
        with open(path, "w") as fh:
            json.dump({"level": level, "ok": report.ok, "rows": rows}, fh,
                      indent=1, default=str)
    assert report.ok, f"rig (b) sequences failed in sim:\n{report.summary()}"
    assert rows, "basalt_ab ran no rows"


def test_basalt_granite(request):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "basalt_granite_tb_top"
    level = os.environ.get("TEST_LEVEL", "gate")
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path="projects/fpga-systems/NexysA7/cache-ip/basalt/dv/filelists/basalt_granite_tb_top.f")
    tag = f"test_basalt_granite_{level}"
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    extra_env = {
        "DUT": dut_name,
        "TEST_LEVEL": level,
        "COCOTB_LOG_LEVEL": "INFO",
        "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
        "RESULT_JSON": os.path.join(log_dir, f"{tag}_result.json"),
    }
    compile_args = [
        "+define+USE_ASYNC_RESET",
        FIELD_COMBO_VLT, "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-WIDTH",
        "-Wno-CASEINCOMPLETE", "-Wno-SELRANGE", "-Wno-DECLFILENAME",
        "-Wno-UNUSEDSIGNAL", "-Wno-VARHIDDEN", "-Wno-IMPLICIT",
        "-Wno-CASEOVERLAP", "-Wno-MODDUP", "-Wno-PINMISSING",
        "-Wno-fatal", "-Werror-MULTIDRIVEN",
    ]
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_basalt_granite",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env,
        compile_args=compile_args,
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
