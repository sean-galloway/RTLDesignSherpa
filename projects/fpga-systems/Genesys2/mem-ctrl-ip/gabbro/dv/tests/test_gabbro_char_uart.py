# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""gabbro on the Genesys 2: the board gate.

The host program (host/gabbro_char.py `smoke()`, the function host_smoke.py
runs on the board) drives the FULL gabbro_char_harness through a cocotb UART:
the real uart_axil_bridge, config bridge, harness_csr, char engines, gabbro
DDR3 controller and the board-side DFI alignment stages. The PHY is the
framework DFISlavePHY + MemoryModel, configured with the LiteDRAM k7ddrphy's
DFI contract at 80 MHz (host/gabbro_device.py has the derivation):

  read : data anchored to the READ command, valid = rddata_en + 8 (the PHY's
         read_latency), free-running -- a controller whose rddata_en is not in
         the command's cycle captures the wrong word.
  write: data SAMPLED off the wire at WRITE command + 1 (write_latency),
         whatever wrdata_en says; and wrdata_en must be high IN the command's
         cycle (the PHY derives DQ/DQS output enable from it) -- checked here
         on every WRITE on the PHY-side bus.

Pass: init completes, the alignment and the MR decode read back, the engines
write then read N bursts, CRC matches, zero beats mismatched, zero misplaced
data enables. Config replicates the board build (80 MHz, AXI 128, the CSR
reset init timings); only the UART divisor and the transfer count shrink.

Pattern B: cocotb_test_* function, pytest wrapper launches it.
"""

import dataclasses
import os
import random
import sys

import cocotb
import pytest
from cocotb._bridge import bridge
from cocotb.triggers import ReadOnly, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT
from TBClasses.harness.harness import UartSimHarness

from CocoTBFramework.components.dfi.dfi_base import DFIBase
from CocoTBFramework.components.dfi.dfi_signals import DFIVersion, MemoryType
from CocoTBFramework.components.dfi.dfi_slave_phy import DFISlavePHY
from CocoTBFramework.components.dfi.dfi_timing import (
    READ_REF_COMMAND, WRITE_REF_COMMAND, DFITimingProfile)
from CocoTBFramework.components.dfi.dram_state import (
    AddressMapping, DramStateModel, ViolationPolicy)
from CocoTBFramework.components.dfi.jedec_timings import timings_from_params
from CocoTBFramework.components.shared.memory_model import MemoryModel

_REPO = os.environ["REPO_ROOT"]
_AREA = os.path.join(_REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro")
for _p in (os.path.join(_AREA, "host"),
           os.path.join(_REPO, "projects/fpga-systems/bin")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from gabbro_char import GabbroCharDriver, result_dict, smoke   # noqa: E402
from gabbro_device import k7ddrphy_alignment                   # noqa: E402

# ---- the board build (gabbro_char_top / gabbro_char_harness) ----
CLK_HZ = 80_000_000
MC_NS = 12.5
CK_NS = 3.125
CLKS_PER_BIT = int(os.environ.get("TEST_CLKS_PER_BIT", "4"))   # sim UART only
AXI_DATA_WIDTH = 128
ROW_W, COL_W, NUM_BANKS = 15, 10, 8
DFI_RATE, DRAM_BL = 4, 8
DRAM_BEAT_BYTES, DRAM_DEVICE_BYTES = 8, 4

PHY = k7ddrphy_alignment(CLK_HZ)   # CL 6 / CWL 5, read_latency 8, write_latency 1

_CELLS = {
    # name: (txns, burst_len, start_addr)
    "smoke": (16, 4, 0x0000_0000),
    "rows":  (64, 8, 0x0123_4000),   # crosses rows and banks
    # MUTATIONS: the gate must FAIL each of these, or it is not checking the
    # alignment it claims to. Same traffic as smoke, one knob off by a cycle.
    "mut_wrlag0":  (16, 4, 0x0000_0000),   # harness WRDATA_LAG = 0
    "mut_rden1":   (16, 4, 0x0000_0000),   # PHY_TIMING.t_rddata_en = 1
    "mut_wrlat1":  (16, 4, 0x0000_0000),   # PHY_TIMING.t_phy_wrlat = 1
}
# Per-cell overrides, passed explicitly (RTL parameter / host alignment).
_RTL_OVERRIDES = {"mut_wrlag0": {"WRDATA_LAG": "0"}}
_ALIGN_OVERRIDES = {"mut_rden1": {"t_rddata_en": 1},
                    "mut_wrlat1": {"t_phy_wrlat": 1}}


def _k7ddrphy_bfm(dut, log):
    mapping = AddressMapping(num_ranks=1, num_banks=NUM_BANKS,
                             num_rows=1 << ROW_W, num_cols=1 << COL_W,
                             mapping="row|bank|col")
    memory = MemoryModel(num_lines=NUM_BANKS * (1 << ROW_W) * (1 << COL_W),
                         bytes_per_line=DRAM_DEVICE_BYTES, log=log)
    base = DFIBase(
        dfi_version=DFIVersion.V3_1, memory_type=MemoryType.DDR3,
        timings=timings_from_params(
            tCK_ns=CK_NS, tRCD_ns=13.75, tRP_ns=13.75, tRAS_min_ns=35.0,
            tRC_ns=48.75, tWR_ns=15.0, tWTR_ns=12.5, tRTP_ns=12.5,
            tRRD_ns=12.5, tFAW_ns=50.0, tREFI_ns=7800.0, tRFC_ns=260.0,
            CL=PHY.cl, CWL=PHY.cwl, BL=DRAM_BL),
        mapping=mapping, beats_per_burst=DRAM_BL)
    profile = DFITimingProfile(
        name="k7ddrphy",
        read_ref=READ_REF_COMMAND, read_latency=PHY.phy_read_latency,
        read_en_gated=False, read_free_running=True,
        read_valid_latency=PHY.phy_read_latency,
        write_ref=WRITE_REF_COMMAND, write_latency=PHY.phy_write_latency)
    slave = DFISlavePHY(dut, dut.aclk, base=base, memory=memory,
                        dfi_phase_bytes=DRAM_BEAT_BYTES, timing=profile, log=log)
    # Count the state model's JEDEC findings rather than abort on them: it
    # ticks in CK on whole controller cycles, not the unit the controller is
    # spaced in (gabbro DV does the wire audit). Data is the verdict here.
    slave.dram = DramStateModel(timings=base.timings, num_banks=NUM_BANKS,
                                policy=ViolationPolicy(hard=frozenset()))
    return slave, memory


async def _enable_contract(dut, stats):
    """Every WRITE / READ on the PHY-side bus must carry its data enable in
    the same DFI cycle (the k7ddrphy's contract: see gabbro_device.py)."""
    while True:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        try:
            cs, ras = int(dut.phy_dfi_cs_n.value), int(dut.phy_dfi_ras_n.value)
            cas, we = int(dut.phy_dfi_cas_n.value), int(dut.phy_dfi_we_n.value)
            wen, ren = int(dut.phy_dfi_wrdata_en.value), int(dut.phy_dfi_rddata_en.value)
        except ValueError:
            continue
        for p in range(DFI_RATE):
            if (cs >> p) & 1 or (ras >> p) & 1 == 0 or (cas >> p) & 1:
                continue
            if (we >> p) & 1 == 0:          # WRITE
                stats["wr_cmds"] += 1
                stats["wr_phases"].add(p)
                stats["wr_en_misplaced"] += int(wen == 0)
            else:                           # READ
                stats["rd_cmds"] += 1
                stats["rd_phases"].add(p)
                stats["rd_en_misplaced"] += int(ren == 0)


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_gabbro_char_uart(dut):
    cell = os.environ["TEST_CELL"]
    txns, blen, addr = _CELLS[cell]
    seed = int(os.environ.get("SEED", "1"))
    h = UartSimHarness(dut, clk_period_ns=MC_NS, clks_per_bit=CLKS_PER_BIT,
                       idle_inputs={"phy_dfi_init_complete": 0,
                                    "phy_dfi_ctrlupd_ack": 0,
                                    "phy_dfi_phyupd_req": 0,
                                    "phy_dfi_phyupd_type": 0})
    chan = await h.start()
    slave, _mem = _k7ddrphy_bfm(dut, dut._log)
    stats = {"wr_cmds": 0, "rd_cmds": 0, "wr_en_misplaced": 0,
             "rd_en_misplaced": 0, "wr_phases": set(), "rd_phases": set()}
    cocotb.start_soon(_enable_contract(dut, stats))
    drv = GabbroCharDriver(bridge=h.make_bridge(), board=None)
    mutant = cell.startswith("mut_")
    align = dataclasses.replace(PHY, **_ALIGN_OVERRIDES.get(cell, {}))

    def prog():
        try:
            return smoke(drv, txns=txns, burst_len=blen, seed=0x5EED0000 ^ seed,
                         start_addr=addr, alignment=align, log=dut._log.info)
        except TimeoutError as e:      # a mutant may also wedge an engine
            if not mutant:
                raise
            dut._log.info(f"MUTANT {cell}: timed out ({e})")
            return None

    r = await bridge(prog)()
    if mutant:
        killed = r is None or (not r.passed and (r.beats_mismatched > 0 or not r.crc[2]))
        dut._log.info(f"MUTANT {cell}: {'KILLED' if killed else 'SURVIVED'} "
                      f"{result_dict(r) if r is not None else 'timeout'}")
        assert killed, f"mutation {cell} was not detected: {result_dict(r)}"
        return
    res = result_dict(r)
    dut._log.info(f"SMOKE {cell}: {res}")
    dut._log.info(f"PHY bus: {stats}; MRS {[(c, b, hex(a)) for c, b, a in slave.mrs_log]}")

    fails = []
    if not r.passed:
        fails.append(f"smoke failed: {res}")
    if r.alignment != {"rd_phase": PHY.rd_phase, "wr_phase": PHY.wr_phase,
                       "t_phy_wrlat": PHY.t_phy_wrlat, "t_rddata_en": PHY.t_rddata_en,
                       "cmd_delay": PHY.cmd_delay, "rddata_delay": PHY.rddata_delay}:
        fails.append(f"alignment readback {r.alignment}")
    if len(slave.mrs_log) < 4:
        fails.append(f"only {len(slave.mrs_log)} MRS on the wire")
    nbursts = txns * blen * (AXI_DATA_WIDTH // 8) // (DRAM_BEAT_BYTES * DFI_RATE)
    if stats["wr_cmds"] < nbursts or stats["rd_cmds"] < nbursts:
        fails.append(f"expected >= {nbursts} WR and RD on the PHY bus: {stats}")
    if stats["wr_en_misplaced"] or stats["rd_en_misplaced"]:
        fails.append(f"data enable not in the command cycle: {stats}")
    if stats["wr_phases"] != {PHY.wr_phase} or stats["rd_phases"] != {PHY.rd_phase}:
        fails.append(f"commands on phases wr {stats['wr_phases']} rd "
                     f"{stats['rd_phases']}, want {PHY.wr_phase} / {PHY.rd_phase}")
    tx = chan.tx_bytes()
    if not tx.startswith((b"R ", b"W ")) or tx.count(b"\n") < 20:
        fails.append(f"UART stream does not look like the host protocol: {tx[:16]!r}")
    assert not fails, "\n  ".join(fails)


_GATE = ["smoke"]
_FUNC = _GATE + ["rows", "mut_wrlag0", "mut_rden1", "mut_wrlat1"]
_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_LEVEL, _FUNC)


@pytest.mark.parametrize("cell", _PARAMS)
def test_gabbro_char_uart(request, cell):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "gabbro_char_uart_tb_top"
    test_name = f"test_gabbro_char_uart_{cell}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/"
                       "dv/filelists/gabbro_char_uart_tb_top.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_gabbro_char_uart",
        sim_build=sim_build, simulator="verilator",
        parameters={"CLKS_PER_BIT": str(CLKS_PER_BIT), "CLK_HZ": str(CLK_HZ),
                    "AXI_DATA_WIDTH": str(AXI_DATA_WIDTH),
                    **_RTL_OVERRIDES.get(cell, {})},
        extra_env={"DUT": dut_name, "TEST_CELL": cell, "TEST_LEVEL": _LEVEL,
                   "COCOTB_LOG_LEVEL": "INFO",
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", FIELD_COMBO_VLT,
                      "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-CASEINCOMPLETE",
                      "-Wno-SELRANGE", "-Wno-DECLFILENAME", "-Wno-UNUSEDSIGNAL",
                      "-Wno-VARHIDDEN", "-Wno-CASEOVERLAP", "-Wno-MODDUP",
                      "-Wno-PINMISSING"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True, timescale="1ns/1ps")
