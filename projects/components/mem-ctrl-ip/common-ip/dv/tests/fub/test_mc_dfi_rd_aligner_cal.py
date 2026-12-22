# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""mc_dfi_rd_aligner: the calibration capture takes the MRR's beat, never a
demand read's (memory-controllers BUG-019).

A DQ calibration arms the capture (cal_expect_i) when its MRR is granted. The
banks are closed by then, but a read's data can still be on its way back: RD ->
PRE -> tRP is not bounded below by the read latency. The device returns data in
command order, so the first beats after the arm may belong to that read.

* ``behind_reads`` -- armed with 1..3 reads outstanding, over return gaps; the
  reads' words all reach the read stream unchanged and the capture holds the
  first MRR beat, once per arm.
* ``idle``         -- armed with nothing outstanding: the first beat is taken.

In both, the MRR opens its own rddata_en window, t_rddata_en after it and one
burst long, and a valid ahead of the first window (a PHY preamble) is not
captured (memory-controllers BUG-021).
"""

import os
import random

import cocotb
import pytest
from cocotb.triggers import RisingEdge, Timer
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.tbbase import TBBase
from TBClasses.shared.utilities import get_paths, sim_build_path

_FILELIST = ("projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/"
             "mc_dfi_rd_aligner.f")
DFI_DATA_WIDTH, DFI_RATE, BL_WORDS, RDLAT = 128, 2, 2, 6
ALL_VALID = (1 << DFI_RATE) - 1


class AlignerCalTB(TBBase):
    def __init__(self, dut):
        super().__init__(dut)
        self.stream, self.cal, self.en = [], [], []

    async def setup_clocks_and_reset(self):
        d = self.dut
        await self.start_clock('dfi_clk', 10, 'ns')
        for s in (d.op_valid_i, d.dfi_rddata_i, d.dfi_rddata_valid_i, d.cal_expect_i, d.mrr_fire_i,
                  d.rd_dbi_en_i, d.dfi_rddata_dbi_i):
            s.value = 0
        d.t_rddata_en_i.value = RDLAT
        d.rd_ready_i.value = 1
        await self.assert_reset()
        await self.wait_clocks('dfi_clk', 5)
        await self.deassert_reset()
        await self.wait_clocks('dfi_clk', 2)
        await Timer(1, 'ns')

    async def assert_reset(self):
        self.dut.dfi_rstn.value = 0

    async def deassert_reset(self):
        self.dut.dfi_rstn.value = 1

    async def cycle(self, *, admit=0, expect=0, mrr=0, word=None):
        """One dfi_clk with these inputs; records the read stream and capture."""
        d = self.dut
        d.op_valid_i.value = admit
        d.cal_expect_i.value = expect
        d.mrr_fire_i.value = mrr
        d.dfi_rddata_valid_i.value = ALL_VALID if word is not None else 0
        d.dfi_rddata_i.value = word if word is not None else 0
        await Timer(1, 'ns')
        self.en.append(int(d.dfi_rddata_en_o.value) != 0)
        if int(d.rd_valid_o.value):
            self.stream.append(int(d.rd_data_o.value))
        if int(d.cal_valid_o.value):
            self.cal.append(int(d.cal_data_o.value))
        await RisingEdge(d.dfi_clk)
        await Timer(1, 'ns')

    async def round(self, rng, n_reads: int):
        """n_reads reads, the MRR's arm while they are outstanding, their
        data, then the MRR's two beats. Returns (read words, MRR words)."""
        self.stream, self.cal, self.en = [], [], []
        reads = [rng.getrandbits(DFI_DATA_WIDTH) for _ in range(n_reads * BL_WORDS)]
        mrr = [rng.getrandbits(DFI_DATA_WIDTH) for _ in range(2)]
        for _ in range(n_reads):
            await self.cycle(admit=1)
            for _ in range(BL_WORDS - 1):      # one burst's bus time apart (tCCD)
                await self.cycle()
        # the enable window of every read opens before its data is driven
        # and the MRR's right behind them
        arm_at = rng.randrange(0, RDLAT - 1)
        stray_at = arm_at + 1 if (n_reads == 0 and rng.random() < 0.5) else -1
        for i in range(RDLAT + BL_WORDS):
            stray = rng.getrandbits(DFI_DATA_WIDTH) if i == stray_at else None
            await self.cycle(expect=int(i == arm_at), mrr=int(i == 0), word=stray)
        for w in reads:
            for _ in range(rng.choice((0, 0, 1, 3))):
                await self.cycle()
            await self.cycle(word=w)
        for _ in range(rng.choice((0, 1, 4))):
            await self.cycle()
        for w in mrr:
            await self.cycle(word=w)
        for _ in range(4):
            await self.cycle()
        return reads, mrr


@cocotb.test(timeout_time=20, timeout_unit="ms")
async def cocotb_test_mc_dfi_rd_aligner_cal(dut):
    tt = os.environ["TEST_TYPE"]
    seed = int(os.environ["SEED"])
    rng = random.Random(seed)
    tb = AlignerCalTB(dut)
    await tb.setup_clocks_and_reset()
    fails = []
    rounds = int(os.environ["ROUNDS"])
    for k in range(rounds):
        n = 0 if tt == "idle" else rng.randint(1, 3)
        reads, mrr = await tb.round(rng, n)
        # n reads and the MRR, one burst apart from cycle 0
        want = [RDLAT <= i < RDLAT + (n + 1) * BL_WORDS for i in range(len(tb.en))]
        if tb.en != want:
            fails.append(f"round {k}: rddata_en high in cycles "
                         f"{[i for i, e in enumerate(tb.en) if e]}, expected "
                         f"{[i for i, e in enumerate(want) if e]}")
        if tb.stream != reads:
            fails.append(f"round {k}: read stream {len(tb.stream)} words, "
                         f"expected the {len(reads)} driven, unchanged")
        if tb.cal != mrr[:1]:
            src = "a demand read's word" if tb.cal and tb.cal[0] in reads else "neither"
            fails.append(f"round {k}: {n} read(s) outstanding, captured "
                         f"{[hex(c) for c in tb.cal]} ({src}), expected the MRR's "
                         f"first beat {mrr[0]:#x}")
    tb.log.info(f"{tt}: {rounds} rounds, SEED={seed}, {len(fails)} failure(s)")
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:10])


_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_ROUNDS = {"GATE": 20, "FUNC": 200, "FULL": 2000}.get(_LEVEL, 200)


@pytest.mark.parametrize("test_type", ["behind_reads", "idle"])
def test_mc_dfi_rd_aligner_cal(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_dfi_rd_aligner"
    test_name = f"test_mc_dfi_rd_aligner_cal_{test_type}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    env = {"DUT": dut_name, "TEST_TYPE": test_type, "ROUNDS": str(_ROUNDS),
           "LOG_PATH": os.path.join(log_dir, f"{test_name}.log"),
           "COCOTB_LOG_LEVEL": "INFO",
           "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
           "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")}
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_mc_dfi_rd_aligner_cal",
        sim_build=sim_build, simulator="verilator", extra_env=env,
        parameters={"DFI_DATA_WIDTH": str(DFI_DATA_WIDTH), "DFI_RATE": str(DFI_RATE),
                    "BL_WORDS": str(BL_WORDS), "HAS_CAL_CAPTURE": "1"},
        compile_args=["+define+USE_ASYNC_RESET", "--assert",
                      "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        keep_files=True, timescale="1ns/1ps")
