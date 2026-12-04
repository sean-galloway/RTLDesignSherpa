# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""`mc_dfi_3p1_cmd_path` with DUAL_ISSUE=1: the DDR3 row lane (gabbro TASK-001).

The DUAL_ISSUE=0 build is scoria's and is held by scoria's own
test_scoria_dfi_cmd_path (the conduit-must-not-pace and sub-packing cells);
this file is the lane build only.

The command word carries, above the main command, the lane and its phase:
{row_phase, act, pre, bank, row, ap, col, row, bank, rank, op}. The lane is a
second mc_xddr3_dfi_cmd_formatter whose phase-0 output is ROTATED to
row_phase, and a non-column main command is rotated the same way, so every row
command shares one phase. The formatter fills only its phase 0 for these ops,
so the transform is checked where its DIRECTION shows: at row_phase 1 on a
4-phase bus phase 0 must land on 1, and a rotation the wrong way lands it on 3
(mutation-checked 2026-12-04: four cells fail). The cells use row phases 1 and
3 (and rd/wr phases off 0); row_phase 0 and 2 cannot tell the directions apart.

Cells (each decodes the bus per phase -- cs_n, ras/cas/we, bank, A10, address
-- and checks every selected phase, not just the one it expects):

  lane_beside_column     RD + lane ACT and WR + lane PRE in ONE DFI word, at
                         four (rd, wr, row) phase sets incl. the board (2, 3, 0)
  row_ops_follow_row_phase  main ACT/PRE/PREA/REF/MRS/ZQCS on row_phase, the
                         columns still on rd/wr_phase
  lane_alone_main_nop    a word whose main op is NOP drives only the lane
  lane_bits_clear_is_single_issue  random traffic with the lane fields 0 at
                         row_phase 0: one phase per word, no idle cycle -- the
                         DUAL_ISSUE=0 behaviour on the DUAL_ISSUE=1 fabric
  lpddr3_no_lane_no_rotation  memtype LPDDR3: the lane fields change nothing
  non_column_ops_use_only_sub0  N_SUBCMD 2 fabric: a rotated ACT is not
                         duplicated by sub 1 on phase 0
  fire_strobes_ignore_the_lane  rd/wr_fire and the FIFO pop follow the MAIN op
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

OP_NOP, OP_ACT, OP_RD, OP_RDA, OP_WR, OP_WRA = 0x0, 0x1, 0x2, 0x3, 0x4, 0x5
OP_PRE, OP_PREA, OP_REF = 0x6, 0x7, 0x8

NUM_BANKS, ROW_WIDTH, COL_WIDTH, DFI_RATE = 8, 14, 10, 4
MEMTYPE_DDR3, MEMTYPE_LPDDR3 = 0b001, 0b101     # mc_common_pkg memtype_e
ADDR_W, BANK_W = 14, 3
OP_W = 5                                        # $bits(dram_op_e)
MAIN_W = OP_W + 1 + 3 + ROW_WIDTH + COL_WIDTH + 1
PHW = 2

# JESD79-3F: (ras_n, cas_n, we_n) -> command (cs_n low)
DECODE = {(0, 1, 1): "ACT", (1, 0, 1): "RD", (1, 0, 0): "WR", (0, 1, 0): "PRE",
          (0, 0, 1): "REF", (0, 0, 0): "MRS", (1, 1, 0): "ZQ", (1, 1, 1): "NOP"}


def _enum(name):
    """dram_op_e values the cells use beyond the six above (read from the
    package so a renumbering cannot silently retarget a cell)."""
    src = open(os.path.join(os.environ.get("REPO_ROOT", "."),
                            "projects/components/mem-ctrl-ip/common-ip/rtl/"
                            "includes/mc_common_pkg.sv")).read()
    import re
    m = re.search(rf"\b{name}\s*=\s*\d+'(?:h|d)([0-9A-Fa-f]+)", src)
    assert m, f"{name} not found in mc_common_pkg"
    return int(m.group(1), 16 if "'h" in m.group(0) else 10)


def pack(op, *, bank=0, row=0, col=0, rank=0, ap=0,
         row_phase=0, act2=0, pre2=0, bank2=0, row2=0):
    """{row_phase, act, pre, bank2, row2, ap, col, row, bank, rank, op}."""
    v = op & ((1 << OP_W) - 1)
    v |= (rank & 0x1) << OP_W
    v |= (bank & 0x7) << (OP_W + 1)
    v |= (row & ((1 << ROW_WIDTH) - 1)) << (OP_W + 4)
    v |= (col & ((1 << COL_WIDTH) - 1)) << (OP_W + 4 + ROW_WIDTH)
    v |= (ap & 0x1) << (OP_W + 4 + ROW_WIDTH + COL_WIDTH)
    hi = row2 & ((1 << ROW_WIDTH) - 1)
    hi |= (bank2 & 0x7) << ROW_WIDTH
    hi |= (pre2 & 1) << (ROW_WIDTH + 3)
    hi |= (act2 & 1) << (ROW_WIDTH + 4)
    hi |= (row_phase & ((1 << PHW) - 1)) << (ROW_WIDTH + 5)
    return v | (hi << MAIN_W)


class DualCmdPathTB(TBBase):
    async def setup(self, *, rd_phase=0, wr_phase=0, n_subcmd=1,
                    sub_phase_stride=1, sub_col_stride=0, memtype=MEMTYPE_DDR3):
        await self.start_clock('dfi_clk', 10, 'ns')
        d = self.dut
        d.memtype_i.value = memtype
        d.rd_phase_i.value = rd_phase
        d.wr_phase_i.value = wr_phase
        d.n_subcmd_i.value = n_subcmd
        d.sub_col_stride_i.value = sub_col_stride
        d.sub_phase_stride_i.value = sub_phase_stride
        d.cmd_valid_i.value = 0
        d.cmd_data_i.value = 0
        d.rd_op_ready_i.value = 1
        d.wr_op_ready_i.value = 1
        await self.assert_reset()
        await self.wait_clocks('dfi_clk', 5)
        await self.deassert_reset()
        await self.wait_clocks('dfi_clk', 2)
        await Timer(1, 'ns')

    async def assert_reset(self):
        self.dut.dfi_rstn.value = 0

    async def deassert_reset(self):
        self.dut.dfi_rstn.value = 1

    async def setup_clocks_and_reset(self):
        await self.setup()

    async def tick(self):
        await RisingEdge(self.dut.dfi_clk)
        await Timer(1, 'ns')

    def bus(self):
        """{phase: (cmd, bank, addr)} for every SELECTED phase this cycle."""
        d = self.dut
        cs, ras, cas, we = (int(d.dfi_cs_n_o.value), int(d.dfi_ras_n_o.value),
                            int(d.dfi_cas_n_o.value), int(d.dfi_we_n_o.value))
        bank, addr = int(d.dfi_bank_o.value), int(d.dfi_address_o.value)
        out = {}
        for p in range(DFI_RATE):
            if (cs >> p) & 1:
                continue
            key = ((ras >> p) & 1, (cas >> p) & 1, (we >> p) & 1)
            out[p] = (DECODE[key], (bank >> (p * BANK_W)) & 0x7,
                      (addr >> (p * ADDR_W)) & ((1 << ADDR_W) - 1))
        return out

    def raw(self):
        d = self.dut
        return tuple(int(getattr(d, n).value) for n in (
            "dfi_address_o", "dfi_bank_o", "dfi_cas_n_o", "dfi_ras_n_o",
            "dfi_we_n_o", "dfi_cs_n_o", "dfi_odt_o"))

    def idle_cmd(self):
        self.dut.cmd_valid_i.value = 0
        self.dut.cmd_data_i.value = 0

    async def drive(self, word):
        """Present one command; return the bus the cycle it reaches the wire
        (the formatters are strict-flop: one cycle after the accept)."""
        self.dut.cmd_valid_i.value = 1
        self.dut.cmd_data_i.value = word
        await self.tick()
        self.idle_cmd()
        return self.bus()


@cocotb.test(timeout_time=30, timeout_unit="ms")
async def cocotb_test_mc_dfi_3p1_cmd_path(dut):
    tt = os.environ["TEST_TYPE"]
    tb = DualCmdPathTB(dut)
    fails = []

    def chk(c, m):
        if not c:
            fails.append(m)
            tb.log.error(m)

    if tt == "lane_beside_column":
        # (rd_phase, wr_phase, row_phase): the board (2, 3, 0), a row phase
        # that a reflection would misplace (1 and 3), and columns on phase 0.
        for rdp, wrp, rp in ((2, 3, 0), (2, 3, 1), (0, 0, 3), (0, 1, 2)):
            await tb.setup(rd_phase=rdp, wr_phase=wrp)
            got = await tb.drive(pack(OP_RD, bank=1, col=0x48, row_phase=rp,
                                      act2=1, bank2=5, row2=0x1234))
            want = {rp: ("ACT", 5, 0x1234), rdp: ("RD", 1, 0x48)}
            chk(got == want, f"(rd {rdp}, wr {wrp}, row {rp}) RD + lane ACT drove "
                             f"{got}, want {want}")
            got = await tb.drive(pack(OP_WR, bank=2, col=0x50, row_phase=rp,
                                      pre2=1, bank2=6, row2=0x3FFF))
            # PRE: bank 6, A10 = 0 (single-bank), row bits not driven
            want = {rp: ("PRE", 6, 0), wrp: ("WR", 2, 0x50)}
            chk(got == want, f"(rd {rdp}, wr {wrp}, row {rp}) WR + lane PRE drove "
                             f"{got}, want {want}")
            # the next idle cycle drives nothing (no lane residue)
            await tb.tick()
            chk(tb.bus() == {}, f"row {rp}: bus not idle after the word: {tb.bus()}")

    elif tt == "row_ops_follow_row_phase":
        mrs, zqcs = _enum("OP_MRS"), _enum("OP_ZQCS")
        for rp in (0, 1, 3):
            await tb.setup(rd_phase=2, wr_phase=1)
            for op, name in ((OP_ACT, "ACT"), (OP_PRE, "PRE"), (OP_PREA, "PRE"),
                             (OP_REF, "REF"), (mrs, "MRS"), (zqcs, "ZQ")):
                got = await tb.drive(pack(op, bank=3, row=0x2A5, row_phase=rp))
                chk(list(got) == [rp] and got[rp][0] == name,
                    f"row_phase {rp}: op 0x{op:X} drove {got}, want {name} on "
                    f"phase {rp} only")
            # columns are not rotated
            got = await tb.drive(pack(OP_RD, bank=1, col=8, row_phase=rp))
            chk(list(got) == [2], f"row_phase {rp}: RD drove {got}, want phase 2")
            got = await tb.drive(pack(OP_WR, bank=1, col=8, row_phase=rp))
            chk(list(got) == [1], f"row_phase {rp}: WR drove {got}, want phase 1")

    elif tt == "lane_alone_main_nop":
        await tb.setup(rd_phase=2, wr_phase=3)
        got = await tb.drive(pack(OP_NOP, row_phase=1, act2=1, bank2=4, row2=0x77))
        chk(got == {1: ("ACT", 4, 0x77)},
            f"a NOP main word with a lane ACT drove {got}; only the lane, on its "
            f"phase (no selected NOP from the main formatter)")

    elif tt == "lane_bits_clear_is_single_issue":
        rng = random.Random(int(os.environ.get("SEED", "1")))
        await tb.setup(rd_phase=2, wr_phase=1)
        ops = [OP_ACT, OP_RD, OP_WR, OP_PRE, OP_REF, OP_RDA, OP_WRA]
        n = {"GATE": 20, "FUNC": 120, "FULL": 400}.get(
            os.environ.get("TEST_LEVEL", "FUNC").upper(), 120)
        words = [(o, pack(o, bank=rng.randrange(8), row=rng.randrange(1 << 14),
                          col=rng.randrange(1 << 10)))
                 for o in (rng.choice(ops) for _ in range(n))]
        seen, stalls = [], 0
        dut.cmd_valid_i.value = 1
        for i, (op, w) in enumerate(words):
            dut.cmd_data_i.value = w
            await Timer(1, 'ns')
            stalls += int(dut.cmd_ready_o.value) == 0
            await tb.tick()
            seen.append(tb.bus())
        tb.idle_cmd()
        # bus() after the tick IS the word presented before it (strict-flop
        # formatter: accepted on the edge, on the wire just after it)
        want_ph = {OP_RD: 2, OP_RDA: 2, OP_WR: 1, OP_WRA: 1}
        bad = [(i, op, b) for i, ((op, _), b) in enumerate(zip(words, seen))
               if list(b) != [want_ph.get(op, 0)]]
        chk(stalls == 0, f"cmd_ready_o low {stalls} cycles with nothing blocked")
        chk(not bad, f"{len(bad)} of {n} words not on exactly their one phase; "
                     f"first {bad[:3]}")

    elif tt == "lpddr3_no_lane_no_rotation":
        # The LPDDR3 CA word spans dfi_address; a rotation or a second CA word
        # would corrupt it. The lane fields must change nothing on the bus.
        await tb.setup(memtype=MEMTYPE_LPDDR3)
        for op in (OP_ACT, OP_PRE, OP_RD, OP_WR, OP_REF):
            await tb.drive(pack(op, bank=2, row=0x155, col=0x20))
            base = tb.raw()
            await tb.drive(pack(op, bank=2, row=0x155, col=0x20, row_phase=2,
                                act2=1, bank2=5, row2=0x3AA))
            chk(tb.raw() == base, f"LPDDR3 op 0x{op:X}: the lane fields moved the "
                                  f"bus {tb.raw()} vs {base}")

    elif tt == "non_column_ops_use_only_sub0":
        await tb.setup(n_subcmd=2, sub_phase_stride=2, sub_col_stride=4)
        for op in (OP_ACT, OP_PRE, OP_REF):
            got = await tb.drive(pack(op, bank=3, row=0x77, row_phase=1))
            chk(list(got) == [1], f"op 0x{op:X} with n_subcmd=2, row_phase 1 drove "
                                  f"phases {list(got)}; a second sub would put a "
                                  f"duplicate on phase 0")

    elif tt == "fire_strobes_ignore_the_lane":
        await tb.setup(rd_phase=2, wr_phase=3)
        for op, er, ew in ((OP_RD, 1, 0), (OP_WR, 0, 1), (OP_NOP, 0, 0)):
            dut.cmd_valid_i.value = 1
            dut.cmd_data_i.value = pack(op, bank=1, col=4, row_phase=0, act2=1,
                                        bank2=6, row2=9)
            await Timer(1, 'ns')
            pops = int(dut.cmd_ready_o.value)
            acc = int(dut.wr_accept_o.value)
            await tb.tick()
            tb.idle_cmd()
            rf, wf = int(dut.rd_fire_o.value), int(dut.wr_fire_o.value)
            chk((pops, rf, wf, acc) == (1, er, ew, ew),
                f"op 0x{op:X} + lane ACT: pop {pops} rd_fire {rf} wr_fire {wf} "
                f"wr_accept {acc}, want 1 {er} {ew} {ew}")
            await tb.tick()
    else:
        raise ValueError(f"Unknown TEST_TYPE: {tt}")

    await tb.wait_clocks('dfi_clk', 3)
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails)


_GATE = [("lane_beside_column", 1), ("row_ops_follow_row_phase", 1)]
_FUNC = _GATE + [
    ("lane_alone_main_nop", 1),
    ("lane_bits_clear_is_single_issue", 1),
    ("lpddr3_no_lane_no_rotation", 1),
    ("non_column_ops_use_only_sub0", 2),
    ("fire_strobes_ignore_the_lane", 1),
]
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
               or "FUNC").upper()
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_TEST_LEVEL, _FUNC)


@pytest.mark.parametrize("test_type, n_subcmd", _PARAMS)
def test_mc_dfi_3p1_cmd_path(request, test_type, n_subcmd):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_dfi_3p1_cmd_path"
    test_name = f"test_mc_dfi_3p1_cmd_path_dual_{test_type}_s{n_subcmd}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/common-ip/"
                       "rtl/filelists/fub/mc_dfi_3p1_cmd_path.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_mc_dfi_3p1_cmd_path",
        sim_build=sim_build, simulator="verilator",
        parameters={"NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
                    "COL_WIDTH": str(COL_WIDTH), "DFI_RATE": str(DFI_RATE),
                    "DFI_ADDR_WIDTH": str(ADDR_W),
                    "DUAL_ISSUE": "1",
                    "N_SUBCMD": str(n_subcmd),
                    "SUB_PHASE_STRIDE": str(DFI_RATE // n_subcmd),
                    "SUB_COL_STRIDE": "4"},
        extra_env={"DUT": dut_name, "TEST_TYPE": test_type,
                   "TEST_LEVEL": _TEST_LEVEL, "COCOTB_LOG_LEVEL": "INFO",
                   "REPO_ROOT": repo_root,
                   "SEED": os.environ.get('SEED', str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE":
                       os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET"],
        keep_files=True, timescale="1ns/1ps")
