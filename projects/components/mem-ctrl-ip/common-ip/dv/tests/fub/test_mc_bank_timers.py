# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway

"""Unit test for `mc_bank_timers` -- every per-bank window is honoured at its
programmed value, over the whole 8-bit CSR range.

memory-controllers ISSUE-010: the block used to narrow each 8-bit timing CSR
to a TW-bit timer with a saturating clamp (granite and gabbro built TW = 5),
so a programmed 40 was enforced as 31 -- the window SHORTER than software
asked for, unsafe at the DRAM. The fix keeps the narrow timers and adds an
out-of-range guard: with any CSR above 2^TW - 1, every bank is held for
G = 2 x max(t) after each command. This test programs values above the old
ceiling and measures each window on the readiness outputs, cycle-exact:

  rcd      ACT -> RD/WR ready              tRCD
  ras      ACT -> PRE ready                tRAS
  rc       ACT -> ACT ready (PRE between)  tRC
  rp       PRE -> ACT ready                tRP
  wr       WR  -> PRE ready                tWR
  rtp      RD  -> PRE ready                tRTP
  ap_rd    RDA -> ACT ready                max(RD + tRTP, ACT + tRAS) + tRP_AP_RD
  ap_wr    WRA -> ACT ready                max(WR + tWR,  ACT + tRAS) + tRP_AP_WR

Each window is measured at in-range values (6, 31: the window exactly) and
above 31 up to the CSR maximum 255. Expected spacing: the window itself when
every CSR fits the timers (always at TW 8); otherwise max(window, G + 1), the
guard's hold -- so the check is exact in both regimes, and a window enforced
short (the saturating RTL: 31 for a programmed 40) fails with the measured
and programmed numbers in the message. The lookahead twin (*_la) must not
lead the window by more than BANK_LA nor trail the live output.

Cells: TW 5 (granite / gabbro; these fail on the saturating RTL) and TW 8
(the CSR width, pumice), each with EVT_REG 1 (the pick core) and 0.

Semantics (mc_bank_timer, "safe at C + t"): a command sampled at edge E lets
the dependent command be sampled at edge E + t at the earliest, i.e. the
readiness output reads 1 after edge E + t - 1. Every window below is reported
as that command-to-command spacing.

The DUT is built as the pick core's plane builds it (BANK_LA 2, LA_AP 1).
"""

import os
import random

import cocotb
import pytest
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.tbbase import TBBase
from TBClasses.shared.utilities import get_paths, sim_build_path

BANK_LA = 2
TIMINGS = ("t_rcd_i", "t_rp_i", "t_ras_i", "t_rc_i", "t_wr_i", "t_rtp_i",
           "t_rp_ap_rd_i", "t_rp_ap_wr_i")


class BankTimersTB(TBBase):
    """Drives the bank-event strobes, reads the per-bank readiness."""

    async def setup_clocks_and_reset(self):
        await self.start_clock('aclk', 10, 'ns')
        self._idle_events()
        self.program(dict.fromkeys(TIMINGS, 2))
        await self.assert_reset()
        await self.wait_clocks('aclk', 5)
        await self.deassert_reset()
        await self.wait_clocks('aclk', 3)

    async def assert_reset(self):
        self.dut.aresetn.value = 0

    async def deassert_reset(self):
        self.dut.aresetn.value = 1

    def _idle_events(self):
        d = self.dut
        for s in ("evt_act_i", "evt_rd_i", "evt_wr_i", "evt_pre_i", "evt_ap_i",
                  "evt_rank_i", "evt_bank_i", "evt_row_i",
                  "evt2_act_i", "evt2_pre_i", "evt2_bank_i", "evt2_row_i"):
            getattr(d, s).value = 0

    def program(self, t):
        for k, v in t.items():
            getattr(self.dut, k).value = v

    async def settle(self, cycles=4):
        """CSR derivatives are registered once in the parent: let them land."""
        await self.wait_clocks('aclk', cycles)

    async def fire(self, kind, bank, ap=0, row=0x123):
        """One command strobe on bank `bank`, sampled at the next rising edge.
        Returns after that edge (E)."""
        await FallingEdge(self.dut.aclk)
        d = self.dut
        d.evt_bank_i.value = bank
        d.evt_row_i.value = row
        d.evt_ap_i.value = ap
        getattr(d, f"evt_{kind}_i").value = 1
        await RisingEdge(d.aclk)
        await FallingEdge(d.aclk)
        getattr(d, f"evt_{kind}_i").value = 0
        d.evt_ap_i.value = 0

    def ready(self, which, bank, la=False):
        sig = getattr(self.dut, f"bank_{which}_ready{'_la' if la else ''}_o")
        return (int(sig.value) >> bank) & 1


async def _edge_counter(tb):
    tb.edge = 0
    while True:
        await RisingEdge(tb.dut.aclk)
        tb.edge += 1


class Runner:
    """Each scenario: program, settle, fire the chain, measure one window."""

    def __init__(self, tb, tw):
        self.tb = tb
        self.tw = tw
        self.tmax = 0
        self.fails = []
        self.checked = 0

    def chk(self, cond, msg):
        self.checked += 1
        if not cond:
            self.fails.append(msg)
            self.tb.log.error(msg)
        else:
            self.tb.log.info("ok: " + msg)

    async def cmd(self, kind, bank, ap=0):
        """Fire and return the edge index it was sampled at."""
        await self.tb.fire(kind, bank, ap=ap)
        return self.tb.edge

    async def measure(self, which, bank, e0):
        """Wait from edge e0 (which must be the latest edge) for readiness."""
        tb = self.tb
        live = la = None
        for _ in range(1200):
            await RisingEdge(tb.dut.aclk)
            await ReadOnly()
            # readiness read after edge e0 + j lets the dependent command be
            # sampled at edge e0 + j + 1: the command-to-command spacing
            k = tb.edge - e0 + 1
            if la is None and tb.ready(which, bank, la=True):
                la = k
            if tb.ready(which, bank):
                live = k
                break
        await FallingEdge(tb.dut.aclk)
        return live, la

    def expected(self, want, last=0):
        """The spacing the build must give: the window itself when every CSR
        fits the timers; with one above 2^TW - 1 the out-of-range guard holds
        every bank for G = 2 x max(t) after each command, so the dependent
        command lands at max(window, last + G + 1) -- never sooner than the
        window. `last` is the latest command's offset from the measured one
        (the PRE between the ACTs of the tRC case)."""
        if self.tmax <= (1 << self.tw) - 1:
            return want
        return max(want, last + 2 * self.tmax + 1)

    def check_window(self, name, live, la, want, last=0):
        exp = self.expected(want, last)
        short = live is not None and live < want
        self.chk(live == exp,
                 f"{name}: dependent command {live} cycles after the command, "
                 f"programmed window {want}, expected {exp} (TW {self.tw}, max t "
                 f"{self.tmax})" + ("  <-- enforced SHORT" if short else ""))
        self.chk(la is not None and want - BANK_LA <= la <= live,
                 f"{name}: lookahead ready at {la}, must not lead the window "
                 f"{want} by more than BANK_LA {BANK_LA} nor trail the live {live}")

    async def base(self, t):
        tb = self.tb
        self.tmax = max(t.values())
        tb.program(t)
        await tb.settle()

    async def rcd(self, bank, v):
        await self.base(dict.fromkeys(TIMINGS, 2) | {"t_rcd_i": v})
        e = await self.cmd("act", bank)
        live, la = await self.measure("rdwr", bank, e)
        self.check_window(f"tRCD={v} bank {bank}", live, la, v)
        await self.close(bank)

    async def ras(self, bank, v):
        await self.base(dict.fromkeys(TIMINGS, 2) | {"t_ras_i": v})
        e = await self.cmd("act", bank)
        live, la = await self.measure("pre", bank, e)
        self.check_window(f"tRAS={v} bank {bank}", live, la, v)
        await self.close(bank)

    async def rc(self, bank, v):
        await self.base(dict.fromkeys(TIMINGS, 2) | {"t_rc_i": v, "t_ras_i": 4})
        e = await self.cmd("act", bank)
        await self.measure("pre", bank, e)
        ep = await self.cmd("pre", bank)
        live, la = await self.measure("act", bank, e)
        self.check_window(f"tRC={v} bank {bank}", live, la, v, last=ep - e)

    async def rp(self, bank, v):
        await self.base(dict.fromkeys(TIMINGS, 2) | {"t_rp_i": v})
        e = await self.cmd("act", bank)
        await self.measure("pre", bank, e)
        e = await self.cmd("pre", bank)
        live, la = await self.measure("act", bank, e)
        self.check_window(f"tRP={v} bank {bank}", live, la, v)

    async def col_to_pre(self, kind, field, bank, v):
        await self.base(dict.fromkeys(TIMINGS, 2) | {field: v})
        e = await self.cmd("act", bank)
        await self.measure("rdwr", bank, e)
        e = await self.cmd(kind, bank)
        live, la = await self.measure("pre", bank, e)
        self.check_window(f"{field[:-2]}={v} ({kind.upper()} -> PRE) bank {bank}",
                          live, la, v)
        await self.close(bank)

    async def ap(self, kind, field, rec_field, bank, v, rec, ras):
        """RDA / WRA: the self-close fires at max(col + rec, act + tRAS); the
        ACT is ready t_rp_ap after it."""
        t = dict.fromkeys(TIMINGS, 2) | {field: v, rec_field: rec, "t_ras_i": ras}
        await self.base(t)
        ea = await self.cmd("act", bank)
        await self.measure("rdwr", bank, ea)
        ec = await self.cmd(kind, bank, ap=1)
        close = max(ec + rec, ea + ras)
        live, la = await self.measure("act", bank, ec)
        want = close + v - ec
        self.check_window(f"{field[:-2]}={v} ({kind.upper()}A, rec {rec}, tRAS {ras}) "
                          f"bank {bank}", live, la, want)

    async def close(self, bank):
        tb = self.tb
        e = tb.edge
        await self.measure("pre", bank, e)
        e = await self.cmd("pre", bank)
        await self.measure("act", bank, e)


@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_mc_bank_timers(dut):
    tb = BankTimersTB(dut)
    await tb.setup_clocks_and_reset()
    cocotb.start_soon(_edge_counter(tb))
    r = Runner(tb, int(os.environ["BANK_TW"]))
    lvl = os.environ.get("TEST_LEVEL", "FUNC").upper()
    rng = random.Random(int(os.environ.get("SEED", "1")))

    # in-range controls first, then the values above the old TW = 5 ceiling
    # (31) up to the CSR maximum
    values = [6, 31, 32, 40, 255]
    if lvl != "GATE":
        values += [rng.randrange(33, 255) for _ in range(2 if lvl == "FUNC" else 6)]
    banks = [0, 5] if lvl != "GATE" else [0]
    for b in banks:
        for v in values:
            await r.rcd(b, v)
            await r.ras(b, v)
            await r.rc(b, max(v, 8))
            await r.rp(b, v)
            await r.col_to_pre("rd", "t_rtp_i", b, v)
            await r.col_to_pre("wr", "t_wr_i", b, v)
            # self-close: recovery-bound and tRAS-bound closes, both paths
            await r.ap("rd", "t_rp_ap_rd_i", "t_rtp_i", b, v, rec=min(v + 3, 255), ras=4)
            await r.ap("wr", "t_rp_ap_wr_i", "t_wr_i", b, v, rec=3, ras=min(v + 9, 255))

    tb.log.info(f"{r.checked} checks, {len(r.fails)} failed")
    assert r.checked > 0
    assert not r.fails, f"{len(r.fails)} of {r.checked} checks failed:\n  " + \
        "\n  ".join(r.fails[:16])


_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
               or "FUNC").upper()


@pytest.mark.parametrize("tw", [5, 8])
@pytest.mark.parametrize("evt_reg", [1, 0])
def test_mc_bank_timers(request, evt_reg, tw):
    """tw 5 = the granite / gabbro build (the ISSUE-010 cells: they fail on
    the saturating RTL); tw 8 = the CSR width (pumice), exact everywhere."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_bank_timers"
    test_name = f"test_mc_bank_timers_tw{tw}_evtreg{evt_reg}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/common-ip/"
                       "rtl/filelists/fub/mc_bank_timers.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"NUM_RANKS": "1", "NUM_BANKS": "8", "ROW_WIDTH": "14",
              "BANK_LA": str(BANK_LA), "BANK_LA_AP": "1", "EVT_REG": str(evt_reg),
              "TW": str(tw)}
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_mc_bank_timers",
        sim_build=sim_build, simulator="verilator", parameters=params,
        extra_env={"DUT": dut_name, "TEST_LEVEL": _TEST_LEVEL, "BANK_TW": str(tw),
                   "COCOTB_LOG_LEVEL": "INFO",
                   "SEED": os.environ.get('SEED', str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE":
                       os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET"],
        keep_files=True, timescale="1ns/1ps")
