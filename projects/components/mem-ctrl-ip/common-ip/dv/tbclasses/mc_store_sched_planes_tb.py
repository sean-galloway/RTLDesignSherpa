# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
The shared store + scheduler-plane macro bench (memory-controllers MC-063
Part 3), on common-ip/dv/rtl/mc_store_sched_planes_tb_top.sv.

One testbench class for every controller. The controller picks the compile
define (its scheduler settings file), the store kind and the geometry /
timing point (POINTS below); nothing else differs.

Who drives (RDS-DV GAXI BFMs, delay profiles from GAXI_RANDOMIZER_CONFIGS):
  * masters: write records (aw), write data in whole DRAM bursts (wd), read
    records (ar) -- the record interface mc_axi4_plane presents to a store;
  * slaves: write completions (wdone), the write-data drain to the DFI side
    (cm), the read return entries (rda);
  * the read return ring is the tb top's ticket counter; this class returns a
    burst RET_LATENCY cycles after its read issued, in ticket order.
The command stream is taken with cmd_ready held high: a stalled command FIFO
compresses the spacing the timing checker measures.

What is checked. Every checker counts what it evaluated; finish() fails a
checker that evaluated nothing (a checker that saw nothing proves nothing).

  once     Every burst pushed is issued exactly once: each RD / WR command of
           the stream names (direction, bank, column) of exactly one
           outstanding pushed burst in the row the bank's last ACT opened (a
           command with no such burst, or a second command for one, fails;
           a command for a burst of another row is charged to that burst and
           the timing checker reports the wrong row), and no burst is left at
           the end of a phase. The write data drained toward the DFI side is,
           burst for burst, the data of the bursts the WR commands name, in
           command order. The read return entries follow the RD commands the same way
           (mc_store_cam: the entry taken at issue carries the command's id;
           mc_store_bank_fifo: the ticket notified at issue is the ticket the
           burst took at admission). One completion per write record.
  order    What each store promises, and no more:
           mc_store_bank_fifo -- per direction and bank, bursts issue in push
             order (the queues are FIFOs; so same-id bursts of a bank do too);
           mc_store_cam -- read bursts of one AXI id issue in push order,
             across banks (the same-id issue gate); the bursts of one write
             record issue in column order; completions leave in push order.
             NOT asserted for mc_store_cam: the order of two write records of
             one id (the store does not promise it; inversions are counted
             and logged as an observation).
  timing   The command stream against mc_cmd_stream_checker (bank state,
           tRCD / tRP / tRAS / tRC / tRTP / tWR / tRRD / tFAW / tCCD / tWTR /
           tRTW / tRFC), the row lane's commands included. With NUM_BG > 1
           tCCD / tRRD are the larger of the plain and the same-group value
           (the plane's bank-group stand-in), and
  bg       cmd_bg equals the upper bits of the command's bank.
  starve   No burst waits more than STARVE_BOUND cycles from the cycle it
           could first issue (its record accepted, its write data in, the
           record's previous burst issued) to its command on the stream. A
           watchdog applies the same bound to bursts still waiting.

FAULTS (mutation checks; test_mc_store_sched_planes_faults runs them): a
fault name makes one deliberate error and the test passes only if the named
checker reports it. See FAULTS below.
"""
import os
import random
import re
from collections import deque
from dataclasses import dataclass, field
from typing import Dict, List, Optional

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge

from TBClasses.shared.tbbase import TBBase
from TBClasses.amba.amba_random_configs import GAXI_RANDOMIZER_CONFIGS

from CocoTBFramework.components.gaxi.gaxi_factories import (
    create_gaxi_master, create_gaxi_slave)
from CocoTBFramework.components.shared.field_config import FieldConfig, FieldDefinition
from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer

from mc_cmd_stream_checker import (
    CmdStreamChecker, OP_ACT, OP_NOP, OP_PRE, OP_RD, OP_RDA, OP_WR, OP_WRA)

MEMTYPE_DDR2, MEMTYPE_DDR3, MEMTYPE_DDR4 = 0, 1, 2
IW = 8
DW = 64
LEFT_W = 9

# --------------------------------------------------------------------------
# The controllers' points: geometry and timing in MC cycles, as each top suite
# runs them.
#   DDR2  pumice_dram_configs board_ddr2_300 (75 MHz, CL3, BL4)
#   DDR3  scoria_dram_configs genesys2_ddr3_800 (100 MHz, BL8); tRTW = tWTR as
#         ScoriaCoreTB programs it
#   DDR4  andesite_dram_configs andesite_ddr4_1600 (200 MHz, BL8), 16 flat
#         banks {BG, BA} in 4 bank groups as the andesite top suite; tCCD_L / tRRD_L one above the plain
#         value so the bank-group stand-in is visible (the top suite programs
#         them equal)
# `run` holds the register resets of the scheduler block per class
# (02_convergence_proposed.md, "Reset values"): research = pumice's,
# perf-efficient = granite's.
# --------------------------------------------------------------------------
_DDR2 = dict(tRCD=2, tRP=2, tRAS=4, tRC=5, tWR=4, tRTP=2, tRRD=2, tFAW=4,
             tRFC=11, tREFI=585, tCCD=1, tWTR=4, tRTW=21)
_DDR3 = dict(tRCD=2, tRP=2, tRAS=4, tRC=6, tWR=2, tRTP=1, tRRD=2, tFAW=5,
             tRFC=14, tREFI=781, tCCD=1, tWTR=1, tRTW=1)
_DDR4 = dict(tRCD=3, tRP=3, tRAS=7, tRC=10, tWR=3, tRTP=2, tRRD=1, tFAW=6,
             tRFC=52, tREFI=1560, tCCD=1, tWTR=1, tRTW=1, tCCD_L=2, tRRD_L=2)
# diorite (DDR4 perf-efficient): diorite_core's T_* (tWR / tWTR command to
# command, as gabbro; tFAW 25 ns -> 5; tRTW the JEDEC term), except tREFI:
# 780 = 3.9 us, the JEDEC interval above 85 C, not the core's 1560. At
# BURST_WORDS 1 the gate shapes finish inside one 7.8 us interval, so no REF
# lands and the tRFC / ref_with_open_bank checkers would evaluate nothing.
_DDR4_DIORITE = {**_DDR4, "tWR": 7, "tWTR": 5, "tFAW": 5, "tRTW": 2, "tREFI": 780}
_RESEARCH = dict(page_mode=3, tr_init=0, age_thresh=0, wr_batch_max=16,
                 wr_high_wm=2, wr_low_wm=1, dual_issue=1)
_PERF = dict(page_mode=4, tr_init=2, age_thresh=4, wr_batch_max=255,
             wr_high_wm=2, wr_low_wm=1, dual_issue=1)
_GEO_DDR2 = dict(NUM_BANKS=8, NUM_BG=1, ROW_WIDTH=14, COL_WIDTH=10,
                 BURST_WORDS=2, COL_STRIDE=4, CMD_DELAY=9)
_GEO_DDR3 = dict(NUM_BANKS=8, NUM_BG=1, ROW_WIDTH=15, COL_WIDTH=10,
                 BURST_WORDS=2, COL_STRIDE=8, CMD_DELAY=9)
# andesite_core: 16 flat {BG, BA} banks (4 bank groups x 4 banks), the only
# geometry it builds (memory-controllers BUG-026; it was 8 banks with 4 groups)
_GEO_DDR4 = dict(NUM_BANKS=16, NUM_BG=4, ROW_WIDTH=14, COL_WIDTH=10,
                 BURST_WORDS=4, COL_STRIDE=8, CMD_DELAY=13)
# diorite_core: 16 flat {BG, BA} banks, BL8 in one 1:4 DFI word (BURST_WORDS
# 1, COL_STRIDE = 32 B / 4 B), CMD_DELAY_EFF = 5 + 2 x 1
_GEO_DIORITE = dict(NUM_BANKS=16, NUM_BG=4, ROW_WIDTH=15, COL_WIDTH=10,
                    BURST_WORDS=1, COL_STRIDE=8, CMD_DELAY=7)
# mc_store_bank_fifo as granite_core / gabbro_core set it (core parameter
# defaults and the granite_pkg / gabbro_pkg constants; the per-controller
# sched_binding test compares the package constants)
_FIFO = dict(FIFO_BANK_CAP_MIXED=6, FIFO_HEAD2_EN=1, FIFO_HAS_AGE=1,
             FIFO_WR_DATA_BUF_WORDS=16, FIFO_HEAD_BYPASS=1, FIFO_AR_DIRECT=1,
             FIFO_POP_REG=0, FIFO_BANK_FIFO_DEPTH=0)

POINTS = {
    "pumice":   dict(define="MC_BENCH_PUMICE", store="cam", memtype=MEMTYPE_DDR2,
                     timings=_DDR2, run=_RESEARCH,
                     params=dict(STORE_KIND=0, CAM_BANK_CNT=1, **_GEO_DDR2)),
    "scoria":   dict(define="MC_BENCH_SCORIA", store="cam", memtype=MEMTYPE_DDR3,
                     timings=_DDR3, run=_RESEARCH,
                     params=dict(STORE_KIND=0, CAM_BANK_CNT=1, **_GEO_DDR3)),
    "andesite": dict(define="MC_BENCH_ANDESITE", store="cam", memtype=MEMTYPE_DDR4,
                     timings=_DDR4, run=_RESEARCH,
                     params=dict(STORE_KIND=0, CAM_BANK_CNT=0, **_GEO_DDR4)),
    "granite":  dict(define="MC_BENCH_GRANITE", store="fifo", memtype=MEMTYPE_DDR2,
                     timings=_DDR2, run=_PERF,
                     params=dict(STORE_KIND=1, **_GEO_DDR2, **_FIFO)),
    "gabbro":   dict(define="MC_BENCH_GABBRO", store="fifo", memtype=MEMTYPE_DDR3,
                     timings=_DDR3, run=_PERF,
                     # pool 16 with 8-deep bank queues (MC-065); granite's follow its pool
                     params=dict(STORE_KIND=1, **_GEO_DDR3, **{**_FIFO, 'FIFO_BANK_FIFO_DEPTH': 8})),
    "diorite":  dict(define="MC_BENCH_DIORITE", store="fifo", memtype=MEMTYPE_DDR4,
                     # granite's resets but dual_issue 0: diorite_core binds the
                     # lane enable to CFG_DUAL_ISSUE 0 (no row-lane port, MC-066)
                     timings=_DDR4_DIORITE, run={**_PERF, "dual_issue": 0},
                     # gabbro's pool 16 with 8-deep bank queues (MC-065), on DDR4
                     params=dict(STORE_KIND=1, **_GEO_DIORITE, **{**_FIFO, 'FIFO_BANK_FIFO_DEPTH': 8})),
}

_MC = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *[".."] * 3))
ROCK_DIR = {
    "pumice": "research-ip/pumice-ddr2-lpddr2",
    "scoria": "research-ip/scoria-ddr3-lpddr3",
    "andesite": "research-ip/andesite-ddr4-lpddr4",
    "granite": "perf-efficient-ip/granite-ddr2-lpddr2",
    "gabbro": "perf-efficient-ip/gabbro-ddr3-lpddr3",
    "diorite": "perf-efficient-ip/diorite-ddr4-lpddr4",
}


def setting(rock: str, name: str) -> int:
    """A setting of the controller's <rock>_sched_cfg.svh, as an int."""
    path = os.path.join(_MC, ROCK_DIR[rock], "rtl", "includes", f"{rock}_sched_cfg.svh")
    with open(path) as fh:
        m = re.search(rf"^\s*localparam\s+\w+\s+{name}\s*=\s*(?:\d+'[bdh])?([0-9a-fA-F]+)\s*,",
                      fh.read(), re.M)
    if not m:
        raise KeyError(f"{path}: no {name}")
    return int(m.group(1), 16 if "'h" in m.group(0) else 10)


FILELIST = ("projects/components/mem-ctrl-ip/common-ip/dv/filelists/"
            "mc_store_sched_planes_macro.f")
TB_TOP = "mc_store_sched_planes_tb_top"

# No burst waits longer than this, in cycles, from the cycle it could first
# issue to its command on the stream (the `starve` checker). See the module
# docstring for the start point. The number: the research class lets a
# same-row streak run until a waiting record is CFG_REC_FAIR_AGE (2048) cycles
# old, then caps it at CFG_FAIR_CAP (32) columns; a refresh (tRFC up to 52)
# and a row turn may sit on top. The perf-efficient class turns sooner
# (CFG_WR_STARVE 512, age threshold 4). Largest wait measured at the full
# level, 2026-12-28: andesite 1003, granite 626, gabbro 608, scoria 549,
# pumice 524 cycles.
STARVE_BOUND = 2500
RET_LATENCY = 12          # cycles from a read's issue to its burst's return
RD_RET_DEPTH = 32

# name -> the checker that must report it
FAULTS = {
    "drop_cmd":  "once",    # the monitor loses one column command
    "dup_cmd":   "once",    # the monitor sees one column command twice
    "data":      "once",    # two write bursts' data swapped on the W stream
    "order_rd":  "order",   # a read record's bursts registered in reverse push order
    "order_wr":  "order",   # a write record's bursts registered in reverse push order
    "timing":    "timing",  # the plane programmed with every spacing at one cycle
    "bg_timing": "timing",  # NUM_BG > 1: the plane programmed without the same-group spacing
    "bg":        "bg",      # NUM_BG > 1: the monitor flips a command's bank group
    "starve":    "starve",  # the read return ring stops freeing entries
}

_RD_OPS = (OP_RD, OP_RDA)
_WR_OPS = (OP_WR, OP_WRA)


def level_scale() -> str:
    lvl = os.environ.get("TEST_LEVEL", "gate").lower()
    return lvl if lvl in ("gate", "func", "full") else "gate"


def _fc(fields):
    fc = FieldConfig()
    for name, bits in fields:
        fc.add_field(FieldDefinition(name=name, bits=bits, format="hex"))
    return fc


@dataclass
class Burst:
    rec: "Rec"
    k: int                       # index in its record (column order)
    col: int
    seq: int = -1                # push order of the burst in its direction
    t_data: Optional[int] = None  # write: cycle its last data beat was taken
    t_iss: Optional[int] = None
    ticket: Optional[int] = None  # mc_store_bank_fifo: the return ticket taken


@dataclass
class Rec:
    dirn: str                    # 'R' or 'W'
    bank: int
    row: int
    col: int
    axi_id: int
    left: int
    victim: bool = False
    n: int = -1                  # push order of the record in its direction
    t_acc: Optional[int] = None
    bursts: List[Burst] = field(default_factory=list)


class McStoreSchedPlanesTB(TBBase):
    """A store and mc_scheduler_plane in the closed loop, one controller's."""

    def __init__(self, dut, rock: str, seed: int):
        super().__init__(dut)
        self.rock = rock
        self.pt = POINTS[rock]
        self.store = self.pt["store"]
        self.p = self.pt["params"]
        self.nb = self.p["NUM_BANKS"]
        self.nbg = self.p["NUM_BG"]
        self.bkw = (self.nb - 1).bit_length()
        self.bgw = max(1, (self.nbg - 1).bit_length())
        self.stride = self.p["COL_STRIDE"]
        self.bw = self.p["BURST_WORDS"]
        self.ncol = (1 << self.p["COL_WIDTH"]) // self.stride   # burst slots per row
        self.seed = seed
        # the row lane is built where the settings file says so (andesite: not)
        self.lane_built = bool(setting(rock, "CFG_DUAL_ISSUE"))
        self.rng = random.Random(seed)
        # the checker's timing set: the plane's stand-in gives every pair the
        # same-group spacing
        t = dict(self.pt["timings"])
        t["tCCD"] = max(t["tCCD"], t.get("tCCD_L", 0))
        t["tRRD"] = max(t["tRRD"], t.get("tRRD_L", 0))
        self.t_chk = t
        self.fault: Optional[str] = None
        self.cfg_over: Dict[str, int] = {}   # timings a test programs in place of the point's
        self.errors: List[tuple] = []        # (checker, message)
        self.cyc = 0
        self.cmds: List[dict] = []           # the whole stream (the timing replay needs it from 0)
        self.cmd_mark = 0                    # first command of the current phase
        self.counts = dict(
            once_bursts=0, once_wr_data=0, once_rd_ret=0, once_wdone=0,
            order_pairs=0, order_wdone=0, order_wr_same_id_obs=0, order_wr_same_id_inv=0,
            bg_cmds=0, starve_bursts=0, starve_max=0, starve_victims=0,
            starve_victim_max=0, lane_cmds=0, ref_cmds=0, cmds=0, phases=0)
        self.timing_stats: Dict[str, int] = {}
        self._col_next: Dict[tuple, int] = {}
        self._nrec = {"R": 0, "W": 0}
        self._nburst = {"R": 0, "W": 0}
        self.open_row: Dict[int, Optional[int]] = {}   # bank -> the row its last ACT opened
        self._reset_scoreboard()

    # ------------------------------------------------------------ scoreboard
    def _reset_scoreboard(self):
        self.sent = {"R": deque(), "W": deque()}     # records awaiting their handshake
        self.w_data_q: deque = deque()               # write bursts awaiting their data, AW order
        self.w_stamp_q: deque = deque()              # write bursts whose data has not fully arrived
        self.outstanding: Dict[tuple, List[Burst]] = {}   # (dirn, bank, col) -> bursts, one per row
        self.rd_admit_q: deque = deque()             # read bursts awaiting their return entry (fifo)
        self.exp_wdone: deque = deque()
        self.got_wdone: List[int] = []
        self.cmd_wr: List[Burst] = []                # bursts in WR command order
        self.cmd_rd: List[Burst] = []
        self.cm_bursts: List[int] = []               # drained write bursts (their seq)
        self.cm_cur: List[int] = []
        self.rda_ids: List[int] = []                 # cam: return entries in issue order
        self.iss_tickets: List[int] = []             # fifo: issue notifications
        self.ring: deque = deque()                   # ring stand-in: [ticket, issued cycle or None]
        self.free_credit = 0
        self.last_seq: Dict[tuple, int] = {}
        self.last_wr_rec_by_id: Dict[tuple, int] = {}
        self.all_recs: List[Rec] = []
        self._view_cols = 0
        self._ret_lat = RET_LATENCY
        self._fault_done = False

    def err(self, checker: str, msg: str):
        if not self.errors:
            self._dump_state()
        if len(self.errors) < 200:
            self.errors.append((checker, msg))
        self.log.error(f"[{checker}] {msg}")

    def _dump_state(self):
        """The bench's view at the first error, for the log."""
        d = self.dut
        sig = ("aw_valid", "aw_ready", "wd_valid", "wd_ready", "ar_valid", "ar_ready",
               "rda_valid", "rda_ready", "wdone_valid", "cm_valid", "cmd_valid",
               "wr_commit_valid", "wr_commit_ready_now", "rd_issue_valid", "rd_issue_ready",
               "bank_row_active", "sched_busy", "store_busy", "init_done_i")
        vals = " ".join(f"{x}={int(getattr(d, x).value):x}" for x in sig)
        self.log.info(f"STATE at cycle {self.cyc}: {vals}")
        self.log.info(f"STATE outstanding={sum(map(len, self.outstanding.values()))} "
                      f"ring={list(self.ring)[:6]} "
                      f"wdone={len(self.got_wdone)} drained={len(self.cm_bursts)} "
                      f"cmd_wr={len(self.cmd_wr)} cmd_rd={len(self.cmd_rd)}")
        for c in self.cmds[-24:]:
            self.log.info(f"STATE cmd {c}")

    # ----------------------------------------------------------------- setup
    async def setup_clocks_and_reset(self):
        await self.start_clock("aclk", 10, "ns")
        self._drive_config(**self.cfg_over)
        self._create_bfms()
        await self.assert_reset()
        await self.wait_clocks("aclk", 8)
        await self.deassert_reset()
        await self.wait_clocks("aclk", 4)
        self.dut.init_done_i.value = 1
        cocotb.start_soon(self._monitor())
        cocotb.start_soon(self._ring_driver())
        await self.wait_clocks("aclk", 4)

    async def assert_reset(self):
        self.dut.aresetn.value = 0
        self.dut.init_done_i.value = 0

    async def deassert_reset(self):
        self.dut.aresetn.value = 1

    def _drive_config(self, **over):
        d, t, r = self.dut, dict(self.pt["timings"]), self.pt["run"]
        t.update(over)
        d.init_done_i.value = 0
        d.memtype_i.value = self.pt["memtype"]
        d.page_policy_i.value = 0
        d.page_mode_i.value = r["page_mode"]
        d.page_tr_init_i.value = r["tr_init"]
        d.sched_age_thresh_i.value = r["age_thresh"]
        d.sched_wr_high_wm_i.value = r["wr_high_wm"]
        d.sched_wr_low_wm_i.value = r["wr_low_wm"]
        d.sched_wr_batch_max_i.value = r["wr_batch_max"]
        d.dual_issue_run_i.value = r["dual_issue"]
        d.t_rcd_i.value = t["tRCD"]
        d.t_rp_i.value = t["tRP"]
        d.t_rp_ap_rd_i.value = t["tRP"]
        d.t_rp_ap_wr_i.value = t["tRP"]
        d.t_ras_i.value = t["tRAS"]
        d.t_rc_i.value = t["tRC"]
        d.t_wr_i.value = t["tWR"]
        d.t_rtp_i.value = t["tRTP"]
        d.t_faw_i.value = t["tFAW"]
        d.t_rrd_i.value = t["tRRD"]
        d.t_wtr_i.value = t["tWTR"]
        d.t_rtw_i.value = t["tRTW"]
        d.t_ccd_i.value = t["tCCD"]
        d.t_ccd_l_i.value = t.get("tCCD_L", t["tCCD"])
        d.t_rrd_l_i.value = t.get("tRRD_L", t["tRRD"])
        d.t_refi_i.value = t["tREFI"]
        d.t_rfc_i.value = t["tRFC"]
        d.ring_free_i.value = 0
        d.cmd_ready.value = 1
        # the knob latch's input override and the ZQ request: off unless a
        # test drives them (test_mc_sched_knob_latch)
        d.knob_wr_burst_ovr_en_i.value = 0
        d.knob_wr_burst_ovr_i.value = 0
        d.zq_req_i.value = 0

    def _create_bfms(self):
        d = self.dut
        gk = dict(dut=d, clock=d.aclk, multi_sig=True, log=self.log)
        rw = self.p["ROW_WIDTH"]
        cw = self.p["COL_WIDTH"]
        self.m_aw = create_gaxi_master(title="aw_m", prefix="aw", field_config=_fc(
            [("bank", self.bkw), ("row", rw), ("col", cw), ("id", IW), ("left", LEFT_W),
             ("first", 1), ("last", 1)]), **gk)
        self.m_wd = create_gaxi_master(title="wd_m", prefix="wd", field_config=_fc(
            [("data", DW), ("last", 1)]), **gk)
        self.m_ar = create_gaxi_master(title="ar_m", prefix="ar", field_config=_fc(
            [("bank", self.bkw), ("row", rw), ("col", cw), ("id", IW), ("left", LEFT_W),
             ("rlast", 1)]), **gk)
        self.s_wdone = create_gaxi_slave(title="wdone_s", prefix="wdone",
                                         field_config=_fc([("id", IW)]), **gk)
        self.s_cm = create_gaxi_slave(title="cm_s", prefix="cm", field_config=_fc(
            [("data", DW), ("last", 1)]), **gk)
        self.s_rda = create_gaxi_slave(title="rda_s", prefix="rda", field_config=_fc(
            [("id", IW), ("last", 1)]), **gk)
        # The return entry's ready is the ring's room, which does not wait on
        # valid: mc_store_cam offers the entry only when it can be taken (the
        # GAXI slave's default raises ready after valid and would never see
        # one). The pacing on this side is the ring: its occupancy and the
        # return latency (_ret_lat).
        self.s_rda.set_ready_policy("always")
        self.set_profile("backtoback", "backtoback")

    def set_profile(self, drive: str, sink: str):
        """Delay profiles (GAXI_RANDOMIZER_CONFIGS): `drive` paces the record
        and write-data masters, `sink` the completion slave and the read return latency
        (RET_LATENCY plus four cycles per cycle of the profile's ready delay). The
        write-data drain stays ready: the DFI side takes a burst's data
        whenever its WR command is due."""
        for comp in (self.m_aw, self.m_wd, self.m_ar):
            comp.randomizer = FlexRandomizer(GAXI_RANDOMIZER_CONFIGS[drive]["master"])
        self.s_wdone.randomizer = FlexRandomizer(GAXI_RANDOMIZER_CONFIGS[sink]["slave"])
        self._ret_rand = FlexRandomizer(GAXI_RANDOMIZER_CONFIGS[sink]["slave"])
        self.s_cm.randomizer = FlexRandomizer(GAXI_RANDOMIZER_CONFIGS["backtoback"]["slave"])
        self.profile = (drive, sink)

    # ------------------------------------------------------------- stimulus
    def make_rec(self, dirn, bank, row, axi_id, left, victim=False) -> Rec:
        """A record of `left` bursts; its columns are free of every other
        record of its direction, bank and row that can still be in the store."""
        key = (dirn, bank, row)
        nxt = self._col_next.get(key, 0)
        if nxt + left > self.ncol:
            nxt = 0
        self._col_next[key] = nxt + left
        rec = Rec(dirn, bank % self.nb, row, nxt * self.stride, axi_id, left, victim)
        rec.bursts = [Burst(rec, k, rec.col + k * self.stride) for k in range(left)]
        return rec

    def _register(self, rec: Rec):
        """Scoreboard entry for a record about to be driven (push order)."""
        d = rec.dirn
        rec.n = self._nrec[d]
        self._nrec[d] += 1
        seqs = list(range(self._nburst[d], self._nburst[d] + rec.left))
        self._nburst[d] += rec.left
        fault = {"R": "order_rd", "W": "order_wr"}[d]
        if self.fault == fault and rec.left >= 2 and not self._fault_done:
            seqs.reverse()                    # FAULT: registered in reverse push order
            self._fault_done = True
        for b, s in zip(rec.bursts, seqs):
            b.seq = s
            k = (d, rec.bank, b.col)
            if any(o.rec.row == rec.row for o in self.outstanding.get(k, ())):
                raise RuntimeError(f"bench: column reused while outstanding: {k} row {rec.row:#x}")
            self.outstanding.setdefault(k, []).append(b)
        self.sent[d].append(rec)
        self.all_recs.append(rec)
        if d == "W":
            self.exp_wdone.append(rec.axi_id)

    async def _send_writes(self, recs: List[Rec]):
        for rec in recs:
            self._register(rec)
            self.w_data_q.extend(rec.bursts)
            self.w_stamp_q.extend(rec.bursts)
            await self.m_aw.send(self.m_aw.create_packet(
                bank=rec.bank, row=rec.row, col=rec.col, id=rec.axi_id, left=rec.left,
                first=1, last=1))

    async def _send_wdata(self, n_bursts: int):
        """Each write burst's data, in AW order, once its record is in. The
        beat carries the burst's push number and the beat index."""
        sent = 0
        while sent < n_bursts:
            while not self.w_data_q or self.w_data_q[0].rec.t_acc is None:
                await RisingEdge(self.dut.aclk)
                if self.errors:
                    return
            b = self.w_data_q.popleft()
            tag = b.rec.n * 1024 + b.k
            if self.fault == "data" and not self._fault_done and b.k == 0 and sent >= 4:
                tag ^= 1024                   # FAULT: the neighbour record's data
                self._fault_done = True
            for i in range(self.bw):
                await self.m_wd.send(self.m_wd.create_packet(
                    data=(tag << 8) | i, last=int(i == self.bw - 1)))
            sent += 1

    async def _send_reads(self, recs: List[Rec]):
        for rec in recs:
            self._register(rec)
            if self.store == "fifo":
                self.rd_admit_q.extend(rec.bursts)
            await self.m_ar.send(self.m_ar.create_packet(
                bank=rec.bank, row=rec.row, col=rec.col, id=rec.axi_id, left=rec.left,
                rlast=1))

    async def run_phase(self, name: str, recs: List[Rec], drive="backtoback",
                        sink="backtoback"):
        """Drive `recs` (writes and reads each in list order, the two
        directions concurrently), wait until every burst issued and every
        completion, drain and return arrived, then check the phase."""
        self.set_profile(drive, sink)
        wr = [r for r in recs if r.dirn == "W"]
        rd = [r for r in recs if r.dirn == "R"]
        nwb = sum(r.left for r in wr)
        nrb = sum(r.left for r in rd)
        c0 = self.cyc
        self.log.info(f"phase {name}: {len(wr)} write records / {nwb} bursts, "
                      f"{len(rd)} read records / {nrb} bursts, drive={drive} sink={sink}")
        tasks = [cocotb.start_soon(self._send_writes(wr)),
                 cocotb.start_soon(self._send_wdata(nwb)),
                 cocotb.start_soon(self._send_reads(rd))]
        limit = 4 * STARVE_BOUND + 400 * (nwb + nrb)
        while True:
            await RisingEdge(self.dut.aclk)
            done = (not self.outstanding and len(self.got_wdone) >= len(wr)
                    and len(self.cm_bursts) >= nwb and not self.ring
                    and len(self.cmd_wr) + len(self.cmd_rd) >= nwb + nrb)
            if done or self.errors:
                break
            if self.cyc - c0 > limit:
                self.err("starve", f"phase {name}: not finished after {limit} cycles: "
                                   f"{sum(map(len, self.outstanding.values()))} bursts not issued, "
                                   f"{len(self.got_wdone)}/{len(wr)} completions, "
                                   f"{len(self.cm_bursts)}/{nwb} bursts drained, ring {len(self.ring)}")
                break
        for t in tasks:
            if not t.done():
                t.cancel()
        if not self.errors or self.fault:
            await self.wait_clocks("aclk", 40)   # a late duplicate command would land here
        ncmd = len(self.cmds) - self.cmd_mark
        self._check_phase(name, nwb, nrb)
        self.counts["phases"] += 1
        self.log.info(f"phase {name}: done in {self.cyc - c0} cycles, {ncmd} commands")

    # --------------------------------------------------------------- monitor
    async def _monitor(self):
        d = self.dut
        fifo = self.store == "fifo"
        while True:
            await FallingEdge(d.aclk)
            await ReadOnly()
            if int(d.aresetn.value) == 0:
                continue
            self.cyc += 1
            cyc = self.cyc
            if int(d.aw_valid.value) and int(d.aw_ready.value):
                self._on_rec("W", int(d.aw_bank.value), int(d.aw_col.value))
            if int(d.ar_valid.value) and int(d.ar_ready.value):
                self._on_rec("R", int(d.ar_bank.value), int(d.ar_col.value))
            if int(d.wd_valid.value) and int(d.wd_ready.value) and int(d.wd_last.value):
                if self.w_stamp_q:
                    self.w_stamp_q.popleft().t_data = cyc
                else:
                    self.err("once", f"cycle {cyc}: a write data burst the bench did not drive")
            if int(d.rda_fire.value):
                if fifo:
                    self._on_admit(int(d.rda_ticket.value), int(d.rda_id.value))
                else:
                    self.rda_ids.append(int(d.rda_id.value))
                    self.ring.append([int(d.rda_ticket.value), cyc])
            if fifo and int(d.rd_iss_valid.value):
                tk = int(d.rd_iss_ticket.value)
                self.iss_tickets.append(tk)
                for e in self.ring:
                    if e[0] == tk and e[1] is None:
                        e[1] = cyc
                        break
                else:
                    self.err("once", f"cycle {cyc}: read issue notified ticket {tk}, which no "
                                     f"admitted burst holds")
            if int(d.wdone_valid.value) and int(d.wdone_ready.value):
                self._on_wdone(int(d.wdone_id.value))
            if int(d.cm_valid.value) and int(d.cm_ready.value):
                self._on_cm(int(d.cm_data.value), int(d.cm_last.value))
            if int(d.cmd_valid.value) and int(d.cmd_ready.value):
                self._on_cmd(cyc, d)
            # the read return: the oldest ticket's burst comes back
            # RET_LATENCY cycles after its read issued (ticket order)
            if (self.ring and self.ring[0][1] is not None
                    and cyc - self.ring[0][1] >= self._ret_lat
                    and not (self.fault == "starve" and self._view_cols >= 8)):
                self.ring.popleft()
                self.free_credit += 1
                self._ret_lat = RET_LATENCY + 4 * self._ret_rand.next()["ready_delay"]
            if cyc % 64 == 0:
                self._watchdog(cyc)

    def _on_rec(self, dirn, bank, col):
        if not self.sent[dirn]:
            self.err("once", f"cycle {self.cyc}: a {dirn} record handshake the bench did not drive")
            return
        rec = self.sent[dirn].popleft()
        if (rec.bank, rec.col) != (bank, col):
            self.err("once", f"cycle {self.cyc}: {dirn} record handshake (bank {bank}, col {col}) "
                             f"is not the next one driven (bank {rec.bank}, col {rec.col})")
        rec.t_acc = self.cyc

    def _on_admit(self, ticket, axi_id):
        if not self.rd_admit_q:
            self.err("once", f"cycle {self.cyc}: a return ticket taken with no read burst pushed")
            return
        b = self.rd_admit_q.popleft()
        b.ticket = ticket
        self.ring.append([ticket, None])
        if axi_id != b.rec.axi_id:
            self.err("once", f"cycle {self.cyc}: return ticket {ticket} carries id {axi_id}, the "
                             f"burst admitted is id {b.rec.axi_id}")

    def _on_wdone(self, axi_id):
        self.got_wdone.append(axi_id)
        self.counts["once_wdone"] += 1
        if self.store == "cam":
            # mc_store_cam: one completion per AW, in AW order
            self.counts["order_wdone"] += 1
            exp = self.exp_wdone.popleft() if self.exp_wdone else None
            if exp != axi_id:
                self.err("order", f"cycle {self.cyc}: write completion id {axi_id}, the next "
                                  f"record pushed has id {exp}")

    def _on_cm(self, data, last):
        self.cm_cur.append(data)
        if not last:
            return
        beats, self.cm_cur = self.cm_cur, []
        tags = {x >> 8 for x in beats}
        idx = [x & 0xFF for x in beats]
        if len(tags) != 1 or idx != list(range(self.bw)):
            self.err("once", f"cycle {self.cyc}: drained write burst is not one burst's "
                             f"{self.bw} beats in order: {[hex(x) for x in beats]}")
        self.cm_bursts.append(min(tags))

    def _on_cmd(self, cyc, d):
        op = int(d.cmd_op.value)
        bank = int(d.cmd_bank.value)
        self.counts["cmds"] += 1
        if op != OP_NOP:
            c = dict(cycle=cyc, op=op, bank=bank, row=None, col=None,
                     ap=int(d.cmd_ap.value))
            if op == OP_ACT:
                c["row"] = int(d.cmd_row.value)
                self.open_row[bank] = c["row"]
            if op in _RD_OPS + _WR_OPS:
                col = int(d.cmd_col.value)
                c["col"] = col
                self._view_cols += 1
                drop = dup = False
                if not self._fault_done and self._view_cols == 12:
                    drop = self.fault == "drop_cmd"     # FAULT: the monitor loses it
                    dup = self.fault == "dup_cmd"       # FAULT: the monitor sees it twice
                    self._fault_done = drop or dup
                if not drop:
                    c["row"] = self._on_col(cyc, "R" if op in _RD_OPS else "W", bank, col)
                    if dup:
                        self._on_col(cyc, "R" if op in _RD_OPS else "W", bank, col)
            if op == 8:
                self.counts["ref_cmds"] += 1
            self.cmds.append(c)
            if self.nbg > 1 and op in (OP_ACT, OP_PRE) + _RD_OPS + _WR_OPS:
                bg = int(d.cmd_bg.value)
                if self.fault == "bg" and not self._fault_done and self._view_cols >= 4:
                    bg ^= 1                              # FAULT: the monitor flips it
                    self._fault_done = True
                self.counts["bg_cmds"] += 1
                if bg != bank >> (self.bkw - self.bgw):
                    self.err("bg", f"cycle {cyc}: cmd_bg {bg} with cmd_bank {bank}: the bank "
                                   f"group is the bank's upper {self.bgw} bits")
        # DUAL_ISSUE row lane: a row command beside (or, at NOP, instead of) the main one
        for sig, lop in (("cmd2_act", OP_ACT), ("cmd2_pre", OP_PRE)):
            if int(getattr(d, sig).value):
                b2 = int(d.cmd2_bank.value)
                self.counts["lane_cmds"] += 1
                if op != OP_NOP and b2 == bank:
                    self.err("timing", f"cycle {cyc}: the row lane names bank {b2}, the bank of "
                                       f"the main command")
                row2 = int(d.cmd2_row.value) if lop == OP_ACT else None
                if lop == OP_ACT:
                    self.open_row[b2] = row2
                self.cmds.append(dict(cycle=cyc, op=lop, bank=b2, row=row2,
                                      col=None, ap=0, lane=1))

    def _on_col(self, cyc, dirn, bank, col):
        """A column command: the pushed burst it issues. Returns its row."""
        cands = self.outstanding.get((dirn, bank, col))
        if not cands:
            self.err("once", f"cycle {cyc}: {dirn} command bank {bank} col {col} names no "
                             f"outstanding pushed burst (never pushed, or issued twice)")
            return None
        # the burst of the row the bank's last ACT opened; when no pushed burst
        # is in that row the command is charged to the first candidate and the
        # timing checker reports the wrong row
        row = self.open_row.get(bank)
        b = next((x for x in cands if x.rec.row == row), cands[0])
        cands.remove(b)
        if not cands:
            del self.outstanding[(dirn, bank, col)]
        self.counts["once_bursts"] += 1
        rec = b.rec
        (self.cmd_rd if dirn == "R" else self.cmd_wr).append(b)
        # ---- starve: wait from the cycle the burst could first issue ----
        start = rec.t_acc if rec.t_acc is not None else cyc
        if b.t_data is not None:
            start = max(start, b.t_data)
        if b.k and rec.bursts[b.k - 1].t_iss is not None:
            start = max(start, rec.bursts[b.k - 1].t_iss)
        wait = cyc - start
        b.t_iss = cyc
        self.counts["starve_bursts"] += 1
        self.counts["starve_max"] = max(self.counts["starve_max"], wait)
        if rec.victim:
            self.counts["starve_victims"] += 1
            self.counts["starve_victim_max"] = max(self.counts["starve_victim_max"], wait)
        if wait > STARVE_BOUND:
            self.err("starve", f"cycle {cyc}: {dirn} burst bank {bank} row {rec.row:#x} col {col} "
                               f"id {rec.axi_id} waited {wait} cycles (bound {STARVE_BOUND})")
        # ---- order: what the store promises ----
        if self.store == "fifo":
            keys = [(dirn, "bank", bank)]
        elif dirn == "R":
            keys = [("R", "id", rec.axi_id)]
        else:
            keys = [("W", "rec", rec.n)]
        for key in keys:
            last = self.last_seq.get(key)
            if last is not None:
                self.counts["order_pairs"] += 1
                if b.seq < last:
                    self.err("order", f"cycle {cyc}: {dirn} burst #{b.seq} (bank {bank} col {col} "
                                      f"id {rec.axi_id}) issued after burst #{last} of the same "
                                      f"{key[1]} {key[2]}, pushed later")
            self.last_seq[key] = b.seq
        if self.store == "cam" and dirn == "W" and b.k == 0:
            # observation only: mc_store_cam does not promise the order of two
            # write records of one id
            k2 = (bank, rec.axi_id)
            prev = self.last_wr_rec_by_id.get(k2)
            if prev is not None:
                self.counts["order_wr_same_id_obs"] += 1
                if rec.n < prev:
                    self.counts["order_wr_same_id_inv"] += 1
            self.last_wr_rec_by_id[k2] = max(rec.n, prev if prev is not None else -1)
        return rec.row

    def _watchdog(self, cyc):
        """The starve bound applied to bursts that have not issued."""
        for b in (x for lst in self.outstanding.values() for x in lst):
            rec = b.rec
            if rec.t_acc is None:
                continue
            if rec.dirn == "W" and b.t_data is None:
                continue
            start = rec.t_acc
            if b.t_data is not None:
                start = max(start, b.t_data)
            if b.k:
                prev = rec.bursts[b.k - 1].t_iss
                if prev is None:
                    continue
                start = max(start, prev)
            if cyc - start > STARVE_BOUND:
                self.err("starve", f"cycle {cyc}: {rec.dirn} burst bank {rec.bank} row "
                                   f"{rec.row:#x} col {b.col} id {rec.axi_id} has waited "
                                   f"{cyc - start} cycles and has not issued (bound {STARVE_BOUND})")
                return

    async def _ring_driver(self):
        d = self.dut
        while True:
            await RisingEdge(d.aclk)
            if self.free_credit:
                self.free_credit -= 1
                d.ring_free_i.value = 1
            else:
                d.ring_free_i.value = 0

    # ----------------------------------------------------------- phase check
    def _check_phase(self, name, nwb, nrb):
        left = [x for lst in self.outstanding.values() for x in lst]
        for b in left[:8]:
            dirn, bank, col = b.rec.dirn, b.rec.bank, b.col
            self.err("once", f"phase {name}: {dirn} burst bank {bank} row {b.rec.row:#x} col {col} "
                             f"id {b.rec.axi_id} was pushed and never issued")
        # the drained write data follows the WR commands, burst for burst
        want = [b.rec.n * 1024 + b.k for b in self.cmd_wr]
        self.counts["once_wr_data"] += len(self.cm_bursts)
        if self.cm_bursts != want:
            i = next((i for i, (a, w) in enumerate(zip(self.cm_bursts, want)) if a != w),
                     min(len(self.cm_bursts), len(want)))
            self.err("once", f"phase {name}: drained write data does not follow the WR commands: "
                             f"{len(self.cm_bursts)} bursts drained, {len(want)} commands, first "
                             f"difference at burst {i}: drained "
                             f"{self.cm_bursts[i] if i < len(self.cm_bursts) else None}, the "
                             f"command names {want[i] if i < len(want) else None} (record * 1024 + burst)")
        # the read return follows the RD commands
        if self.store == "cam":
            want_r = [b.rec.axi_id for b in self.cmd_rd]
            got_r = self.rda_ids
            what = "return entry ids"
        else:
            want_r = [b.ticket for b in self.cmd_rd]
            got_r = self.iss_tickets
            what = "issue tickets"
        self.counts["once_rd_ret"] += len(got_r)
        if got_r != want_r:
            self.err("once", f"phase {name}: the read {what} do not follow the RD commands: "
                             f"{len(got_r)} seen, {len(want_r)} commands")
        if self.store == "fifo" and sorted(self.got_wdone) != sorted(self.exp_wdone):
            self.err("once", f"phase {name}: write completions {sorted(self.got_wdone)} are not "
                             f"one per record pushed {sorted(self.exp_wdone)}")
        if len(self.got_wdone) != len([r for r in self.all_recs if r.dirn == "W"]):
            self.err("once", f"phase {name}: {len(self.got_wdone)} write completions for "
                             f"{len([r for r in self.all_recs if r.dirn == 'W'])} records")
        self._check_timing(name)
        self.cmd_mark = len(self.cmds)
        self._reset_scoreboard()

    def _check_timing(self, name):
        ck = CmdStreamChecker(self.t_chk, num_banks=self.nb, label=f"{self.rock} {name}")
        v, stats = ck.check(self.cmds, since=self.cmd_mark)
        for r, n in stats.items():
            self.timing_stats[r] = self.timing_stats.get(r, 0) + n
        for x in v[:6]:
            self.err("timing", str(x))
        if len(v) > 6:
            self.err("timing", f"phase {name}: {len(v)} violations in all")

    # ----------------------------------------------------------------- final
    # timing rules every run must have evaluated (the traffic shapes open,
    # close and turn rows in both directions and a refresh interval passes)
    REQUIRED_RULES = ("col_on_closed", "col_on_wrong_row", "act_on_open",
                      "two_cmds_one_cycle", "tRCD", "tRP", "tRC", "tRRD", "tFAW",
                      "tCCD", "tWTR", "tRTW", "ref_with_open_bank", "tRFC")
    REQUIRED_COUNTS = ("once_bursts", "once_wr_data", "once_rd_ret", "once_wdone",
                       "order_pairs", "starve_bursts")

    def report(self):
        c = self.counts
        armed = " ".join(f"{r}={n}" for r, n in sorted(self.timing_stats.items()) if n)
        self.log.info(
            f"CHECKER COUNTS {self.rock} ({self.store} store, seed {self.seed}): "
            f"once: bursts={c['once_bursts']} wr_data={c['once_wr_data']} "
            f"rd_ret={c['once_rd_ret']} wdone={c['once_wdone']} | "
            f"order: pairs={c['order_pairs']} wdone={c['order_wdone']} "
            f"(cam same-id write records observed={c['order_wr_same_id_obs']} "
            f"inverted={c['order_wr_same_id_inv']}) | "
            f"starve: bursts={c['starve_bursts']} max_wait={c['starve_max']} "
            f"victims={c['starve_victims']} victim_max_wait={c['starve_victim_max']} "
            f"bound={STARVE_BOUND} | bg: cmds={c['bg_cmds']} | "
            f"stream: cmds={c['cmds']} lane={c['lane_cmds']} ref={c['ref_cmds']} "
            f"phases={c['phases']}")
        self.log.info(f"CHECKER COUNTS {self.rock} timing rules evaluated: {armed}")

    def finish(self):
        """Raise on any checker error, or on a checker that evaluated nothing."""
        self.report()
        c = self.counts
        vac = [k for k in self.REQUIRED_COUNTS if not c[k]]
        vac += [f"timing:{r}" for r in self.REQUIRED_RULES if not self.timing_stats.get(r)]
        if self.nbg > 1 and not c["bg_cmds"]:
            vac.append("bg_cmds")
        if self.lane_built and not c["lane_cmds"]:
            vac.append("lane_cmds")
        if self.store == "cam" and not c["order_wdone"]:
            vac.append("order_wdone")
        assert not self.errors, (
            f"{self.rock}: {len(self.errors)} checker errors; first 10:\n  "
            + "\n  ".join(f"[{k}] {m}" for k, m in self.errors[:10]))
        assert not vac, f"{self.rock}: VACUOUS: these checkers evaluated nothing: {vac}"


# ==========================================================================
# Traffic shapes: lists of records. Writes and reads keep their list order on
# their own channel; the two directions run concurrently.
# ==========================================================================
def shape_single_bank_same_row(tb, n):
    """One bank, one row, both directions, two ids."""
    out, i = [], 0
    while sum(r.left for r in out) < n:
        left = (1, 2, 1, 4)[i % 4]
        out.append(tb.make_rec("RW"[(i // 3) % 2], 2, 0x21, 1 + i % 2, left))
        i += 1
    return out


def shape_bank_interleave(tb, n):
    """Every bank in turn, one row per bank, both directions."""
    out, i = [], 0
    while sum(r.left for r in out) < n:
        bank = i % tb.nb
        out.append(tb.make_rec("RW"[(i // tb.nb) % 2], bank, 0x40 + bank, bank % 3, 1 + (i % 5 == 0)))
        i += 1
    return out


def shape_row_major(tb, n):
    """Two banks, the row moving every few records: row misses, closes."""
    out, i = [], 0
    while sum(r.left for r in out) < n:
        bank = (0, 5)[i % 2]
        out.append(tb.make_rec("RW"[(i // 7) % 2], bank, 0x100 + (i // 3) % 6, i % 4, 1 + i % 2))
        i += 1
    return out


def shape_random_mix(tb, n, rng):
    """Random bank / row / direction / id / record length."""
    out = []
    while sum(r.left for r in out) < n:
        bank = rng.randrange(tb.nb)
        out.append(tb.make_rec(rng.choice("RRW"), bank, 0x200 + rng.randrange(4),
                               rng.randrange(4), rng.choice((1, 1, 1, 2, 2, 4))))
    return out


def shape_hot_vs_victim(tb, n):
    """Saturation: a long same-row read stream of one id (bank 0), and
    victims of other ids behind it -- a read of another row of the same bank,
    a read and a write on other banks. Driven back to back; the victims'
    waits are reported apart (starve victims)."""
    out, i = [], 0
    while sum(r.left for r in out) < n:
        out.append(tb.make_rec("R", 0, 0x300, 1, 4))
        if i % 6 == 2:
            out.append(tb.make_rec("R", 0, 0x301 + (i // 6) % 3, 2, 1, victim=True))
            out.append(tb.make_rec("R", 3, 0x310, 3, 1, victim=True))
            out.append(tb.make_rec("W", 6, 0x320, 4, 1, victim=True))
        i += 1
    return out


async def run_bench(dut, rock: str):
    """The comprehensive run: every traffic shape, then random mixes with
    randomized pacing, one seed each. TEST_LEVEL sets the size."""
    level = level_scale()
    seed = int(os.environ.get("SEED", "1"))
    n, n_seeds = {"gate": (48, 1), "func": (160, 3), "full": (480, 8)}[level]
    tb = McStoreSchedPlanesTB(dut, rock, seed)
    await tb.setup_clocks_and_reset()
    tb.log.info(f"store+scheduler planes bench: {rock}, level {level}, seed {seed}, "
                f"{n} bursts per shape, {n_seeds} random-mix seeds, point {tb.pt['params']}, "
                f"timings {tb.pt['timings']}")
    await tb.run_phase("single_bank_same_row", shape_single_bank_same_row(tb, n))
    if not tb.errors:
        await tb.run_phase("bank_interleave", shape_bank_interleave(tb, n), drive="fast", sink="fast")
    if not tb.errors:
        await tb.run_phase("row_major", shape_row_major(tb, n), drive="constrained", sink="fast")
    if not tb.errors:
        await tb.run_phase("hot_vs_victim", shape_hot_vs_victim(tb, 2 * n))
    profiles = ("constrained", "backtoback", "burst_pause", "gaxi_stress", "gaxi_realistic",
                "fast", "gaxi_fine_grain", "high_throughput")
    for s in range(n_seeds):
        if tb.errors:
            break
        rng = random.Random(seed * 1000 + s)
        drive = profiles[s % len(profiles)]
        sink = ("fast", "constrained", "backtoback")[s % 3]
        await tb.run_phase(f"random_mix_seed{seed * 1000 + s}", shape_random_mix(tb, n, rng),
                           drive=drive, sink=sink)
    tb.finish()


async def run_fault(dut, rock: str, fault: str):
    """One mutation check, from reset: a clean phase that must report nothing,
    then the fault, which must be reported by the checker FAULTS names."""
    seed = int(os.environ.get("SEED", "1"))
    tb = McStoreSchedPlanesTB(dut, rock, seed)
    if fault.startswith("bg") and tb.nbg == 1:
        tb.log.info(f"FAULT {fault}: not applicable to {rock} (NUM_BG 1: no bank-group "
                    f"stand-in is built and the bg checker is off)")
        return
    await tb.setup_clocks_and_reset()
    rng = random.Random(seed)
    await tb.run_phase(f"clean_before_{fault}", shape_random_mix(tb, 64, rng),
                       drive="fast", sink="fast")
    assert not tb.errors, f"{rock}: the clean phase before {fault} reported: {tb.errors[:5]}"
    clean = dict(tb.counts)
    tb.fault = fault
    tb._fault_done = False
    if fault == "timing":
        # every spacing the plane is given, one cycle: it then issues what
        # the controller's real timings (the checker's) forbid
        tb._drive_config(**{k: 1 for k in ("tRCD", "tRP", "tRAS", "tRC", "tWR", "tRTP",
                                           "tFAW", "tRRD", "tWTR", "tRTW")})
        tb.dut.init_done_i.value = 1
    if fault == "bg_timing":
        tb._drive_config(tCCD_L=tb.pt["timings"]["tCCD"], tRRD_L=tb.pt["timings"]["tRRD"])
        tb.dut.init_done_i.value = 1
    await tb.wait_clocks("aclk", 4)
    recs = (shape_bank_interleave(tb, 96) if fault == "bg_timing"
            else shape_random_mix(tb, 96, rng))
    await tb.run_phase(f"fault_{fault}", recs)
    kinds = sorted({k for k, _ in tb.errors})
    first = next((m for k, m in tb.errors if k == FAULTS[fault]), None)
    tb.log.info(f"FAULT {fault} on {rock}: clean phase {clean['once_bursts']} bursts, 0 errors; "
                f"with the fault the checkers that reported: {kinds}; the {FAULTS[fault]} "
                f"checker's first report: {first}")
    assert FAULTS[fault] in kinds, (
        f"{rock}: fault {fault} was not caught by the {FAULTS[fault]} checker (reported: {kinds})")


def run_sim(test_file: str, rock: str, test_level: str, testcase: str,
            env: Optional[Dict[str, str]] = None,
            params: Optional[Dict[str, str]] = None, tag: str = ""):
    """The pytest side of a thin per-controller test: build the bench for
    `rock` and run `testcase` from `test_file` at `test_level`; `env` is
    passed to the simulation as given. `params` are bench parameters set on
    top of the controller's point; a build with any takes a `tag`, which names
    its build directory and log apart from the plain build's."""
    from cocotb_test.simulator import run
    from TBClasses.shared.filelist_utils import get_sources_from_filelist
    from TBClasses.shared.test_levels import level_env
    from TBClasses.shared.utilities import get_repo_root, sim_build_path
    from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

    tests_dir = os.path.abspath(os.path.dirname(test_file))
    module = os.path.splitext(os.path.basename(test_file))[0]
    log_dir = os.path.join(tests_dir, "logs")
    repo_root = get_repo_root()
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=FILELIST)
    name = f"{module}_{rock}_{test_level}" + (f"_{tag}" if tag else "")
    sim_build = sim_build_path(tests_dir, name)
    os.makedirs(log_dir, exist_ok=True)
    pt = POINTS[rock]
    params = {**{k: str(v) for k, v in pt["params"].items()}, **(params or {})}
    extra_env = {"DUT": TB_TOP, "LOG_PATH": os.path.join(log_dir, f"{name}.log"),
                 "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{name}.xml"),
                 **level_env(test_level), **(env or {})}
    run(python_search=[tests_dir, os.path.dirname(os.path.abspath(__file__))],
        verilog_sources=verilog_sources, includes=includes,
        toplevel=TB_TOP, module=module, testcase=testcase,
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", f"+define+{pt['define']}", "--assert",
                      FIELD_COMBO_VLT, "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
