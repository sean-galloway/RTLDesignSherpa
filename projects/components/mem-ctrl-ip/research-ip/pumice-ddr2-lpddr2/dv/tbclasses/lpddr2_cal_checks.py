# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""LPDDR2 DQ-calibration scenarios on a BANK_PICK top (pumice, granite).

memory-controllers BUG-015 (the maintenance grant waited on the calibrator's
own busy, so a calibration was never granted) and BUG-017 (CAL_CTRL.cal_start /
cal_abort acted on every write to their byte). Shared by
pumice ``test_pumice_lpddr2_dq_cal.py`` and granite
``test_granite_lpddr2_dq_cal.py``; both tops have the same core hierarchy under
``u_top.u_core`` and the same CAL_* register names (resolved by name).

The DFI slave model returns no data for an MRR, so a calibration ends with
cal_err set (MR32 readout timeout); cal_err is reported, not graded. What is
graded is that the calibration is granted and finishes (cal_done), the
maintenance-port contract, and host data.
"""

from __future__ import annotations

import random

import cocotb
from cocotb.triggers import RisingEdge

CAL_BOUND = 4000          # aclk cycles from cal_start to cal_done
T_MRR, T_READOUT = 8, 64  # CAL_TRAIN_TIMING
T_READOUT_LONG = 3000     # holds a calibration busy (no MRR data comes back)
ZQ_INTERVAL, T_ZQCS = 400, 40


class Geometry:
    def __init__(self, *, dram_beat: int, dfi_rate: int, bl: int,
                 num_banks: int, col_width: int) -> None:
        self.dram_beat, self.bl = dram_beat, bl
        self.num_banks, self.col_width = num_banks, col_width
        self.dw = dram_beat * dfi_rate
        self.beat_bytes = self.dw // 8

    def addr(self, rng: random.Random) -> int:
        # bank_lsb = COL_WIDTH (program_defaults): [burst offset | col | bank | row]
        col_burst = rng.randrange(0, 1 << self.col_width, self.bl)
        bank = rng.randrange(self.num_banks)
        row = rng.randrange(4)
        bkw = (self.num_banks - 1).bit_length()
        word = col_burst | (bank << self.col_width) | (row << (self.col_width + bkw))
        return (word * (self.dram_beat // 8)) & ~(self.beat_bytes - 1)


async def idle(dut, n: int) -> None:
    for _ in range(n):
        await RisingEdge(dut.aclk)


async def traffic(tb, geo: Geometry, fails: list, *, seed: int, n: int,
                  rounds: int = 1, width: int = 8) -> None:
    rng = random.Random(seed)
    addrs = list(dict.fromkeys(geo.addr(rng) for _ in range(n)))
    wr, rd = tb.axi_master_wr, tb.axi_master_rd

    async def _batch(coros):
        tasks = [cocotb.start_soon(c) for c in coros]
        return [await t for t in tasks]

    for r in range(rounds):
        wrote = {a: rng.getrandbits(geo.dw) for a in addrs}
        for i in range(0, len(addrs), width):
            grp = addrs[i:i + width]
            await _batch([wr.single_write(a, wrote[a], id=j) for j, a in enumerate(grp)])
        order = addrs[:]
        rng.shuffle(order)
        for i in range(0, len(order), width):
            grp = order[i:i + width]
            vals = await _batch([rd.single_read(a, id=j) for j, a in enumerate(grp)])
            for a, got in zip(grp, vals):
                if got != wrote[a]:
                    fails.append(f"round {r}: 0x{a:08X} wrote 0x{wrote[a]:X}, read 0x{got:X}")
                    tb.log.error(fails[-1])


class MaintPortWatch:
    """Per-cycle maintenance-port contract on the training plane's port:
    no grant without a request; no MRR granted while ZQ holds the bus
    (tZQCS); no ZQ granted once a calibration has issued its first MRR,
    until it ends (a ZQ granted while the calibration still waits for its
    FIRST grant is legal: nothing of it is on the bus yet)."""

    def __init__(self, dut, fails: list) -> None:
        core = dut.u_top.u_core
        self.req, self.gnt = core.w_trn_req, core.w_trn_grant
        tp = core.u_train_plane
        self.zq_gnt, self.lp_gnt = tp.w_zq_grant, tp.w_lp_grant
        self.zq_busy, self.lp_busy = tp.zq_busy_o, tp.w_lp_busy
        self.dut, self.fails = dut, fails
        self.grants = self.zq_grants = self.lp_grants = 0
        self._lp_issued = False
        self._stop = False

    def _bad(self, msg: str) -> None:
        if len(self.fails) < 20:
            self.fails.append(msg)
        self.dut._log.error(msg)

    async def run(self) -> None:
        cyc = 0
        while not self._stop:
            await RisingEdge(self.dut.aclk)
            cyc += 1
            if not int(self.lp_busy.value):
                self._lp_issued = False
            if not int(self.gnt.value):
                continue
            self.grants += 1
            if not int(self.req.value):
                self._bad(f"cycle {cyc}: maintenance grant with no request "
                          f"(a second command for one request)")
            if int(self.lp_gnt.value):
                self.lp_grants += 1
                self._lp_issued = True
                if int(self.zq_busy.value):
                    self._bad(f"cycle {cyc}: DQ-cal MRR granted while ZQ holds "
                              f"the bus (inside tZQCS)")
            if int(self.zq_gnt.value):
                self.zq_grants += 1
                if self._lp_issued:
                    self._bad(f"cycle {cyc}: ZQ granted inside a DQ calibration "
                              f"(after its first MRR)")

    def stop(self) -> None:
        self._stop = True


def _cal_done(dut) -> int:
    return int(dut.u_top.u_core.cal_done_o.value)


def _cal_busy(dut) -> int:
    return int(dut.u_top.u_core.u_train_plane.w_lp_busy.value)


async def start_cal(tb) -> None:
    """Start a calibration the way a bus host does: a byte-strobed write of
    CAL_CTRL with cal_start = 1 (the ZQ enables written back unchanged)."""
    cur = await tb.csr_read_register("CAL_CTRL")
    start = tb.field_value("CAL_CTRL", "cal_start", 1)
    abort = tb.field_value("CAL_CTRL", "cal_abort", 1)
    await tb.csr_write_register("CAL_CTRL", (cur & ~abort) | start)


async def calibrate(tb, dut, fails: list, tag: str, *,
                    byte_strobe: bool = False) -> bool:
    """Start a calibration and wait for cal_done. byte_strobe False writes
    cal_start alone (bit-masked, the BUG-015 cells); True writes CAL_CTRL
    as a bus host does (the BUG-017 cell)."""
    if byte_strobe:
        await start_cal(tb)
    else:
        await tb.csr_write_field("CAL_CTRL", "cal_start", 1)
    done_at = None
    for c in range(CAL_BOUND):
        await RisingEdge(dut.aclk)
        if _cal_done(dut):
            done_at = c
            break
    if done_at is None:
        fails.append(f"{tag}: cal_done never rose within {CAL_BOUND} aclk of cal_start")
        tb.log.error(fails[-1])
        await tb.csr_write_field("CAL_CTRL", "cal_abort", 1)   # let traffic finish
        return False
    st_busy = await tb.csr_read_field("CAL_STATUS", "cal_busy")
    st_done = await tb.csr_read_field("CAL_STATUS", "cal_done")
    st_err = await tb.csr_read_field("CAL_STATUS", "cal_err")
    tb.log.info(f"{tag}: cal_done after {done_at} aclk (busy={st_busy} "
                f"done={st_done} err={st_err})")
    if st_busy or not st_done:
        fails.append(f"{tag}: CAL_STATUS busy={st_busy} done={st_done} after cal_done")
    return True


async def _strobe_scenario(tb, dut, geo: Geometry, fails: list) -> None:
    """BUG-017: CAL_CTRL's command bits act on their written VALUE."""
    zq_en = tb.field_value("CAL_CTRL", "zq_en", 1)
    # (a) idle: a byte-strobed write of zq_en with cal_start 0 starts nothing
    await tb.csr_write_register("CAL_CTRL", 0)
    for _ in range(50):
        await RisingEdge(dut.aclk)
        if _cal_busy(dut):
            fails.append("a CAL_CTRL write with cal_start 0 started a calibration")
            break
    # (b) a byte-strobed write of cal_start 1 starts one, and it completes
    await calibrate(tb, dut, fails, "byte-strobed cal_start", byte_strobe=True)
    # (c) a running calibration survives a ZQ-enable write (cal_abort 0):
    #     hold it busy with a long readout (no MRR data comes back)
    await tb.csr_write_field("CAL_TRAIN_TIMING", "t_readout", T_READOUT_LONG)
    await start_cal(tb)
    for _ in range(CAL_BOUND):
        await RisingEdge(dut.aclk)
        if _cal_busy(dut) and int(dut.u_top.u_core.u_train_plane.w_lp_grant.value):
            break
    if not _cal_busy(dut):
        fails.append("(c) the calibration did not start")
    await tb.csr_write_register("CAL_CTRL", zq_en)     # zq_en 1, cal_* 0
    await idle(dut, 4)
    if not _cal_busy(dut):
        fails.append("a CAL_CTRL write with cal_abort 0 (zq_en 1) aborted the "
                     "running calibration")
    # (d) cal_abort 1 does abort it
    await tb.csr_write_register("CAL_CTRL", zq_en | tb.field_value("CAL_CTRL", "cal_abort", 1))
    await idle(dut, 4)
    if _cal_busy(dut):
        fails.append("a CAL_CTRL write with cal_abort 1 did not abort the calibration")
    for f in ("cal_start", "cal_abort"):
        if await tb.csr_read_field("CAL_CTRL", f):
            fails.append(f"CAL_CTRL.{f} reads 1 after the write (a command bit reads 0)")
    await tb.csr_write_register("CAL_CTRL", 0)
    await tb.csr_write_field("CAL_TRAIN_TIMING", "t_readout", T_READOUT)
    await traffic(tb, geo, fails, seed=41, n=32)


async def run_scenario(tb, dut, geo: Geometry, tt: str) -> list:
    """Run one cell on a top already brought up as LPDDR2 with AXI masters."""
    await tb.csr_write_field("CAL_TRAIN_TIMING", "t_mrr", T_MRR)
    await tb.csr_write_field("CAL_TRAIN_TIMING", "t_readout", T_READOUT)
    fails: list = []
    watch = MaintPortWatch(dut, fails)
    wt = cocotb.start_soon(watch.run())

    if tt == "cal_idle":
        await calibrate(tb, dut, fails, "idle")
        await traffic(tb, geo, fails, seed=11, n=48)
    elif tt == "cal_traffic":
        await traffic(tb, geo, fails, seed=21, n=32)          # rows open

        async def caller():
            await idle(dut, 200)
            await calibrate(tb, dut, fails, "under traffic")
        ct = cocotb.start_soon(caller())
        await traffic(tb, geo, fails, seed=22, n=96, rounds=2)
        await ct
        await calibrate(tb, dut, fails, "after traffic")
        await traffic(tb, geo, fails, seed=23, n=32)
    elif tt == "cal_zq":
        await tb.csr_write_field("CAL_ZQ_TIMING", "t_zqcs", T_ZQCS)
        await tb.csr_write_field("CAL_ZQ_TIMING", "t_zqcl", T_ZQCS * 2)
        await tb.csr_write_field("CAL_ZQ_INTERVAL", "VAL", ZQ_INTERVAL)
        await tb.csr_write_field("CAL_CTRL", "zq_en", 1)
        zq0 = await tb.csr_read_field("CAL_STATUS", "zqcs_total")
        n_cal = 0

        async def caller():
            nonlocal n_cal
            for k in range(6):
                await idle(dut, 150 + 97 * k)
                if await calibrate(tb, dut, fails, f"zq run {k}"):
                    n_cal += 1
        ct = cocotb.start_soon(caller())
        await traffic(tb, geo, fails, seed=31, n=96, rounds=3)
        await ct
        await traffic(tb, geo, fails, seed=32, n=32)
        zq1 = await tb.csr_read_field("CAL_STATUS", "zqcs_total")
        tb.log.info(f"zqcs_total {zq0} -> {zq1}; grants: maint={watch.grants} "
                    f"zq={watch.zq_grants} lp={watch.lp_grants}; cals={n_cal}")
        if zq1 - zq0 < 2:
            fails.append(f"ZQ did not run beside the calibrations: zqcs_total {zq0} -> {zq1}")
        # one MRR per calibration when MR32's readout times out (the model
        # returns no MRR data), two when it does not
        if not n_cal <= watch.lp_grants <= 2 * n_cal:
            fails.append(f"{watch.lp_grants} MRR grants for {n_cal} completed "
                         f"calibrations (expected 1..2 each)")
    elif tt == "cal_strobe":
        await _strobe_scenario(tb, dut, geo, fails)
    else:
        raise ValueError(f"Unknown TEST_TYPE: {tt}")

    await idle(dut, 20)
    watch.stop()
    await wt
    return fails
