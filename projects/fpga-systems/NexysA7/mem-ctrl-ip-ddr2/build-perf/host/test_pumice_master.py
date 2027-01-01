#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Board-less unit tests for pumice_master.py.

Injects a mock UART bridge that models the harness register space plus a tiny
DDR2/a7ddrphy calibration device (a "good" write phase + a read-tap eye window;
CRC passes only when both are satisfied). This exercises the leveling data-eye
search, the simple write-then-read pass, and the full-characterization sweep
WITHOUT a board -- so the host orchestration logic is CI-checkable.

    pytest test_pumice_master.py -q
"""

import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(__file__))
import ddr2_char as dc
from ddr2_char import (DDR2CharDriver, HARNESS_CSR_BASE, HARNESS_REGMAP,
                       CHARGEN_APB_BASE, CHARGEN_REGMAP)
from TBClasses.harness.uart_register_map import UartRegisterMap
import pumice_master as pm


# --------------------------------------------------------------------------
# Mock device + bridge
# --------------------------------------------------------------------------
class MockDevice:
    """Models a7ddrphy READ calibration (A7 = read-leveling only): a read
    passes iff the read bitslip equals GOOD_BITSLIP and the read IDELAY tap
    sits inside [EYE_LO, EYE_HI]. Mirrors the corrected A7Leveling sweep
    (bitslip x IDELAY tap, dly_sel-bracketed strobes, no PHY_RST/wrphase)."""

    def __init__(self, good_bitslip=2, eye=(8, 22), has_eye=True):
        self.good_bitslip = good_bitslip
        self.eye_lo, self.eye_hi = eye
        self.has_eye = has_eye
        self.rdly_tap = 0
        self.bitslip = 0
        self.phy_addr = 0
        self.phy_wdata = 0

    def apply_phy(self, knob, val):
        if knob == dc.PHY_RDLY_DQ_RST:
            self.rdly_tap = 0
        elif knob == dc.PHY_RDLY_DQ_INC:
            self.rdly_tap += 1
        elif knob == dc.PHY_RDLY_DQ_BITSLIP_RST:
            self.bitslip = 0
        elif knob == dc.PHY_RDLY_DQ_BITSLIP:
            self.bitslip = (self.bitslip + 1) % 8
        # dly_sel / wrphase / rst / wdly bitslips are no-ops for this model

    def read_ok(self):
        if not self.has_eye:
            return False
        return (self.bitslip == self.good_bitslip
                and self.eye_lo <= self.rdly_tap <= self.eye_hi)


class MockBridge:
    """read(addr)->int / write(addr,val)->bool over an in-memory reg model,
    addressed entirely BY NAME via the same PeakRDL harness regmap the driver
    uses -- no hardcoded offsets. (self is the bridge; UartRegisterMap.addr()
    does no I/O, so it is safe to build during construction just to resolve
    absolute address -> register name.)"""

    def __init__(self, dev: MockDevice):
        self.dev = dev
        self.regs = {}                       # keyed by register NAME
        self._txn_count = {}                 # "<WR|RD>_GENn_BLEN_TXN" -> txn_count
        self._rm = UartRegisterMap(self, HARNESS_CSR_BASE,
                                   regmap_file=HARNESS_REGMAP)
        self._name = {self._rm.addr(rn): rn for rn in self._rm.registers}
        # The generators moved to their own block at CHARGEN_APB_BASE, so the
        # mock has to decode that window too or every staging write lands
        # nowhere and the model reports a clean run it never performed.
        self.ctrl_mem = {}
        self._cg = UartRegisterMap(self, CHARGEN_APB_BASE,
                                   regmap_file=CHARGEN_REGMAP)
        self._name.update({self._cg.addr(rn): rn for rn in self._cg.registers})

    def _reg(self, addr):
        return self._name.get(addr)

    def write(self, addr, val):
        name = self._reg(addr)
        if name is None:
            self.ctrl_mem[addr] = val              # the controller's own window
        else:
            self.regs[name] = val
        if name is not None and name.endswith("_BLEN_TXN"):
            # Stash txn_count so the rd-phase GO can answer OBS_HIST_TOTAL
            # with exactly what was programmed -- measure() 1:1-audits the
            # read histogram against it.
            try:
                lo, w = self._cg._field_lo_width(name, "TXN_COUNT")
                self._txn_count[name] = (val >> lo) & ((1 << w) - 1)
            except Exception:                  # noqa: BLE001
                pass
        if name == "PHY_CSR_ADDR":
            self.dev.phy_addr = val
        elif name == "PHY_CSR_WDATA":
            self.dev.phy_wdata = val
        elif name == "PHY_CSR_CTRL" and (val & 1):
            self.dev.apply_phy(self.dev.phy_addr, self.dev.phy_wdata)
        elif name == "GO":
            # Launch. Bits 7:0 are the write generators, 15:8 the readers; a
            # single write can start any subset, which is the behaviour the
            # model has to reproduce for a multi-generator run to mean anything.
            wr_mask = val & 0xFF
            rd_mask = (val >> 8) & 0xFF
            if wr_mask:
                self.regs["STATUS"] = self.regs.get("STATUS", 0) | (1 << 0)
                done = self.regs.get("DONE", 0) | wr_mask
                self.regs["DONE"] = done
                for g in range(8):
                    if wr_mask >> g & 1:
                        self.regs[f"WR_GEN{g}_STATUS"] = 0b011   # done, crc_valid
                        self.regs[f"WR_GEN{g}_EXPECTED_CRC"] = 0xABCD
            if rd_mask:
                self.regs["STATUS"] = self.regs.get("STATUS", 0) | (1 << 1)
                ok = self.dev.read_ok()
                self.regs["DONE"] = self.regs.get("DONE", 0) | (rd_mask << 8)
                self.regs["CRC_MATCH"] = 1 if ok else 0
                self.regs["ERRORS"] = 0 if ok else (rd_mask << 8)
                g0 = (rd_mask & -rd_mask).bit_length() - 1
                self.regs["OBS_HIST_TOTAL"] = self._txn_count.get(
                    f"RD_GEN{g0}_BLEN_TXN", self.regs.get("OBS_HIST_TOTAL", 0))
                for g in range(8):
                    if rd_mask >> g & 1:
                        self.regs[f"RD_GEN{g}_STATUS"] = 0b011 if ok else 0b111
                        self.regs[f"RD_GEN{g}_ACTUAL_CRC"] = 0xABCD if ok else 0xDEAD
                        self.regs[f"RD_GEN{g}_BEATS_MISM"] = 0 if ok else 4
        elif name == "CTRL":
            # start_wr / start_rd (bits 0/1) are RETIRED -- launch is GO above.
            if val & (1 << 2):                       # clear_stats
                self.regs["STATUS"] = 0
                self.regs["DONE"] = 0
                self.regs["ERRORS"] = 0
            if val & (1 << 4):                       # soft_reset
                self.regs["STATUS"] = 0
                self.regs["DONE"] = 0
                self.regs["ERRORS"] = 0
        return True

    def read(self, addr):
        name = self._reg(addr)
        if name == "BUILD_ID":
            return 0x4444_5232
        if name == "PHY_CSR_RDATA":
            return 0
        # timer window
        if name == "TIMER_STATUS":
            return 0b101                 # done + pass
        if name == "TIMER_CYCLES_LO":
            return 5000
        if name in ("TIMER_R_FIRST_LO", "TIMER_W_FIRST_LO"):
            return 10
        if name in ("TIMER_R_LAST_LO", "TIMER_W_LAST_LO"):
            return 5010
        # perf bus meters (util ~= 800/1000 = 80%)
        if name in ("OBS_RD_PROD", "OBS_WR_PROD"):
            return 800
        if name in ("OBS_RD_BP", "OBS_WR_BP"):
            return 100
        if name in ("OBS_RD_STARV", "OBS_WR_STARV",
                    "OBS_RD_IDLE", "OBS_WR_IDLE"):
            return 50
        if name == "OBS_HIST_COUNT":
            return self.regs.get("OBS_HIST_COUNT", 7)
        if name == "OBS_HIST_TOTAL":
            # Default models a busy histogram; the rd-phase GO rewrites it to
            # the programmed txn_count so measure()'s 1:1 audit can pass.
            return self.regs.get("OBS_HIST_TOTAL", 100)
        if name is None:
            # set_jedec_timings() reads the TIMINGS_* registers back
            return self.ctrl_mem.get(addr, 0)
        return self.regs.get(name, 0)


def _mk_driver(dev: MockDevice) -> DDR2CharDriver:
    """Build a DDR2CharDriver with the mock bridge (no serial port opened).

    Uses the real constructor via bridge injection, so this exercises the
    same by-name UartRegisterMap path as the silicon/sim flows.
    """
    return DDR2CharDriver(bridge=MockBridge(dev))


# --------------------------------------------------------------------------
# Tests
# --------------------------------------------------------------------------
def test_read_integrity_covers_every_launched_reader():
    """memory-controllers ISSUE-013: a run is judged over EVERY reader its
    read launch started. The driver used to read RD_GEN0_BEATS_MISM only, so
    reader 2 here (5 beats wrong, rresp error) left the run "clean"."""
    drv = _mk_driver(MockDevice())
    drv.num_gen = 4
    drv.go(rd_mask=0b0110)                        # readers 1 and 2
    r = drv.bridge.regs
    r["RD_GEN0_BEATS_MISM"] = 9                   # NOT launched: a stale count
    r["RD_GEN1_BEATS_MISM"], r["RD_GEN1_STATUS"] = 0, 0b011
    r["RD_GEN2_BEATS_MISM"], r["RD_GEN2_STATUS"] = 5, 0b1111   # data + rresp
    assert drv.launched_readers() == [1, 2]
    assert drv.beats_mismatched() == 5            # the sum over 1 and 2, not reader 0
    assert drv.beats_mismatched(0) == 9           # an explicit reader still works
    ri = drv.read_integrity()
    assert ri.mask == 0b0110 and ri.mismatched == 5 and not ri.ok
    assert ri.rresp_error_mask == 0b0100 and ri.data_error_mask == 0b0100
    assert any("gen2:5" in n for n in ri.notes())
    # A clean set of launched readers is ok, whatever the unlaunched one holds.
    r["RD_GEN2_BEATS_MISM"], r["RD_GEN2_STATUS"] = 0, 0b011
    assert drv.read_integrity().ok
    # A later single-reader launch narrows the set again (the mock's GO
    # model rewrites reader 0's count when it launches).
    drv.go(rd_mask=0b0001)
    assert drv.launched_readers() == [0]
    assert drv.beats_mismatched() == r["RD_GEN0_BEATS_MISM"]


def test_build_id_reads_back():
    drv = _mk_driver(MockDevice())
    assert drv.build_id() == 0x4444_5232


def test_leveling_finds_eye():
    dev = MockDevice(good_bitslip=2, eye=(9, 21))
    drv = _mk_driver(dev)
    res = pm.A7Leveling(drv, base_addr=0x0, txn_count=2, verbose=False).run()
    assert res.ok, res.notes
    assert res.bitslip == 2
    lo, hi = res.rd_window
    assert (lo, hi) == (9, 21)
    assert res.rd_tap == (9 + 21) // 2          # centred
    assert lo <= res.rd_tap <= hi


def test_leveling_fails_without_eye():
    dev = MockDevice(has_eye=False)
    drv = _mk_driver(dev)
    res = pm.A7Leveling(drv, base_addr=0x0, txn_count=4, verbose=False).run()
    assert not res.ok
    assert res.notes


def test_simple_passes_after_leveling():
    dev = MockDevice(good_bitslip=1, eye=(8, 22))
    drv = _mk_driver(dev)
    st = pm.SimpleTest(drv, base_addr=0x0)
    st.init(do_leveling=True)
    assert st.level is not None and st.level.ok
    r = st.run(burst_len=8, txn_count=16)
    assert r.ok
    assert r.mismatched == 0


def test_simple_fails_when_uncalibrated():
    # skip leveling on a device whose default (phase 0, tap 0) is outside the eye
    dev = MockDevice(good_bitslip=1, eye=(8, 22))
    drv = _mk_driver(dev)
    st = pm.SimpleTest(drv, base_addr=0x0)
    st.init(do_leveling=False)
    r = st.run()
    assert not r.ok                              # uncalibrated -> CRC mismatch


def test_full_characterization_sweep():
    dev = MockDevice(good_bitslip=1, eye=(8, 22))
    drv = _mk_driver(dev)
    fc = pm.FullCharacterization(drv, base_addr=0x0, txn_count=8)
    fc.init(do_leveling=True)
    pts = fc.run()
    assert len(pts) == len(fc.DEFAULT_GRID)
    assert all(p.ok for p in pts)                # calibrated -> every point passes
    assert all(p.cycles > 0 for p in pts)
    assert all(0.0 <= p.rd_util <= 1.0 for p in pts)
    assert all(len(p.rd_hist) == 16 for p in pts)


if __name__ == "__main__":
    sys.exit(pytest.main([__file__, "-q"]))


# --------------------------------------------------------------------------
# ensure_leveled -- the "never measure an unleveled PHY" policy
# --------------------------------------------------------------------------
class TestEnsureLeveled:
    def test_idempotent_returns_prior_result(self):
        """A driver already leveled this connection is not re-swept."""
        dev = MockDevice(good_bitslip=2, eye=(8, 22))
        drv = _mk_driver(dev)
        res = pm.A7Leveling(drv, verbose=False).run()
        assert res.ok
        again = pm.ensure_leveled(drv, verbose=False)
        assert again is res

    def test_restore_from_cache_and_verify(self, tmp_path):
        dev = MockDevice(good_bitslip=2, eye=(8, 22))
        drv = _mk_driver(dev)
        cache = tmp_path / "level_cache.json"
        pm.A7Leveling.save_level(
            str(cache), pm.LevelingResult(ok=True, bitslip=2, rd_tap=15,
                                          rd_window=(8, 22)))
        res = pm.ensure_leveled(drv, level_cache=str(cache), verbose=False)
        assert res.ok and res.bitslip == 2 and res.rd_tap == 15

    def test_hard_raises_when_no_eye(self, tmp_path):
        dev = MockDevice(has_eye=False)
        drv = _mk_driver(dev)
        with pytest.raises(RuntimeError, match=r"no \(bitslip, tap\) eye"):
            pm.ensure_leveled(drv, level_cache=str(tmp_path / "missing.json"),
                              hard=True, verbose=False)

    def test_run_matrix_auto_levels_mock_driver(self, tmp_path):
        """run_matrix on a PHY-capable driver levels first (hard-gated)."""
        import pumice_char as pc
        dev = MockDevice(good_bitslip=2, eye=(8, 22))
        drv = _mk_driver(dev)
        # Hermetic cache (nonexistent -> full sweep) + a pinned clock so the
        # mock never falls into the wall-clock meter measurement.
        drv.build_info = lambda: {"clk_hz": 75_000_000}
        recs = pc.run_matrix(drv, configs=[pc.CLOSE_PAGE], level="basic",
                             families=("incremental",), clk_mhz=75.0,
                             level_cache=str(tmp_path / "level_cache.json"))
        assert recs and all(r.ok for r in recs)
        assert getattr(drv, "_phy_leveled_result", None) is not None
