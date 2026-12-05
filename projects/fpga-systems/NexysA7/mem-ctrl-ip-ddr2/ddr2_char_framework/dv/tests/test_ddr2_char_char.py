# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Sim regression for the pumice access-pattern characterization suite.

Runs the SAME host characterization engine (pumice_char) that the board CLI
(`pumice_master.py --char`) uses, over the DFI-loopback sim, through the real
UART bridge RTL. It exercises all three access-pattern families -- incremental,
row_major (page-hit), col_major (same-bank page thrash) and its bank-interleaved
variant -- and the perf read-back path (axi_bus_meter + axi_perf_latency_hist,
by name via the harness regmap).

SCOPE -- what this proves and what it cannot. The DFI loopback (DFISlavePHY +
MemoryModel, no a7ddrphy) does NOT model DDR2 page timing, so the families move
identical data in identical time here: this test validates the *mechanism*
(program every family -> run -> freeze -> read counters -> derive metrics ->
integrity) and that the records are well-formed. The *timing separation* between
the families (the page-management penalty, bank parallelism) only appears on the
board -- see project_ddr2_char_sim_equivalence. So the asserts here are
functional (integrity clean, counters self-consistent, every read txn counted),
not perf-ordering.

The bringup mirrors test_ddr2_char_uart.py (kept self-contained so that passing
suite is untouched).
"""

import os
import re
import sys

import pytest
import cocotb
from cocotb.triggers import ClockCycles
from cocotb._bridge import bridge
from cocotb_test.simulator import run

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist

from CocoTBFramework.components.dfi.dfi_signals import DFIVersion, MemoryType
from CocoTBFramework.components.dfi.dfi_slave_phy import DFISlavePHY
from CocoTBFramework.components.dfi.dfi_base import DFIBase
from CocoTBFramework.components.dfi.dram_state import (
    AddressMapping, DramStateModel, ViolationPolicy,
)
from CocoTBFramework.components.dfi.jedec_timings import builtin_timings
from CocoTBFramework.components.dfi.dfi_timing import (
    READ_REF_COMMAND, WRITE_REF_WRDATA_EN, DFITimingProfile,
)
from CocoTBFramework.components.shared.memory_model import MemoryModel

_REPO = os.environ["REPO_ROOT"]
_HOST = os.path.join(_REPO, "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/"
                            "build-perf/host")
_TBC = os.path.join(_REPO, "projects/fpga-systems/rtl/mem_char_framework/dv/tbclasses")
_BRIDGE = os.path.join(_REPO, "projects/components/utility-ip/converters/bin")
for _p in (_HOST, _TBC, _BRIDGE):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from TBClasses.harness.harness import UartSimHarness      # noqa: E402
import ddr2_char as dc                                  # noqa: E402
import pumice_char as pc                                # noqa: E402
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT  # noqa: E402  (not -Wno-MULTIDRIVEN)


# UART bit rate in system clocks. MEASURED floor is 4: 3 and 2 both FAIL
# (uart_rx samples at (CLKS_PER_BIT-1)/2, which leaves no margin below 4),
# while 16 and 4 both pass. Was 16.
# The win is modest -- 126s -> 99s on the smoke test, ~1.3x -- so these
# suites are NOT UART-bound and further baud tuning will not help.
# Passed to the RTL as UART_BAUD = FPGA_CLK_HZ / CLKS_PER_BIT so the RTL
# divisor and this constant cannot drift apart.
CLKS_PER_BIT   = int(os.environ.get("TEST_CLKS_PER_BIT", "4"))
# THE SIM RUNS THE BOARD'S CONFIGURATION BY DEFAULT. Every constant below is the
# value the Nexys A7 build actually reports at init:
#
#   [init] board: DDR2 v1 dfi_rate=2 gear=1 bl=4 row=13 bank=6
#                 axi=64b beat=32b dev=16b clk=75.00MHz
#
# It used to be 100 MHz with bl=8 / beat=8B / dev=8B, which is FOUR differences
# from the board at once, and that made every sim-vs-board comparison invalid
# without anyone having to make a mistake. JEDEC timings are specified in ns and
# converted to CYCLES, so a 100 MHz sim gives every timing 1.33x more cycles than
# the board -- longer gaps, more idle windows, different arbiter behaviour. That
# is not a smaller version of the board, it is a DIFFERENT DUT.
#
# It also defeated the env overrides meant to paper over it: the correct names are
# TEST_DRAM_BEAT_BYTES and TEST_DRAM_DEVICE_BYTES (BYTES), and runs were passing
# TEST_DRAM_BEAT=32 / TEST_DRAM_DEVICE_W=16, which nothing reads -- so two of
# three "corrections" were silently inert while the run looked configured.
#
# RULE: the DEFAULT is the board. An override is for deliberately studying a
# DIFFERENT geometry, never for restoring parity -- parity is not opt-in.
# See feedback_sim_match_fpga_exactly and pumice TASK-015.
FPGA_CLK_HZ    = int(os.environ.get("TEST_FPGA_CLK_HZ", "75000000"))
UART_BAUD      = FPGA_CLK_HZ // CLKS_PER_BIT
# THE SIMULATION CLOCK PERIOD IS DERIVED FROM FPGA_CLK_HZ, not hard-coded.
# UartSimHarness defaults to clk_period_ns=10 (100 MHz) and this suite never
# overrode it, so the sim really did run at 100 MHz while the board runs 75 --
# and FPGA_CLK_HZ=100e6 was CONSISTENT with that, just not with the board.
# Setting FPGA_CLK_HZ alone is worse than leaving it: it tells the RTL a
# frequency the TB is not driving (measured -- all 4 char tests fail that way).
# Deriving the period here means the two cannot disagree: change the frequency
# and the clock follows.
# QUANTISED TO WHOLE PICOSECONDS. 1e9/75e6 is 13.3333...ns, which cocotb refuses
# outright: "Unable to accurately represent 13.333333333333334(ns) with the
# simulator precision of 1e-12". Round to the nearest ps so the period is exactly
# representable; the residual frequency error is ~2.5e-5 (75.0019 MHz vs 75), far
# below anything a JEDEC timing in whole cycles can notice.
# AND DIVISIBLE BY THE DERIVED RATIOS. Representable is not enough: the TB
# derives a DFI clock at half the MC period (DFI_RATE=2), and 13333/2 = 6666.5 ps
# is not a whole picosecond either -- measured as
# "Unable to accurately represent 6.6665(ns)". Quantise to a multiple of 8 ps so
# /2, /4 and /8 derivations all land on whole picoseconds.
_PS_GRAIN      = 8
_CLK_PERIOD_PS = _PS_GRAIN * round(1e12 / FPGA_CLK_HZ / _PS_GRAIN)   # 13336 ps
CLK_PERIOD_NS  = _CLK_PERIOD_PS / 1000.0        # 13.333 ns, exact at 1 ps
CLK_ACTUAL_HZ  = round(1e12 / _CLK_PERIOD_PS)   # 75_001_875 -- report the truth
ROW_W, COL_W   = 13, 10
NUM_BANKS      = 8
# JEDEC burst length in device beats, FOLLOWING the build under test.
#
# History, because the stale version of this comment cost real time: 72a73fe2
# moved DDR2 to BL8 because BL8 is the only legal a7ddrphy burst at nphases=4
# (a BL4 read filled 4 of the fixed 8 de-interleave slots and left the rest
# stale). That reasoning applied to an nphases=4 board. The board has since
# moved to DFI_RATE=2 / BL4 (build-perf ddr2_char_top.sv: DFI_RATE=2,
# DRAM_BL=4), where a BL4 burst fills its slots exactly and the constraint
# does not apply -- but the constant stayed pinned at 8 with a comment still
# asserting "BL8 is what the board runs".
#
# Consequence: no test in this suite could reach the geometry silicon ships,
# and "the char sim does not reproduce pumice BUG-014 (was PUMICE-037)" was recorded as a property
# of the DEFECT when it was a property of the TEST. Worse, a wrapper asking
# for BL4 got a BL4 *RTL* build with the HOST still programming BL8 through
# set_dfi_phase(bl=...) and bank_lsb -- a configuration matching neither.
# Follows the RTL parameter the wrapper elaborated with (_run passes the
# same value as TEST_DRAM_BL). As a hard literal this silently pinned the
# HOST to BL8 while a BL4 build ran underneath it: set_dfi_phase(bl=...)
# and the host's bank_lsb both come from here, so a BL4 test programmed
# BL8 and was not the configuration it claimed to be.
DRAM_BL        = int(os.environ.get("TEST_DRAM_BL", "4"))          # board: bl=4
DFI_RATE        = int(os.environ.get("TEST_DFI_RATE", "2"))
DRAM_BEAT_BYTES = int(os.environ.get("TEST_DRAM_BEAT_BYTES", "4"))  # board: beat=32b
DRAM_DEVICE_BYTES = int(os.environ.get("TEST_DRAM_DEVICE_BYTES", "2"))  # board: dev=16b
# DFI beats per DRAM burst.
#
# TESTED TWICE AND REJECTED: BL/K, where K = beat_bytes/device_bytes.
#
# The BFM documents beats_per_burst as DFI beats per DRAM burst, defaulting to
# BL//2 "assuming the canonical K=2 PHY-to-DRAM ratio" with BL as the K=1
# override (dfi_base.py). The board is x16 under a 32-bit beat, so K=2, which
# makes BL/K look obviously correct.
#
# It is not. First attempt was CONFOUNDED -- it appeared to break both families
# tests, but that was the pumice ISSUE-012 (was PUMICE-040) board default (t_rddata_en 6 -> 1) leaking
# into the sim because _run pinned two of the three read-path knobs. With
# TEST_T_RDDATA_EN pinned and the confound gone, re-tested cleanly:
#
#     families      (default geometry, K=1, value UNCHANGED at 8)  PASSED
#     families_x16  (K=2, value changed 8 -> 4)                    FAILED
#     concurrent_gap_board (BL4, K=2, 4 -> 2)                      still xfail
#
# So the formula is wrong on its own merits: it breaks the one test whose value
# it changes and does not fix BL4 (pumice BUG-016 (was PUMICE-041)). Whatever the BFM means by
# beats_per_burst here, these tests want DRAM_BL. Do not re-derive it from K
# without first explaining why families_x16 passes at 8 and fails at 4.
# ---------------------------------------------------------------------------
# BOARD IS THE DEFAULT; OTHER CONFIGS ARE FIRST-CLASS BUT MUST BE VISIBLE.
#
# Running other geometries (BL, beat width, device width, clock) is WANTED --
# that is real coverage and pumice TASK-015 sweeps it deliberately. What must
# never happen is DIVERGENCE NOBODY NOTICED. Two distinct failures produced that,
# and only one of them is about deviation:
#
#   1. The defaults were not the board (100 MHz / bl8 / 8B beat / 8B device vs
#      75 MHz / bl4 / 4B / 2B). Fixed above: the defaults ARE the board now.
#   2. The overrides meant to correct it were MISSPELLED and therefore inert.
#      The real names take BYTES -- TEST_DRAM_BEAT_BYTES, TEST_DRAM_DEVICE_BYTES
#      -- and runs were passing TEST_DRAM_BEAT=32 / TEST_DRAM_DEVICE_W=16, which
#      nothing reads. The run LOOKED configured and silently was not.
#
# (2) is the dangerous one: a typo that errors costs a minute, a typo that is
# ignored costs months of invalid comparisons. So an unrecognised TEST_* knob is
# a HARD ERROR, and any deviation from the board is announced beside the results
# rather than forbidden.
BOARD_REFERENCE = {
    "FPGA_CLK_HZ":       75_000_000,   # clk=75.00MHz
    "DRAM_BL":           4,            # bl=4
    "DRAM_BEAT_BYTES":   4,            # beat=32b
    "DRAM_DEVICE_BYTES": 2,            # dev=16b
    "DFI_RATE":          2,            # dfi_rate=2
}

# The allowed TEST_* set is DERIVED FROM THIS FILE, not hand-listed. A
# hand-maintained whitelist rots: the first version of this guard missed the
# names the test itself passes into the simulator subprocess and failed all four
# char tests. Anything this module mentions is legitimate; a typo does not appear
# in the source and so is caught.
# Known-typo names appear as literals in the hints table below, so they would be
# re-admitted by the source scan -- subtract them explicitly.
_TYPO_NAMES = {
    "TEST_DRAM_BEAT", "TEST_DRAM_DEVICE_W", "TEST_DRAM_DEVICE_WIDTH",
    "TEST_CLK_MHZ", "TEST_CLK_HZ",
}
_KNOWN_TEST_ENV = (
    set(re.findall(r"TEST_[A-Z0-9_]+", open(__file__).read()))
    | {"TEST_LEVEL", "TEST_ALLOW_CONFIG_DEVIATION"}
) - _TYPO_NAMES

def _reject_unknown_test_env() -> None:
    """A misspelled knob must FAIL, never be silently ignored.

    The failure this exists for: runs were passing TEST_DRAM_BEAT=32 and
    TEST_DRAM_DEVICE_W=16, names nothing reads, so the run LOOKED configured and
    silently was not -- which is how a 100 MHz / bl8 sim got compared against a
    75 MHz / bl4 board. An ignored override costs months; an error costs a minute.
    """
    unknown = sorted(k for k in os.environ
                     if k.startswith("TEST_") and k not in _KNOWN_TEST_ENV)
    if not unknown:
        return
    hints = {
        "TEST_DRAM_BEAT":         "TEST_DRAM_BEAT" + "_BYTES (BYTES, not bits)",
        "TEST_DRAM_DEVICE_W":     "TEST_DRAM_DEVICE" + "_BYTES (BYTES, not bits)",
        "TEST_DRAM_DEVICE_WIDTH": "TEST_DRAM_DEVICE" + "_BYTES (BYTES, not bits)",
        "TEST_CLK_MHZ":           "TEST_FPGA" + "_CLK_HZ (Hz)",
        "TEST_CLK_HZ":            "TEST_FPGA" + "_CLK_HZ (Hz)",
    }
    lines = [f"  {k}" + (f"   -- did you mean {hints[k]}?" if k in hints else "")
             for k in unknown]
    raise AssertionError(
        "unrecognised TEST_* environment knob(s):\n" + "\n".join(lines) +
        "\n\nThis is an error, not a warning: an ignored override makes a run "
        "look configured while it is not. Recognised knobs:\n  " +
        "\n  ".join(sorted(_KNOWN_TEST_ENV)))

def _announce_config() -> None:
    """Print the EFFECTIVE config, and flag any deviation from the board.

    Other geometries are legitimate and expected; they simply must be legible in
    the log next to the numbers they produced.
    """
    actual = {
        "FPGA_CLK_HZ": FPGA_CLK_HZ, "DRAM_BL": DRAM_BL,
        "DRAM_BEAT_BYTES": DRAM_BEAT_BYTES,
        "DRAM_DEVICE_BYTES": DRAM_DEVICE_BYTES, "DFI_RATE": DFI_RATE,
    }
    delta = {k: (v, BOARD_REFERENCE[k]) for k, v in actual.items()
             if v != BOARD_REFERENCE[k]}
    cfg = " ".join(f"{k}={v}" for k, v in actual.items())
    cfg += (f" CLK_PERIOD_NS={CLK_PERIOD_NS:.3f}"
            f" CLK_ACTUAL_HZ={CLK_ACTUAL_HZ}")
    if not delta:
        print(f"[cfg] BOARD PARITY: {cfg}")
        return
    print("\n*** NON-BOARD CONFIGURATION -- not comparable to board numbers ***")
    for k, (got, want) in delta.items():
        print(f"      {k}: this run={got}  board={want}")
    print(f"[cfg] {cfg}\n")

_reject_unknown_test_env()
_announce_config()

BEATS_PER_BURST  = DRAM_BL


def _make_dfi_slave(dut):
    num_lines = NUM_BANKS * (1 << ROW_W) * (1 << COL_W)
    memory = MemoryModel(num_lines=num_lines, bytes_per_line=DRAM_DEVICE_BYTES,
                         log=dut._log)
    mapping = AddressMapping(num_ranks=1, num_banks=NUM_BANKS,
                             num_rows=1 << ROW_W, num_cols=1 << COL_W,
                             mapping="row|bank|col")
    base = DFIBase(dfi_version=DFIVersion.V2_1, memory_type=MemoryType.DDR2,
                   timings=builtin_timings("ddr2-650-mt47h64m16hr"),
                   mapping=mapping, beats_per_burst=BEATS_PER_BURST)
    # READ CAPTURE WINDOW (read_en_gated) -- the ONE deviation from the stock
    # "legacy" profile, and it is a physics fix, not a tuning knob.
    #
    # The default profile self-times reads off the RD command and IGNORES
    # dfi_rddata_en, presenting each word for exactly ONE cycle and popping it
    # from the pending queue whether or not the controller captured it
    # (dfi_slave_phy.py::_serve_reads). Measured here, that put the first
    # rddata_valid a full cycle BEFORE the controller had EVER asserted
    # dfi_rddata_en (probe: first_valid=712950 first_en=712960,
    # en_cycles_before=0) -- a device answering before it was asked.
    #
    # That waveform is bit-identical to the a7ddrphy READ PREAMBLE, where the
    # cycle before the capture window carries UNDRIVEN DQ (all-ones on the
    # board ILA) and MUST be discarded. The two cannot be told apart by any
    # controller-side gate, so a rejected preamble and a destroyed data word
    # look the same; the aligner correctly rejects it and this model loses a
    # real beat, which then shifts every later beat ("read engine did not
    # complete", 62 beats mismatched).
    #
    # Real silicon does not behave the way the stock profile does: a gated PHY
    # holds the word until the capture window opens (the early-return path does
    # not popleft), and the free-running a7ddrphy model holds its last DQ word
    # for the same reason. Gating here makes the loopback obey that, changing
    # NOTHING else -- read_ref and the JEDEC-CL latency stay exactly as the
    # legacy profile had them, so the families still move identical data in
    # identical time and this test's scope (mechanism, not PHY fidelity) is
    # unchanged. The rest of this framework already moved off the unphysical
    # zero-latency loopback (test_ddr2_char_uart.py, test_ddr2_char_macro.py's
    # DFI_PROFILE=a7ddrphy); this file was the last one left on it.
    timing = DFITimingProfile(
        name="char_gated",
        read_ref=READ_REF_COMMAND,   # as legacy
        read_latency=None,           # as legacy: JEDEC CL
        # CHAR_READ_EN_GATED=0 reverts to the stock ungated model. Kept as a
        # switch so 'gating broke this' is a measurement rather than a
        # guess -- at BL4 the aligner's enable window is ceil(BL/DFI_RATE)
        # = 2 cycles against BL8's 4, so a model that only presents data
        # INSIDE that window has half the slack to hit it.
        read_en_gated=(os.environ.get("CHAR_READ_EN_GATED", "1") != "0"),
        # pumice BUG-016 (was PUMICE-041) probe. DEFAULT 0 = unchanged, so no existing cell moves.
        #
        # The BFM models a short burst under-filling its DFI phases: the phases
        # the burst does NOT drive hold the PREVIOUS read's beats (stale), which
        # is what real a7ddrphy does. The stock profile instead presents ideal
        # all-phase data. This TB never set the flag, so BL4 has always been
        # modelled as if it filled every phase.
        #
        # Whether it APPLIES here is the open question and the reason this is a
        # switch rather than a default: the a7ddrphy_bl4 preset that sets this
        # flag documents BL4 at nphases=4, and this board is nphases=2. At
        # nphases=2 with words_per_beat=2 a BL4 burst is 4 device words =
        # exactly one full DFI cycle, which would under-fill nothing -- but the
        # field's own doc computes the occupied phases as BL/(2*words_per_beat)
        # = 1 of 2, which WOULD under-fill. The two readings disagree, so
        # measure instead of arguing.
        read_bl_anchored=(os.environ.get("CHAR_READ_BL_ANCHORED", "0") != "0"),
        write_ref=WRITE_REF_WRDATA_EN,  # as legacy
        write_latency=None,             # as legacy
    )
    # CHAR_A7_FREE="rd_lat,valid_lat,wr_lat" swaps in the a7ddrphy-faithful
    # free-running read model (data anchored to the RD command, valid = the
    # controller's rddata_en delayed): the board's PHY, not the gated loopback.
    # For board-tuple runs (TEST_T_RDDATA_EN / TEST_RDDATA_DELAY /
    # TEST_T_PHY_WRLAT / TEST_CMD_DELAY at the board values).
    _a7 = os.environ.get("CHAR_A7_FREE")
    if _a7:
        _rl, _vl, _wl = (int(x) for x in _a7.split(","))
        timing = DFITimingProfile.a7ddrphy_free_running(
            read_latency=_rl, read_valid_latency=_vl, write_latency=_wl)
    slave = DFISlavePHY(dut, dut.aclk, base=base, memory=memory,
                        timing=timing, dfi_phase_bytes=DRAM_BEAT_BYTES)
    slave.dram = DramStateModel(timings=base.timings, num_banks=NUM_BANKS,
                                policy=ViolationPolicy(hard=frozenset()))
    return slave, memory


async def _dfi_port_trace(dut, max_lines: int):
    """CHAR_DFI_TRACE=N: log the PHY-side DFI read signals cycle by cycle
    (raw per-phase buses, hex) on every cycle with a chip-select, a
    rddata_en or a rddata_valid, for the first N such cycles. For aligning
    the free-running a7ddrphy model (CHAR_A7_FREE) against the controller's
    rddata_en cadence (pumice BUG-033): a RD is cs_n low with ras_n=1,
    cas_n=0, we_n=1 in that phase."""
    n = 0
    cyc = 0
    cs_all = (1 << len(dut.phy_dfi_cs_n)) - 1
    while n < max_lines:
        await ClockCycles(dut.aclk, 1)
        cyc += 1
        cs = int(dut.phy_dfi_cs_n.value)
        en = int(dut.phy_dfi_rddata_en.value)
        vld = int(dut.phy_dfi_rddata_valid.value)
        ras = int(dut.phy_dfi_ras_n.value)
        cas = int(dut.phy_dfi_cas_n.value)
        # any command (chip select low in any phase: ACT/PRE/RD/WR/REF/MRS),
        # or a read enable or valid. CHAR_DFI_TRACE_COLONLY=1 keeps only column
        # commands (RD/WR) plus en/vld, for the read-alignment traces.
        col = ((~cs) & ras & (~cas)) & cs_all
        anycmd = (cs != cs_all)
        want = col if os.environ.get("CHAR_DFI_TRACE_COLONLY") == "1" else anycmd
        if want or en or vld:
            dut._log.info("DFITRACE %d cs_n=%x ras=%x cas=%x we=%x bank=%x addr=%x en=%x vld=%x rddata=%x",
                          cyc, cs, int(dut.phy_dfi_ras_n.value), int(dut.phy_dfi_cas_n.value),
                          int(dut.phy_dfi_we_n.value), int(dut.phy_dfi_bank.value),
                          int(dut.phy_dfi_address.value), en, vld, int(dut.phy_dfi_rddata.value))
            n += 1


async def _bringup(dut, *, init_complete_delay: int = 20, driver_cls=None):
    """Common transport bringup via the shared UartSimHarness; only the
    DFI backend BFM + init_complete are DDR2-specific and stay here.
    `driver_cls` (default dc.DDR2CharDriver) lets a cell use a driver
    subclass that changes what it programs -- a mutant, passed explicitly."""
    h = UartSimHarness(dut, clks_per_bit=CLKS_PER_BIT,
                       clk_period_ns=CLK_PERIOD_NS,
                       idle_inputs={"phy_dfi_init_complete": 0,
                                    "phy_dfi_ctrlupd_ack": 0,
                                    "phy_dfi_phyupd_req": 0,
                                    "phy_dfi_phyupd_type": 0})
    chan = await h.start()

    dfi_slave, memory = _make_dfi_slave(dut)
    if os.environ.get("CHAR_DFI_TRACE"):
        cocotb.start_soon(_dfi_port_trace(dut, int(os.environ["CHAR_DFI_TRACE"])))

    async def _assert_init_complete():
        await ClockCycles(dut.aclk, init_complete_delay)
        dut.phy_dfi_init_complete.value = 1
    cocotb.start_soon(_assert_init_complete())

    drv = (driver_cls or dc.DDR2CharDriver)(bridge=h.make_bridge())
    return drv, chan, dfi_slave, memory


class _CorruptReaderDriver(dc.DDR2CharDriver):
    """Programs ONE reader (gen `corrupt_gen`) with a wrong hash seed, so that
    reader -- and only that reader -- reads data it does not expect. From the
    reader's side that is exactly corrupted read data on generator > 0."""

    corrupt_gen = None          # set per cell; None = honest driver

    def program_rd_engine(self, gen: int = 0, **kw):
        if gen == self.corrupt_gen:
            kw = dict(kw, hash_seed0=kw.get("hash_seed0", 0) ^ 0x1)
        return super().program_rd_engine(gen=gen, **kw)


@cocotb.test(timeout_time=3000, timeout_unit="ms")
async def cocotb_test_char_multi_reader_integrity(dut):
    """memory-controllers ISSUE-013: a multi-generator cell must judge EVERY
    launched reader. The char hosts read RD_GEN0_BEATS_MISM only, so a cell
    whose reader 1 read wrong data reported ok=1 / mismatched=0 -- 4,186
    committed board rows (multigen, concurrent, mixed, windows, half_*) were
    judged on reader 0 alone.

    One writer + two readers through pumice_char.measure_concurrent, the same
    host code the board runs. Control: honest driver, must be clean (and
    moved bytes, so the check is not vacuous). Mutant: reader 1 programmed
    with a wrong hash seed -- must report ok=False with reader 1's beats in
    `mismatched`. The pre-fix host reports the mutant clean.
    """
    drv, chan, _dfi, _mem = await _bringup(dut, driver_cls=_CorruptReaderDriver)
    txn = int(os.environ.get("TEST_TXN", "16"))

    def prog():
        drv.soft_reset()
        drv.set_dfi_cmd_delay(int(os.environ.get("TEST_CMD_DELAY", "0")))
        drv.set_dfi_phase(rd_phase=int(os.environ.get("TEST_RD_PHASE", "0")),
                          wr_phase=int(os.environ.get("TEST_WR_PHASE", "0")),
                          gear_ratio=DFI_RATE.bit_length() - 1,
                          bl=DRAM_BL)
        out = {}
        for label, corrupt in (("control", None), ("reader1_corrupt", 1)):
            drv.corrupt_gen = corrupt
            sc = pc.Scenario(name=f"multi_reader_{label}",
                             family=pc.FAM_INCREMENTAL,
                             burst_len=8, txn_count=txn, gap=0)
            out[label] = pc.measure_concurrent(drv, sc, cfg=pc.CONFIGS["open_page"],
                                               n_wr=1, n_rd=2, timeout_s=120.0)
        drv.corrupt_gen = None
        return out

    recs = await bridge(prog)()
    for label, r in recs.items():
        dut._log.info("%s: ok=%s mismatched=%s n_rd=%s notes=%s",
                      label, r.ok, r.mismatched, r.n_rd_gen, r.notes)

    ctl, mut = recs["control"], recs["reader1_corrupt"]
    assert ctl.n_rd_gen == 2 and mut.n_rd_gen == 2, (
        f"cell did not run two readers (control {ctl.n_rd_gen}, mutant "
        f"{mut.n_rd_gen}) -- the build has fewer read generators")
    assert ctl.bytes_moved > 0, "control moved no bytes -- vacuous check"
    assert ctl.ok and ctl.mismatched == 0, (
        f"control cell not clean: ok={ctl.ok} mismatched={ctl.mismatched} "
        f"notes={ctl.notes}")
    assert mut.mismatched > 0, (
        f"reader 1 read wrong data but the cell reports mismatched="
        f"{mut.mismatched}: only reader 0 was checked (ISSUE-013). "
        f"notes={mut.notes}")
    assert not mut.ok, f"reader-1-corrupt cell reported ok: {mut.notes}"
    assert any("gen1:" in n for n in mut.notes), (
        f"failure not attributed to reader 1: {mut.notes}")


@cocotb.test(timeout_time=3000, timeout_unit="ms")
async def cocotb_test_char_families(dut):
    """Cross a few controller configs against a couple of access families;
    assert the mechanism + integrity. Exercises the paging-scheme switch
    (BANK_INTERLEAVE), the page policy (open_page) and the scheduling order
    CSR (inorder = SCHED_POLICY.order_mode), proving they
    round-trip clean over the loopback. Perf ordering is NOT asserted -- the
    loopback models no DDR2 page timing (see module docstring)."""
    drv, chan, _dfi, _mem = await _bringup(dut)
    # CHAR_TXN_SCALE multiplies the profile's txn counts (the board runs ~4000);
    # a rare board fault needs more than the default single pass to show.
    txn_scale = int(os.environ.get("CHAR_TXN_SCALE", "1"))

    # Pull the SAME run definition the board CLI uses (RUN_PROFILES["smoke"]);
    # the only difference from an FPGA run is txn_scale (sim=1 for speed, the
    # board uses ~1000). "smoke" crosses close_page/bank_interleave/open_page/inorder with
    # the incremental + col_major families -- enough to exercise the
    # config-apply CSR path (scheme switch + scheduler) and the perf read-back.
    profile = os.environ.get("TEST_CHAR_PROFILE", "smoke")

    def prog():
        drv.soft_reset()
        drv.set_dfi_cmd_delay(int(os.environ.get("TEST_CMD_DELAY", "0")))
        # set_dfi_phase writes the WHOLE DFI_PHASE word, so gear_ratio and bl
        # must be passed or they are clobbered rather than preserved.
        # gear_ratio = log2(active DFI rate): rate-2 => 1. Its CSR reset is 2
        # (the board's fixed 1:4), and pumice computes
        #     active_rate = (RATEW'(1) << gear_i),  RATEW = clog2(DFI_RATE)+1
        # so a stale gear_i=2 overflows the 2-bit shift to 0, every DFI phase
        # reads inactive, and dfi_wrdata_en is held low -- writes vanish with
        # B=OKAY and memory stays zero.
        drv.set_dfi_phase(rd_phase=int(os.environ.get("TEST_RD_PHASE", "0")),
                          wr_phase=int(os.environ.get("TEST_WR_PHASE", "0")),
                          gear_ratio=DFI_RATE.bit_length() - 1,
                          bl=DRAM_BL)
        # CHAR_NO_LEVEL=1 skips the a7ddrphy read-leveling sweep. In sim the
        # IDELAY/bitslip strobes are no-ops, so the sweep only re-tests one
        # (rden, rddata_delay, wrlat) alignment 256 times; with the free-running
        # PHY model (CHAR_A7_FREE) the alignment itself is what is being
        # calibrated, and the families' mismatch counts are the measurement.
        return pc.run_profile(drv, profile, txn_scale=txn_scale, base_addr=0x0,
                              do_leveling=(os.environ.get("CHAR_NO_LEVEL", "0") != "1"),
                              timeout_s=60 * txn_scale)

    recs = await bridge(prog)()
    # DRAM-model timing violations (all soft here: counted, not fatal). A
    # data-integrity pass can hide a JEDEC violation the model does not turn
    # into wrong data; the board does.
    dut._log.info("DRAM-model violations: %s",
                  _dfi.dram.policy.soft_violation_counts or "none")
    configs = sorted({r.config for r in recs})
    dut._log.info("\n%s", pc.format_table(recs))

    # Exact latency statistics (histogram EXACT_STATS) against the bins they
    # sit beside: same sample count, min in the lowest populated bin, max in
    # the highest, mean between them. A stat that drifted from the samples the
    # bins counted fails here; the bins alone could never show it.
    for r in recs:
        if r.rd_hist_total <= 0:
            continue
        lat = r.rd_lat
        assert lat is not None, f"{r.config}/{r.scenario.name}: no exact latency stats"
        assert lat.total == r.rd_hist_total, \
            f"{r.config}/{r.scenario.name}: stats total {lat.total} != {r.rd_hist_total}"
        used = [b for b, c in enumerate(r.rd_hist) if c]
        bin_of = lambda v: min(max(v.bit_length() - 1, 0), 15)
        assert bin_of(lat.min) == used[0] and bin_of(lat.max) == used[-1], \
            (f"{r.config}/{r.scenario.name}: min {lat.min} / max {lat.max} not in "
             f"bins {used[0]}..{used[-1]} ({list(r.rd_hist)})")
        assert lat.min <= lat.mean <= lat.max, \
            f"{r.config}/{r.scenario.name}: mean {lat.mean} outside [{lat.min}, {lat.max}]"

    # Optional raw-data dump (CHAR_DUMP=<path>) for eyeballing that the perf
    # counters are gathered properly: raw bus-meter buckets + the 16-bin
    # latency histogram per item. cocotb swallows the sim stdout, so this
    # writes to a file the caller can read. Inert unless CHAR_DUMP is set.
    _dump = os.environ.get("CHAR_DUMP")
    if _dump:
        with open(_dump, "w") as fh:
            for r in recs:
                sc = r.scenario
                fh.write(f"{r.config}/{sc.name}  ok={r.ok} mism={r.mismatched}"
                         f"  blen={sc.burst_len} txn={sc.txn_count}\n")
                fh.write(f"  WR cyc={r.wr_cycles:<6} "
                         f"[prod={r.wr_meter.prod} bp={r.wr_meter.bp} "
                         f"starv={r.wr_meter.starv} idle={r.wr_meter.idle}] "
                         f"util={r.wr_meter.util:.3f} bw={r.wr_bw_mb_s:.1f}\n")
                fh.write(f"  RD cyc={r.rd_cycles:<6} "
                         f"[prod={r.rd_meter.prod} bp={r.rd_meter.bp} "
                         f"starv={r.rd_meter.starv} idle={r.rd_meter.idle}] "
                         f"util={r.rd_meter.util:.3f} bw={r.rd_bw_mb_s:.1f} "
                         f"lat={r.rd_avg_latency_cyc:.1f}"
                         + (f" exact mean={r.rd_lat.mean:.2f} min={r.rd_lat.min}"
                            f" max={r.rd_lat.max}" if r.rd_lat else "")
                         + "\n")
                fh.write(f"  RD hist(total={r.rd_hist_total}) = "
                         f"{list(r.rd_hist)}\n")
                # Controller-side telemetry (PageStats delta over the phase).
                # This is the TASK-002 signal: bandwidth scores a config,
                # these say why it scored that. Printed as "no telemetry"
                # rather than zeros when absent -- a 0% hit rate and a failed
                # read must not look alike.
                # Stall-cause attribution (TASK-006). Printed with the TOTAL
                # so the exclusivity property is checkable by eye: the seven
                # buckets must sum to it, and a cause the RTL failed to
                # classify shows up as an inflated neighbour.
                sl = r.rd_stalls
                if sl is None:
                    fh.write("  RD stalls: no telemetry\n")
                else:
                    fh.write(f"  RD stalls: total={sl.total} "
                             + " ".join(f"{k}={v:.1%}" for k, v in
                                        sorted(sl.split().items(), key=lambda kv: -kv[1]))
                             + f"  dram_bound={sl.dram_bound:.1%}\n")
                for lbl, st in (("WR", r.wr_stats), ("RD", r.rd_stats)):
                    if st is None:
                        fh.write(f"  {lbl} page: no telemetry\n")
                        continue
                    hr = st.row_hit_rate
                    mf = st.miss_frac
                    fh.write(f"  {lbl} page: col_ops={st.col_ops} "
                             f"hit={'-' if hr is None else f'{hr:.1%}'} "
                             f"ACT={st.acts} (miss={st.miss} empty={st.empty} "
                             f"thrash={'-' if mf is None else f'{mf:.1%}'}) "
                             f"PRE={st.pres} REF={st.refs}\n")
        dut._log.info("wrote raw perf dump to %s", _dump)

    seen_cfgs = set()
    for r in recs:
        sc = r.scenario
        seen_cfgs.add(r.config)
        tag = f"{r.config}/{sc.name}"
        # Integrity: every (config, family) round-trips clean -- proves the
        # scheme/scheduler CSR writes took effect without corrupting the path.
        assert r.ok and r.mismatched == 0, f"{tag}: integrity failed -- {r.notes}"
        # Counters self-consistent: meter buckets accumulated, util in range.
        assert r.rd_meter.total > 0, f"{tag}: read meter never counted"
        assert r.wr_meter.total > 0, f"{tag}: write meter never counted"
        assert 0.0 <= r.rd_meter.util <= 1.0, f"{tag}: rd util out of range"
        assert 0.0 <= r.wr_meter.util <= 1.0, f"{tag}: wr util out of range"
        # Latency histogram counted exactly one entry per read command.
        # ONE histogram entry per read command. Scale by the reader count:
        # a concurrent profile programs n_rd engines, each issuing txn_count,
        # so the single-generator form under-counts by exactly that factor
        # (4 readers x 8 txn read as "32 != 8").
        expect_hist = sc.txn_count * max(r.n_rd_gen, 1)
        assert r.rd_hist_total == expect_hist, (
            f"{tag}: hist total {r.rd_hist_total} != txn {sc.txn_count} "
            f"x {r.n_rd_gen} reader(s) = {expect_hist}")
        # Derived bandwidth is finite/positive.
        assert r.rd_bw_mb_s > 0 and r.wr_bw_mb_s > 0, (
            f"{tag}: non-positive BW rd={r.rd_bw_mb_s} wr={r.wr_bw_mb_s}")

    assert seen_cfgs == set(configs), f"missing configs: {set(configs) - seen_cfgs}"
    # The (multi-config) summary + cross-config comparison run without error.
    lines = pc.summarize(recs)
    dut._log.info("summary:\n%s", "\n".join(lines))


# =============================================================================
# pytest wrapper
# =============================================================================
def _run(request, testcase: str, dfi_rate: int = 2, dram_beat_width: int = 32,
         dram_device_width: int = 16, dram_bl: int = None):
    # DEFAULTS ARE THE BOARD: 32b pumice beat over an x16 device at BL4
    # (dram_bl=None -> DRAM_BL, whose default is the board's 4). They used to be
    # beat=64 / device=64 / BL8 -- a geometry the board does not have -- so a test
    # that specified nothing got a DUT that does not exist in hardware.
    #
    # The comment below already named this as the reason the concurrent-gap defect
    # "did not reproduce in the char sim". The per-test override was added but the
    # DEFAULT was left non-board, so every test that did not opt in kept running
    # the wrong geometry. Defaults are what tests actually get.
    #
    # Other geometries are supported and wanted -- see
    # test_ddr2_char_char_concurrent_gap_board_bl8, which passes dram_bl=8 as a
    # deliberate one-variable control. They are just never the default.
    if dram_device_width == 0:
        dram_device_width = dram_beat_width
    # BL is per-test, not a module constant. The board runs BL4 and this suite
    # was pinned to BL8, so the one geometry the board actually uses could not
    # be reached from here -- which is why the concurrent-gap defect was called
    # "does not reproduce in the char sim".
    bl = DRAM_BL if dram_bl is None else int(dram_bl)
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "ddr2_char_uart_tb_top"
    filelist_path = ("projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/"
                     "ddr2_char_framework/dv/filelists/ddr2_char_uart_tb_top.f")
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=filelist_path)

    # sim_build named from the pytest node name -- already
    # <test_name>_<unique parameters> by repo convention, so unique per test by
    # construction. It was {testcase}_r{dfi_rate}, which gave the default and
    # x16 board-geometry builds ONE directory despite being different RTL.
    tag = request.node.name.replace("[", "_").replace("]", "").replace("-", "_")
    # CHAR_BUILD_TAG: a private build dir, so variants of one test run in parallel.
    if os.environ.get("CHAR_BUILD_TAG"):
        tag += "_" + os.environ["CHAR_BUILD_TAG"]
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)

    extra_env = {
        # DFI-loopback sim: zero-skew BFM -> the host programs' board-tuple
        # PHY-timing defaults (t_phy_wrlat=1 / rddata_delay=7) do not apply.
        "TEST_CHAR_PROFILE": os.environ.get("TEST_CHAR_PROFILE", "smoke"),
        "TEST_T_PHY_WRLAT": os.environ.get("TEST_T_PHY_WRLAT", "0"),
        "TEST_RDDATA_DELAY": os.environ.get("TEST_RDDATA_DELAY", "0"),
        # The sim harness runs cmd_delay 0 (prog() above). pumice_char's
        # ControllerConfig re-programs DFI_TUNING.cmd_delay on EVERY config
        # since 4fdbd72c7, from TEST_CMD_DELAY with the BOARD default of 1;
        # unpinned here, each config silently moved the sim to 1 and the
        # close-page reads lost their returns (families, concurrent_gap_board).
        # The perf runners pin it the same way.
        "TEST_CMD_DELAY": os.environ.get("TEST_CMD_DELAY", "0"),
        # PIN t_rddata_en TOO. These three are ONE tuple describing the read/
        # write path, and only two were pinned -- so when the BOARD default
        # moved 6 -> 1 (pumice ISSUE-012 (was PUMICE-040), a real board win) it silently changed this
        # sim's read capture window and broke both families tests. The failure
        # looked like it came from an unrelated edit in this file, and a
        # correct hypothesis about BEATS_PER_BURST got reverted chasing it.
        # Pin the whole tuple: a zero-skew loopback needs its own alignment,
        # independent of whatever the board has been tuned to.
        "TEST_T_RDDATA_EN": os.environ.get("TEST_T_RDDATA_EN", "6"),
        "DUT": dut_name,
        "COCOTB_LOG_LEVEL": "INFO",
        "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
        "TEST_DFI_RATE": str(dfi_rate),
        "TEST_DRAM_BEAT_BYTES": str(dram_beat_width // 8),
        "TEST_DRAM_DEVICE_BYTES": str(dram_device_width // 8),
        # The HOST also holds a burst length, and it is not decorative:
        # ddr2_char.BOARD_BURST_COLS = BOARD_DRAM_BL sets bank_lsb, because a
        # JEDEC burst spans exactly BL COLUMN units (the column address is
        # device-word granular). Leave the host at its BL4 default while the
        # RTL runs BL8 and the bank field lands INSIDE the burst's 8-column
        # span, striping every burst across banks -- which is the 2026-08-25
        # silicon signature this suite exists to reproduce, and exactly what
        # it reported here: "bank_interleave: 16 beats mismatched".
        # Pass-through knobs for the concurrent-gap repro. These must ride in
        # extra_env: cocotb_test hands the simulator THIS dict, so a shell
        # export alone is not guaranteed to reach the test.
        "TEST_GAPS": os.environ.get("TEST_GAPS", "0,8,13,15"),
        "TEST_TXN": os.environ.get("TEST_TXN", "64"),
        "CONCURRENT_DUMP": os.environ.get("CONCURRENT_DUMP", ""),
        "TEST_DRAM_BL": str(bl),
        # pumice BUG-033: TEST_FAST_RD=1 has pumice_char set
        # SCHED_POLICY.fast_rd_release on every config.
        "TEST_FAST_RD": os.environ.get("TEST_FAST_RD", "0"),
        # MR0 burst-length field must agree: A[2:0] 010 = BL4, 011 = BL8.
        "TEST_MR0": "0x0433" if bl == 8 else "0x0432",
    }
    compile_args = [
        "+define+USE_ASYNC_RESET",
        FIELD_COMBO_VLT, "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-WIDTH",
        "-Wno-CASEINCOMPLETE", "-Wno-SELRANGE", "-Wno-DECLFILENAME",
        "-Wno-UNUSEDSIGNAL", "-Wno-VARHIDDEN", "-Wno-IMPLICIT",
        "-Wno-CASEOVERLAP", "-Wno-MODDUP", "-Wno-PINMISSING",  # subtractive-slave optional status outputs (matches make lint LINT_WAIVERS)
    ]
    run(python_search=[tests_dir],
        verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module="test_ddr2_char_char",
        testcase=testcase,
        parameters={"UART_BAUD": str(UART_BAUD),
                    "FPGA_CLK_HZ": str(FPGA_CLK_HZ),
                    # CHAR_RESEARCH_CFG=1: the research configuration (the FPGA SKU is the default since 2026-11-08; memory-controllers
                    # MC-006): write/read combiners, the snarf forward and the
                    # narrow pack all off. Unset = the research configuration.
                    **({"WR_MERGE_EN": "1", "RD_MERGE_EN": "1", "HAS_SNARF": "1", "NARROW_EN": "1", "RUNTIME_PICK_MODES": "1"}
                       if os.environ.get("CHAR_RESEARCH_CFG", "0") == "1" else {}),
                    "DFI_RATE": str(dfi_rate),
                    "DRAM_BEAT_WIDTH": str(dram_beat_width),
                    "DRAM_DEVICE_WIDTH": str(dram_device_width),
                    # Explicit, not inherited: ddr2_char_uart_tb_top still
                    # defaults DRAM_BL=4, and a TB that does not pass an RTL
                    # parameter cannot track it when the RTL changes.
                    # `bl`, NOT the module-level DRAM_BL. DRAM_BL is read from
                    # the environment at IMPORT time, so it is whatever the shell
                    # had (default 8) and never the per-test dram_bl -- while
                    # line ~375 correctly pushes `bl` into extra_env for the
                    # cocotb/BFM side. The two disagreed, so a "BL4" cell built
                    # the RTL at BL8 and told the DRAM model BL4: the BFM
                    # returned one DFI word per read while the aligner waited
                    # for BL_WORDS=2, no read ever retired, and the cell failed
                    # with "hist total 8 != 64". That is pumice BUG-016 (was PUMICE-041), and it was
                    # a harness bug, not the BL4 read path.
                    "DRAM_BL": str(bl),
                    # DFI-WIRE command-history scoreboard. Off unless asked,
                    # because it is a $fatal scoreboard and a wrong window turns
                    # every cell red. Arm it with:
                    #   CMD_HISTORY_EN=1 HIST_T_RTW_CORE=20 ...
                    #
                    # This is the gate that TASK-007 needed and did not have:
                    # the scheduler-side checker binds upstream of CMD_DELAY,
                    # the CDC FIFO and the DFI path, so it reported ZERO tRTW
                    # violations while the board ILA showed four per capture.
                    # These windows watch the command stream where it leaves the
                    # FIFO, i.e. the spacing the DRAM actually sees.
                    **{k: os.environ[k] for k in
                       ("CMD_HISTORY_EN", "HIST_T_RFC_CORE",
                        "HIST_T_RTW_CORE", "HIST_T_WTR_CORE")
                       if int(os.environ.get(k, "0"))}},
        sim_build=sim_build, simulator="verilator",
        extra_env=extra_env, compile_args=compile_args,
        waves=bool(int(os.environ.get("WAVES", "0"))),
        # cocotb's verilator main only dumps when the RUNTIME --trace arg is
        # present; cocotb_test's waves=True adds only the compile-time flags,
        # and its Verilator runner forwards plus_args (not sim_args) to the
        # binary.
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")


@cocotb.test(timeout_time=6000, timeout_unit="ms")
async def cocotb_test_char_concurrent_gap(dut):
    """The pumice BUG-014 (was PUMICE-037) shape, driven by the REAL hardware engines.

    Everything about the stimulus here is the silicon datapath: the same
    axi4_master_wr_injector / axi4_master_rd_crc_check instances inside
    char_gen_unit, the same pumice_top, the same harness CSRs, programmed by
    the same host code (pumice_char.measure_concurrent) that runs on the board.
    Only the PHY + DRAM are modelled. Nothing here approximates a generator
    with an AXI sequence and a delay -- that approximation is what made the
    controller-level TB pass at rd_gap=15 while silicon failed: at the board
    geometry it issued ONE column command per transaction inside a single DRAM
    page, where the board issues eight and crosses a page every 2048 B.

    On silicon (75 MHz, BL4 x16, open_page, 1 writer + 1 reader, incremental):
        gap 0..12  clean
        gap >= 13  wrong data -- 13: 1547, 14: 1436, 15: 709 beats mismatched
    with the fixed timing derivation applied. Reader-alone is clean at every
    gap, so it needs the concurrent writer.
    """
    drv, chan, _dfi, _mem = await _bringup(dut)
    gaps = [int(x) for x in os.environ.get("TEST_GAPS", "0,8,13,15").split(",")]
    txn = int(os.environ.get("TEST_TXN", "64"))

    def prog():
        drv.soft_reset()
        drv.set_dfi_cmd_delay(int(os.environ.get("TEST_CMD_DELAY", "0")))
        drv.set_dfi_phase(rd_phase=int(os.environ.get("TEST_RD_PHASE", "0")),
                          wr_phase=int(os.environ.get("TEST_WR_PHASE", "0")),
                          gear_ratio=DFI_RATE.bit_length() - 1,
                          bl=DRAM_BL)
        out = []
        for gap in gaps:
            sc = pc.Scenario(name=f"concurrent_gap{gap}",
                             family=pc.FAM_INCREMENTAL,
                             burst_len=8, txn_count=txn, gap=gap)
            r = pc.measure_concurrent(drv, sc, cfg=pc.CONFIGS["open_page"],
                                      n_wr=1, n_rd=1, timeout_s=120.0)
            out.append((gap, r))
        return out

    recs = await bridge(prog)()

    # Results to a FILE, not just the log. cocotb output is swallowed on a
    # PASS, so a passing run leaves no evidence of what it actually ran -- and
    # a run that silently did not simulate (stale sim_build, a leftover
    # .sim_busy lock in the shared build dir) is indistinguishable from a
    # genuine clean result. Writing the per-gap numbers out makes "it passed"
    # checkable instead of trusted.
    dump = os.environ.get("CONCURRENT_DUMP")
    if dump:
        with open(dump, "w") as fh:
            fh.write(f"gaps={gaps} txn={txn} BL={DRAM_BL} "
                     f"rate={DFI_RATE} beat={DRAM_BEAT_BYTES}B "
                     f"dev={DRAM_DEVICE_BYTES}B\n")
            for gap, r in recs:
                fh.write(f"gap={gap} ok={r.ok} mismatched={r.mismatched} "
                         f"bytes={r.bytes_moved} notes={r.notes}\n")

    # A verdict needs a count behind it: a scenario that moved no read beats
    # would "pass" the mismatch check while proving nothing.
    bad = []
    for gap, r in recs:
        dut._log.info("gap %-3d ok=%s mismatched=%s notes=%s",
                      gap, r.ok, r.mismatched, r.notes)
        assert r.bytes_moved > 0, f"gap {gap}: no bytes moved -- vacuous check"
        if r.mismatched or not r.ok:
            bad.append((gap, r.mismatched, r.notes))
    assert not bad, ("concurrent gap defect reproduced: "
                     + "; ".join(f"gap{g}: {m} beats mismatched {n}"
                                 for g, m, n in bad))


def test_ddr2_char_char_multi_reader_integrity(request):
    """memory-controllers ISSUE-013 lock: reader 1 corrupt -> ok=0. Board
    geometry (the _run defaults)."""
    _run(request, "cocotb_test_char_multi_reader_integrity")


def test_ddr2_char_char_families(request):
    _run(request, "cocotb_test_char_families")


def test_ddr2_char_char_families_x16(request):
    # The BOARD's geometry: 32b pumice beat over an x16 device. The column
    # address is DEVICE-WORD granular (BYTE_OFFSET_WIDTH=clog2(DEVICE/8)), so a
    # BL4 burst spans BL(=4) column units and the legal minimum bank_lsb for
    # BANK_INTERLEAVE is 2 -- NOT BL*DEVICE/BEAT(=2)->lsb=1, which lands the
    # bank field inside the burst's column span and stripes every burst across
    # banks (the 2026-08-25 board signature: bank_interleave 32000/32000 beats
    # mismatched while device==beat sim passed). At device==beat the wrong and
    # right formulas coincide, which is exactly why the default-geometry
    # families test above cannot catch this class.
    _run(request, "cocotb_test_char_families", dfi_rate=2, dram_beat_width=32,
         dram_device_width=16)


def test_ddr2_char_char_concurrent_gap_board(request):
    """The board point exactly: DFI_RATE=2, 32b beat over x16, BL4.

    WAS xfail(strict) as "BL4 read path does not work in THIS sim". It was not
    the read path: the harness passed the per-test dram_bl to the BFM and MR0
    but built the RTL from a module-level DRAM_BL captured at import, so a
    "BL4" cell ran the controller at BL8 against a BL4 DRAM model. The BFM
    returned one DFI word per read while the aligner waited for BL_WORDS=2, so
    no read retired -- "hist total 8 != 64", 61/64 beats bad, at every gap
    including 0. One line (see _run). With the RTL actually built at BL4
    (DRAM_BL=4, BL_WORDS=1, RD_EN_CYC=1) this passes clean.
    """
    # The BOARD point exactly: DFI_RATE=2, 32b pumice beat over an x16 device,
    # and BL4 -- the burst length silicon runs. The x16 families test already
    # used the first three; BL was stuck at the module's 8, so no test in this
    # suite has ever run the geometry the board actually ships.
    _run(request, "cocotb_test_char_concurrent_gap", dfi_rate=2,
         dram_beat_width=32, dram_device_width=16, dram_bl=4)



def test_ddr2_char_char_concurrent_gap_board_bl8(request):
    """pumice BUG-016 (was PUMICE-041) CONTROL: the BL4 cell's twin, identical except dram_bl=8.

    Not a coverage cell -- a controlled comparison. concurrent_gap_board (BL4)
    fails and families_x16 (BL8) passes, but those differ in BOTH burst length
    AND scenario, so neither isolates BL. This shares the scenario, geometry,
    gaps and txn count with the failing cell and changes ONE variable.

    If this passes, BL is the whole difference and the BFM's per-RD column
    queuing is the place to look: at BL8 a burst spans two due_cycles
    (k//words_per_cycle for k=0..7 with words_per_cycle=4), at BL4 exactly one.
    If it ALSO fails, the fault is in the concurrent scenario rather than BL,
    and the 61/64-beat signature recorded for BL4 is not BL-specific at all.

    Deliberately NOT xfail: its verdict is the measurement.
    """
    _run(request, "cocotb_test_char_concurrent_gap", dfi_rate=2,
         dram_beat_width=32, dram_device_width=16, dram_bl=8)
