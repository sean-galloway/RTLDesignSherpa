# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway

"""Comprehensive top-level suite for the rearchitected pumice_top.

Ported from the old APB/FSM-era suite to the new interface (pumice_core +
PeakRDL CSR). Config is programmed BY NAME through the cpuif (PumiceTopCsrTB);
host traffic is driven ONLY through the AXI4 BFMs via AXI4Sequence + the shared
pumice_sequences builders; timing variety (backtoback / burst_pause /
slow_producer / constrained) comes from the AXI randomizer profiles, never from
hand-poked signals. Reads are checked against the sequence's expected payload,
which round-trips through the strict DFISlavePHY + golden MemoryModel. That
golden end-to-end check replaces the old FSM-internal divergence trackers (which
hooked u_command_scheduler / u_data_path hierarchy that no longer exists).

Geometry: AXI data width = DRAM_BEAT_WIDTH * DFI_RATE. One AXI burst
(BL/DFI_RATE beats) == one DRAM burst (BL beats).
"""

import os
import sys
import random

import cocotb
from cocotb.triggers import ClockCycles, RisingEdge

from cocotb_test.simulator import run
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.pumice_top_csr_tb import PumiceTopCsrTB  # noqa: E402
from CocoTBFramework.components.axi4.axi4_sequence import (  # noqa: E402
    AXI4Sequence, run_axi4_sequence_engine,
)
from tbclasses.pumice_sequences import (  # noqa: E402
    build_b2b_wr_rd_sequences, build_addr_pattern_sequences,
    build_random_sequences,
    build_patho_addresses,
)

# REG_LEVEL SELECTS THE DEPTH. This test grades on basic / medium / full, but
# the regression speaks GATE / FUNC / FULL, and the conftest stamp used to hand
# it `gate` and `func` -- neither of which is in the depth tables, so both fell
# to the `basic` default and a FUNC run was exactly as shallow as a GATE run.
# The `medium` tier was dead code that no run ever reached. This maps the
# regression's names onto the tables so the three levels are distinct.
_LEVEL = {"GATE": "gate", "BASIC": "gate",
          "FUNC": "func", "MEDIUM": "func",
          "FULL": "full"}.get(
    (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
     or "FUNC").upper(), "func")

_FILELIST = ("projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/"
             "dv/filelists/pumice_top_csr_tb_top.f")

# ---- geometry -------------------------------------------------------------
# Selected per TEST by the wrapper (see GEOMETRIES), not by a global env knob
# nobody sets. BL4-on-x16 is the BOARD's shape and BL8 is the historical sim
# point; both are now real pytest parameters so the board geometry actually
# runs instead of being merely "overridable" (pumice ISSUE-008 (was PUMICE-028)).
DFI_RATE   = int(os.environ.get("DFI_RATE", "2"))
DRAM_BEAT  = int(os.environ.get("DRAM_BEAT_WIDTH", "64"))
# Read DRAM_BL, which is what the wrapper actually exports. This used to read
# "BL" -- a name nothing ever set -- so the Python side believed BL=8 no matter
# what the RTL was built as. At the default that is harmless because both
# formulas agree; at the board point it silently computes 2 AXI beats per burst
# where the hardware has 1, which is exactly how a geometry "override" can be
# present and still never test anything. "BL" stays as a fallback for anyone
# who set it by hand.
BL         = int(os.environ.get("DRAM_BL", os.environ.get("BL", "8")))
# Device width. Defaults to the beat width (the historical sim point, where
# device == beat); the board's x16 part is 16.
DRAM_DEV_W = int(os.environ.get("DRAM_DEVICE_WIDTH", str(DRAM_BEAT)))
NUM_RANKS  = int(os.environ.get("NUM_RANKS", "1"))
NUM_BANKS, ROW_WIDTH, COL_WIDTH = 8, 14, 10
DW         = DRAM_BEAT * DFI_RATE                     # AXI data width
# AXI beats per DRAM burst = (BL x device bits) / core width -- the same
# formula test_pumice_core_dfi.py uses. The old `BL // DFI_RATE` happens to
# agree when device == beat, and is wrong the moment it does not.
BL_WORDS   = max(1, (BL * DRAM_DEV_W) // DW)
BASE       = 0x10000                                 # 64 KB-aligned base

# name -> (dfi_rate, dram_beat_width, dram_device_width, dram_bl)
GEOMETRIES = {
    "bl8":   (2, 64, 64, 8),   # historical sim point: one burst = 4 AXI beats
    "bl4x16": (2, 32, 16, 4),  # the Nexys A7 board: one burst = 1 AXI beat
    # MC-044: one burst = 2 AXI beats, the BL8 board build's beats per burst
    # (BL4 on a 32-bit device; BUG-037: the bench now models x16 too)
    "bl4x32": (2, 32, 32, 4),
}


def _geom_params(name):
    """RTL parameters + matching TEST env for one named geometry."""
    rate, beat, dev, bl = GEOMETRIES[name]
    return ({"DFI_RATE": str(rate), "DRAM_BEAT_WIDTH": str(beat),
             "DRAM_BL": str(bl), "DRAM_DEVICE_WIDTH": str(dev)},
            {"DRAM_DEVICE_WIDTH": str(dev)})


def _config_vector():
    """The covering-array vector this cell runs, or None outside the sweep."""
    idx = os.environ.get("CFG_INDEX")
    if idx is None:
        return None
    sys.path.insert(0, _DV_DIR) if _DV_DIR not in sys.path else None
    from tbclasses.pumice_config_array import covering_array
    return covering_array()[int(idx)]


# CSR home of each selector, by NAME -- offsets churn every respin.
_CFG_FIELD = {
    "policy_mode":    ("PAGE_POLICY_CFG", "policy_mode"),
    "tr_init":        ("PAGE_TIMEOUT_CFG", "tr_init"),
    "page_policy_or": ("REFRESH_TUNING", "page_policy_or"),
    "order_mode":     ("SCHED_POLICY", "order_mode"),
    "prio_sub":       ("SCHED_POLICY", "prio_sub"),
    "row_sel":        ("SCHED_POLICY", "row_sel"),
    "col_sel":        ("SCHED_POLICY", "col_sel"),
    "access_pref":    ("SCHED_POLICY", "access_pref"),
    "qos_en":         ("SCHED_POLICY", "qos_en"),
    "age_thresh":     ("SCHED_POLICY", "age_thresh"),
    "ref_mode":       ("REF_CTRL", "mode"),
    "postpone_limit": ("REF_CTRL", "postpone_limit"),
    "pullin_limit":   ("REF_CTRL", "pullin_limit"),
    "wr_high_wm":     ("SCHED_WR_WM", "wr_high_wm"),
    "wr_batch_max":   ("SCHED_WR_WM", "wr_batch_max"),
}


async def _apply_config_vector(tb):
    """Program one covering-array vector, and pin the read gap.

    Changing these between runs is integrity-safe by construction: a write and a
    read decode a given address identically under any of them, so the same data
    round-trips and only the TIMING changes. That is what lets one golden model
    serve every cell.
    """
    vec = _config_vector()
    if vec is None:
        return
    for name, val in sorted(vec.items()):
        reg, field = _CFG_FIELD[name]
        await tb.csr_write_field(reg, field, val)
    gap = os.environ.get("CFG_GAP")
    if gap is not None:
        tb.set_read_gap(int(gap))
    await ClockCycles(tb.dut.aclk, 64)
    tb.log.info(f"TASK-015 cell: idx={os.environ.get('CFG_INDEX')} "
                f"gap={gap} dir={os.environ.get('CFG_DIR')} vector={vec}")
    tb._cfg_telemetry_before = await tb.read_telemetry()


async def _config_cell_epilogue(tb):
    """Plane-2b invariants over the cell's window. No-op outside the sweep.

    The golden data check is the cell's primary oracle; this is the second one,
    and it is the reason a sweep can FAIL rather than merely run.
    """
    if _config_vector() is None:
        return
    import importlib.util as _ilu
    _sp = _ilu.spec_from_file_location(
        "pumice_telemetry_invariants",
        os.path.join(_DV_DIR, "tbclasses", "pumice_telemetry_invariants.py"))
    ti = _ilu.module_from_spec(_sp)
    _sp.loader.exec_module(ti)

    before = getattr(tb, "_cfg_telemetry_before", None)
    after = await tb.read_telemetry()
    if before is None:
        return
    d = {k: (after[k] - before[k]) & 0xFFFFFFFF for k in after}
    if d["PAGE_STATS_HIT"] == 0:
        raise AssertionError(
            f"config cell moved no column ops -- the cell ran no traffic, which "
            f"must not read as a pass: {d}")
    armed = ti.assert_clean(d, require=tuple(r.name for r in ti.RULES),
                            context=f"config cell {os.environ.get('CFG_INDEX')}")
    tb.log.info(f"TASK-015 cell PASS: {armed} invariants armed, 0 violations, "
                f"col_ops={d['PAGE_STATS_HIT']} ACT={d['SCHED_STATS_ACT']}")


async def _bringup(dut, *, mem_type="DDR2", page_policy=2, profile="backtoback",
                   t_refi=None):
    # Seed the global RNG so the AXI BFM timing randomizers are DETERMINISTIC
    # run-to-run (else "flaky" failures can't be reproduced from the SEED).
    random.seed(int(os.environ.get("SEED", "1")))
    tb = PumiceTopCsrTB(dut, dram_beat_width=DRAM_BEAT, dfi_rate=DFI_RATE,
                        dram_bl=BL, num_ranks=NUM_RANKS, num_banks=NUM_BANKS,
                        row_width=ROW_WIDTH, col_width=COL_WIDTH, mem_type=mem_type,
                        dram_device_width=DRAM_DEV_W)
    await tb.reset()
    tb.init_dfi_slave()
    # T_REFI from the environment when the caller did not pin one, so a test
    # can drive refreshes INTO its traffic instead of around it.
    if t_refi is None:
        t_refi = int(os.environ.get("T_REFI", "0x400"), 0)
    await tb.program_defaults(page_policy=page_policy, mem_type=mem_type, t_refi=t_refi)
    await tb.wait_for_init_done()
    # bready/rready are NOT tied high here: init_axi_masters() builds the
    # master BFMs, which own every signal on s_axi including the response
    # readies. Poking them first only creates a second driver (pumice TASK-023 (was PUMICE-014)).
    tb.init_axi_masters()
    tb.set_axi_timing_profile(profile)

    # TASK-015 plane 1. When the config sweep selects a cell, overwrite the mode
    # selectors with that covering-array vector and pin the read gap. Placed
    # AFTER init_axi_masters + set_axi_timing_profile on purpose: the gap lives
    # on the R-channel randomizer the profile installs, so setting it earlier
    # would either fail (no masters yet) or be overwritten by the profile.
    # Inert when CFG_INDEX is unset -- every existing test sees the bring-up it
    # always did.
    await _apply_config_vector(tb)

    # pumice BUG-008 (was PUMICE-012)/013: opt-in trackers. This is the MEANINGFUL place to
    # measure AXI utilization -- the masters here are real BFMs at the
    # 'backtoback' randomizer profile (zero inter-beat delay), so a low
    # utilization number reflects the DUT, not a lazy driver. (The core
    # TB hand-drives its stimulus and starves the bus by construction --
    # 91% starvation / 0% backpressure there measures the testbench.)
    if os.environ.get("PUMICE_TRACKERS", "0") == "1":
        from tbclasses.trackers import wire_trackers, wire_axi_channels
        wire_axi_channels(dut, prefix="s_axi_", log=tb.log, clk_signal="aclk")
        wire_trackers(dut, log=tb.log, num_banks=NUM_BANKS, scope_paths={
            "sched":   "u_top.u_core.u_sched.u_core.u_arbiter",
            "btmr":    "u_top.u_core.u_sched.u_core.u_bank_timers",
            "refr":    "u_top.u_core.u_sched.u_refresh",
            "pgpol":   "u_top.u_core.u_sched.u_page_policy",
            "init":    "u_top.u_core.u_sched.u_init",
            "camrd":   "u_top.u_core.u_ifc.u_rd_cam",
            "camwr":   "u_top.u_core.u_ifc.u_wr_cam",
            "dficmd":  "u_top.u_core.u_dfi.u_cmd",
            "wrbeat":  "u_top.u_core.u_dfi.u_wr",
            "rdalign": "u_top.u_core.u_dfi.u_rd",
        })
        tb.log.info(f"PUMICE_TRACKERS=1: trackers wired (axi profile={profile})")

    return tb


def _mask():
    return (1 << DW) - 1


async def _dq_collision_monitor(dut, stop, hits):
    """Flag every cycle where the controller drives WRITE data while a READ is
    still returning.

    This is the pumice BUG-014 (was PUMICE-037) mechanism, and the reason it never showed up in
    simulation before: DFI carries wrdata and rddata on SEPARATE buses, so the
    overlap is perfectly legal AT THE DFI BOUNDARY and only becomes destructive
    on the PHY's shared DQ pins, one plane below anything a DFI-level model
    represents. The board ILA (reports/ila_pumice037_wrdata_into_read.csv)
    caught 49 such cycles, with 80% of corrupted beats landing within 12 cycles
    of one and 51% of them reading back all-ones -- an undriven bus.

    The COLLISION cannot be simulated here. The OVERLAP can, exactly, because
    both enables are controller outputs. So this turns a defect that only
    reproduces on silicon into one a sim can fail on.

    Deliberately not an RTL assertion: this repo keeps properties out of the
    modules (they break some tools), so the check lives in the testbench.
    """
    while not stop[0]:
        await RisingEdge(dut.aclk)
        try:
            # TB-top net names, not the DUT port names: the DUT here is the
            # wrapper pumice_top_csr_tb_top, which wires pumice_top's dfi_*_o
            # ports to phy_dfi_* nets one level up.
            wen = int(dut.phy_dfi_wrdata_en.value)
            ren = int(dut.phy_dfi_rddata_en.value)
            rvl = int(dut.phy_dfi_rddata_valid.value)
        except (ValueError, AttributeError):
            continue          # X/Z during reset
        if wen and (ren or rvl):
            hits.append((cocotb.utils.get_sim_time("ns"), wen, ren, rvl))


def _golden_beat(tb, byte_addr):
    return int.from_bytes(bytes(tb.peek_memory(byte_addr, DW // 8)), "little")


async def _wr_rd_check(tb, wr_seq, rd_seq, *, drain=300):
    """Drive writes then reads (all via BFMs) and check against the golden
    MemoryModel using each transaction's OWN address from the sequence / BFM
    result (authoritative — no snoop race, robust to out-of-order multi-id read
    completion and repeated-address WAW patterns).

      WRITE path: golden[addr] == the LAST write the sequence issued to addr.
      READ  path: each read result's data == golden[its own addr]."""
    bpw = DW // 8
    await tb.run_writes(wr_seq, drain_cycles=drain)

    # expected golden = last write to each byte address (in-order commit => youngest)
    exp = {}
    for b in wr_seq.bursts:
        if not getattr(b, "is_write", True):
            continue
        for ki, val in enumerate(b.data):
            exp[b.addr + ki * bpw] = val & _mask()
    for byte_addr, val in exp.items():
        g = _golden_beat(tb, byte_addr)
        assert g == val, f"WRITE path: golden @ {byte_addr:#x} = {g:#x} != wrote {val:#x}"

    # reads: each result dict carries its own address; compare data vs golden
    rd_dicts = await tb.run_sequence(rd_seq)
    for d in rd_dicts:
        assert d.get("data") is not None, f"read @ {d.get('addr'):#x} returned no data ({d})"
        for ki, val in enumerate(d["data"]):
            byte_addr = d["addr"] + ki * bpw
            g = _golden_beat(tb, byte_addr)
            assert (val & _mask()) == g, \
                f"READ path: R @ {byte_addr:#x} = {val & _mask():#x} != golden {g:#x} (id={d.get('axid')})"



# ===========================================================================
# Partial-WSTRB writes
# ===========================================================================
# A masked byte must be PRESERVED, not zeroed. That is the whole contract:
# WSTRB=0 on a lane means "do not write this byte", and pumice turns it into
# DRAM DM=1 (pumice_dfi_wr_serializer: dfi_wrdata_mask_o = ~wd_strb_i). If a
# masked lane instead lands as 0x00, a read-modify-write anywhere above the
# controller silently corrupts the neighbouring bytes -- and no full-strobe
# test can see it, because every lane is written every time.
#
# Nothing here covered that: every existing sequence writes full strobes
# (AXI4Sequence.add_write hardcodes strb = all-ones). Partial strobes reach
# pumice in two ways that are NOT the generator's doing:
#   * a narrow host write (a CPU storing one word), and
#   * the 64->128 down-gear converter, which turns ONE 64-bit host beat into
#     one 128-bit core beat with half the lanes masked.
# The second is how the ddr2-char harness produces them.

_STRB_PATTERNS = [
    ("low_half",    lambda n: (1 << (n // 2)) - 1),          # 0x00FF @16B
    ("high_half",   lambda n: ((1 << (n // 2)) - 1) << (n // 2)),
    ("first_byte",  lambda n: 0x1),
    ("last_byte",   lambda n: 1 << (n - 1)),
    ("alternating", lambda n: int("01" * (n // 2), 2)),
    ("sparse",      lambda n: (1 << (n - 1)) | 0x1),
    ("none",        lambda n: 0x0),                          # legal: writes nothing
    ("all",         lambda n: (1 << n) - 1),                 # control
]


def _apply_strb(seq, mask):
    for b in seq.bursts:
        if getattr(b, "is_write", True):
            b.strb = mask


@cocotb.test(timeout_time=60, timeout_unit="ms")
async def cocotb_test_pumice_top_partial_strb(dut):
    """Masked bytes must survive a partial-strobe write untouched."""
    pattern = os.environ.get("STRB_PATTERN", "low_half")
    blen    = int(os.environ.get("BURST_LEN", "1"))
    nbytes  = DW // 8
    mask    = dict(_STRB_PATTERNS)[pattern](nbytes)

    tb = await _bringup(dut, mem_type="DDR2", page_policy=2)

    # 1. Preload with a known non-zero pattern, FULL strobes. If a later masked
    #    lane comes back as 0x00 we can tell it apart from "never written".
    pre, _, _ = build_b2b_wr_rd_sequences(
        n_bursts=1, burst_len=blen, base_addr=BASE, data_width=DW,
        payload_fn=lambda bi, ki: 0xA5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5 & _mask())
    await tb.run_writes(pre, drain_cycles=300)

    before = [bytes(tb.peek_memory(BASE + k * nbytes, nbytes)) for k in range(blen)]
    for k, b in enumerate(before):
        assert any(b), f"preload beat {k} never landed ({b.hex()}) -- test setup"

    # 2. Overwrite the SAME addresses with a partial strobe.
    wr, _, _ = build_b2b_wr_rd_sequences(
        n_bursts=1, burst_len=blen, base_addr=BASE, data_width=DW,
        payload_fn=lambda bi, ki: 0x5C5C5C5C5C5C5C5C5C5C5C5C5C5C5C5C & _mask())
    _apply_strb(wr, mask)
    await tb.run_writes(wr, drain_cycles=300)

    # 3. Byte-granular check: strobed lanes take the new value, masked lanes
    #    keep the old one.
    newv = (0x5C5C5C5C5C5C5C5C5C5C5C5C5C5C5C5C & _mask()).to_bytes(nbytes, "little")
    bad = []
    for k in range(blen):
        got = bytes(tb.peek_memory(BASE + k * nbytes, nbytes))
        for i in range(nbytes):
            want = newv[i] if (mask >> i) & 1 else before[k][i]
            if got[i] != want:
                bad.append((k, i, got[i], want, bool((mask >> i) & 1)))
    assert not bad, (
        f"strb={pattern}({mask:#06x}) blen={blen}: {len(bad)} byte(s) wrong in "
        f"MEMORY. First 6 (beat, byte, got, want, was_strobed): {bad[:6]}. "
        f"A masked byte that came back 0x00 means the strobe was dropped and "
        f"the lane was written with zero instead of left alone.")

    # 4. Now read the SAME bytes back over AXI. Step 3 checked the write path
    #    against the memory model; this checks the READ path returns what is
    #    actually in memory -- including the half-written words a partial
    #    strobe leaves behind, which is the case the read beat-budget has to
    #    frame correctly.
    rd = AXI4Sequence(name="partial_rd", data_width=DW)
    rd.add_read(BASE, blen)
    rd_dicts = await tb.run_sequence(rd)
    assert len(rd_dicts) == 1, f"expected 1 read burst, got {len(rd_dicts)}"
    got_beats = rd_dicts[0].get("data")
    assert got_beats is not None, f"read returned no data: {rd_dicts[0]}"
    assert len(got_beats) == blen, (
        f"read {len(got_beats)} beats, asked for {blen} -- the read path is "
        f"not framing a sub-DRAM-burst read to the requested length")
    rbad = []
    for k in range(blen):
        want = int.from_bytes(bytes(tb.peek_memory(BASE + k * nbytes, nbytes)),
                              "little")
        if (got_beats[k] & _mask()) != want:
            rbad.append((k, hex(got_beats[k] & _mask()), hex(want)))
    assert not rbad, (
        f"strb={pattern} blen={blen}: AXI read disagrees with memory at "
        f"beat(s) {rbad} -- write path was correct, read path is not")

    tb.log.info("PASS partial_strb %s (%#06x) blen=%d: %d bytes verified "
                "in memory AND through the AXI read path",
                pattern, mask, blen, blen * nbytes)




@cocotb.test(timeout_time=60, timeout_unit="ms")
async def cocotb_test_pumice_top_partial_rd(dut):
    """Sub-DRAM-burst READS at every length and every offset in the burst.

    A DRAM burst always returns BL_WORDS beats; the host may ask for fewer,
    and may start part-way in. pumice_rd_intake carries a per-sub beat budget
    so the surplus beats are consumed from the CAM and dropped instead of
    being pushed at the host. This is the suite for that budget: nothing else
    exercises "asked for 1, DRAM returned 4".

    Checks all three things that can go wrong independently:
      * BEAT COUNT   -- surplus beats leaking onto R (or beats going missing)
      * DATA         -- the wrong beats forwarded (an offset error)
      * COMPLETION   -- the burst framing/RLAST, caught as a hang or a
                        never-completing read
    """
    nbeats = int(os.environ.get("RD_BEATS", "1"))
    offset = int(os.environ.get("RD_OFFSET", "0"))
    nbytes = DW // 8
    # Keep the read inside ONE DRAM burst so each case is a pure partial read
    # rather than a split across two bursts (that is the burst_len sweep's job).
    if offset + nbeats > BL_WORDS:
        nbeats = BL_WORDS - offset
    if nbeats < 1:
        raise cocotb.result.TestSuccess(
            f"offset {offset} leaves no room in a {BL_WORDS}-beat burst")

    tb = await _bringup(dut, mem_type="DDR2", page_policy=2)

    # Fill one whole DRAM burst with per-beat-distinguishable data, so a beat
    # forwarded from the wrong position is caught by VALUE, not just by count.
    span = BL_WORDS
    pre, _, _ = build_b2b_wr_rd_sequences(
        n_bursts=1, burst_len=span, base_addr=BASE, data_width=DW,
        payload_fn=lambda bi, ki: (0xBEEF0000 + ki) & _mask())
    await tb.run_writes(pre, drain_cycles=300)

    # SEVERAL consecutive short reads, not one. A single short read cannot
    # detect surplus beats: the master stops collecting at RLAST, so beats the
    # DRAM returned beyond the request are simply never looked at. They leak
    # into the NEXT burst's data instead -- so the bug only becomes visible
    # once a second read follows. (Verified: with the beat budget disabled, a
    # single-burst version of this test passes clean.)
    N_RD = 4
    addr0 = BASE + offset * nbytes

    # COUNT R BEATS ON THE BUS. A data check alone cannot see surplus beats:
    # they carry the burst's own RID and arrive AFTER its RLAST, so the master
    # BFM discards them and every value still matches. The damage is a
    # PROTOCOL violation (beats past RLAST) plus R bandwidth burned fetching
    # data nobody asked for. Only a bus-level count exposes it -- verified by
    # mutation: with the beat budget disabled, the data checks all pass and
    # this counter is what fails.
    r_beats = 0

    async def _count_r():
        nonlocal r_beats
        while True:
            await RisingEdge(dut.aclk)
            try:
                if int(dut.s_axi_rvalid.value) and int(dut.s_axi_rready.value):
                    r_beats += 1
            except ValueError:
                pass
    counter = cocotb.start_soon(_count_r())
    rd = AXI4Sequence(name="sub_rd", data_width=DW)
    for i in range(N_RD):
        rd.add_read(addr0, nbeats, axid=i & 0x7)
    rd_dicts = await tb.run_sequence(rd)

    assert len(rd_dicts) == N_RD, (
        f"expected {N_RD} read bursts, got {len(rd_dicts)}")
    for bi, d in enumerate(rd_dicts):
        data = d.get("data")
        assert data is not None, f"read {bi} @ {addr0:#x} no data: {d}"
        assert len(data) == nbeats, (
            f"read {bi} @ {addr0:#x} asked for {nbeats} beat(s), got "
            f"{len(data)} -- a DRAM burst is {span} beats, so surplus beats "
            f"are leaking onto R")
        for k in range(nbeats):
            want = int.from_bytes(
                bytes(tb.peek_memory(addr0 + k * nbytes, nbytes)), "little")
            assert (data[k] & _mask()) == want, (
                f"read {bi} @ {addr0:#x} beat {k} = {data[k] & _mask():#x} "
                f"!= {want:#x} -- wrong beat forwarded (offset {offset}, "
                f"len {nbeats}); a surplus beat from the previous burst "
                f"shifts every following beat")
    await ClockCycles(dut.aclk, 200)      # let any surplus beats drain out
    counter.kill()
    assert r_beats == N_RD * nbeats, (
        f"{r_beats} R beats on the bus, expected {N_RD * nbeats} "
        f"({N_RD} bursts x {nbeats}). A DRAM burst returns {span} beats; the "
        f"beats past each request must be dropped inside the controller, not "
        f"driven onto R after RLAST.")
    tb.log.info("PASS partial_rd: %d x %d beat(s) at offset %d of a %d-beat "
                "DRAM burst, %d R beats on the bus (exact)",
                N_RD, nbeats, offset, span, r_beats)


# ============================================================================
# Dispatching cocotb test (TEST_TYPE env selects the scenario)
# ============================================================================
@cocotb.test(timeout_time=60, timeout_unit="ms")
async def cocotb_test_pumice_top(dut):
    test_type = os.environ.get("TEST_TYPE", "smoke")
    mem_type = os.environ.get("MEM_TYPE", "DDR2")
    level = os.environ.get("TEST_LEVEL", "basic").lower()
    seed = int(os.environ.get("SEED", "1"))
    rng = random.Random(seed)

    # REFRESH_TUNING.page_policy_or SOFTWARE encoding: 0=build default(OPEN),
    # 1=OPEN, 2=CLOSE, 3=reserved (was HYBRID -- retired). The old values here
    # predated the fab57682 encoding fix: "CLOSE" tests were writing 1 =
    # software-OPEN and the happy test 2 = software-CLOSE. Corrected to intent.
    if test_type in ("open_page_workload", "open_page_lpddr2",
                     "adapt_time_workload"):
        page_policy = 1        # OPEN (adapt_time planes its mode on top)
    else:
        page_policy = 2        # CLOSE

    # PAGE AXIS OVERRIDES. This suite pins page_policy=2 (CLOSE) for everything
    # except three named tests, so most of it -- gen_replica included -- has
    # NEVER run open page, and the mode-3/4/5 engine is reachable from exactly
    # one test. That is the config-coverage hole pumice TASK-015 is about, and
    # it is how BUG-003 stayed latent: the reset change flipped gen_replica from
    # always-auto-precharge to open-page-with-background-PRE, a path it had
    # never exercised.
    page_policy = int(os.environ.get("TEST_PAGE_POLICY", page_policy))
    _policy_mode = os.environ.get("TEST_POLICY_MODE")
    _tr_init     = os.environ.get("TEST_TR_INIT")

    tb = await _bringup(dut, mem_type=mem_type, page_policy=page_policy)

    if _policy_mode is not None:
        await tb.csr_write_field("PAGE_POLICY_CFG", "policy_mode",
                                 int(_policy_mode))
        if _tr_init is not None:
            await tb.csr_write_field("PAGE_TIMEOUT_CFG", "tr_init",
                                     int(_tr_init))
        dut._log.info("[cfg] page_policy=%d policy_mode=%s tr_init=%s",
                      page_policy, _policy_mode, _tr_init)

    if test_type == "adapt_time_workload":
        # adapt_time (mode 4) RETIRED 2026-09-27. The workload is KEPT and
        # re-pointed at fixed_open, because mode 4 was measured to BE
        # fixed_open(tr_min) -- so this is the same traffic against the policy
        # that actually shipped, rather than a scenario deleted along with a
        # mode. The name is left alone so the cell's history stays traceable.
        w = tb.csr_write_field
        await w("PAGE_POLICY_CFG", "policy_mode", 3)
        await w("PAGE_TIMEOUT_CFG", "tr_init", 24)

    def payload(bi, ki):
        return (rng.getrandbits(DW - 1) ^ ((bi << 8) | ki)) if False else \
               (((bi & 0xFFFF) << 16) | (ki & 0xFFFF))

    # ---- GATE ----
    if test_type in ("smoke", "smoke_lpddr2"):
        idv = await tb.csr_read_field("ID", "module_id")
        assert idv == 0xD2, f"ID.module_id {idv:#x} != 0xD2"
        assert int(dut.init_done_o.value) == 1
        if mem_type == "LPDDR2":
            # Verify the JEDEC LPDDR2 init programmed the expected mode registers
            # (decoded off the CA bus by the DFI slave). MR63=Reset, MR10=ZQ Init,
            # MR1=BL8/nWR3, MR2=RL3/WL1, MR3=DS 40ohm.
            mr = tb.dfi_slave.mode_regs
            expected = {63: 0x00, 10: 0xFF, 1: 0x23, 2: 0x01, 3: 0x02}
            for idx, val in expected.items():
                assert mr.get(idx) == val, \
                    f"LPDDR2 MR{idx} = {mr.get(idx)} != {val:#x} (decoded MRs: {mr})"
            tb.log.info(f"PASS smoke_lpddr2: init programmed MRs {mr}")
        tb.log.info(f"PASS smoke ({mem_type}): init_done + ID ok")
        return

    if test_type == "lp_mr_op_csr_sweep_lpddr2":
        # LP_MR1/2/3_OP CSRs must reach the LPDDR2 MRW stream. The values only
        # take effect on a (re-)init, so: verify defaults programmed at
        # bring-up, sweep the CSRs, force a restart, then re-check the decoded
        # MRs off the CA bus. Also exercises CTRL.init_force_restart end-to-end.
        mr = tb.dfi_slave.mode_regs
        for idx, val in ((1, 0x23), (2, 0x01), (3, 0x02)):
            assert mr.get(idx) == val, \
                f"pre-restart MR{idx} = {mr.get(idx)} != {val:#x} (decoded MRs: {mr})"
        await tb.csr_write_field("LP_MR1_OP", "VAL", 0x5A)
        await tb.csr_write_field("LP_MR2_OP", "VAL", 0xC3)
        await tb.csr_write_field("LP_MR3_OP", "VAL", 0x3C)
        await tb.csr_write_field("CTRL", "init_force_restart", 1)
        # init_done_o lags the restart by a cycle and wait_for_init_done only
        # polls for the rise -- wait for the fall first.
        for _ in range(1000):
            await RisingEdge(dut.aclk)
            if not int(dut.init_done_o.value):
                break
        assert not int(dut.init_done_o.value), "restart never dropped init_done"
        await tb.wait_for_init_done()
        mr = tb.dfi_slave.mode_regs
        for idx, val in ((1, 0x5A), (2, 0xC3), (3, 0x3C)):
            assert mr.get(idx) == val, \
                f"post-restart MR{idx} = {mr.get(idx)} != {val:#x} (decoded MRs: {mr})"
        tb.log.info("PASS lp_mr_op_csr_sweep_lpddr2: CSR OP values reached the MRW stream")
        return

    if test_type == "configure_via_csr":
        await tb.csr_write_field("REFRESH_TUNING", "page_policy_or", 0x2)
        await tb.csr_write_field("SCHED_POLICY", "order_mode", 0x1)
        rt = await tb.csr_read_field("REFRESH_TUNING", "page_policy_or")
        st = await tb.csr_read_field("SCHED_POLICY", "order_mode")
        assert rt == 0x2 and st == 0x1, f"readback rt={rt} st={st}"
        await tb.csr_write_field("SCHED_POLICY", "order_mode", 0x0)
        tb.log.info("PASS configure_via_csr: fields program+readback by name")
        return

    # ---- single write->read roundtrip ----
    if test_type in ("axi_write_smoke", "wr_rd_roundtrip"):
        wr, rd, exp = build_b2b_wr_rd_sequences(
            n_bursts=1, burst_len=BL_WORDS, base_addr=BASE, data_width=DW)
        if test_type == "axi_write_smoke":
            await tb.run_writes(wr)
            tb.log.info("PASS axi_write_smoke: write burst accepted+drained (BFM)")
            return
        await _wr_rd_check(tb, wr, rd)
        tb.log.info("PASS wr_rd_roundtrip: BFM write->read vs golden")
        return

    # ---- back-to-back multi-burst (stresses DQ pacing) ----
    if test_type in ("wr_rd_b2b_multi", "wr2rd_forward_burst"):
        n = {"gate": 8, "basic": 8, "func": 24, "medium": 24, "full": 48}.get(level, 8)
        wr, rd, exp = build_b2b_wr_rd_sequences(
            n_bursts=n, burst_len=BL_WORDS, base_addr=BASE, data_width=DW)
        await _wr_rd_check(tb, wr, rd)
        tb.log.info(f"PASS {test_type}: {n} back-to-back bursts (BFM) vs golden")
        return

    # ---- SEEDED RANDOM SOAK: the traffic nobody designed ------------------
    # Every other scenario in this file walks an axis on purpose, so between them
    # they reach the states somebody thought of. This one randomises burst order,
    # burst LENGTH, AXI ID, QoS and inter-burst delay all at once, which is what
    # puts several differently-IDed transactions in the read-reorder CAM while a
    # short write is being padded out to a whole DRAM burst behind a long one.
    #
    # The oracle is unchanged and exact: _wr_rd_check compares the golden
    # MemoryModel against each transaction's OWN address, so out-of-order read
    # completion across IDs is handled by construction. The builder places bursts
    # in distinct slots precisely so that stays true -- overlapping random writes
    # would make the expected data depend on an ordering AXI does not guarantee
    # between different IDs, and a real reorder bug would then be
    # indistinguishable from the test not knowing the answer.
    #
    # SEEDED from the suite's own SEED, so a failure replays
    # (project_seed_rerun_masks_failures).
    if test_type == "random_soak":
        n = {"gate": 16, "basic": 16, "func": 64, "medium": 64,
             "full": 256}.get(level, 16)
        seed = int(os.environ.get("SEED", "0"))
        wr, rd, exp = build_random_sequences(
            n_bursts=n, base_addr=BASE, data_width=DW, seed=seed,
            max_burst_len=16, n_ids=8, max_delay=8)
        await _wr_rd_check(tb, wr, rd, drain=600)
        lens = sorted({len(e) for e in exp})
        tb.log.info("PASS random_soak: %d random bursts, seed=%d, "
                    "burst lengths present=%s, 8 ids, randomised QoS+delay",
                    n, seed, lens)
        # A soak that happened to draw one length, or one id, proves much less
        # than its name suggests -- so say what it actually drew, and fail if the
        # randomisation collapsed.
        assert len(lens) >= min(4, n), (
            f"random_soak drew only {len(lens)} distinct burst lengths from "
            f"{n} bursts ({lens}) -- the randomisation is not varying, so this "
            f"is a back-to-back test wearing a soak's name.")
        return

    # ---- burst-length coverage: EVERY legal AxLEN must work ----
    # A DRAM burst is BL_WORDS AXI beats. A host burst may be ANY legal AxLEN,
    # including shorter than that: pumice_wr_splitter pads the write out to a
    # whole DRAM burst with zero-strobe filler beats (strb=0 -> DM=1, the device
    # writes nothing) and pumice_rd_intake forwards only the beats the host
    # actually asked for out of the full burst the DRAM returns.
    #
    # This is the end-to-end proof of that: golden-memory check on the WRITE
    # side catches a filler beat that wrongly wrote (it would clobber the
    # neighbouring words), and the READ side catches surplus/short R framing.
    # Unit tests on the splitter cannot see either failure mode.
    if test_type == "burst_len":
        blen = int(os.environ.get("BURST_LEN", "1"))
        n = {"gate": 4, "basic": 4, "func": 8, "medium": 8, "full": 16}.get(level, 4)
        wr, rd, exp = build_b2b_wr_rd_sequences(
            n_bursts=n, burst_len=blen, base_addr=BASE, data_width=DW)
        await _wr_rd_check(tb, wr, rd)
        tb.log.info("PASS burst_len=%d: %d bursts write+read vs golden "
                    "(DRAM burst = %d beats)", blen, n, BL_WORDS)
        return

    # ---- write+read each bank ----
    # ---- concurrent read + write, reader paced (pumice BUG-014 (was PUMICE-037)) ----------------
    if test_type == "concurrent_rw":
        # Reproduce the board defect at the CONTROLLER, not through the char
        # harness: concurrent read and write with the READER pacing itself.
        #
        # On silicon, reader gap 0..7 is clean and 8..15 returns wrong data and
        # corrupts cells. The char-framework sim does not reproduce it, and the
        # leading explanation is geometry: that build is BL8 where the board is
        # BL4, so one DRAM burst is 2 AXI beats there against 1 on silicon
        # (pumice ISSUE-008 (was PUMICE-028)). This test lives where the geometry is an env knob, so
        # the board point is actually reachable:
        #     TEST_DRAM_BEAT=32 TEST_DRAM_BL=4 TEST_DRAM_DEVICE_W=16
        #
        # Writer and reader use DISJOINT banks, which is the board's failing
        # row_major 1+1 shape -- the two never touch the same address, so a
        # mismatch cannot be a same-address race between them.
        gap = int(os.environ.get("RD_GAP", "8"))
        depth = int(os.environ.get("RD_DEPTH", "1"))   # reads in flight
        # Enough bursts that a deep group is a group and not one short batch.
        n   = max({"gate": 32, "basic": 32, "func": 64, "medium": 64,
                   "full": 128}.get(level, 32), depth * 2)
        n   = int(os.environ.get("RD_N", str(n)))
        bpw = DW // 8
        # AXI BEATS PER BURST -- the board's shape, not this test's default.
        #
        # The board generators issue AxLEN=8 bursts (8 beats x 8 B = 64 B), so
        # ONE AXI transaction becomes 8 DRAM column commands. The default here
        # is BL_WORDS, which is 1 for the board geometry (bl4x16: 4*16//64 = 1)
        # -- one column command per transaction. That is not a smaller version
        # of the board's command stream, it is a different one, and it is the
        # likeliest reason this test passes at rd_gap=15 while silicon fails.
        NB = int(os.environ.get("RD_BEATS", str(BL_WORDS)))
        WR_BANK, RD_BANK = 0, 4
        wr_base = BASE + WR_BANK * 0x2000
        # SPAN must cross pages and banks. At the old NB=1 / n=32 this moved
        # 256 B and never left a single 2048 B page, so after the first ACTIVATE
        # it generated no page management at all -- while the board marches
        # 128 KB (64 pages) and crosses a bank every bank_stride (2048 B) with a
        # writer doing the same thing concurrently. Keep the reader clear of the
        # writer's whole span so a mismatch still cannot be a same-cell race.
        span = n * NB * bpw
        rd_base = BASE + max(RD_BANK * 0x2000, span + 0x2000)

        # Preload the reader's region into the golden model AND the device, so
        # the reader has something correct to find.
        for k in range(n):
            for ki in range(NB):
                tb.preload_memory(rd_base + (k * NB + ki) * bpw,
                                  payload(RD_BANK, k * NB + ki)
                                  .to_bytes(bpw, "little"))

        wr_reqs = [(wr_base + k * NB * bpw,
                    [payload(WR_BANK, k * NB + ki)
                     for ki in range(NB)]) for k in range(n)]

        rd_results: list = []

        async def _engine(seq):
            """Engine-style: AR/AW queued back-to-back, no per-burst response
            wait. The default runner serialises a burst against its own B/R and
            leaves ~5-15 idle cycles between commands, which caps outstanding at
            one and is NOT what the board's generators do."""
            return await run_axi4_sequence_engine(
                seq, master_wr=tb.axi_master_wr, master_rd=tb.axi_master_rd,
                log=tb.log)

        async def _writer():
            wseq = AXI4Sequence(name="cc_wr", data_width=DW)
            for a, data in wr_reqs:
                wseq.add_write(a, list(data), axid=0)
            await _engine(wseq)

        async def _reader():
            # GROUPS of `depth` bursts issued back-to-back, then `gap` idle
            # clocks. This is the board's shape: its reader runs many reads
            # outstanding AND paces between them. At depth=1 the gap lands
            # with an empty pipe and nothing is ever in flight across it --
            # which is the state the first version of this test measured, and
            # why it could not have seen an in-flight hazard.
            for k0 in range(0, n, depth):
                grp = list(range(k0, min(k0 + depth, n)))
                rseq = AXI4Sequence(name=f"cc_rd{k0}", data_width=DW)
                for k in grp:
                    rseq.add_read(rd_base + k * NB * bpw,
                                  length=NB, axid=k & 0xF)
                res = await _engine(rseq)
                for k, d in zip(grp, res):
                    rd_results.append((rd_base + k * NB * bpw,
                                       list(d.get("data") or [])))
                if gap:
                    await ClockCycles(dut.aclk, gap)

        wt = cocotb.start_soon(_writer())
        rt = cocotb.start_soon(_reader())
        await wt
        await rt
        await ClockCycles(dut.aclk, 300)

        # A verdict needs a COUNT behind it. The golden model is the same
        # memory the DFI slave serves, so a read that returned NOTHING compares
        # nothing and the loop below passes vacuously -- which is how a
        # concurrent test can report clean while measuring zero beats. Assert
        # the traffic happened before asserting it was correct.
        want_beats = n * NB
        got_beats = sum(len(b) for _a, b in rd_results)
        assert len(rd_results) == n, (
            f"concurrent_rw rd_gap={gap}: {len(rd_results)} read bursts "
            f"returned, programmed {n}")
        assert got_beats == want_beats, (
            f"concurrent_rw rd_gap={gap}: compared {got_beats} read beats, "
            f"expected {want_beats} -- the check would have been vacuous")

        # 1. every READ beat matches golden -- the board's "returns bad data".
        bad_rd = []
        for a, beats in rd_results:
            for ki, val in enumerate(beats):
                ba = a + ki * bpw
                g = _golden_beat(tb, ba)
                if (val & _mask()) != g:
                    bad_rd.append((ba, val & _mask(), g))
        # 2. every WRITTEN cell holds what was written -- the board's
        #    "corrupts cells". Checked separately because on silicon the two
        #    symptoms come apart: disjoint banks gave transient bad reads with
        #    memory intact, overlapping ranges left real damage.
        bad_wr = []
        for a, data in wr_reqs:
            for ki, val in enumerate(data):
                ba = a + ki * bpw
                g = _golden_beat(tb, ba)
                if g != (val & _mask()):
                    bad_wr.append((ba, g, val & _mask()))

        assert not bad_rd, (
            f"concurrent_rw rd_gap={gap}: {len(bad_rd)} read beat(s) != golden "
            f"(first: @{bad_rd[0][0]:#x} got {bad_rd[0][1]:#x} want "
            f"{bad_rd[0][2]:#x})")
        assert not bad_wr, (
            f"concurrent_rw rd_gap={gap}: {len(bad_wr)} written cell(s) wrong "
            f"(first: @{bad_wr[0][0]:#x} holds {bad_wr[0][1]:#x} wrote "
            f"{bad_wr[0][2]:#x})")
        tb.log.info(f"PASS concurrent_rw: rd_gap={gap}, {n} bursts each way, "
                    f"BL={BL} beat={DRAM_BEAT} dev={DRAM_DEV_W} "
                    f"({NB} AXI beat(s)/burst, span {span} B = "
                    f"{span/2048:.1f} pages)")
        return

    if test_type == "gen_replica":
        # EXACT replica of the two HARDWARE generators, driven through the AXI4
        # master BFMs at the pumice_top boundary.
        #
        # The concurrent_rw shape above approximates the reader as "issue a
        # group, then idle". That is NOT what the silicon engines do, and the
        # difference is the whole defect. From
        # rtl/amba/shared/axi4_master_rd_crc_check.sv:
        #
        #     input logic [3:0] cfg_rd_gap,   // 0..15 cycles between RLAST on
        #                                     // burst N and the AR for N+1
        #     assign fub_arvalid   = (r_state == S_RUN) && ...
        #     assign w_r_consuming = (r_state == S_RUN);
        #
        #   ... else if (r_rd_gap != 4'd0) begin
        #           r_state    <= S_GAP;      // entered on EVERY rlast
        #           r_gap_left <= r_rd_gap;
        #
        # so a non-zero gap does TWO things on every RLAST: it stops issuing
        # ARs, and it DEASSERTS RREADY -- the header says it outright, "cfg_rd_
        # gap > 0 pauses both AR and R together". With reads still outstanding
        # that backpressures read data already in flight, while a concurrent
        # writer keeps running. An "issue a group then idle" model never
        # deasserts RREADY mid-return and therefore cannot produce that state,
        # which is why this test passed at rd_gap=15 while silicon failed.
        #
        # The writer is symmetric (cfg_wr_gap > 0 pauses AW and W together).
        # RREADY is driven through the BFM's documented ready_policy hook, not
        # by poking the handshake.
        gap  = int(os.environ.get("GEN_GAP", "13"))
        n    = int(os.environ.get("GEN_N", "256"))
        NB   = int(os.environ.get("GEN_BEATS", "8"))    # board AxLEN=8
        oslim = int(os.environ.get("GEN_OS", "8"))
        bpw  = DW // 8
        stride = NB * bpw                 # contiguous march == FAM_INCREMENTAL
        span = n * stride
        wr_base = BASE
        rd_base = BASE + max(4 * 0x2000, span + 0x2000)

        for k in range(n):
            for ki in range(NB):
                tb.preload_memory(rd_base + (k * NB + ki) * bpw,
                                  payload(4, k * NB + ki).to_bytes(bpw, "little"))

        r_ch = tb.axi_master_rd.r_channel
        normal_policy = getattr(r_ch, "ready_policy", "valid_first")
        rd_results: list = []
        stalls = {"n": 0}

        async def _gap_pause():
            """S_GAP: ARs stop AND RREADY drops, for `gap` cycles."""
            r_ch.ready_policy = "stall"
            stalls["n"] += 1
            await ClockCycles(dut.aclk, gap)
            r_ch.ready_policy = normal_policy

        async def _reader():
            k, pending = 0, []
            while len(rd_results) < n:
                while k < n and len(pending) < oslim:
                    # id= NOT axid=. read_transaction() reads the ID from
                    # transaction_kwargs['id']; an axid= kwarg is silently
                    # swallowed and every read goes out as ID 0. With several
                    # in flight they then share one per-ID response deque and
                    # each coroutine picks up whichever burst finished first --
                    # which showed up as reads returning a neighbouring burst's
                    # data at EVERY gap, gap 0 included. (The sequence API used
                    # by concurrent_rw does spell it axid; these are different
                    # interfaces that look alike.)
                    t = cocotb.start_soon(tb.axi_master_rd.read_transaction(
                        rd_base + k * stride, burst_len=NB, id=k & 0xF))
                    pending.append((k, t))
                    k += 1
                kk, t = pending.pop(0)
                data = await t
                rd_results.append((rd_base + kk * stride, list(data or [])))
                if gap:
                    await _gap_pause()

        async def _writer():
            # SERIALISED on purpose. AXI4 forbids W-channel interleaving, so
            # firing several write_transaction() coroutines at once makes their
            # W beats interleave -- an illegal stream the slave cannot match to
            # its AWs. That showed up as "W_Master TIMEOUT waiting for ready"
            # plus "timeout waiting for B response", and it corrupted the run so
            # thoroughly that ALL FOUR gaps failed at the same address, gap 0
            # included, which silicon passes. The hardware writer keeps W in AW
            # order too; one burst at a time is the faithful model here, and
            # write outstanding is not what this test is probing.
            for k in range(n):
                d = [payload(0, k * NB + ki) for ki in range(NB)]
                await tb.axi_master_wr.write_transaction(
                    wr_base + k * stride, d, id=0)
                if gap:
                    await ClockCycles(dut.aclk, gap)

        # GEN_NOWRITER=1 runs the reader ALONE. On the board that control is
        # what separates "concurrent hazard" from "the reader/checker is wrong":
        # reader-alone is clean at every gap there. If it is dirty HERE, the
        # fault is in this test's addressing or preload, not in the DUT.
        # TASK-007 write batching. SCHED_WR_WM is the arbiter's existing
        # drain: once write-CAM occupancy crosses high_wm, writes outrank reads
        # until it falls to low_wm, so the tWTR/tRTW turnaround is amortised
        # over a batch instead of paid per direction switch. It ships DISABLED
        # (high_wm=0) and had no host accessor, so it is untested RTL.
        #
        # On the board, enabling it recovers +25-30% bus bandwidth AND corrupts:
        # an ILA capture caught dfi_wrdata_en and dfi_rddata_en asserted on the
        # SAME cycle (a write driving DQ inside an open read window), twice per
        # run. With CMD_HISTORY_EN armed, check (7) GLOBAL tRTW ($fatal, "a
        # WR-class column must be >= T_RTW cycles after a RD") decides WHERE
        # that comes from: fire => the ARBITER issues the violation; silent =>
        # the spacing is compressed downstream in the DFI cmd path, which a
        # DFI-boundary capture cannot distinguish.
        wr_hi = int(os.environ.get("GEN_WR_HIGH_WM", "0"))
        wr_lo = int(os.environ.get("GEN_WR_LOW_WM", "0"))
        if wr_hi:
            await tb.csr_write_field("SCHED_WR_WM", "wr_high_wm", wr_hi)
            await tb.csr_write_field("SCHED_WR_WM", "wr_low_wm", wr_lo)
            # READ IT BACK. A CSR write that silently did not land makes the
            # whole run meaningless -- it would report "batching clean" while
            # batching was off, which is the same class of false-clean that
            # cost this investigation repeatedly (SCHED_WR_WM had no host
            # accessor at all; CMD_HISTORY_EN was unbuildable; the char suite
            # could not reach the board's BL). Verify, do not trust.
            # wr_batch_max BOUNDS the drain (pumice BUG-018 (was PUMICE-043)/047). The RTL gates
            # batch-done on `sched_wr_batch_max_i != 0`, so 0 means UNBOUNDED:
            # once writes win they never yield and reads starve. That makes 0
            # the mutation that proves the knob is wired -- see the
            # GEN_WR_BATCH_MAX cell pair below.
            wr_bmax = os.environ.get("GEN_WR_BATCH_MAX")
            if wr_bmax is not None:
                await tb.csr_write_field("SCHED_WR_WM", "wr_batch_max",
                                         int(wr_bmax))

            # READ THE WHOLE REGISTER, not just the fields we wrote.
            # ISSUE-003 was filed because a per-field readback cannot see a
            # CLOBBER: it re-reads the one field it just set, which is exactly
            # the bit a whole-register write would have got right. Decode all
            # three fields from one word so collateral damage to a NEIGHBOUR
            # is visible.
            word = await tb.csr_read_register("SCHED_WR_WM")
            rb_hi = word & 0xFF
            rb_lo = (word >> 8) & 0xFF
            rb_bm = (word >> 16) & 0xFF
            want_bm = int(wr_bmax) if wr_bmax is not None else 0x10
            assert (rb_hi, rb_lo) == (wr_hi, wr_lo), (
                f"SCHED_WR_WM readback {rb_hi}/{rb_lo} != written "
                f"{wr_hi}/{wr_lo} -- batching did NOT take, so any verdict "
                f"from this run is about the DISABLED path")
            assert rb_bm == want_bm, (
                f"SCHED_WR_WM.wr_batch_max reads {rb_bm}, expected {want_bm} "
                f"(whole word {word:#010x}) -- a write to a NEIGHBOURING field "
                f"clobbered it, which is ISSUE-003")
            tb.log.info(f"gen_replica: write batching ON hi={rb_hi} lo={rb_lo} "
                        f"batch_max={rb_bm} (whole-word readback {word:#010x})")

        dq_stop, dq_hits = [False], []
        dq_mon = cocotb.start_soon(_dq_collision_monitor(dut, dq_stop, dq_hits))

        no_wr = os.environ.get("GEN_NOWRITER", "0") == "1"
        wt = None if no_wr else cocotb.start_soon(_writer())
        rt = cocotb.start_soon(_reader())
        if wt is not None:
            await wt
        await rt
        await ClockCycles(dut.aclk, 400)

        dq_stop[0] = True
        await ClockCycles(dut.aclk, 2)
        dq_mon.kill()

        # Anti-vacuity FIRST: a run that returned nothing, or never actually
        # entered the gap state, proves nothing about the gap.
        want_beats = n * NB
        got_beats = sum(len(b) for _a, b in rd_results)
        assert len(rd_results) == n, (
            f"gen_replica gap={gap}: {len(rd_results)} bursts returned of {n}")
        assert got_beats == want_beats, (
            f"gen_replica gap={gap}: {got_beats} beats compared, want "
            f"{want_beats} -- the check would have been vacuous")
        if gap:
            assert stalls["n"] >= n // 2, (
                f"gen_replica gap={gap}: only {stalls['n']} RREADY stalls for "
                f"{n} bursts -- the S_GAP backpressure this test exists to "
                f"reproduce did not happen")

        bad_rd = [(a + ki * bpw, v & _mask(), _golden_beat(tb, a + ki * bpw))
                  for a, beats in rd_results
                  for ki, v in enumerate(beats)
                  if (v & _mask()) != _golden_beat(tb, a + ki * bpw)]
        assert not bad_rd, (
            f"gen_replica gap={gap}: {len(bad_rd)} read beat(s) != golden "
            f"(first @{bad_rd[0][0]:#x} got {bad_rd[0][1]:#x} want "
            f"{bad_rd[0][2]:#x}) -- {stalls['n']} RREADY stalls applied")
        # The DQ-collision check. Reported with a COUNT so "no collisions" is a
        # measurement and not the monitor having silently failed to run.
        tb.log.info(f"gen_replica gap={gap}: DQ overlap cycles = {len(dq_hits)}")
        # OFF by default, deliberately. Measured 2026-09-15: this fires with a
        # count of 1 even at gap 0, which the BOARD passes cleanly -- so a
        # single overlap is evidently not sufficient to corrupt, and turning
        # this on now would fail a configuration that works on silicon. The
        # board's damage comes from 49 overlaps at a 42-cycle cadence (see
        # reports/ila_pumice037_wrdata_into_read.csv). Turn it on to verify a
        # fix drives the count to zero; until then the count is logged, not
        # asserted, so the number is visible without manufacturing a failure.
        if os.environ.get("GEN_DQ_STRICT", "0") == "1":
            assert not dq_hits, (
                f"gen_replica gap={gap}: {len(dq_hits)} cycle(s) drove WRITE "
                f"data while a READ was still returning -- the pumice BUG-014 (was PUMICE-037) "
                f"mechanism (first at {dq_hits[0][0]}ns: wrdata_en={dq_hits[0][1]:#x} "
                f"rddata_en={dq_hits[0][2]:#x} rddata_valid={dq_hits[0][3]:#x}). "
                f"Legal on DFI's separate buses; destructive on the PHY's "
                f"shared DQ.")

        tb.log.info(f"PASS gen_replica: gap={gap} n={n} beats/burst={NB} "
                    f"os={oslim} span={span}B ({span/2048:.1f} pages) "
                    f"{stalls['n']} RREADY stalls")
        return

    if test_type == "wr_rd_bank_sweep":
        addrs = [BASE + b * 0x2000 for b in range(NUM_BANKS)]   # bank stride 8 KB
        wr, rd, exp = build_addr_pattern_sequences(
            burst_len=BL_WORDS, data_width=DW, addresses=addrs)
        await _wr_rd_check(tb, wr, rd)
        tb.log.info(f"PASS wr_rd_bank_sweep: all {NUM_BANKS} banks (BFM)")
        return

    # ---- fresh read each bank (preload golden, read-only sequence) ----
    if test_type == "fresh_read_each_bank":
        addrs = [BASE + b * 0x2000 for b in range(NUM_BANKS)]
        bpw = DW // 8
        for bi, a in enumerate(addrs):
            for ki in range(BL_WORDS):
                tb.preload_memory(a + ki * bpw,
                                  payload(bi, ki).to_bytes(bpw, "little"))
        rd = build_addr_pattern_sequences(
            burst_len=BL_WORDS, data_width=DW, addresses=addrs)[1]
        rd_dicts = await tb.run_sequence(rd)
        for d in rd_dicts:
            assert d.get("data") is not None, f"fresh-read @ {d.get('addr'):#x} no data"
            for ki, val in enumerate(d["data"]):
                g = _golden_beat(tb, d["addr"] + ki * bpw)
                assert (val & _mask()) == g, \
                    f"fresh-read @ {d['addr'] + ki * bpw:#x} = {val & _mask():#x} != golden {g:#x}"
        tb.log.info("PASS fresh_read_each_bank: preloaded reads (BFM) vs golden")
        return

    # ---- row-hit pattern (walking columns on one row) ----
    if test_type == "row_hit_pattern":
        bank, row = 2, 9
        k = {"gate": 6, "basic": 6, "func": 16, "medium": 16, "full": 32}.get(level, 6)
        row_base = BASE + row * 0x10000 + bank * 0x2000
        addrs = [row_base + c * (BL_WORDS * (DW // 8)) for c in range(k)]
        wr, rd, exp = build_addr_pattern_sequences(
            burst_len=BL_WORDS, data_width=DW, addresses=addrs)
        await _wr_rd_check(tb, wr, rd)
        tb.log.info("PASS row_hit_pattern: walking-column hits (BFM) vs golden")
        return

    # ---- workload mix (varied banks/rows) ----
    if test_type in ("workload_mix", "workload_mix_lpddr2"):
        n = {"gate": 12, "basic": 12, "func": 32, "medium": 32, "full": 64}.get(level, 12)
        seen, addrs = set(), []
        while len(addrs) < n:
            a = (BASE + rng.randint(0, 127) * 0x10000
                 + rng.randint(0, NUM_BANKS - 1) * 0x2000
                 + rng.randint(0, 31) * (BL_WORDS * (DW // 8)))
            if a in seen:
                continue
            seen.add(a)
            addrs.append(a)
        wr, rd, exp = build_addr_pattern_sequences(
            burst_len=BL_WORDS, data_width=DW, addresses=addrs)
        await _wr_rd_check(tb, wr, rd)
        tb.log.info(f"PASS {test_type}: {n}-burst mixed workload (BFM) vs golden")
        return

    # ---- out-of-order multi-id reads ----
    if test_type == "wr_rd_ooo_multi_id":
        await tb.csr_write_field("SCHED_POLICY", "order_mode", 0x0)   # FR-FCFS
        n = 8
        addrs = [BASE + k * 0x10000 + (k % NUM_BANKS) * 0x2000 for k in range(n)]
        wr, rd, exp = build_addr_pattern_sequences(
            burst_len=BL_WORDS, data_width=DW, addresses=addrs,
            rd_axid_fn=lambda bi: bi & 0xF)
        await _wr_rd_check(tb, wr, rd)
        tb.log.info("PASS wr_rd_ooo_multi_id: distinct-id reads (BFM) vs golden")
        return

    # ---- open/happy-page workloads (row hits + misses) ----
    if test_type in ("open_page_workload", "adapt_time_workload", "open_page_lpddr2"):
        n = {"gate": 8, "basic": 8, "func": 20, "medium": 20, "full": 40}.get(level, 8)
        addrs = [BASE + (k // 2) * 0x10000 + (k % NUM_BANKS) * 0x2000
                 + (k % 4) * (BL_WORDS * (DW // 8)) for k in range(n)]
        # de-dup while preserving order
        addrs = list(dict.fromkeys(addrs))
        wr, rd, exp = build_addr_pattern_sequences(
            burst_len=BL_WORDS, data_width=DW, addresses=addrs)
        await _wr_rd_check(tb, wr, rd)
        tb.log.info(f"PASS {test_type}: open/adaptive-page hits+misses (BFM) vs golden")
        return

    raise AssertionError(f"unknown TEST_TYPE '{test_type}'")


# ============================================================================
# engine-mirror: N back-to-back bursts (stresses DQ pacing), BFM + profiles
# ============================================================================
@cocotb.test(timeout_time=180, timeout_unit="ms")
async def cocotb_test_engine_mirror(dut):
    n = int(os.environ.get("ENG_N", "64"))
    profile = os.environ.get("ENG_PROFILE", "backtoback")
    id_mode = os.environ.get("ENG_ID_MODE", "counter")
    id_fixed = int(os.environ.get("ENG_ID_FIXED", "0"))
    seed = int(os.environ.get("SEED", "1"))
    tb = await _bringup(dut, page_policy=2, profile=profile)  # CLOSE (software encoding)

    def wid(bi):
        if id_mode == "fixed":
            return id_fixed
        if id_mode == "lfsr":
            return (seed * (bi + 1) * 2654435761) & 0xF
        return bi & 0xF

    wr, rd, exp = build_b2b_wr_rd_sequences(
        n_bursts=n, burst_len=BL_WORDS, base_addr=BASE, data_width=DW,
        wr_axid_fn=wid, rd_axid_fn=wid)
    await _wr_rd_check(tb, wr, rd, drain=400)
    tb.log.info(f"PASS engine_mirror: N={n} profile={profile} id_mode={id_mode} (BFM)")


# ============================================================================
# pathological address patterns, BFM + profiles
# ============================================================================
@cocotb.test(timeout_time=180, timeout_unit="ms")
async def cocotb_test_patho(dut):
    kind = os.environ.get("PATHO_KIND", "bank_hazard")
    profile = os.environ.get("PATHO_PROFILE", "backtoback")
    tb = await _bringup(dut, page_policy=0, profile=profile)   # OPEN
    addrs = build_patho_addresses(kind, burst_len=BL, base_addr=BASE)
    wr, rd, _ = build_addr_pattern_sequences(
        burst_len=BL_WORDS, data_width=DW, addresses=addrs,
        rd_axid_fn=lambda bi: bi & 0xF)
    await _wr_rd_check(tb, wr, rd, drain=400)
    tb.log.info(f"PASS patho {kind} profile={profile} ({len(addrs)} bursts, BFM)")


@cocotb.test(timeout_time=900, timeout_unit="ms")
async def cocotb_test_config_soak(dut):
    """TASK-015 plane 3: seeded random config soak.

    The covering array reaches every 2-way interaction and, by construction,
    nothing deeper. This reaches 3-way and beyond eventually and promises
    nothing in particular -- that is the trade, and why it is nightly and never
    a gate.

    The seed comes from the suite's SEED / RDS_SEED_BASE plumbing, so a failure
    REPLAYS: the message carries the seed, the round, and the full vector id, so
    a soak failure becomes a pinned regression cell rather than an anecdote
    (project_seed_rerun_masks_failures).
    """
    import importlib.util as _ilu
    _sp = _ilu.spec_from_file_location(
        "pumice_config_array",
        os.path.join(_DV_DIR, "tbclasses", "pumice_config_array.py"))
    ca = _ilu.module_from_spec(_sp)
    _sp.loader.exec_module(ca)

    seed = int(os.environ.get("SEED", "0"))
    rounds = {"gate": 1, "basic": 1, "func": 3, "medium": 3,
              "full": 12}.get(_LEVEL, 3)
    rounds = int(os.environ.get("SOAK_ROUNDS", str(rounds)))
    rng = random.Random(seed ^ 0x50AC)

    tb = await _bringup(dut, profile="backtoback")
    bpw = DW // 8
    tb.log.info(f"TASK-015 plane 3: seed={seed} rounds={rounds} level={_LEVEL}")

    for rnd in range(rounds):
        vec = ca.random_vector(rng)
        gap = rng.choice((0, 4, 8, 15))
        vid = ca.vector_id(vec)
        replay = (f"SEED={seed} SOAK_ROUNDS={rounds} REG_LEVEL={_LEVEL.upper()} "
                  f"pytest test_pumice_top.py -k config_soak   # round {rnd}")
        tb.log.info(f"[soak {rnd}] gap={gap} {vid}")

        for name, val in sorted(vec.items()):
            reg, field = _CFG_FIELD[name]
            await tb.csr_write_field(reg, field, val)
        tb.set_read_gap(gap)
        await ClockCycles(dut.aclk, 64)

        before = await tb.read_telemetry()
        # Random address walk, so the stimulus is not the same shape every round.
        base = BASE + rng.randrange(0, 4) * 0x2000
        addrs = [base + rng.randrange(0, 32) * BL_WORDS * bpw
                 + rng.randrange(0, 3) * 0x10000 for _ in range(24)]
        addrs = list(dict.fromkeys(addrs))
        wr, rd, _ = build_addr_pattern_sequences(
            burst_len=BL_WORDS, data_width=DW, addresses=addrs,
            rd_axid_fn=lambda bi: bi & 0xF)
        try:
            await _wr_rd_check(tb, wr, rd, drain=400)
        except AssertionError as exc:
            raise AssertionError(
                f"SOAK FAILURE, round {rnd}, gap={gap}\n"
                f"  vector: {vid}\n"
                f"  replay: {replay}\n"
                f"  golden check said: {exc}") from exc

        after = await tb.read_telemetry()
        d = {k: (after[k] - before[k]) & 0xFFFFFFFF for k in after}
        if d["PAGE_STATS_HIT"] == 0:
            raise AssertionError(
                f"soak round {rnd} moved no column ops -- no traffic reached the "
                f"DUT, which must not read as a pass. vector: {vid}")
        try:
            ti_mod = _ilu.spec_from_file_location(
                "pumice_telemetry_invariants",
                os.path.join(_DV_DIR, "tbclasses",
                             "pumice_telemetry_invariants.py"))
            ti = _ilu.module_from_spec(ti_mod)
            ti_mod.loader.exec_module(ti)
            ti.assert_clean(d, require=tuple(r.name for r in ti.RULES),
                            context=f"soak round {rnd}")
        except AssertionError as exc:
            raise AssertionError(
                f"SOAK FAILURE (telemetry invariant), round {rnd}, gap={gap}\n"
                f"  vector: {vid}\n"
                f"  replay: {replay}\n"
                f"  {exc}") from exc

    tb.log.info(f"PASS soak: {rounds} random configs, seed={seed}, "
                f"golden data and 5 telemetry invariants clean on every round")


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_config_cell(dut):
    """One cell of the TASK-015 plane-1 covering array.

    CFG_INDEX picks the config vector, CFG_GAP the read-gap hazard axis, CFG_DIR
    the traffic direction. `_bringup` programs the vector (see
    `_apply_config_vector`), so everything below is ordinary traffic against a
    DUT configured somewhere in the 15-selector space.

    TWO ORACLES, because a sweep with none cannot fail: golden data through the
    DFI slave's MemoryModel, and the plane-2b telemetry invariants in the
    epilogue.
    """
    direction = os.environ.get("CFG_DIR", "sequential")
    tb = await _bringup(dut, profile="backtoback")
    bpw = DW // 8
    # Per-cell depth. TASK-015 budgeted 1-3 min per cell; the first build ran a
    # cell in well under a second, which covers the config crossing but probes
    # each configuration shallowly. FULL spends the headroom -- more address
    # clusters and more concurrent bursts -- while GATE and FUNC stay quick
    # enough to sit in the ordinary regression.
    reps = {"gate": 1, "basic": 1, "func": 1, "medium": 1, "full": 4}.get(_LEVEL, 1)

    if direction == "sequential":
        # Writes then reads over a page/bank-crossing pattern. Hits AND misses,
        # so the paging selectors in the vector actually get to matter.
        addrs = []
        for r in range(reps):
            off = r * 0x40000        # a fresh row band per repetition
            addrs += (build_patho_addresses("page_close_boundary", burst_len=BL,
                                            base_addr=BASE + off)
                      + build_patho_addresses("hit_miss_oscillation", burst_len=BL,
                                              base_addr=BASE + off)
                      + [BASE + off + b * 0x2000 + h * BL_WORDS * bpw
                         for b in range(8) for h in range(2)])
        addrs = list(dict.fromkeys(addrs))
        wr, rd, _ = build_addr_pattern_sequences(
            burst_len=BL_WORDS, data_width=DW, addresses=addrs,
            rd_axid_fn=lambda bi: bi & 0xF)
        await _wr_rd_check(tb, wr, rd, drain=400)

    elif direction == "concurrent":
        # Writer and reader on DISJOINT banks, running at the same time. The two
        # never touch the same address, so a mismatch cannot be a same-cell race
        # between them -- it is the controller. This is the board's failing
        # row_major shape, and the direction axis BUG-003 needed.
        n, NB = 24 * reps, BL_WORDS
        wr_base = BASE
        rd_base = BASE + max(4 * 0x2000, n * NB * bpw + 0x2000)

        # SEED THE READER'S REGION THROUGH THE DUT, not with preload_memory.
        # preload writes the model at a LINEAR byte address, which silently
        # assumes the identity address map. This sweep varies bank_lsb and
        # hash_en, so the DUT would decode that same address to a different DRAM
        # cell and every read would come back zero -- which is exactly what the
        # first run of this cell did. Writing through the DUT means the seed and
        # the later read share whatever mapping the vector selected.
        seed_seq = AXI4Sequence(name="cfg_seed", data_width=DW)
        for k in range(n):
            seed_seq.add_write(rd_base + k * NB * bpw,
                               [(0xC0DE0000 + k * NB + i) & 0xFFFFFFFF
                                for i in range(NB)])
        await tb.run_writes(seed_seq, drain_cycles=300)

        wr_seq = AXI4Sequence(name="cfg_wr", data_width=DW)
        rd_seq = AXI4Sequence(name="cfg_rd", data_width=DW)
        for k in range(n):
            wr_seq.add_write(wr_base + k * NB * bpw,
                             [(0xA5A50000 + k * NB + i) & 0xFFFFFFFF
                              for i in range(NB)])
            rd_seq.add_read(rd_base + k * NB * bpw, NB)

        wr_task = cocotb.start_soon(tb.run_writes(wr_seq, drain_cycles=0))
        rd_results = await tb.run_sequence(rd_seq)
        await wr_task
        await ClockCycles(dut.aclk, 400)

        # Each result carries a BURST: "data" is a list of beats and "addr" the
        # burst base, so compare per beat at addr + ki*bpw -- the same shape
        # _wr_rd_check uses.
        bad = []
        for d in rd_results:
            assert d.get("data") is not None, \
                f"concurrent cell: read @ {d.get('addr'):#x} returned no data ({d})"
            for ki, val in enumerate(d["data"]):
                byte_addr = d["addr"] + ki * bpw
                g = _golden_beat(tb, byte_addr)
                if (val & _mask()) != g:
                    bad.append((hex(byte_addr), hex(val & _mask()), hex(g)))
        assert not bad, (
            f"concurrent cell: {len(bad)} read beat(s) disagree with golden "
            f"while a writer ran on disjoint banks -- first {bad[:3]} "
            f"(addr, got, want)")
    else:
        raise AssertionError(f"unknown CFG_DIR {direction!r}")

    await _config_cell_epilogue(tb)


@cocotb.test(timeout_time=180, timeout_unit="ms")
async def cocotb_test_row_hit_counters(dut):
    """pumice BUG-020 regression: OBS_ROW_HIT[8] must actually count.

    The plane-2b invariants alone CANNOT catch a dead counter here. At the
    shipping default (policy_mode=3, tr_init=2) the background close retires a
    row almost immediately, so real hits are ~0 -- and both per-bank rules are
    bounds that zero satisfies. That is how 35 undriven OBS_* registers survived
    in the map: every check that touched them was satisfied by zero.

    So this runs a policy where rows STAY open (static_open, mode 1) on a pattern
    of repeated same-row accesses, and asserts the counters move -- and that they
    agree with the independent global arithmetic.
    """
    # static_open AND refresh parked. The default bring-up runs t_refi=0x400,
    # which on this stimulus precharges every bank before a row can be reused --
    # the first attempt at this test measured 96 column ops against 96
    # activations with empty=47/48, i.e. the banks were repeatedly found CLOSED.
    # That is a property of the stimulus, not of the counters: a pattern that
    # cannot produce a hit cannot show a hit counter working.
    tb = await _bringup(dut, profile="backtoback", t_refi=0xFFFF)
    # NOTE _bringup's `page_policy=` is REFRESH_TUNING.page_policy_or, NOT the
    # paging mode -- program_defaults says so and I read the name instead of the
    # docstring. The paging mode is PAGE_POLICY_CFG.policy_mode, and at its reset
    # (3 = fixed_open, tr_init=2) the background precharge retires a row before
    # its next access: measured empty=63 of 64 activations with PRE=64, so there
    # were no hits to count. static_open keeps the row open.
    await tb.csr_write_field("PAGE_POLICY_CFG", "policy_mode", 1)
    await ClockCycles(dut.aclk, 32)

    before = await tb.read_telemetry()
    # One bank, one row, walking columns: the densest hit pattern available.
    # Expect roughly one activation and one hit per subsequent column op.
    same_row = [BASE + k * BL_WORDS * 8 for k in range(32)]
    wr, rd, _ = build_addr_pattern_sequences(
        burst_len=BL_WORDS, data_width=DW, addresses=same_row,
        rd_axid_fn=lambda bi: bi & 0xF)
    await _wr_rd_check(tb, wr, rd, drain=400)
    await ClockCycles(dut.aclk, 512)
    after = await tb.read_telemetry()
    d = {k: (after[k] - before[k]) & 0xFFFFFFFF for k in after}

    mode = await tb.csr_read_field("PAGE_POLICY_CFG", "policy_mode")
    tr   = await tb.csr_read_field("PAGE_TIMEOUT_CFG", "tr_init")
    tb.log.info(f"BUG-020 diag: policy_mode={mode} tr_init={tr} "
                f"miss={d['PAGE_STATS_MISS']} empty={d['PAGE_STATS_EMPTY']} "
                f"PRE={d['SCHED_STATS_PRE']} REF={d['REF_STATS_REF']}")

    per_bank = [d[f"OBS_ROW_HIT{b}_ROW_HIT"] for b in range(8)]
    total = sum(per_bank)
    col_ops, acts = d["PAGE_STATS_HIT"], d["SCHED_STATS_ACT"]
    tb.log.info(f"BUG-020 regression: col_ops={col_ops} ACT={acts} "
                f"per_bank={per_bank} total_hits={total}")

    assert col_ops > 0, f"no traffic reached the DUT: {d}"
    assert total > 0, (
        f"OBS_ROW_HIT[8] counted ZERO row hits across {col_ops} column ops with "
        f"only {acts} activations, under static_open with refresh parked. The "
        f"counters are not "
        f"driven -- this is pumice BUG-020 returning.")

    # Independent cross-check. Every column op either hit an open row or was
    # preceded by an activation, so hits + (activating col ops) == col_ops, and
    # the activating ones cannot exceed ACT.
    assert total <= col_ops, f"hits {total} > col_ops {col_ops}: {d}"
    assert total >= col_ops - acts, (
        f"hits {total} < col_ops({col_ops}) - ACT({acts}) = {col_ops - acts}: {d}")
    tb.log.info(f"PASS BUG-020 regression: {total} row hits counted across 8 banks "
                f"({col_ops} column ops, {acts} activations)")


@cocotb.test(timeout_time=180, timeout_unit="ms")
async def cocotb_test_telemetry_invariants(dut):
    """TASK-015 plane 2b: the exported counters must be arithmetically consistent.

    Nothing in sim read these counters before this test -- the telemetry was
    exported and only the board host ever looked at it, so a counter could be
    wired to the wrong event and every sim run would still pass. With plane 2a
    dropped (no assertions in RTL) these relations are the oracle a config sweep
    needs in order to be able to FAIL rather than merely run.

    The stimulus deliberately spans all eight banks and re-visits rows, so that
    hits, row misses AND empty-bank opens all occur -- an invariant that never
    armed proves nothing, so `require=` names every rule and refuses a vacuous
    pass. Refresh is left at the bring-up interval so the refresh counters move.

    The relations are in dv/tbclasses/pumice_telemetry_invariants.py, which also
    records why TASK-015's drafted `hit + miss + empty == ACT` is NOT one of
    them: PAGE_STATS_HIT counts every column op, not hits.
    """
    import importlib.util as _ilu
    _ti_path = os.path.join(_DV_DIR, "tbclasses", "pumice_telemetry_invariants.py")
    _sp = _ilu.spec_from_file_location("pumice_telemetry_invariants", _ti_path)
    ti = _ilu.module_from_spec(_sp)
    _sp.loader.exec_module(ti)

    # policy_mode 3 (fixed_open) is the SHIPPING reset default, so this runs the
    # configuration the board runs rather than a TB-only one.
    tb = await _bringup(dut, page_policy=3, profile="backtoback")

    before = await tb.read_telemetry()

    # Two of the shared pathological patterns, chosen because each guarantees
    # BOTH hits and misses: page_close_boundary is miss + 5 same-row hits x 4
    # clusters, hit_miss_oscillation is 5 hits then 3 fresh rows x 4. Every
    # build_patho_addresses kind lives on bank 0 (the docstring's "bank_hazard"
    # walks ROWS, not banks), so a third, bank-spreading list is added here --
    # otherwise seven of the eight per-bank hit counters stay at zero and
    # per_bank_hits_reconcile passes while checking one bank.
    BANK_STRIDE = 0x2000                     # bank is addr[15:13], row-major
    bank_spread = [BASE + b * BANK_STRIDE + h * BL_WORDS * 8
                   for b in range(8) for h in range(3)]
    patterns = [("page_close_boundary",
                 build_patho_addresses("page_close_boundary", burst_len=BL, base_addr=BASE)),
                ("hit_miss_oscillation",
                 build_patho_addresses("hit_miss_oscillation", burst_len=BL, base_addr=BASE)),
                ("bank_spread", bank_spread)]

    async def _quiesce():
        prev = await tb.read_telemetry()
        for _ in range(12):
            await ClockCycles(dut.aclk, 256)
            cur = await tb.read_telemetry()
            if cur == prev:
                return cur
            prev = cur
        raise AssertionError(f"telemetry never went quiescent: {prev}")

    # Per-pattern windows, so an accounting discrepancy can be ATTRIBUTED to a
    # pattern and measured for scale instead of showing up as one aggregate
    # number that could be a constant or a proportion.
    per_pattern = []
    mark = await _quiesce()
    for name, addrs in patterns:
        wr, rd, _ = build_addr_pattern_sequences(
            burst_len=BL_WORDS, data_width=DW, addresses=addrs,
            rd_axid_fn=lambda bi: bi & 0xF)
        await _wr_rd_check(tb, wr, rd, drain=400)
        now = await _quiesce()
        d = {k: (now[k] - mark[k]) & 0xFFFFFFFF for k in now}
        per_pattern.append((name, len(addrs), d))
        tb.log.info(f"  window {name}: bursts={len(addrs)} col_ops={d['PAGE_STATS_HIT']} "
                    f"ACT={d['SCHED_STATS_ACT']} PRE={d['SCHED_STATS_PRE']} "
                    f"miss={d['PAGE_STATS_MISS']} empty={d['PAGE_STATS_EMPTY']} "
                    f"ACT-col_ops={d['SCHED_STATS_ACT'] - d['PAGE_STATS_HIT']}")
        mark = now

    # Read at PROVEN quiescence, not after a magic drain. The counters are read
    # one APB transaction at a time, so a design still in flight can report ACT
    # ahead of its own column op -- the first run of this test saw ACT=161
    # against col_ops=160, exactly one apart, which is a window edge and not a
    # defect. Sampling until two consecutive full reads agree removes the edge
    # without weakening the relation, which is the alternative (a tolerance
    # equal to the in-flight depth would mask a real off-by-one forever).
    after = await tb.read_telemetry()
    for settle in range(12):
        await ClockCycles(dut.aclk, 256)
        again = await tb.read_telemetry()
        if again == after:
            break
        after = again
    else:
        raise AssertionError(
            f"telemetry never went quiescent after 12 x 256 cycles -- something "
            f"is still issuing commands with no traffic offered: {after}")
    tb.log.info(f"telemetry quiescent after {settle} settle round(s)")

    # The counters clear only on aresetn and free-run, so compare the WINDOW.
    # Mask the 32-bit wrap rather than letting a delta go negative.
    delta = {k: (after[k] - before[k]) & 0xFFFFFFFF for k in after}

    tb.log.info("TASK-015 plane 2b -- telemetry window:")
    for k in sorted(delta):
        tb.log.info(f"    {k:<26} {delta[k]}")
    hits = delta["PAGE_STATS_HIT"] - delta["SCHED_STATS_ACT"]
    tb.log.info(f"    derived row hits            {hits}")

    # Nothing moved => the stimulus did not reach the DUT, which must not read
    # as a clean pass.
    assert delta["PAGE_STATS_HIT"] > 0, (
        f"no column ops counted in the window -- the telemetry is not wired or "
        f"the traffic never ran: {delta}")
    assert delta["SCHED_STATS_ACT"] > 0, f"no activations counted: {delta}"

    armed = ti.assert_clean(delta, require=tuple(r.name for r in ti.RULES),
                            context="cocotb_test_telemetry_invariants")
    # require= above already refuses a vacuous pass, but pin the count too: this
    # test passing must mean every rule was evaluated against real counters, not
    # that the rule list shrank.
    assert armed == len(ti.RULES) >= 5, (
        f"{armed} of {len(ti.RULES)} rules armed -- a rule was added without "
        f"counters, or the rule set shrank below the five that plane 2b ships")
    tb.log.info(f"PASS telemetry invariants: {armed}/{len(ti.RULES)} rules armed "
                f"and clean over {delta['PAGE_STATS_HIT']} column ops, "
                f"{delta['SCHED_STATS_ACT']} activations, {hits} row hits")


@cocotb.test(timeout_time=180, timeout_unit="ms")
async def cocotb_test_refpb(dut):
    """TASK-001 Axis 3: refpb_rr (REF_CTRL.mode=2, LPDDR2 per-bank refresh).

    The DFI slave's DRAM model decodes REFpb off the CA bus (Table 60
    CA3r=0) and enforces the JESD209-2 semantics: the DEVICE'S internal
    rotor picks the bank, that bank must be precharged, the other banks
    stay accessible. Observables: dram.refpb_total / refpb_rotor and the
    model's violation counters (lenient policy COUNTS instead of raising —
    the assertions below turn the counts into the oracle).

      strap: REF_CTRL.perbank_supported must read 1 on the LPDDR2 build.
      arm A (REFab red guard): mode 0 -> REFs tick, refpb_total stays 0.
      arm B (mode 2): tREFIpb-paced REFpb commands -> refpb_total advances
        through a full rotation (>= 8, strict device order by construction),
        BFM write/read traffic across banks during the refpb stream stays
        golden, and zero refresh-class violations are recorded.
      arm C (disarm): mode 0 -> refpb_total freezes, REFab resumes.
    """
    from CocoTBFramework.components.dfi.dfi_packet import DRAMCommand as _DC
    tb = await _bringup(dut, mem_type="LPDDR2", page_policy=1, t_refi=0x400)
    dram = tb.dfi_slave.dram
    w = tb.csr_write_field

    cap = await tb.csr_read_field("REF_CTRL", "perbank_supported")
    assert cap == 1, "LPDDR2 build: REF_CTRL.perbank_supported strap reads 0"

    def _refs():
        return tb.dfi_slave.cmd_counts.get(_DC.REF, 0)

    # Small tREFI for the whole test. The interval counter reloads on
    # EXPIRY, so the stale bring-up period (0x400) must elapse once first.
    await w("TIMINGS_RFC_REFI", "tREFI", 200)
    await ClockCycles(dut.aclk, 0x400 + 100)

    # ---- arm A: REFab baseline (red guard) --------------------------------
    b = _refs()
    await ClockCycles(dut.aclk, 1000)            # ~5 REFab ticks
    assert _refs() - b >= 2, "REFab baseline: refresh not ticking"
    assert dram.refpb_total == 0, (
        f"{dram.refpb_total} REFpb decoded in REFab mode -- mode gate leaks")

    # ---- arm B: refpb_rr ---------------------------------------------------
    await w("REF_TIMING_PB", "trefi_pb", 64)
    await w("REF_TIMING_PB", "trfc_pb", 8)
    await w("REF_CTRL", "mode", 2)
    pb0 = dram.refpb_total
    # stale REFab interval drains once, then >= 8 tREFIpb ticks
    await ClockCycles(dut.aclk, 200 + 64 * 10 + 300)
    pb_rot = dram.refpb_total - pb0
    assert pb_rot >= 8, (
        f"refpb_rr: only {pb_rot} REFpb across ~10 tREFIpb ticks -- the "
        f"per-bank command stream is not running (full rotation needs 8)")

    # traffic THROUGH the refpb stream: every bank written+read, golden.
    addrs = [BASE + bk * 0x2000 for bk in range(NUM_BANKS)]
    wr_seq, rd_seq, _ = build_addr_pattern_sequences(
        burst_len=BL_WORDS, data_width=DW, addresses=addrs,
        rd_axid_fn=lambda bi: bi & 0xF)
    try:
        await _wr_rd_check(tb, wr_seq, rd_seq, drain=400)
    except AssertionError:
        tb.log.warning(f"DBGREFPB refpb_total={dram.refpb_total} "
                       f"rotor={dram.refpb_rotor} "
                       f"cmds={ {k.name: v for k, v in tb.dfi_slave.cmd_counts.items()} } "
                       f"soft={dict(dram.policy._soft_counts)}")
        raise

    # the model recorded no refresh-class violations while all that ran
    soft = dram.policy._soft_counts
    for k in ("refpb_with_open_row", "cmd_during_refresh",
              "ref_with_open_row"):
        assert soft.get(k, 0) == 0, (
            f"{soft.get(k, 0)}x {k} recorded during the refpb stream")

    # ---- arm C: disarm -----------------------------------------------------
    await w("REF_CTRL", "mode", 0)
    await ClockCycles(dut.aclk, 300)             # let a queued REFpb finish
    pb1 = dram.refpb_total
    b = _refs()
    await ClockCycles(dut.aclk, 1200)
    assert dram.refpb_total == pb1, "REFpb still issuing after disarm"
    assert _refs() - b >= 2, "REFab did not resume after disarm"
    tb.log.info(f"PASS refpb_rr: strap ok, {pb_rot} REFpb (full rotation), "
                f"traffic golden through the stream, zero violations, disarm ok")


# ============================================================================
# pytest wrappers
# ============================================================================
import pytest  # noqa: E402
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT  # noqa: E402  (not -Wno-MULTIDRIVEN)


def _run(request, testcase, extra_env=None, params_over=None):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_top_csr_tb_top"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=_FILELIST)
    tag = request.node.name.replace("[", "_").replace("]", "").replace("-", "_")
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "DFI_RATE": "2",
              "DRAM_BEAT_WIDTH": "64", "DRAM_BL": "8",
              "NUM_ENTRIES": "8", "N_SRAM_SLOTS": "8"}
    if params_over:
        params.update(params_over)
    # Share one compiled sim across all tests with identical RTL params (the
    # cocotb testcase is selected at runtime), so the full suite compiles ~twice
    # (nr1 + nr2) instead of once per test — the run is otherwise recompile-bound.
    #
    # pumice BUG-009 (was PUMICE-019): sharing is only safe WITHIN one process. cocotb_test's
    # Verilator path re-runs `verilator -cc` + make UNCONDITIONALLY on every
    # run() call (no staleness check), so two processes in one sim_build
    # regenerate the sources under each other's compiles/sims and destroy the
    # artifacts (the 48/31-spurious-FAIL clean-parallel tallies). Under
    # pytest-xdist each WORKER runs its tests sequentially, so a per-worker
    # suffix keeps the compile-sharing win inside a worker while removing all
    # cross-process sharing. ccache absorbs the duplicate C++ compiles.
    _worker = os.environ.get("PYTEST_XDIST_WORKER", "")
    # The build key MUST carry every RTL parameter that changes the netlist.
    # It used to be NUM_RANKS alone, which was fine while geometry was fixed --
    # but a BL4 test sharing a key with the BL8 suite recompiles the shared
    # sim_build out from under it, and the tests that ran before it silently
    # became tests of a different DUT. Geometry is a parameter now, so it goes
    # in the key.
    build_key = ("nr" + params["NUM_RANKS"]
                 + "_r" + params["DFI_RATE"]
                 + "_b" + params["DRAM_BEAT_WIDTH"]
                 + "_bl" + params["DRAM_BL"]
                 # device width: bl4x16 and bl4x32 differ ONLY in it (BUG-037)
                 + ("_dw" + params["DRAM_DEVICE_WIDTH"]
                    if "DRAM_DEVICE_WIDTH" in params else "")
                 # netlist knobs a cell may set (pumice TASK-063 round 6);
                 # absent from every other cell, so their keys are unchanged
                 + "".join(f"_{k.lower()}{params[k]}" for k in
                           ("RD_PER_ID", "SCHED_CORE", "HEAD_REC_STORE", "HEAD_REC_EXACT", "RD_MERGE_EN",
                            "N_SRAM_SLOTS")
                           if k in params)
                 + (f"_{_worker}" if _worker else ""))
    sim_build = sim_build_path(tests_dir, "shared_" + build_key)
    os.makedirs(sim_build, exist_ok=True)
    # pumice BUG-009 (was PUMICE-019): echo the per-test seed. pytest shows captured stdout for
    # FAILING tests, so a one-off red is reproducible with PUMICE_SEED=<n>
    # even after logs/ are cleaned.
    seed = os.environ.get("PUMICE_SEED", str(random.randint(0, 100000)))
    print(f"[seed] {tag} PUMICE_SEED={seed}")
    env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
           "COCOTB_LOG_LEVEL": "INFO",
           "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
           "SEED": seed,
           "TEST_LEVEL": _LEVEL,
           "DFI_RATE": params["DFI_RATE"], "DRAM_BEAT_WIDTH": params["DRAM_BEAT_WIDTH"],
           "DRAM_BL": params["DRAM_BL"], "NUM_RANKS": params["NUM_RANKS"]}
    if extra_env:
        env.update(extra_env)
    env.update(params)
    # Anchor the 2.x unanchored COCOTB_TEST_FILTER regex: this module holds
    # cocotb_test_pumice_top plus ..._partial_rd / ..._partial_strb, so an
    # unanchored name selects the partial tests too (same cocotb-2.1 pin-flip
    # root cause as the ISSUE-020 fub fixes).
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase=testcase, sim_build=sim_build, simulator="verilator",
        extra_env=env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw",
                      FIELD_COMBO_VLT],
        waves=(os.environ.get("WAVES", "0") == "1"),
        # cocotb_test compiles --trace-fst under waves= but never passes the
        # RUNTIME --trace argv (cocotb's verilator.cpp only opens dump.fst when
        # the sim binary gets --trace), so waves alone produces no dump. Pass it
        # through plus_args (runtime argv = [binary] + plus_args).
        plus_args=(["--trace"] if os.environ.get("WAVES", "0") == "1" else []),
        keep_files=True, timescale="1ns/1ps")


# LPDDR2 traffic (reads AND writes) now works end-to-end: bit-exact JESD209-2F CA
# encoding (docs/uarch/LPDDR2_CA_ENCODING.md) + the DFI slave now handling WRA/RDA
# (auto-precharge variants) — LPDDR2's HAPPY_HYBRID row-miss policy issues WRA, which
# the slave previously dropped as "stray data beats". No LPDDR2 xfail remains.
_FUNC = ["smoke", "configure_via_csr", "axi_write_smoke", "wr_rd_roundtrip",
         "wr_rd_b2b_multi", "wr2rd_forward_burst", "wr_rd_bank_sweep",
         "fresh_read_each_bank", "row_hit_pattern", "workload_mix",
         "wr_rd_ooo_multi_id", "open_page_workload", "adapt_time_workload",
         "smoke_lpddr2", "open_page_lpddr2", "workload_mix_lpddr2",
         "lp_mr_op_csr_sweep_lpddr2",
         "random_soak"]


# ---- pumice BUG-014 (was PUMICE-037): concurrent read + write, reader paced ---------------------
# Geometry is a PARAMETER, not an env override. The board is BL4 on an x16
# device (one DRAM burst = one AXI beat); the historical sim point is BL8 with
# device == beat (one burst = four beats). pumice ISSUE-008 (was PUMICE-028)'s whole point is that the
# board shape was reachable in principle and never actually run, so both shapes
# run here and the board one is not opt-in.
#
# Gaps straddle the silicon edge: 0 and 4 are clean on the board, 8 and 15 are
# not. Keeping the clean side in the matrix is what separates "reproduced the
# defect" from "the test is broken".
# DFI read latency is the third board-faithful axis and it matters more than
# it looks. The default DFISlavePHY returns read data 2 cycles after the
# command, which is close enough to a loopback that same-bank overlap never
# builds up -- that is precisely how the per-entry arbiter bug stayed hidden
# until the open_page test drove real a7ddrphy latency. The board's bring-up
# tuple is rden 6 / rddata_delay 7, so 7 is the silicon-faithful point.
# Refresh is the last board-faithful axis, and the one with a standing
# suspicion attached: the bring-up notes record the residual on-silicon
# corruption as a possible refresh collision. The default t_refi here is far
# enough apart that a short run may see no refresh at all, so the tight point
# forces refreshes INTO the concurrent traffic rather than around it.
# Reads IN FLIGHT when the gap lands. At depth 1 the pipe is empty across every
# gap, so nothing can be in flight over it -- the board's generators run up to
# 32 outstanding AND pace, which is a different machine state entirely and the
# one the S_GAP / stray-beat path would bite. The BFM engine runner queues ARs
# back-to-back with no per-burst response wait, so this is the board's shape
# rather than an approximation of it.
@pytest.mark.parametrize("depth", [1, 32], ids=["depth1", "depth32_board"])
@pytest.mark.parametrize("trefi", [0x400, 0x40], ids=["refi_default", "refi_tight"])
@pytest.mark.parametrize("rdlat", [2, 7], ids=["rdlat2", "rdlat7_board"])
@pytest.mark.parametrize("geom", ["bl4x16", "bl8"])
@pytest.mark.parametrize("rd_gap", [0, 4, 8, 15])
def test_pumice_top_concurrent_rw(request, geom, rd_gap, rdlat, trefi, depth):
    """Read and write in flight together, reader pacing itself between bursts.

    The board returns wrong data and corrupts cells whenever the reader's gap
    is 8 or above; gap 0..7 is clean. This drives the same shape straight at
    pumice_top, with the golden MemoryModel checking BOTH symptoms separately:
    read beats against golden (bad data) and written cells against what was
    written (corruption).
    """
    params, env = _geom_params(geom)
    _run(request, "cocotb_test_pumice_top",
         extra_env={"TEST_TYPE": "concurrent_rw", "MEM_TYPE": "DDR2",
                    "RD_GAP": str(rd_gap), "DFI_READ_LATENCY": str(rdlat),
                    "T_REFI": str(trefi), "RD_DEPTH": str(depth), **env},
         params_over=params)


# pumice TASK-063 round 6 (the default since round 7): R released in order PER AXI ID,
# interleaving ids. On the record store (MC-043, ruling 2026-12-10) the return
# is a plain FIFO in ISSUE order: the scheduler issues ids out of AR order and
# the CAM's same-id gate keeps each id in AR order, so reads -- and, on a
# geometry where a burst is several DRAM bursts, the bursts of different ids
# -- reach R out of AR order and interleave. The cells: 8-id random soak (random lengths, ids,
# QoS, delays and the profile's R backpressure), distinct-id out-of-order
# reads, back-to-back bursts and the mixed workload, each read checked against
# the golden model by its own address and id (_wr_rd_check), on the record
# store (below).
_PER_ID_TYPES = ["random_soak", "wr_rd_ooo_multi_id", "wr_rd_b2b_multi", "workload_mix"]
# memory-controllers MC-043 package 5: pumice is on the record store
# outright. "bank_pick" is the default (the record store: BANK_PICK, exact
# head records, the record lock). The per-entry arbiter ("per_entry"), read
# combining ("combiner") and the AR-order ring ("ar_order") are retired for
# pumice and no longer elaborate in pumice_core; granite / gabbro keep the
# AR-order ring covered in their own suites. "pool32" is the write data pool
# at 32 slots (N_SRAM_SLOTS kept as a parameter for the perf gate, NQ5).
_PER_ID_CORES = {"bank_pick": {},
                 "pool32":    {"N_SRAM_SLOTS": "32"}}


@pytest.mark.parametrize("test_type", _PER_ID_TYPES)
@pytest.mark.parametrize("core", list(_PER_ID_CORES))
@pytest.mark.parametrize("geom", ["default", "bl4x16"])
def test_pumice_top_rd_per_id(request, geom, core, test_type):
    params, env = _geom_params(geom) if geom != "default" else ({}, {})
    _run(request, "cocotb_test_pumice_top",
         extra_env={"TEST_TYPE": test_type, "MEM_TYPE": "DDR2", **env},
         params_over={**params, "RD_PER_ID": "1", **_PER_ID_CORES[core]})


@pytest.mark.parametrize("test_type", _FUNC)
def test_pumice_top(request, test_type):
    mem = "LPDDR2" if test_type.endswith("lpddr2") else "DDR2"
    _run(request, "cocotb_test_pumice_top",
         extra_env={"TEST_TYPE": test_type, "MEM_TYPE": mem})

# Every legal AxLEN must work -- a compliant master may issue any of these, and
# a CPU storing one word issues AxLEN=0 routinely. 1 and 2 beats get the full
# treatment because they are the sub-DRAM-burst cases the padding exists for
# (at BL_WORDS=4 they are entirely filler-completed); 3 is the remaining
# sub-burst length; 4 is the exactly-aligned case; 5 and 7 are ragged
# multi-burst (a whole burst plus a remainder); 8 and 16 are whole multiples.
# Together they cover under / exact / over / ragged without a 256-wide sweep.
_BURST_LENS = [1, 2, 3, 4, 5, 7, 8, 16]


@pytest.mark.parametrize("blen", _BURST_LENS)
def test_pumice_top_burst_len(request, blen):
    _run(request, "cocotb_test_pumice_top",
         extra_env={"TEST_TYPE": "burst_len", "MEM_TYPE": "DDR2",
                    "BURST_LEN": str(blen)})

# Partial-WSTRB suite: every strobe shape x short burst lengths. `none` (all
# lanes masked) is legal AXI and must be a no-op, not a zero-fill; `all` is the
# control that must behave exactly like an ordinary write.
@pytest.mark.parametrize("blen", [1, 2, 4])
@pytest.mark.parametrize("pattern", [p for p, _ in _STRB_PATTERNS])
def test_pumice_top_partial_strb(request, pattern, blen):
    _run(request, "cocotb_test_pumice_top_partial_strb",
         extra_env={"STRB_PATTERN": pattern, "BURST_LEN": str(blen),
                    "MEM_TYPE": "DDR2"})

# Sub-burst READS: every length 1..BL_WORDS crossed with every start offset in
# the DRAM burst. offset+len is clamped in the test body to stay inside one
# burst, so each case is a pure "partial read of one DRAM burst".
@pytest.mark.parametrize("offset", [0, 1, 2, 3])
@pytest.mark.parametrize("nbeats", [1, 2, 3, 4])
def test_pumice_top_partial_rd(request, nbeats, offset):
    _run(request, "cocotb_test_pumice_top_partial_rd",
         extra_env={"RD_BEATS": str(nbeats), "RD_OFFSET": str(offset),
                    "MEM_TYPE": "DDR2"})





# Sustained same-bank back-to-back traffic (engine_mirror N up to 1024, patho
# same-bank ACT/PRE/RD churn) previously failed with write beat-drops / read-0 —
# now FIXED by the FSM-free bank_timer rework: the old double-registered bank
# readiness (behind a 3-state FSM) let the arbiter and the refresh gate schedule
# into STALE bank state, which manifested as data landing wrong / a beat dropped.
# Single-stage countdown "safe" timers (bank_timer.sv) made readiness reflect the
# just-issued command with one register of latency, and the whole cluster cleared
# (incl. the refresh-vs-ACT race, repro PUMICE_SEED=7 patho hit_miss). Now hard tests.
_ENG_N = [16, 17, 18, 32, 64, 128, 1024]
_ENG_ID = [("fixed", 0), ("fixed", 5), ("fixed", 15), ("counter", 0), ("lfsr", 1), ("lfsr", 42)]
_PATHO_PROFILES = ["backtoback", "burst_pause", "slow_producer"]


@pytest.mark.parametrize("n", _ENG_N)
def test_pumice_top_engine_mirror_kbN(request, n):
    _run(request, "cocotb_test_engine_mirror",
         extra_env={"ENG_N": str(n), "ENG_PROFILE": "backtoback", "ENG_ID_MODE": "counter"})


@pytest.mark.parametrize("id_mode,id_fixed", _ENG_ID)
def test_pumice_top_engine_mirror_idmode(request, id_mode, id_fixed):
    _run(request, "cocotb_test_engine_mirror",
         extra_env={"ENG_N": "64", "ENG_PROFILE": "backtoback",
                    "ENG_ID_MODE": id_mode, "ENG_ID_FIXED": str(id_fixed)})


@pytest.mark.parametrize("profile", ["backtoback", "burst_pause", "slow_producer"])
def test_pumice_top_engine_mirror_profile(request, profile):
    _run(request, "cocotb_test_engine_mirror",
         extra_env={"ENG_N": "64", "ENG_PROFILE": profile, "ENG_ID_MODE": "counter"})


_PATHO_KINDS = ["bank_hazard", "page_miss_sustained", "page_close_boundary", "hit_miss_oscillation"]


@pytest.mark.parametrize("kind", _PATHO_KINDS)
@pytest.mark.parametrize("profile", _PATHO_PROFILES)
def test_pumice_top_patho_addr_pattern(request, kind, profile):
    _run(request, "cocotb_test_patho",
         extra_env={"PATHO_KIND": kind, "PATHO_PROFILE": profile})


def test_pumice_top_nr2(request):
    """Dual-rank build smoke + workload."""
    _run(request, "cocotb_test_pumice_top",
         extra_env={"TEST_TYPE": "workload_mix", "MEM_TYPE": "DDR2"},
         params_over={"NUM_RANKS": "2"})


def _sweep_cells():
    """The plane-1 cells for this REG_LEVEL. Imported from the sweep module so
    the array and the cell list have exactly one definition."""
    sys.path.insert(0, _DV_DIR) if _DV_DIR not in sys.path else None
    import importlib.util as _ilu
    _sp = _ilu.spec_from_file_location(
        "_cfg_sweep", os.path.join(os.path.dirname(__file__),
                                   "test_pumice_config_sweep.py"))
    m = _ilu.module_from_spec(_sp)
    _sp.loader.exec_module(m)
    return m.cells_for_level(_LEVEL)


def test_pumice_top_config_soak(request):
    """TASK-015 plane 3: seeded random config soak. Nightly, never a gate."""
    _run(request, "cocotb_test_config_soak")


@pytest.mark.parametrize("idx,gap,direction", _sweep_cells())
def test_pumice_top_config_cell(request, idx, gap, direction):
    """TASK-015 plane 1: one covering-array config x gap x direction.

    FULL is 39 vectors x 4 gaps x 2 directions = 312 cells, which is a nightly
    run at -n 16 and not a gate. GATE and FUNC take a strided subset.
    """
    _run(request, "cocotb_test_config_cell",
         extra_env={"CFG_INDEX": str(idx), "CFG_GAP": str(gap),
                    "CFG_DIR": direction, "MEM_TYPE": "DDR2"})


def test_pumice_top_row_hit_counters(request):
    """pumice BUG-020: the per-bank row-hit counters must actually count."""
    _run(request, "cocotb_test_row_hit_counters")


def test_pumice_top_telemetry_invariants(request):
    """TASK-015 plane 2b: arithmetic consistency of the exported counters."""
    _run(request, "cocotb_test_telemetry_invariants")


def test_pumice_top_refpb(request):
    """TASK-001 Axis 3: LPDDR2 per-bank refresh round-robin."""
    _run(request, "cocotb_test_refpb", extra_env={"MEM_TYPE": "LPDDR2"})


@pytest.mark.parametrize("gap", [0, 8, 13, 15])
def test_pumice_top_gen_replica(request, gap):
    """Board geometry + the hardware generators' EXACT pacing, including the
    S_GAP RREADY backpressure that the concurrent_rw model cannot express."""
    params, env = _geom_params("bl4x16")
    _run(request, "cocotb_test_pumice_top",
         extra_env={"TEST_TYPE": "gen_replica", "MEM_TYPE": "DDR2",
                    "GEN_GAP": str(gap),
                    "GEN_N": os.environ.get("GEN_N", "256"),
                    "GEN_BEATS": os.environ.get("GEN_BEATS", "8"),
                    "GEN_OS": os.environ.get("GEN_OS", "8"),
                    # Board tuple: read latency 7, deep return ring.
                    "DFI_READ_LATENCY": "7", "RD_DEPTH": "8",
                    # DFI read model. The default here is the IDEALISED
                    # loopback, which returns data with no PHY pipeline at all
                    # -- so a read/write turnaround hazard cannot appear in it
                    # no matter how faithfully the generators are replicated.
                    # DFI_PROFILE=a7ddrphy anchors the data to the READ COMMAND
                    # at read_latency like the board's PHY.
                    "DFI_PROFILE": os.environ.get("DFI_PROFILE", "ideal"),
                    "GEN_WR_HIGH_WM": os.environ.get("GEN_WR_HIGH_WM", "0"),
                    "GEN_WR_LOW_WM": os.environ.get("GEN_WR_LOW_WM", "0"),
                    # Unset -> the CSR default (16) stands. Set to 0 to make
                    # the drain UNBOUNDED, which is the ISSUE-003 mutation.
                    **({"GEN_WR_BATCH_MAX": os.environ["GEN_WR_BATCH_MAX"]}
                       if "GEN_WR_BATCH_MAX" in os.environ else {}),
                    **env},
         params_over={**params,
                      # Arm the command-history scoreboard when asked: its
                      # check (7) is the GLOBAL tRTW assertion. Added ONLY when
                      # non-zero -- a 0 here is consumed as a filename further
                      # down the parameter plumbing ("TypeError: expected str,
                      # bytes or os.PathLike object, not int", filename=0) and
                      # kills the run before it simulates.
                      **({"CMD_HISTORY_EN": int(os.environ["CMD_HISTORY_EN"])}
                         if int(os.environ.get("CMD_HISTORY_EN", "0")) else {}),
                      # Windows for the DFI-WIRE checker in pumice_dfi_cmd_path.
                      # The scheduler-side checker binds at the scheduler's own
                      # output, UPSTREAM of CMD_DELAY, the CDC FIFO and the DFI
                      # path -- so it is structurally blind to spacing that is
                      # correct where it looks and wrong at the pins. That is not
                      # hypothetical: with it armed it reported ZERO tRTW
                      # violations while the board ILA showed FOUR per capture
                      # (TASK-007). These arm the twin instance that watches
                      # the command stream where it leaves the FIFO.
                      **({"HIST_T_RTW_CORE": int(os.environ["HIST_T_RTW_CORE"])}
                         if int(os.environ.get("HIST_T_RTW_CORE", "0")) else {}),
                      **({"HIST_T_RFC_CORE": int(os.environ["HIST_T_RFC_CORE"])}
                         if int(os.environ.get("HIST_T_RFC_CORE", "0")) else {}),
                      **({"HIST_T_WTR_CORE": int(os.environ["HIST_T_WTR_CORE"])}
                         if int(os.environ.get("HIST_T_WTR_CORE", "0")) else {})})
