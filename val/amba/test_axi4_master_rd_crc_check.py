# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway

# TODO(amba-profiles): exercise every BFM here with the random-timing
# profiles in bin/TBClasses/amba/amba_random_configs.py (backtoback /
# constrained / fast / slow_*). Current scenarios use default timing
# only and miss valid/ready stall-pattern edge cases.
"""Unit-test runner for `axi4_master_rd_crc_check`."""

import os
import sys
import random
import pytest

import cocotb
from cocotb.triggers import RisingEdge, Timer
from cocotb_test.simulator import run

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist, filelist_for
from TBClasses.axi4.axi4_master_rd_crc_check_tb import RdCrcCheckTB
from TBClasses.axi4.axi4_master_wr_injector_tb import WrInjectorTB


@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_axi4_master_rd_crc_check(dut):
    test_type = os.environ.get("TEST_TYPE", "smoke_match")
    slave_profile = os.environ.get("SLAVE_PROFILE", "backtoback")
    tb = RdCrcCheckTB(dut)
    # the out-of-order scenarios answer ARs out of order across IDs and
    # interleave R (BUG-043)
    await tb.setup_clocks_and_reset(ooo=test_type in _OOO_TYPES)
    tb.set_slave_delay_profile(slave_profile)
    scenarios = {
        "smoke_match":         _smoke_match,
        "multi_burst_match":   _multi_burst_match,
        "address_walk":        _address_walk,
        "data_mismatch_sticky": _data_mismatch_sticky,
        "beats_mismatched_count": _beats_mismatched_count,
        "rresp_error_sticky":  _rresp_error_sticky,
        "rerun_after_done":    _rerun_after_done,
        "rd_gap_inserts_idle": _rd_gap_inserts_idle,
        "hash_mode_match":     _hash_mode_match,
        "hash_mode_low_entropy": _hash_mode_low_entropy,
        "hammer_mode":         _hammer_mode,
        "idx1_bit_order":      _idx1_bit_order,
        "gap_sweep":           _gap_sweep,
        "wide_gap":            _wide_gap,
        "fill_mode_match":     _fill_mode_match,
        "fill_mismatch_err_bits": _fill_mismatch_err_bits,
        "arvalid_no_drop":     _arvalid_no_drop,
        "id_mode_counter":     _id_mode_counter,
        "id_mode_lfsr":        _id_mode_lfsr,
        "kb4":                 _kb4,
        "kb32":                _kb32,
        "stray_beat_drained":  _stray_beat_drained,
        "rready_never_throttles": _rready_never_throttles,
        "outstanding_dial":    _outstanding_dial,
        "crc_sees_rdata":      _crc_sees_rdata,
        "err_bits_clear_on_restart": _err_bits_clear_on_restart,
        "ooo_hash_multi_id":   _ooo_hash_multi_id,
        "ooo_hash_shared_id":  _ooo_hash_shared_id,
        "ooo_fill_multi_id":   _ooo_fill_multi_id,
        "ooo_lfsr_refused":    _ooo_lfsr_refused,
        "lfsr_stray_mid_run":  _lfsr_stray_mid_run,
        "blind_rearm":         _blind_rearm,
    }
    if test_type not in scenarios:
        raise ValueError(f"Unknown TEST_TYPE: {test_type}")
    await scenarios[test_type](tb)


# ---------------------------------------------------------------------------
# Scenarios
# ---------------------------------------------------------------------------


async def _smoke_match(tb: RdCrcCheckTB):
    """Slave returns the matching LFSR pattern → no data_error,
    actual_crc valid at cfg_done."""
    await tb.program(start_addr=0x100, burst_len=1, txn_count=1,
                     axi_id=3, lfsr_seed=0xDEADBEEF)
    await tb.pulse_start()
    await tb.wait_done()
    assert len(tb.ar_log) == 1
    assert int(tb.dut.o_data_error.value)       == 0
    assert int(tb.dut.o_rresp_error.value)      == 0
    assert int(tb.dut.o_actual_crc_valid.value) == 1
    assert int(tb.dut.o_beats_mismatched.value) == 0


async def _multi_burst_match(tb: RdCrcCheckTB):
    """4 bursts of 4 beats, all matching → all clean."""
    BURST = 4
    N = 4
    await tb.program(start_addr=0x200, stride_0=0x20, burst_len=BURST,
                     txn_count=N, axi_id=5)
    await tb.pulse_start()
    await tb.wait_done()
    assert len(tb.ar_log) == N
    assert int(tb.dut.o_data_error.value)       == 0
    assert int(tb.dut.o_beats_mismatched.value) == 0


async def _address_walk(tb: RdCrcCheckTB):
    BASE = 0x4000
    STRIDE = 0x100
    N = 6
    await tb.program(start_addr=BASE, stride_0=STRIDE, burst_len=2,
                     txn_count=N)
    await tb.pulse_start()
    await tb.wait_done()
    assert len(tb.ar_log) == N
    for i, ar in enumerate(tb.ar_log):
        expected = BASE + i * STRIDE
        assert ar.addr == expected, (
            f"AR[{i}].addr = 0x{ar.addr:X} want 0x{expected:X}"
        )


async def _data_mismatch_sticky(tb: RdCrcCheckTB):
    """Slave returns garbage → o_data_error latches."""
    tb.return_lfsr_data = False
    tb.garbage_word = 0xBADCAFE_DEADBEEF
    await tb.program(start_addr=0, burst_len=2, txn_count=2)
    await tb.pulse_start()
    await tb.wait_done()
    assert int(tb.dut.o_data_error.value) == 1, (
        "o_data_error did not latch on garbage R data"
    )


async def _beats_mismatched_count(tb: RdCrcCheckTB):
    """Garbage data → o_beats_mismatched counts every mismatching beat."""
    tb.return_lfsr_data = False
    BURST = 4
    N = 3
    await tb.program(start_addr=0, burst_len=BURST, txn_count=N)
    await tb.pulse_start()
    await tb.wait_done()
    expected_mismatches = BURST * N
    got = int(tb.dut.o_beats_mismatched.value)
    assert got == expected_mismatches, (
        f"o_beats_mismatched = {got}, want {expected_mismatches}"
    )


async def _rresp_error_sticky(tb: RdCrcCheckTB):
    """Slave returns SLVERR on rresp → o_rresp_error latches."""
    tb.rresp_override = 2   # SLVERR
    await tb.program(start_addr=0, burst_len=2, txn_count=2)
    await tb.pulse_start()
    await tb.wait_done()
    assert int(tb.dut.o_rresp_error.value) == 1


async def _rd_gap_inserts_idle(tb: RdCrcCheckTB):
    """cfg_rd_gap > 0 inserts idle cycles between AR bursts. Clean
    workload still completes; LFSR phase still matches what's preloaded
    in MemoryModel. Stride must be ≥ burst_len*bpp so each beat lands
    at a unique address (memory-backed slave can't return different
    data for the same addr)."""
    BURST = 2
    await tb.program(start_addr=0, stride_0=BURST * tb.BYTES_PER_BEAT,
                     burst_len=BURST, txn_count=3, rd_gap=7)
    await tb.pulse_start()
    await tb.wait_done()
    assert len(tb.ar_log) == 3
    assert int(tb.dut.o_data_error.value) == 0


async def _id_mode_counter(tb: RdCrcCheckTB):
    """id_mode=COUNTER: AR IDs walk start..start+N-1 (mod 256)."""
    BURST = 2
    N = 5
    START = 23
    await tb.program(start_addr=0, burst_len=BURST, txn_count=N,
                     axi_id=START, id_mode=1)
    await tb.pulse_start()
    await tb.wait_done()
    assert len(tb.ar_log) == N
    for i, ar in enumerate(tb.ar_log):
        expected = (START + i) & 0xFF
        assert ar.axid == expected, (
            f"AR[{i}].id = {ar.axid} want {expected}"
        )


async def _id_mode_lfsr(tb: RdCrcCheckTB):
    """id_mode=LFSR: AR IDs are an 8-bit Fibonacci LFSR."""
    BURST = 1
    N = 16
    SEED_IN = 0x42
    await tb.program(start_addr=0, burst_len=BURST, txn_count=N,
                     axi_id=SEED_IN, id_mode=2)
    await tb.pulse_start()
    await tb.wait_done()
    assert len(tb.ar_log) == N
    ids = [ar.axid for ar in tb.ar_log]
    distinct = len(set(ids))
    assert distinct >= N // 2, (
        f"LFSR id distribution looks stuck: only {distinct}/{N} distinct"
    )
    assert all(i != 0 for i in ids)


async def _arvalid_no_drop(tb: RdCrcCheckTB):
    """At cfg_rd_gap=0 with pipelined AR, arvalid must NOT drop between
    the first AR being driven and the last AR being handshaked."""
    BURST = 4
    N = 4
    await tb.program(start_addr=0x200, stride_0=BURST * 8,
                     burst_len=BURST, txn_count=N, rd_gap=0)
    await tb.pulse_start()

    saw_arvalid_high = False
    ar_handshakes = 0
    drops_observed = 0
    prev_v = 0
    # Sample at FallingEdge: AXI4SlaveRead drives arready on a
    # FallingEdge-aligned coroutine; sample-at-rising-edge would miss
    # the second-and-later handshakes by ~200ps.
    from cocotb.triggers import FallingEdge as _FallingEdge
    MAX_CYCLES = 50_000
    for _ in range(MAX_CYCLES):
        await _FallingEdge(tb.dut.aclk)
        v = int(tb.dut.m_axi_arvalid.value)
        r = int(tb.dut.m_axi_arready.value)
        if v and r:
            ar_handshakes += 1
            if ar_handshakes == N:
                break
        if v:
            saw_arvalid_high = True
        if prev_v == 1 and v == 0 and ar_handshakes < N:
            drops_observed += 1
        prev_v = v
    assert ar_handshakes == N, (
        f"only saw {ar_handshakes}/{N} AR handshakes in {MAX_CYCLES} cycles"
    )
    assert drops_observed == 0, (
        f"arvalid dropped {drops_observed} cycles mid-run at gap=0"
    )
    await tb.wait_done()


async def _outstanding_dial(tb: RdCrcCheckTB):
    """cfg_max_outstanding caps bursts in flight below the built ceiling.

    MAX_OUTSTANDING is the hardware ceiling; this port dials the ACTIVE limit
    down without a rebuild, so one bitstream can walk a bandwidth-vs-
    outstanding curve instead of needing one build per point. The property
    under test is the cap: (ARs handshaked - RLASTs seen) must never exceed
    the programmed limit.

    Checked in three tiers, because "never exceeds" on its own is satisfied by
    a dial that does nothing at all:
      - Under EVERY slave profile, peak <= limit. The safety property.
      - Dialled DOWN (1, 2, 4) under a back-pressuring profile, peak == limit.
        The proof the dial binds rather than sitting above the natural depth.
        A back-to-back slave retires each burst before the next AR goes out, so
        its peak is 1 whatever the limit says, and asserting equality there
        would fail a correct design -- hence the profile list.
      - At the CEILING, peak > the deepest dialled-down value. Not equality:
        saturating exactly at the ceiling is a race between the AR issue rate
        and the slave's stall pattern, and burst_pause genuinely reaches 7 of 8
        on some seeds. What must hold is that the cap was lifted.

    0 means "as built" and is the reset value, so that case is also the proof
    that an instance which never writes the field behaves exactly as it did
    before the field existed.
    """
    from cocotb.triggers import FallingEdge as _FallingEdge

    BUILT = 8        # MAX_OUTSTANDING, pinned in the run() parameters below
    BURST = 2
    N     = 24       # comfortably more than the deepest limit under test
    profile = os.environ.get("SLAVE_PROFILE", "backtoback")
    # Profiles that hold R off long enough for ARs to queue up. On the others
    # the engine never reaches its limit and only the ceiling is checkable.
    BINDING = ("constrained", "burst_pause", "slow_producer")

    async def _run_at(limit, expect, exact):
        await tb.program(start_addr=0x1000, stride_0=BURST * 8,
                         burst_len=BURST, txn_count=N,
                         max_outstanding=limit)
        await tb.pulse_start()
        live = peak = rlasts = 0
        for _ in range(200_000):
            await _FallingEdge(tb.dut.aclk)
            if int(tb.dut.m_axi_arvalid.value) and int(tb.dut.m_axi_arready.value):
                live += 1
                peak = max(peak, live)
            if (int(tb.dut.m_axi_rvalid.value) and int(tb.dut.m_axi_rready.value)
                    and int(tb.dut.m_axi_rlast.value)):
                live -= 1
                rlasts += 1
                if rlasts == N:
                    break
        assert rlasts == N, f"limit={limit}: only {rlasts}/{N} bursts completed"
        await tb.wait_done()
        assert int(tb.dut.o_data_error.value) == 0, \
            f"limit={limit}: throttling the AR path corrupted the compare"
        assert peak <= expect, \
            f"limit={limit}: {peak} bursts in flight, cap is {expect}"
        if profile in BINDING and exact:
            assert peak == expect, (
                f"limit={limit} on {profile}: peak {peak} never reached the "
                f"cap {expect} -- the dial is not binding"
            )
        elif profile in BINDING:
            # At the ceiling, exact saturation is a race between the AR issue
            # rate and the slave's stall pattern -- burst_pause reaches 7 of 8
            # on some seeds, which is a correct design and a wrong assertion.
            # What must hold is that the cap was LIFTED: the engine goes
            # strictly deeper than the deepest value it was dialled down to.
            assert peak > DIALLED[-1], (
                f"limit={limit} on {profile}: peak {peak} is no deeper than "
                f"the dialled-down cap {DIALLED[-1]} -- 'as built' is not "
                f"releasing the limit"
            )

    DIALLED = (1, 2, 4)
    for limit in DIALLED:
        await _run_at(limit, limit, exact=True)

    await _run_at(0, BUILT, exact=False)

    # Above the ceiling saturates rather than wrapping. The port is only
    # $clog2(BUILT+1) bits -- sized from the ceiling, not from the host field --
    # so the largest over-request expressible here is all-ones. A CSR field
    # WIDER than the port (chargen_regs carries six bits whatever the build) is
    # clamped before it reaches this port, in char_gen_unit's g_os_limit; that
    # is where a 40-into-an-8-deep-engine write is caught.
    OSW = BUILT.bit_length()          # == $clog2(BUILT + 1) for every BUILT
    await _run_at((1 << OSW) - 1, BUILT, exact=False)


async def _hash_mode_match(tb: RdCrcCheckTB):
    """data_mode=1: slave responder returns addr_hash32 of each beat's
    byte address; DUT regenerates the same hash locally and compares per
    beat. Asserts clean compare and o_actual_crc_valid stays low (CRC is
    not the contract in hash mode)."""
    SEEDS = (0x9E3779B9, 0x85EBCA6B, 0xC2B2AE35)
    BURST = 4
    N = 3
    BYTES_PER_BEAT = tb.AXI_DATA_WIDTH // 8
    await tb.program(start_addr=0x100, stride_0=BURST * BYTES_PER_BEAT,
                     burst_len=BURST, txn_count=N, data_mode=1,
                     hash_seed0=SEEDS[0], hash_seed1=SEEDS[1],
                     hash_seed2=SEEDS[2])
    await tb.pulse_start()
    await tb.wait_done()
    assert len(tb.ar_log) == N
    assert int(tb.dut.o_data_error.value)       == 0
    assert int(tb.dut.o_beats_mismatched.value) == 0
    assert int(tb.dut.o_actual_crc_valid.value) == 0


async def _hash_mode_low_entropy(tb: RdCrcCheckTB):
    """Low-entropy addresses (start at 0, contiguous bytes) must NOT
    produce stuck/repeating data — the whole point of the hash seeds is
    to defeat that. Run with start_addr=0 and check that consecutive
    beats produce distinct data."""
    SEEDS = (0xDEADBEEF, 0xCAFEBABE, 0x12345678)
    BURST = 8
    N = 1
    BYTES_PER_BEAT = tb.AXI_DATA_WIDTH // 8
    await tb.program(start_addr=0, stride_0=BURST * BYTES_PER_BEAT,
                     burst_len=BURST, txn_count=N, data_mode=1,
                     hash_seed0=SEEDS[0], hash_seed1=SEEDS[1],
                     hash_seed2=SEEDS[2])
    await tb.pulse_start()
    await tb.wait_done()
    assert int(tb.dut.o_data_error.value) == 0
    # Sanity check on the Python mirror itself: consecutive byte addresses
    # at addr=0 must not collide. (If they do, the hash is broken even
    # before talking about RTL.)
    from TBClasses.axi4.axi4_master_wr_injector_tb import WrInjectorTB
    vals = set()
    for k in range(BURST):
        byte_addr = (k * BYTES_PER_BEAT) & 0xFFFFFFFF
        v = WrInjectorTB.addr_hash32(byte_addr, *SEEDS)
        vals.add(v)
    assert len(vals) == BURST, (
        f"hash collisions at low-entropy addrs: only {len(vals)}/{BURST} distinct"
    )


async def _hammer_mode(tb: RdCrcCheckTB):
    """cfg_hammer_en=1: AR addresses alternate base / base+stride_0 per
    transaction. Because the same address is visited multiple times, the
    data must be address-derived (hash mode) rather than a phase-counter
    LFSR, or the final memory state would not match the reader's beat-0
    expectation."""
    BASE = 0x1000
    STRIDE = 0x1000
    BURST = 1
    SEEDS = (0x9E3779B9, 0x85EBCA6B, 0xC2B2AE35)
    for N in (4, 5):
        tb.ar_log.clear()
        tb.return_lfsr_data = True
        await tb.program(start_addr=BASE, stride_0=STRIDE, burst_len=BURST,
                         txn_count=N, hammer_en=1, data_mode=1,
                         hash_seed0=SEEDS[0], hash_seed1=SEEDS[1],
                         hash_seed2=SEEDS[2])
        await tb.pulse_start()
        await tb.wait_done()
        assert len(tb.ar_log) == N, f"N={N}: ARs got {len(tb.ar_log)}"
        for i, ar in enumerate(tb.ar_log):
            expected_addr = BASE + (i & 1) * STRIDE
            assert ar.addr == expected_addr, (
                f"N={N} AR[{i}].addr = 0x{ar.addr:X} "
                f"want 0x{expected_addr:X}"
            )
        assert int(tb.dut.o_data_error.value) == 0
        assert int(tb.dut.o_actual_crc_valid.value) == 0


async def _idx1_bit_order(tb: RdCrcCheckTB):
    """cfg_idx1_bit=1 (pumice TASK-060): AR addresses walk bursts with the
    half toggling every 2^k transactions -- k = 3 reads the low halves of
    eight bursts, then their high halves. Address-hash data, since the
    order is not the memory order."""
    BASE, BL, H = 0x2000, 64, 32
    SEEDS = (0x9E3779B9, 0x85EBCA6B, 0xC2B2AE35)
    for k, N in ((3, 32), (0, 10)):
        tb.ar_log.clear()
        tb.return_lfsr_data = True
        await tb.program(start_addr=BASE, stride_0=BL, stride_1=H, burst_len=1,
                         txn_count=N, idx1_shift=k, idx1_bit=1, data_mode=1,
                         hash_seed0=SEEDS[0], hash_seed1=SEEDS[1], hash_seed2=SEEDS[2])
        await tb.pulse_start()
        await tb.wait_done()
        assert len(tb.ar_log) == N, f"k={k}: ARs got {len(tb.ar_log)}"
        for n, ar in enumerate(tb.ar_log):
            half = (n >> k) & 1
            burst = (n & ((1 << k) - 1)) | ((n >> (k + 1)) << k)
            want = BASE + burst * BL + half * H
            assert ar.addr == want, (
                f"k={k} AR[{n}].addr = 0x{ar.addr:X} want 0x{want:X} "
                f"(burst {burst}, half {half})")
        assert int(tb.dut.o_data_error.value) == 0


async def _gap_sweep(tb: RdCrcCheckTB):
    """cfg_gap_sweep=1 (pumice TASK-060): the gap after burst n is cfg_rd_gap
    + (n mod 8), saturating at 15. With one burst in flight the next AR
    issues only after the previous burst's rlast plus the gap, so the AR
    spacing carries the gap plus a constant return latency; on the
    back-to-back slave the differences prove the ramp and the ceiling."""
    from cocotb.triggers import FallingEdge as _FallingEdge

    async def run(base, n_txn):
        tb.ar_log.clear()
        await tb.program(start_addr=0, stride_0=tb.BYTES_PER_BEAT, burst_len=1,
                         txn_count=n_txn, rd_gap=base, gap_sweep=1, max_outstanding=1)
        await tb.pulse_start()
        cycle, ars, at = 0, 0, []
        for _ in range(n_txn * 64 + 20000):
            await _FallingEdge(tb.dut.aclk)
            cycle += 1
            if int(tb.dut.m_axi_arvalid.value) and int(tb.dut.m_axi_arready.value):
                at.append(cycle)
                ars += 1
                if ars == n_txn:
                    break
        assert ars == n_txn, f"base {base}: only {ars}/{n_txn} ARs seen"
        await tb.wait_done()
        assert int(tb.dut.o_data_error.value) == 0
        return [at[i + 1] - at[i] - 1 for i in range(n_txn - 1)]

    strict = os.environ.get("SLAVE_PROFILE") == "backtoback"
    idle = await run(0, 17)
    for n, g in enumerate(idle):
        assert g >= (n % 8), f"base 0: AR spacing after burst {n} = {g}, want >= {n % 8}"
    if strict:
        for n in range(1, 8):
            assert idle[n] - idle[n - 1] == 1, f"base 0: spacing {idle[:8]} should rise by one per burst"
        assert idle[8:16] == idle[0:8], f"base 0: the sweep must repeat every 8 bursts: {idle}"
    idle = await run(12, 9)
    if strict:
        assert idle[3] - idle[0] == 3, f"base 12: spacing {idle} should rise 12, 13, 14, 15"
        assert idle[3:8] == [idle[3]] * 5, f"base 12: phases 3..7 must saturate at 15: {idle}"


async def _wide_gap(tb: RdCrcCheckTB):
    """GAP_WIDTH widens cfg_rd_gap past 4 bits, and the full value is honoured
    (mirrors the writer's wide_gap: the reader took gap << gap_shift from the
    harness only since 2026-10-25). Built with GAP_WIDTH=11 by the runner for
    this scenario only, at gap 200 -- a value the 4-bit port cannot express
    (truncated it would be 8). One burst in flight, so AR(n+1) issues only
    after rlast(n) plus the gap: the last AR cannot issue before (N-1) gaps
    have elapsed, and on the back-to-back slave each AR spacing is >= the gap.
    """
    from cocotb.triggers import FallingEdge as _FallingEdge
    GAP, BURST, N = 200, 2, 4
    tb.ar_log.clear()
    await tb.program(start_addr=0x400, stride_0=BURST * tb.BYTES_PER_BEAT,
                     burst_len=BURST, txn_count=N, rd_gap=GAP, max_outstanding=1)
    await tb.pulse_start()
    cycle, ars, at = 0, 0, []
    for _ in range(N * (GAP + 64) + 20000):
        await _FallingEdge(tb.dut.aclk)
        cycle += 1
        if int(tb.dut.m_axi_arvalid.value) and int(tb.dut.m_axi_arready.value):
            at.append(cycle)
            ars += 1
            if ars == N:
                break
    assert ars == N, f"only {ars}/{N} ARs seen"
    assert at[-1] - at[0] >= (N - 1) * GAP, (
        f"last AR at cycle {at[-1]}, first at {at[0]}: fewer than (N-1) gaps = {(N - 1) * GAP} "
        f"cycles between them (a 4-bit truncation to {GAP & 0xF} would allow far less)")
    if os.environ.get("SLAVE_PROFILE") == "backtoback":
        spacing = [at[k] - at[k - 1] - 1 for k in range(1, N)]
        assert all(g >= GAP for g in spacing), f"AR spacing {spacing}, want >= {GAP} each"
    await tb.wait_done()
    assert int(tb.dut.o_data_error.value) == 0


async def _fill_mode_match(tb: RdCrcCheckTB):
    """data_mode=2: the reader expects cfg_fill_pattern on every beat.
    Preload the same replicated pattern and assert a clean compare.
    o_actual_crc_valid stays low because the CRC pipeline is only
    meaningful for the LFSR stream."""
    BURST = 4
    N = 3
    PAT = 0x5A5A5A5A
    BYTES_PER_BEAT = tb.AXI_DATA_WIDTH // 8
    await tb.program(start_addr=0x200, stride_0=BURST * BYTES_PER_BEAT,
                     burst_len=BURST, txn_count=N, data_mode=2,
                     fill_pattern=PAT)
    await tb.pulse_start()
    await tb.wait_done()
    assert len(tb.ar_log) == N
    assert int(tb.dut.o_data_error.value) == 0
    assert int(tb.dut.o_beats_mismatched.value) == 0
    assert int(tb.dut.o_actual_crc_valid.value) == 0


async def _fill_mismatch_err_bits(tb: RdCrcCheckTB):
    """data_mode=2 with garbage R data: o_data_error sticks, every beat
    mismatches, and o_err_bits accumulates the per-beat bit-flip
    popcount (saturating at 32 bits)."""
    BURST = 2
    N = 2
    PAT = 0x12345678
    GARBAGE = 0xBADCAFE_DEADBEEF
    BYTES_PER_BEAT = tb.AXI_DATA_WIDTH // 8
    tb.return_lfsr_data = False
    tb.garbage_word = GARBAGE
    await tb.program(start_addr=0x300, stride_0=BURST * BYTES_PER_BEAT,
                     burst_len=BURST, txn_count=N, data_mode=2,
                     fill_pattern=PAT)
    await tb.pulse_start()
    await tb.wait_done()
    total_beats = BURST * N
    assert int(tb.dut.o_data_error.value) == 1
    assert int(tb.dut.o_beats_mismatched.value) == total_beats
    expected_per_beat = bin(GARBAGE ^ WrInjectorTB.expected_fill_beat_data(tb, PAT)).count('1')
    expected_bits = expected_per_beat * total_beats
    expected_bits = min(expected_bits, (1 << 32) - 1)
    got_bits = int(tb.dut.o_err_bits.value)
    assert got_bits == expected_bits, (
        f"o_err_bits = {got_bits}, want {expected_bits} "
        f"({total_beats} beats × {expected_per_beat} bits)"
    )


async def _kb4(tb: RdCrcCheckTB):
    """4 KiB engine read — 128 bursts × 4 beats × 8 bytes from BASE=0.

    MemoryModel is preloaded with LFSR-derived bytes before
    cfg_start fires; reader engine walks the same descriptor and its
    per-beat compare must match every preloaded value (o_data_error=0).
    Isolates the reader engine against the RD-side AXI4 slave BFM —
    pass here pins any NexysA7 kb4 read mismatch on the controller."""
    BURST = 4
    N = 128
    STRIDE = BURST * tb.BYTES_PER_BEAT
    await tb.program(start_addr=0, stride_0=STRIDE, burst_len=BURST,
                     txn_count=N, axi_id=0, id_mode=0,
                     lfsr_seed=0xDEAD_BEEF)
    await tb.pulse_start()
    await tb.wait_done(timeout_cycles=200_000)
    assert int(tb.dut.o_data_error.value) == 0, (
        f"kb4 reader saw mismatched data after preloading 4 KiB of LFSR "
        f"pattern; beats_mismatched={int(tb.dut.o_beats_mismatched.value)}"
    )
    assert int(tb.dut.o_rresp_error.value) == 0
    assert len(tb.ar_log) == N
    assert int(tb.dut.o_actual_crc_valid.value) == 1


async def _kb32(tb: RdCrcCheckTB):
    """32 KiB engine read — 1024 bursts × 4 beats × 8 bytes. Same
    structure as kb4 scaled out to the kb32 workload that fails in
    NexysA7. Isolates reader engine + RD-side AXI BFM."""
    BURST = 4
    N = 1024
    STRIDE = BURST * tb.BYTES_PER_BEAT
    await tb.program(start_addr=0, stride_0=STRIDE, burst_len=BURST,
                     txn_count=N, axi_id=0, id_mode=0,
                     lfsr_seed=0xDEAD_BEEF)
    await tb.pulse_start()
    await tb.wait_done(timeout_cycles=2_000_000)
    assert int(tb.dut.o_data_error.value) == 0, (
        f"kb32 reader saw mismatched data after preloading 32 KiB of "
        f"LFSR pattern; "
        f"beats_mismatched={int(tb.dut.o_beats_mismatched.value)}"
    )
    assert int(tb.dut.o_rresp_error.value) == 0
    assert len(tb.ar_log) == N
    assert int(tb.dut.o_actual_crc_valid.value) == 1


async def _rerun_after_done(tb: RdCrcCheckTB):
    """A second cfg_start pulse after cfg_done must re-run cleanly.
    Both runs use stride = burst_len*bpp so each beat reads a unique
    addr (memory-backed slave preload requirement)."""
    BPP = tb.BYTES_PER_BEAT
    await tb.program(start_addr=0x100, stride_0=2 * BPP,
                     burst_len=2, txn_count=2)
    await tb.pulse_start()
    await tb.wait_done()
    tb.ar_log.clear()
    await tb.program(start_addr=0x800, stride_0=4 * BPP,
                     burst_len=4, txn_count=3, axi_id=7)
    await tb.pulse_start()
    await tb.wait_done()
    assert len(tb.ar_log) == 3
    assert tb.ar_log[0].addr == 0x800
    assert tb.ar_log[0].axid == 7
    assert int(tb.dut.o_data_error.value) == 0


async def _stray_beat_drained(tb: RdCrcCheckTB):
    """A stray R beat between runs is counted AND genuinely drained.

    The drain once detected on the m_axi pins while popping on the FUB side
    of the internal skid: the stray was counted, accepted into the skid, and
    PARKED there -- poisoning the next run's first compare (near-certain
    o_data_error) exactly as the mechanism's own header said it prevents.
    Detection now rides fub_rvalid; this scenario is the regression lock:
    pre-fix RTL fails the second run's clean-compare assertion.
    """
    BPP = tb.BYTES_PER_BEAT
    await tb.program(start_addr=0x100, stride_0=2 * BPP,
                     burst_len=2, txn_count=2)
    await tb.pulse_start()
    await tb.wait_done()
    assert int(tb.dut.o_data_error.value) == 0
    assert int(tb.dut.o_stray_beat_error.value) == 0

    # Unsolicited R beat: drive the slave BFM's R channel directly (no AR
    # outstanding -- the engine is in S_DONE).
    pkt = tb.slave.r_channel.create_packet(
        data=0xDEAD_BEEF, id=0, resp=0, last=1)
    await tb.slave.r_channel.send(pkt)
    await tb.wait_clocks('aclk', 20)

    assert int(tb.dut.o_stray_beat_error.value) == 1, \
        "stray beat not flagged"
    assert int(tb.dut.o_stray_beats.value) == 1, \
        f"stray count {int(tb.dut.o_stray_beats.value)} != 1"

    # Second run must compare clean: pre-fix RTL pops the parked stray as
    # this run's first beat and o_data_error goes sticky.
    await tb.program(start_addr=0x800, stride_0=2 * BPP,
                     burst_len=2, txn_count=2)
    await tb.pulse_start()
    await tb.wait_done()
    assert int(tb.dut.o_data_error.value) == 0, \
        "stray beat poisoned the following run's compare"
    # The re-arm from S_DONE clears the stray pair (memory-controllers
    # ISSUE-013): before, the previous run's stray stuck to this one.
    assert int(tb.dut.o_stray_beat_error.value) == 0, \
        "previous run's stray flag survived the re-arm"
    assert int(tb.dut.o_stray_beats.value) == 0, \
        f"stray count {int(tb.dut.o_stray_beats.value)} survived the re-arm"


async def _crc_sees_rdata(tb: RdCrcCheckTB):
    """o_actual_crc is computed over the RECEIVED data (memory-controllers
    ISSUE-011). The reader used to hash its own regenerated expected stream,
    so its CRC equalled the writer's on any completed run: three gabbro
    alignment mutants put 30..64 of 64 beats wrong with the CRC "matching".

    Four runs, LFSR mode, 16 x 4 beats each; every run's CRC is also checked
    against the TB's received-data reference by wait_done():
      1. clean           -> CRC == writer CRC, 0 mismatches
      2. one-beat shift  -> every beat wrong, CRC != writer CRC (the mutant)
      3. one lane-0 bit  -> 1 beat wrong,    CRC != writer CRC
      4. upper lane only -> 1 beat wrong,    CRC != writer CRC (lane split)
    Pre-fix RTL fails runs 2-4 (CRC equals the writer's).
    """
    BURST, N = 4, 16
    BPP = tb.BYTES_PER_BEAT
    total = BURST * N

    async def run(base, *, shift=0, corrupt=None):
        tb.lfsr_phase_shift = shift
        tb.corrupt_beats = dict(corrupt or {})
        await tb.program(start_addr=base, stride_0=BURST * BPP,
                         burst_len=BURST, txn_count=N, lfsr_seed=0x1234_5678)
        await tb.pulse_start()
        await tb.wait_done()
        return (int(tb.dut.o_actual_crc.value),
                int(tb.dut.o_beats_mismatched.value))

    writer_crc = tb.expected_crc32(total, seed=0x1234_5678)

    crc, mism = await run(0x0000)
    assert mism == 0 and crc == writer_crc, (
        f"clean run: crc 0x{crc:08X} want writer 0x{writer_crc:08X}, mism {mism}")

    cases = [
        ("one-beat shift", dict(shift=1), total),
        ("lane-0 bit flip", dict(corrupt={37: 1 << 5}), 1),
    ]
    if tb.AXI_DATA_WIDTH > 32:
        cases.append(("upper lane only",
                      dict(corrupt={10: 1 << (tb.AXI_DATA_WIDTH - 1)}), 1))
    for i, (name, kw, want_mism) in enumerate(cases):
        crc, mism = await run(0x4000 * (i + 1), **kw)
        assert mism == want_mism, f"{name}: beats_mismatched {mism}, want {want_mism}"
        assert crc != writer_crc, (
            f"{name}: {mism} of {total} beats wrong but o_actual_crc "
            f"0x{crc:08X} still equals the writer's CRC -- the CRC is blind "
            f"to the read data (memory-controllers ISSUE-011)")
    tb.lfsr_phase_shift = 0
    tb.corrupt_beats = {}


async def _err_bits_clear_on_restart(tb: RdCrcCheckTB):
    """A start clears o_err_bits (memory-controllers ISSUE-011). The
    accumulate used to be the last assignment in the block and overrode the
    cfg_start clear, so RD_GENn_ERR_BITS only ever grew across runs (gabbro
    leveling had to difference it).

    Run 1: FILL mode, garbage data -> err_bits = per-run count B > 0.
    Run 2: the same again          -> err_bits == B again (not 2B).
    Run 3: clean                   -> err_bits == 0, beats_mismatched == 0,
                                      data_error == 0.
    Pre-fix RTL reads 2B after run 2 and B after run 3.
    """
    BURST, N = 2, 3
    PAT = 0x0F0F_0F0F
    BPP = tb.BYTES_PER_BEAT

    async def run(base, garbage):
        tb.return_lfsr_data = not garbage
        await tb.program(start_addr=base, stride_0=BURST * BPP,
                         burst_len=BURST, txn_count=N, data_mode=2,
                         fill_pattern=PAT)
        await tb.pulse_start()
        await tb.wait_done()
        return int(tb.dut.o_err_bits.value)

    b1 = await run(0x100, True)
    want = bin((tb.garbage_word & tb.MASK_DATA)
               ^ WrInjectorTB.expected_fill_beat_data(tb, PAT)).count('1') * BURST * N
    assert b1 == want, f"run 1 err_bits {b1}, want {want}"
    b2 = await run(0x400, True)
    assert b2 == b1, (
        f"run 2 err_bits {b2}, want {b1}: the count carried over from run 1 "
        f"-- a start does not clear o_err_bits")
    b3 = await run(0x800, False)
    assert b3 == 0, f"clean run 3 err_bits {b3}, want 0 (stale count survived the restart)"
    assert int(tb.dut.o_beats_mismatched.value) == 0
    assert int(tb.dut.o_data_error.value) == 0
    tb.return_lfsr_data = True


# ---------------------------------------------------------------------------
# Out-of-order returns (rtl/amba BUG-043)
# ---------------------------------------------------------------------------
# The slave BFM answers ARs out of order across IDs and interleaves the R
# beats of different IDs, as AXI4 allows. Until 2026-12-06 the checker tied
# each R burst to the AR of the same ordinal (an R-side address generator
# popped at RLAST), so every reordered or interleaved beat counted as wrong
# data -- in hash mode too, which its header called order-free. basalt's
# Device-read flush (cache-ip basalt BUG-001) returned 248 of 256 bursts
# ahead of an older AR and the engine reported 1,984 of 2,048 correct beats
# as mismatched. These cells require the slave to have actually reordered
# (else they would prove nothing) and the checker to report zero mismatches.

_OOO_TYPES = ("ooo_hash_multi_id", "ooo_hash_shared_id", "ooo_fill_multi_id",
              "ooo_lfsr_refused")
_OOO_SEEDS = (0x1234_5678, 0x0BAD_F00D, 0x7777_0001)


async def _ooo_run(tb: RdCrcCheckTB, *, data_mode: int, txn: int = 64,
                   bl: int = 8) -> None:
    await tb.program(start_addr=0x2000, burst_len=bl, txn_count=txn,
                     stride_0=bl * 8, axi_id=0, id_mode=1,
                     data_mode=data_mode, fill_pattern=0xC0FFEE11,
                     hash_seed0=_OOO_SEEDS[0], hash_seed1=_OOO_SEEDS[1],
                     hash_seed2=_OOO_SEEDS[2], lfsr_seed=0x600DCAFE)
    await tb.pulse_start()
    await tb.wait_done()
    tb.log.info("ooo: %d of %d bursts completed ahead of an older AR, "
                "%d beats interleaved, %d mismatched, %d stray",
                tb.bursts_overtaking, txn, tb.beats_interleaved,
                int(tb.dut.o_beats_mismatched.value), int(tb.dut.o_stray_beats.value))
    assert tb.bursts_overtaking > 0, (
        "the slave returned every burst in AR order: this cell no longer "
        "exercises reordering")


def _assert_clean(tb: RdCrcCheckTB) -> None:
    mism = int(tb.dut.o_beats_mismatched.value)
    assert mism == 0, (
        f"{mism} correct beats counted as mismatched under a legal reorder "
        f"({tb.bursts_overtaking} bursts ahead of an older AR): the checker "
        f"is not matching R to AR by RID")
    assert int(tb.dut.o_data_error.value) == 0
    assert int(tb.dut.o_err_bits.value) == 0
    assert int(tb.dut.o_stray_beat_error.value) == 0, "a beat matched no open burst"


async def _ooo_hash_multi_id(tb: RdCrcCheckTB):
    """Hash mode, a new ID per burst, eight outstanding, the slave
    reordering and interleaving: every beat must compare clean."""
    await _ooo_run(tb, data_mode=1)
    assert tb.beats_interleaved > 0, "the slave never interleaved R across IDs"
    _assert_clean(tb)


async def _ooo_hash_shared_id(tb: RdCrcCheckTB):
    """Hash mode at AXI_ID_WIDTH 2 (the runner builds it): the counter IDs
    wrap every four bursts, so with eight outstanding two bursts share each
    ID. The slave keeps same-ID order and reorders across IDs; the table must
    give each same-ID beat to the OLDER open burst."""
    await _ooo_run(tb, data_mode=1)
    _assert_clean(tb)


async def _ooo_fill_multi_id(tb: RdCrcCheckTB):
    """Fill mode under the same reordering: order-free by construction."""
    await _ooo_run(tb, data_mode=2)
    _assert_clean(tb)


async def _ooo_lfsr_refused(tb: RdCrcCheckTB):
    """LFSR mode (0) is an arrival-order contract. Reordered, the CRC
    cannot be the writer's: the checker must REFUSE it (o_actual_crc_valid
    low), never report a CRC as if it were meaningful. Then the same reader
    re-armed in order must report a valid, exact CRC again (the refusal is
    per run)."""
    tb.expect_crc_refused = True
    await _ooo_run(tb, data_mode=0)
    assert int(tb.dut.o_actual_crc_valid.value) == 0
    tb.expect_crc_refused = False
    # one ID: the slave keeps AXI same-ID order, so the run is in order
    await tb.program(start_addr=0x2000, burst_len=8, txn_count=16,
                     stride_0=64, axi_id=0x10, id_mode=0, data_mode=0,
                     lfsr_seed=0x600DCAFE)
    await tb.pulse_start()
    await tb.wait_done()           # checks o_actual_crc_valid and the CRC
    assert tb.bursts_overtaking == 0
    assert int(tb.dut.o_beats_mismatched.value) == 0


# ---------------------------------------------------------------------------
# Review findings on the BUG-043 table (2026-12-06)
# ---------------------------------------------------------------------------

async def _lfsr_stray_mid_run(tb: RdCrcCheckTB):
    """LFSR mode, one ID, in order, with one stray beat (an RID never
    issued) on the bus mid-run. The stray is drained and counted, and must
    not touch the data path: before the review fix it stepped the LFSR and
    entered the CRC, so every later beat mismatched while
    o_actual_crc_valid stayed 1 over a wrong CRC."""
    BL, N = 8, 16
    await tb.program(start_addr=0x3000, stride_0=BL * 8, burst_len=BL, txn_count=N,
                     axi_id=0x01, id_mode=0, lfsr_seed=0x5EED_1234)
    await tb.pulse_start()
    await tb.wait_rlasts(4)
    await tb.inject_stray(rid=0x5A, data=0x0123_4567_89AB_CDEF)
    await tb.wait_for_done()
    tb.log.info("stray mid-run: strays %d, mismatched %d, crc_valid %d, crc 0x%08X "
                "(reference 0x%08X)",
                int(tb.dut.o_stray_beats.value), int(tb.dut.o_beats_mismatched.value),
                int(tb.dut.o_actual_crc_valid.value), int(tb.dut.o_actual_crc.value),
                tb.received_crc32())
    tb.check_actual_crc()         # o_actual_crc_valid == 1 and the CRC exact
    assert tb.strays_seen == 1, f"the TB put {tb.strays_seen} strays on the bus, want 1"
    assert int(tb.dut.o_stray_beat_error.value) == 1
    assert int(tb.dut.o_stray_beats.value) == 1
    assert int(tb.dut.o_beats_mismatched.value) == 0, (
        f"{int(tb.dut.o_beats_mismatched.value)} beats mismatched after a drained "
        f"stray: the stray moved the LFSR")
    assert int(tb.dut.o_data_error.value) == 0
    assert int(tb.dut.o_actual_crc_valid.value) == 1


async def _blind_rearm(tb: RdCrcCheckTB):
    """Re-arm on the FIRST cycle the FSM is in S_DONE, before cfg_done is
    polled, with a different data mode and seed. The previous run's final
    beat is still in the compare pipeline then; before the review fix it
    was scored against the NEW run's program, so the new run started with
    a mismatch and error bits it never earned."""
    BL, N = 8, 8
    # run 1: LFSR data, clean
    await tb.program(start_addr=0x1000, stride_0=BL * 8, burst_len=BL, txn_count=N,
                     axi_id=0x02, id_mode=0, lfsr_seed=0x0BAD_CAFE)
    await tb.pulse_start()
    # run 2 staged while run 1 runs: fill mode, another region, another seed
    await tb.program(start_addr=0x8000, stride_0=BL * 8, burst_len=BL, txn_count=N,
                     axi_id=0x03, id_mode=0, data_mode=2, fill_pattern=0x5555_AAAA,
                     lfsr_seed=0x7777_0001)
    tb.preload_for_current_program()
    waited = await tb.start_on_first_done_cycle()
    tb.log.info("blind re-arm %d cycles after the run-2 program", waited)
    await tb.wait_done()
    mism, bits = int(tb.dut.o_beats_mismatched.value), int(tb.dut.o_err_bits.value)
    tb.log.info("blind re-arm run 2: mismatched %d, err_bits %d, strays %d",
                mism, bits, int(tb.dut.o_stray_beats.value))
    assert mism == 0, (f"run 2 reports {mism} mismatched beats: run 1's last beat "
                       f"was scored against run 2's program")
    assert bits == 0, f"run 2 reports {bits} error bits from run 1"
    assert int(tb.dut.o_data_error.value) == 0
    assert int(tb.dut.o_stray_beats.value) == 0
    assert int(tb.dut.o_stray_beat_error.value) == 0


# ---------------------------------------------------------------------------
# Pytest matrix
# ---------------------------------------------------------------------------

_ALL_TYPES = ["smoke_match", "multi_burst_match", "address_walk",
              "data_mismatch_sticky", "beats_mismatched_count",
              "rresp_error_sticky", "rerun_after_done",
              "rd_gap_inserts_idle", "hash_mode_match",
              "hash_mode_low_entropy", "hammer_mode", "fill_mode_match",
              "fill_mismatch_err_bits", "arvalid_no_drop",
              "id_mode_counter", "id_mode_lfsr",
              "kb4", "kb32", "stray_beat_drained", "rready_never_throttles",
              "outstanding_dial", "idx1_bit_order", "gap_sweep", "wide_gap",
              "crc_sees_rdata", "err_bits_clear_on_restart",
              "ooo_hash_multi_id", "ooo_hash_shared_id", "ooo_fill_multi_id",
              "ooo_lfsr_refused", "lfsr_stray_mid_run", "blind_rearm"]
_GATE = ["smoke_match", "multi_burst_match", "data_mismatch_sticky",
         "crc_sees_rdata", "err_bits_clear_on_restart", "ooo_hash_multi_id",
         "ooo_hash_shared_id", "lfsr_stray_mid_run", "blind_rearm"]
_FUNC = list(_ALL_TYPES)
_FULL = list(_ALL_TYPES)

_TEST_LEVEL = os.environ.get("TEST_LEVEL", "FUNC").upper()
_SCENARIOS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FULL}.get(_TEST_LEVEL, _FUNC)

_SLAVE_PROFILES = ("backtoback", "fixed", "fast", "constrained",
                   "burst_pause", "high_throughput", "slow_producer")


@pytest.mark.parametrize("slave_profile", _SLAVE_PROFILES)
@pytest.mark.parametrize("test_type", _SCENARIOS)
def test_axi4_master_rd_crc_check(request, test_type, slave_profile):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "axi4_master_rd_crc_check"
    test_name = f"test_axi4_master_rd_crc_check_{test_type}_{slave_profile}"

    filelist_path = filelist_for(repo_root, 'axi4_master_rd_crc_check')
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=filelist_path)

    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)

    extra_env = {
        "DUT": dut_name,
        "TEST_TYPE": test_type,
        "SLAVE_PROFILE": slave_profile,
        "AXI_DATA_WIDTH": "64",
        "AXI_ID_WIDTH":   "8",
        "SEED": os.environ.get('SEED', str(random.randint(0, 100000))),
        "TEST_LEVEL": os.environ.get("TEST_LEVEL", "FUNC"),
        "COCOTB_LOG_LEVEL": "INFO",
        "COCOTB_RESULTS_FILE":
            os.path.join(log_dir, f"results_{test_name}.xml"),
    }
    parameters = {
        "AXI_DATA_WIDTH": "64",
        "AXI_ID_WIDTH":   "8",
        "AXI_ADDR_WIDTH": "32",
        "AXI_USER_WIDTH": "1",
        # Pinned rather than left at the module default: outstanding_dial
        # asserts against this number, and a test whose expectations track a
        # default it does not state stops testing the moment the default moves.
        "MAX_OUTSTANDING": "8",
    }
    # wide_gap builds the widened gap port; every other scenario keeps the
    # 4-bit default every existing instance uses (mirrors the writer's runner).
    if test_type == "wide_gap":
        parameters["GAP_WIDTH"] = "11"
        extra_env["GAP_WIDTH"] = "11"
    # ooo_hash_shared_id: a 2-bit ID so the counter IDs wrap and bursts share
    # an ID with eight outstanding (BUG-043)
    if test_type == "ooo_hash_shared_id":
        parameters["AXI_ID_WIDTH"] = "2"
        extra_env["AXI_ID_WIDTH"] = "2"


    enable_waves = bool(int(os.environ.get("WAVES", "0")))
    compile_args = ["+define+USE_ASYNC_RESET", "-Wno-WIDTHTRUNC"]
    sim_args = []
    plus_args = []
    if enable_waves:
        compile_args += ["--trace-fst", "--trace-structs", "--trace-depth", "99"]
        sim_args     += ["--trace", "--trace-structs", "--trace-depth", "99"]
        plus_args    += ["--trace"]
        extra_env["VERILATOR_TRACE_FST"] = "1"

    run(python_search=[tests_dir],
        verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module,
        testcase="cocotb_test_axi4_master_rd_crc_check",
        sim_build=sim_build, simulator="verilator",
        extra_env=extra_env, parameters=parameters,
        compile_args=compile_args, sim_args=sim_args, plus_args=plus_args,
        waves=enable_waves, keep_files=True, timescale="1ns/1ps")


async def _rready_never_throttles(tb: RdCrcCheckTB):
    """The read path must NEVER back-pressure R: rready stays asserted for the
    whole run, so every gap between beats is the SLAVE's and none is ours.

    Why this is a gate and not a curiosity. On 2026-09-10 the board measured
    read bandwidth pinned at 48.7% of peak while writes reached 95.7%, and the
    first suspect was this generator consuming R at half rate -- if it did, the
    controller would have been blamed for a harness bug. It does not, and this
    test is what says so: across all seven slave timing profiles, rready is
    high on 100% of run cycles and the stall count is exactly zero. A future
    change that makes the checker throttle R would silently halve every board
    read number, and would fail here instead.
    """
    from cocotb.triggers import RisingEdge

    BL, N = 16, 8
    await tb.program(start_addr=0x1000, burst_len=BL, txn_count=N,
                     axi_id=1, lfsr_seed=0xA5A5F00D, stride_0=BL * 8)

    st = {"cyc": 0, "beats": 0, "rready_hi": 0, "stall": 0}
    done = {"f": False}

    async def mon():
        while not done["f"]:
            await RisingEdge(tb.dut.aclk)
            rv = int(tb.dut.m_axi_rvalid.value)
            rr = int(tb.dut.m_axi_rready.value)
            st["cyc"] += 1
            st["rready_hi"] += rr
            st["stall"] += (rv and not rr)
            st["beats"] += (rv and rr)

    task = cocotb.start_soon(mon())
    await tb.pulse_start()
    await tb.wait_done()
    done["f"] = True
    await RisingEdge(tb.dut.aclk)

    tb.log.info("rready: %d/%d beats, rready high %d/%d cycles, stalls %d",
                st["beats"], BL * N, st["rready_hi"], st["cyc"], st["stall"])
    assert st["beats"] == BL * N, (
        f"lost beats: {st['beats']} of {BL*N}")
    assert st["stall"] == 0, (
        f"the checker back-pressured R on {st['stall']} cycles -- it must "
        f"never throttle reads; every R gap has to be the slave's. This "
        f"halves board read bandwidth without failing any integrity check.")
    assert st["rready_hi"] == st["cyc"], (
        f"rready was low on {st['cyc'] - st['rready_hi']} of {st['cyc']} run "
        f"cycles; it must be held continuously for the whole run")
    assert int(tb.dut.o_data_error.value) == 0
    assert int(tb.dut.o_beats_mismatched.value) == 0
