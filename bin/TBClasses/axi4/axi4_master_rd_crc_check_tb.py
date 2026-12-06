# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
#
# Module: axi4_master_rd_crc_check_tb
# Purpose: Direct FUB TB for axi4_master_rd_crc_check. Drives the cfg
#          interface and acts as a minimal AXI4 read slave on the M side.

"""TB for `axi4_master_rd_crc_check`.

Terminates the M-side AXI with the framework's ``AXI4SlaveRead`` BFM
backed by a shared ``MemoryModel``:
  * BFM drives ``arready`` per ``slave_profile`` (default ``backtoback``
    = 0 ready_delay).
  * On each AR, the BFM walks consecutive beats out of ``MemoryModel``
    starting at the AR's base addr, packing them into R beats with the
    AR's id, plus ``rresp_override`` for non-OKAY-resp scenarios.
  * The TB preloads MemoryModel with the LFSR pattern (or constant
    garbage) the reader expects to see; ``return_lfsr_data=True``
    preload-fills, ``return_lfsr_data=False`` writes the same
    ``garbage_word`` everywhere — preserves the legacy scenario knobs.

ar_log is populated from the BFM's AR channel callback so existing
scenario assertions keep working unchanged.

The Python LFSR mirror delegates to the canonical
``TBClasses.common.lfsr_mirror.simulate_xor_lfsr`` to stay in sync with
the writer engine TB and the LFSR unit-test TB — no per-TB drift.
"""

from __future__ import annotations

import logging
import os
from dataclasses import dataclass
from typing import Deque, List, Optional
from collections import deque

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge, Timer

from TBClasses.shared.tbbase import TBBase
from TBClasses.amba.amba_random_configs import AXI_RANDOMIZER_CONFIGS
from TBClasses.common.lfsr_mirror import simulate_xor_lfsr as _shared_lfsr
from TBClasses.axi4.axi4_master_wr_injector_tb import (
    WrInjectorTB as _LfsrMirror,
)

from CocoTBFramework.components.axi4.axi4_interfaces import AXI4SlaveRead
from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer
from CocoTBFramework.components.shared.memory_model import MemoryModel


_NBA_SETTLE_PS = 100


@dataclass
class CapturedAr:
    addr: int
    axid: int
    arlen: int  # len-1 per AXI4


class _Axi4SlaveReadWithRrespOverride(AXI4SlaveRead):
    """AXI4SlaveRead that lets the test inject a non-OKAY rresp.

    Mirrors the WR-side wrapper: ``self.rresp_override`` is spliced
    into every R packet by intercepting ``r_channel.create_packet``."""

    def __init__(self, *args, **kwargs) -> None:
        super().__init__(*args, **kwargs)
        self.rresp_override: int = 0
        _orig_create = self.r_channel.create_packet
        outer = self

        def _wrapped(**kw):
            pkt = _orig_create(**kw)
            pkt.resp = outer.rresp_override
            return pkt
        self.r_channel.create_packet = _wrapped


class RdCrcCheckTB(TBBase):
    CLK = 10
    LFSR_DEFAULT_SEED = _LfsrMirror.LFSR_DEFAULT_SEED
    LFSR_TAPS         = _LfsrMirror.LFSR_TAPS
    DEFAULT_MEM_BYTES = 64 * 1024   # 64 KiB — covers kb32 (32 KiB) headroom

    def __init__(self, dut, *, mem_bytes: int = DEFAULT_MEM_BYTES) -> None:
        super().__init__(dut)
        self.dut = dut
        self.log = logging.getLogger("rd_crc_check_tb")
        self.log.setLevel(logging.INFO)

        self.AXI_DATA_WIDTH = self.convert_to_int(
            os.environ.get("AXI_DATA_WIDTH", "64"))
        self.AXI_ID_WIDTH = self.convert_to_int(
            os.environ.get("AXI_ID_WIDTH", "8"))
        self.LFSR_WIDTH = 32
        self.MASK_LFSR = (1 << self.LFSR_WIDTH) - 1
        self.MASK_DATA = (1 << self.AXI_DATA_WIDTH) - 1
        self.BYTES_PER_BEAT = self.AXI_DATA_WIDTH // 8

        # Slave-side responder behavior knobs (test overrides per scenario)
        self.return_lfsr_data: bool = True   # True: preload LFSR; False: preload garbage
        self.garbage_word: int = 0xBADCAFE_DEADBEEF
        self.lfsr_seed: int = self.LFSR_DEFAULT_SEED
        # LFSR-mode data faults (memory-controllers ISSUE-011). phase_shift
        # deposits LFSR word (k + shift) at beat k -- the shape a write/read
        # alignment error leaves (data correct, one beat late/early).
        # corrupt_beats maps a beat index (arrival order) to an XOR mask
        # applied to that beat's full-width word.
        self.lfsr_phase_shift: int = 0
        self.corrupt_beats: dict = {}
        # rdata of every R beat accepted at the DUT pins since the last
        # pulse_start(), in arrival order (see _r_beat_recorder).
        self._rx_beats: List[int] = []
        # Return order at the pins (BUG-043): ARIDs in AR order, and how many
        # bursts completed (RLAST) while an older AR was still open.
        self._open_ar_ids: List[int] = []
        self.bursts_overtaking: int = 0
        self.strays_seen: int = 0
        self.rlasts_seen: int = 0
        self.beats_interleaved: int = 0
        self._last_rid: Optional[int] = None
        self._mid_burst: bool = False
        # A run whose LFSR-mode CRC the DUT must REFUSE (o_actual_crc_valid
        # low): mode 0 with returns out of AR order.
        self.expect_crc_refused: bool = False

        # Hash-mode mirror state (set by program()). When data_mode=1 the
        # preload uses hash_beat_data instead of LFSR_advance.
        self.data_mode: int = 0
        self.hash_seeds: tuple = (0, 0, 0)
        # Rowhammer / aggressor-pair mode (set by program()). When 1 the
        # address generator index is the transaction counter LSB, so burst
        # bases alternate start_addr / start_addr+stride_0.
        self.hammer_en: int = 0
        self._preload_stride_1: int = 0
        self._preload_idx1_shift: int = 0
        self._preload_idx1_bit: int = 0
        # Preload geometry — saved on program() so we know what range to
        # fill once pulse_start() is called.
        self._preload_start_addr: int = 0
        self._preload_stride: int = 0
        self._preload_burst_len: int = 1
        self._preload_txn_count: int = 0

        self.ar_log: List[CapturedAr] = []

        self._mem_bytes = mem_bytes
        self.memory = MemoryModel(
            num_lines=mem_bytes // self.BYTES_PER_BEAT,
            bytes_per_line=self.BYTES_PER_BEAT,
            log=self.log,
        )
        self.slave: Optional[_Axi4SlaveReadWithRrespOverride] = None

    # ---- rresp override convenience ----

    @property
    def rresp_override(self) -> int:
        return self.slave.rresp_override if self.slave else 0

    @rresp_override.setter
    def rresp_override(self, v: int) -> None:
        if self.slave is None:
            raise RuntimeError("rresp_override set before setup_clocks_and_reset()")
        self.slave.rresp_override = int(v) & 0x3

    # ---- setup ----

    async def setup_clocks_and_reset(self, *, ooo: bool = False):
        """ooo=True: the slave BFM answers ARs out of order across IDs
        (its own same-ID order kept) and interleaves R beats of different
        IDs, as AXI4 allows (rtl/amba BUG-043)."""
        cocotb.start_soon(Clock(self.dut.aclk, self.CLK, units="ns").start())
        self._drive_idle_cfg()
        self.dut.aresetn.value = 0
        for _ in range(10):
            await RisingEdge(self.dut.aclk)
        self.dut.aresetn.value = 1
        for _ in range(5):
            await RisingEdge(self.dut.aclk)
        self.slave = _Axi4SlaveReadWithRrespOverride(
            dut=self.dut, clock=self.dut.aclk,
            prefix="m_axi_",
            data_width=self.AXI_DATA_WIDTH,
            id_width=self.AXI_ID_WIDTH,
            addr_width=32,
            user_width=1,
            multi_sig=True,
            memory_model=self.memory,
            log=self.log,
            enable_ooo=ooo,
            interleave_r=ooo,
            ooo_config={'mode': 'random', 'reorder_probability': 0.6,
                        'min_delay_cycles': 1, 'max_delay_cycles': 40},
        )
        self.set_slave_delay_profile("backtoback")

        def _ar_cb(pkt) -> None:
            self.ar_log.append(CapturedAr(
                addr  = int(getattr(pkt, "addr", 0)),
                axid  = int(getattr(pkt, "id", 0)),
                arlen = int(getattr(pkt, "len", 0)),
            ))

        self.slave.ar_channel.add_callback(_ar_cb)
        cocotb.start_soon(self._r_beat_recorder())

    async def _r_beat_recorder(self) -> None:
        """Record every R beat the DUT accepts at its pins, in arrival order.
        The received-data CRC reference is computed from this list, so it is
        right whatever order the slave returns bursts in (distinct-ID modes)
        and whatever data it returns (rresp overrides, faults). Sampled at
        the edge itself (the values the DUT's flops capture), not in
        ReadOnly: the slave BFM retires an accepted beat in the same time
        step, so a ReadOnly sample misses it."""
        while True:
            await RisingEdge(self.dut.aclk)
            try:
                if int(self.dut.m_axi_arvalid.value) and int(self.dut.m_axi_arready.value):
                    self._open_ar_ids.append(int(self.dut.m_axi_arid.value))
                if int(self.dut.m_axi_rvalid.value) and int(self.dut.m_axi_rready.value):
                    rid = int(self.dut.m_axi_rid.value)
                    # a beat no open AR owns is a stray: the DUT drains it
                    # and keeps it out of the CRC, so the reference does too
                    if rid not in self._open_ar_ids:
                        self.strays_seen += 1
                        continue
                    self._rx_beats.append(int(self.dut.m_axi_rdata.value))
                    if self._mid_burst and rid != self._last_rid:
                        self.beats_interleaved += 1
                    self._last_rid = rid
                    self._mid_burst = not int(self.dut.m_axi_rlast.value)
                    if int(self.dut.m_axi_rlast.value):
                        self.rlasts_seen += 1
                    if int(self.dut.m_axi_rlast.value) and rid in self._open_ar_ids:
                        k = self._open_ar_ids.index(rid)
                        if k:
                            self.bursts_overtaking += 1
                        del self._open_ar_ids[k]
            except ValueError:
                continue

    def _drive_idle_cfg(self) -> None:
        self.dut.cfg_start_addr.value       = 0
        self.dut.cfg_addr_stride_0.value    = 0
        self.dut.cfg_addr_stride_1.value    = 0
        self.dut.cfg_addr_wrap_mask_0.value = 0
        self.dut.cfg_addr_wrap_mask_1.value = 0
        self.dut.cfg_burst_len.value        = 1
        self.dut.cfg_txn_count.value        = 0
        self.dut.cfg_axi_id.value           = 0
        self.dut.cfg_id_mode.value          = 0
        self.dut.cfg_axi_size.value         = 3
        self.dut.cfg_axi_burst.value        = 1
        self.dut.cfg_lfsr_seed.value        = 0
        self.dut.cfg_hammer_en.value        = 0
        self.dut.cfg_idx1_shift.value       = 0
        self.dut.cfg_idx1_bit.value         = 0
        self.dut.cfg_gap_sweep.value        = 0
        self.dut.cfg_addr_lfsr.value        = 0
        self.dut.cfg_data_mode.value        = 0
        self.dut.cfg_fill_pattern.value     = 0
        self.dut.cfg_hash_seed0.value       = 0
        self.dut.cfg_hash_seed1.value       = 0
        self.dut.cfg_hash_seed2.value       = 0
        self.dut.cfg_rd_gap.value           = 0
        # 0 = use the built MAX_OUTSTANDING. Driven explicitly rather
        # than left floating: the engine compares this against zero to
        # pick the limit, so an undriven X wedges the address channel
        # with no error anywhere.
        self.dut.cfg_max_outstanding.value  = 0
        self.dut.cfg_start.value            = 0
        # Debug FIFO drain idle (DBG_FIFO_DEPTH default=0 → ports tied
        # off internally; the per-engine FUB tests don't enable it).
        self.dut.dbg_ready.value            = 0

    def set_slave_delay_profile(self, profile: str) -> None:
        """Apply ``profile`` (from ``AXI_RANDOMIZER_CONFIGS``) to the
        slave's AR/R channel randomizers. Use ``backtoback`` for 0-delay."""
        if profile not in AXI_RANDOMIZER_CONFIGS:
            raise ValueError(
                f"unknown profile {profile!r}; valid: "
                f"{sorted(AXI_RANDOMIZER_CONFIGS.keys())}"
            )
        cfg = AXI_RANDOMIZER_CONFIGS[profile]
        slave_constraints = cfg["slave"]
        master_constraints = cfg["master"]
        self.slave.ar_channel.set_randomizer(FlexRandomizer(slave_constraints))
        self.slave.r_channel.set_randomizer(FlexRandomizer(master_constraints))

    # ---- preload helpers ----

    def _replicate(self, lfsr_word: int) -> int:
        rep = (self.AXI_DATA_WIDTH + 31) // 32
        out = 0
        w = lfsr_word & 0xFFFFFFFF
        for k in range(rep):
            out |= w << (k * 32)
        return out & self.MASK_DATA

    def _preload_memory(self) -> None:
        """Fill MemoryModel with the data the reader will compare
        against. Called from pulse_start() after the seed is locked.
        Lays out one beat per (start_addr + k*BPP) for the entire
        workload range — this is what an idealized writer would have
        deposited before the read phase.
        """
        if self._preload_txn_count == 0:
            return
        total_beats = self._preload_txn_count * self._preload_burst_len
        bpp = self.BYTES_PER_BEAT
        base = self._preload_start_addr

        def burst_base(bi: int) -> int:
            # In hammer mode the address generator index is the transaction
            # counter LSB, so burst bases alternate base / base+stride_0.
            if self.hammer_en:
                return base + (bi & 1) * self._preload_stride
            # Index shaping (TASK-049 split, TASK-060 one-bit split) mirrors
            # the engine: dimension 0 walks stride_0, dimension 1 stride_1.
            # Wrap masks are not modelled (no test uses them with a preload).
            k = self._preload_idx1_shift
            if self._preload_idx1_bit:
                idx0 = (bi & ((1 << k) - 1)) | ((bi >> (k + 1)) << k)
                idx1 = (bi >> k) & 1
            elif k:
                idx0 = bi & ((1 << k) - 1)
                idx1 = bi >> k
            else:
                idx0, idx1 = bi, 0
            return base + idx0 * self._preload_stride + idx1 * self._preload_stride_1

        if self.data_mode == 1:
            # Hash mode: data per byte addr (engine reader hashes
            # araddr+k*bpp; mirror at the same bpp granularity).
            for bi in range(self._preload_txn_count):
                for k in range(self._preload_burst_len):
                    byte_addr = burst_base(bi) + k * bpp
                    data = _LfsrMirror.expected_hash_beat_data(
                        self, byte_addr & 0xFFFFFFFF, self.hash_seeds)
                    self.memory.write(byte_addr,
                                      self.memory.integer_to_bytearray(
                                          data, bpp))
        elif self.data_mode == 2:
            # FILL mode: cfg_fill_pattern replicated across each beat.
            data = _LfsrMirror.expected_fill_beat_data(self, self.fill_pattern)
            if not self.return_lfsr_data:
                data = self.garbage_word & self.MASK_DATA
            for bi in range(self._preload_txn_count):
                for k in range(self._preload_burst_len):
                    byte_addr = burst_base(bi) + k * bpp
                    self.memory.write(byte_addr,
                                      self.memory.integer_to_bytearray(
                                          data, bpp))
        else:
            # LFSR mode: phases 0..total_beats-1 starting from seed.
            shift = self.lfsr_phase_shift
            lfsr_seq = _shared_lfsr(
                seed=self.lfsr_seed,
                taps=self.LFSR_TAPS,
                cycles=total_beats - 1 + max(shift, 0),
                width=self.LFSR_WIDTH,
                include_seed=True,
            )
            payload = []
            for i in range(total_beats):
                j = i + shift
                if not self.return_lfsr_data:
                    word = self.garbage_word & self.MASK_DATA
                elif 0 <= j < len(lfsr_seq):
                    word = self._replicate(lfsr_seq[j])
                else:
                    word = 0        # shifted before the stream start
                payload.append((word ^ self.corrupt_beats.get(i, 0)) & self.MASK_DATA)
            idx = 0
            for bi in range(self._preload_txn_count):
                for k in range(self._preload_burst_len):
                    byte_addr = burst_base(bi) + k * bpp
                    self.memory.write(byte_addr,
                                      self.memory.integer_to_bytearray(
                                          payload[idx], bpp))
                    idx += 1

    # ---- cfg drive helpers ----

    async def program(self, *, start_addr: int, stride_0: int = 0,
                      stride_1: int = 0, wrap_mask_0: int = 0,
                      wrap_mask_1: int = 0, burst_len: int = 1,
                      txn_count: int = 1, axi_id: int = 0,
                      axi_size: int = 3, axi_burst: int = 1,
                      lfsr_seed: int = 0, rd_gap: int = 0,
                      hammer_en: int = 0,
                      data_mode: int = 0,
                      fill_pattern: int = 0,
                      hash_seed0: int = 0,
                      hash_seed1: int = 0,
                      hash_seed2: int = 0,
                      id_mode: int = 0,
                      max_outstanding: int = 0,
                      idx1_shift: int = 0, addr_lfsr: int = 0,
                      idx1_bit: int = 0, gap_sweep: int = 0) -> None:
        self.dut.cfg_start_addr.value       = start_addr
        self.dut.cfg_idx1_shift.value       = idx1_shift & 0xF
        self.dut.cfg_addr_lfsr.value        = addr_lfsr & 0x1
        self.dut.cfg_idx1_bit.value         = idx1_bit & 0x1
        self.dut.cfg_gap_sweep.value        = gap_sweep & 0x1
        self.dut.cfg_addr_stride_0.value    = stride_0
        self.dut.cfg_addr_stride_1.value    = stride_1
        self.dut.cfg_addr_wrap_mask_0.value = wrap_mask_0
        self.dut.cfg_addr_wrap_mask_1.value = wrap_mask_1
        self.dut.cfg_burst_len.value        = burst_len
        self.dut.cfg_txn_count.value        = txn_count
        self.dut.cfg_axi_id.value           = axi_id
        self.dut.cfg_id_mode.value          = id_mode & 0x3
        self.dut.cfg_axi_size.value         = axi_size
        self.dut.cfg_axi_burst.value        = axi_burst
        self.dut.cfg_lfsr_seed.value        = lfsr_seed
        self.dut.cfg_hammer_en.value        = hammer_en & 0x1
        self.dut.cfg_data_mode.value        = data_mode & 0x3
        self.dut.cfg_fill_pattern.value     = fill_pattern & 0xFFFFFFFF
        self.dut.cfg_hash_seed0.value       = hash_seed0 & 0xFFFFFFFF
        self.dut.cfg_hash_seed1.value       = hash_seed1 & 0xFFFFFFFF
        self.dut.cfg_hash_seed2.value       = hash_seed2 & 0xFFFFFFFF
        # GAP_WIDTH: the build's cfg_rd_gap width (4 unless the runner widens it).
        self.dut.cfg_rd_gap.value           = rd_gap & ((1 << int(os.environ.get('GAP_WIDTH', '4'))) - 1)
        self.dut.cfg_max_outstanding.value  = max_outstanding
        # Mirror the DUT's seed selection so the preloaded MemoryModel
        # contents phase-lock with what the reader engine expects.
        self.lfsr_seed = (lfsr_seed if lfsr_seed != 0
                          else self.LFSR_DEFAULT_SEED)
        self.data_mode   = data_mode & 0x3
        self.fill_pattern = fill_pattern & 0xFFFFFFFF
        self.hammer_en   = hammer_en & 0x1
        self.hash_seeds  = (hash_seed0 & 0xFFFFFFFF,
                            hash_seed1 & 0xFFFFFFFF,
                            hash_seed2 & 0xFFFFFFFF)
        # Save the geometry so pulse_start() can preload memory.
        # stride_0 is the per-burst byte stride (engine semantics).
        self._preload_start_addr = start_addr
        self._preload_stride     = stride_0 if stride_0 else burst_len * self.BYTES_PER_BEAT
        self._preload_stride_1   = stride_1
        self._preload_idx1_shift = idx1_shift & 0xF
        self._preload_idx1_bit   = idx1_bit & 0x1
        self._preload_burst_len  = burst_len
        self._preload_txn_count  = txn_count
        await RisingEdge(self.dut.aclk)
        await Timer(_NBA_SETTLE_PS, units="ps")

    async def pulse_start(self) -> None:
        # Preload MemoryModel with the data the reader expects BEFORE
        # firing the engine. Old hand-rolled stub generated R-data on
        # the fly via an LFSR mirror; the BFM pulls from MemoryModel,
        # so the same data has to live there ahead of time.
        self._preload_memory()
        self._rx_beats = []
        self._open_ar_ids = []
        self.bursts_overtaking = 0
        self.strays_seen = 0
        self.rlasts_seen = 0
        self.beats_interleaved = 0
        self._mid_burst = False
        self.dut.cfg_start.value = 1
        await RisingEdge(self.dut.aclk)
        await Timer(_NBA_SETTLE_PS, units="ps")
        self.dut.cfg_start.value = 0
        await RisingEdge(self.dut.aclk)

    async def inject_stray(self, *, rid: int, data: int, last: int = 1) -> None:
        """Put one unsolicited R beat on the bus through the slave BFM's own
        R channel (queued behind whatever it is sending), on an ID the
        reader has not issued."""
        pkt = self.slave.r_channel.create_packet(data=data & self.MASK_DATA,
                                                 id=rid, resp=0, last=last)
        await self.slave.r_channel.send(pkt)

    async def wait_rlasts(self, n: int, timeout_cycles: int = 100_000) -> None:
        """Wait until n RLAST handshakes have been seen at the pins this run."""
        for _ in range(timeout_cycles):
            await RisingEdge(self.dut.aclk)
            if self.rlasts_seen >= n:
                return
        raise TimeoutError(f"only {self.rlasts_seen} of {n} RLASTs seen")

    async def start_on_first_done_cycle(self, timeout_cycles: int = 200_000) -> int:
        """A blind re-arm: pulse cfg_start in the FIRST cycle the engine's
        FSM is in S_DONE (one cycle after the run's final beat was taken),
        without waiting for cfg_done. The cfg_* inputs must already hold
        the next run's program and its memory must already be preloaded
        (preload_for_current_program). Returns the cycle count waited."""
        S_DONE = 3
        for k in range(timeout_cycles):
            await RisingEdge(self.dut.aclk)
            await Timer(_NBA_SETTLE_PS, units="ps")
            if int(self.dut.r_state.value) == S_DONE:
                self._rx_beats = []
                self._open_ar_ids = []
                self.bursts_overtaking = 0
                self.strays_seen = 0
                self.rlasts_seen = 0
                self.beats_interleaved = 0
                self._mid_burst = False
                self.dut.cfg_start.value = 1
                await RisingEdge(self.dut.aclk)
                await Timer(_NBA_SETTLE_PS, units="ps")
                self.dut.cfg_start.value = 0
                return k
        raise TimeoutError("the engine never reached S_DONE")

    def preload_for_current_program(self) -> None:
        """Preload memory for the program last written by program(),
        without starting (for a blind re-arm)."""
        self._preload_memory()

    async def wait_for_done(self, timeout_cycles: int = 200_000) -> None:
        """Wait for cfg_done only (no CRC check), so a scenario can log the
        run's counts before it judges them."""
        for _ in range(timeout_cycles):
            await RisingEdge(self.dut.aclk)
            await Timer(_NBA_SETTLE_PS, units="ps")
            if int(self.dut.cfg_done.value):
                return
        raise TimeoutError(f"cfg_done did not assert within {timeout_cycles} cycles")

    async def wait_done(self, timeout_cycles: int = 200_000) -> None:
        for _ in range(timeout_cycles):
            await RisingEdge(self.dut.aclk)
            await Timer(_NBA_SETTLE_PS, units="ps")
            if int(self.dut.cfg_done.value):
                self.check_actual_crc()
                return
        raise TimeoutError(
            f"cfg_done did not assert within {timeout_cycles} cycles"
        )

    # ---- CRC cross-check (reference independent of the DUT) ----

    def expected_lfsr_words(self, count: int, seed=None):
        seed = seed if seed not in (None, 0) else self.LFSR_DEFAULT_SEED
        return _shared_lfsr(seed=seed, taps=self.LFSR_TAPS,
                            cycles=count - 1, width=32, include_seed=True)

    @staticmethod
    def _crc32_words(words) -> int:
        """Standard CRC-32 (reflected) over 32-bit words, little-end byte
        first -- the block's dataint_crc config (CRC_REFIN/REFOUT=1, matching
        the slave-side blocks so the family's CRCs interchange)."""
        from crc import Calculator, Configuration
        cfg = Configuration(width=32, polynomial=0x04C11DB7,
                            init_value=0xFFFFFFFF, final_xor_value=0xFFFFFFFF,
                            reverse_input=True, reverse_output=True)
        data = bytearray()
        for w in words:
            data += (int(w) & 0xFFFFFFFF).to_bytes(4, 'little')
        return Calculator(cfg).checksum(bytes(data))

    def expected_crc32(self, count: int, seed=None) -> int:
        """The WRITER's CRC: CRC-32 over the first `count` LFSR words. This
        is what o_actual_crc must equal on a clean wire, and must NOT equal
        when the read data is wrong (memory-controllers ISSUE-011: the
        reader used to hash its regenerated stream, so it matched always)."""
        return self._crc32_words(self.expected_lfsr_words(count, seed=seed))

    def received_crc32(self) -> int:
        """Reference for o_actual_crc computed from the R beats the DUT
        accepted this run (recorded at its pins, in arrival order): CRC-32
        over lane 0 of every beat, inverted if any beat's 32-bit lanes
        disagree. Independent of the DUT's internals."""
        rep = (self.AXI_DATA_WIDTH + 31) // 32
        lane0s, split = [], False
        for beat in self._rx_beats:
            l0 = beat & 0xFFFFFFFF
            lane0s.append(l0)
            want = 0
            for s in range(rep):
                want |= l0 << (32 * s)
            if beat != (want & self.MASK_DATA):
                split = True
        crc = self._crc32_words(lane0s)
        return crc ^ 0xFFFFFFFF if split else crc

    def check_actual_crc(self) -> None:
        if getattr(self, 'data_mode', 1) != 0:
            return
        if self.expect_crc_refused:
            assert int(self.dut.o_actual_crc_valid.value) == 0, (
                "o_actual_crc_valid asserted on an LFSR-mode run whose bursts "
                "came back out of AR order: the arrival-order CRC cannot be "
                "the writer's and must be refused (BUG-043)")
            return
        assert int(self.dut.o_actual_crc_valid.value) == 1, \
            "o_actual_crc_valid not asserted after cfg_done (LFSR mode)"
        count = self._preload_txn_count * self._preload_burst_len
        assert len(self._rx_beats) == count, (
            f"R beat recorder saw {len(self._rx_beats)} beats, want {count}")
        got = int(self.dut.o_actual_crc.value)
        want = self.received_crc32()
        assert got == want, (
            f"o_actual_crc mismatch: got 0x{got:08X}, want 0x{want:08X} "
            f"(CRC of the {count} received beats)")
