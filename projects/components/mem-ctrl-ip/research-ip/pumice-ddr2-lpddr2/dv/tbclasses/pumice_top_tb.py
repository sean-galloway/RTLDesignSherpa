# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway

"""Test-bench harness for pumice_top.

Three live BFMs glued to one DUT:

  * APBMaster + RegisterMap                          → CSR programming
  * AXI4MasterWrite + AXI4MasterRead + AXI4Sequence  → host traffic
  * DFISlavePHY + MemoryModel + AddressMapping       → DFI loopback +
                                                       preloadable DRAM

The DFI side is the framework's full DFISlavePHY BFM, bound through
the dv/tb/pumice_top_tb_top.sv alias module (`phy_dfi_*` ports
shadow the DUT's `dfi_*` ports so the BFM auto-binds without per-DUT
plumbing). The BFM uses MemoryModel for storage — preload via
`tb.preload_memory(byte_addr, data)` and inspect via
`tb.peek_memory(byte_addr, length)`.
"""

from __future__ import annotations

import logging
import os
from typing import Optional, Sequence

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, RisingEdge, Timer

from CocoTBFramework.components.apb.apb_components import APBMaster
from CocoTBFramework.components.apb.apb_packet import APBPacket
from CocoTBFramework.components.axi4.axi4_interfaces import (
    AXI4MasterRead, AXI4MasterWrite,
)
from CocoTBFramework.components.axi4.axi4_sequence import (
    AXI4Sequence, run_axi4_sequence,
)
from CocoTBFramework.components.dfi.dfi_base import DFIBase
from CocoTBFramework.components.dfi.dfi_monitor import DFIMonitor
from CocoTBFramework.components.dfi.dfi_packet import DRAMCommand
from CocoTBFramework.components.dfi.dfi_signals import DFIVersion, MemoryType
from CocoTBFramework.components.dfi.dfi_slave_phy import DFISlavePHY
from CocoTBFramework.components.dfi.dram_state import (
    AddressMapping, DramStateModel, ViolationPolicy,
)
from CocoTBFramework.components.shared.memory_model import MemoryModel

from TBClasses.apb.register_map import RegisterMap

from tbclasses.pumice_dram_configs import describe, dram_config


class DDR2LPDDR2TopTB:
    """End-to-end TB for pumice_top."""

    REGMAP_FILE = os.path.join(
        os.path.dirname(__file__), "pumice_regmap.py"
    )

    def __init__(self, dut, *, mc_period_ns: Optional[float] = None, pclk_period_ns: int = 10,
                 axi_data_width: int = 64, axi_id_width: int = 4,
                 axi_addr_width: int = 32,
                 dram_beat_width: int | None = None,
                 num_ranks: int = 1, num_banks: int = 8,
                 row_width: int = 14, col_width: int = 10,
                 dram_bl: int = 8,
                 dram_device_bytes: int | None = None,
                 dram_point: Optional[str] = None) -> None:
        self.dut = dut
        self.log = logging.getLogger("pumice_top_tb")
        self.log.setLevel(logging.INFO)
        # The DRAM operating point (pumice_dram_configs): clock, controller
        # timings and the DRAM model's timings all come from it. Default: the
        # board's part and clock at this bench's burst length.
        self.dram_model, self.dram_ctrl, self.dram_meta = dram_config(
            dram_point or {4: "board_ddr2_300", 8: "board_ddr2_300_bl8"}[dram_bl])
        self.mc_period_ns = mc_period_ns or self.dram_meta["aclk_ns"]
        self.pclk_period_ns = pclk_period_ns
        self.axi_data_width = axi_data_width
        self.axi_id_width = axi_id_width
        self.axi_addr_width = axi_addr_width

        # DRAM geometry
        self.num_ranks = num_ranks
        self.num_banks = num_banks
        self.row_width = row_width
        self.col_width = col_width
        # AXI beat bytes — used by the AXI-side snoop scoreboards (s_axi_*).
        self.bytes_per_beat = axi_data_width // 8
        # TASK-GEAR: DFI/DRAM beat bytes — the MemoryModel line size + the
        # DFISlavePHY access granularity. Default (None) => beat==AXI (GEAR=1).
        self.dram_beat_width = dram_beat_width or axi_data_width
        self.dram_beat_bytes = self.dram_beat_width // 8
        # PHYSICAL device width. The board carries an MT47H64M16 -- x16, so 2
        # bytes -- while a pumice DRAM beat here is wider. Those are different
        # quantities and the RTL already treats them so:
        # BYTE_OFFSET_WIDTH = clog2(DRAM_DEVICE_WIDTH/8) sets the column
        # granularity, and BL_SHIFT = clog2(beat/device) scales JEDEC BL into
        # pumice beats. The model has to be told the same split, or the RTL
        # decodes an address at device granularity while MemoryModel stores at
        # beat granularity and the write lands somewhere else.
        # Default = beat (ratio 1) reproduces the previous single-granularity
        # behaviour exactly.
        self.dram_device_bytes = dram_device_bytes or self.dram_beat_bytes

        # Address mapping mirrors the RTL's default ROW_MAJOR scheme:
        #   byte_addr = {row, bank, col, byte_off}
        # AddressMapping decodes flat-column-index → (rank, bank, row, col).
        # For preload byte_addr we use the same packing the RTL applies.
        # ROW_MAJOR with rank in the top bits when NUM_RANKS>1 — matches
        # the RTL addr_mapper default for the rank parameter.
        mapping_str = ("rank|row|bank|col" if num_ranks > 1
                       else "row|bank|col")
        self.mapping = AddressMapping(
            num_ranks=num_ranks,
            num_banks=num_banks,
            num_rows=1 << row_width,
            num_cols=1 << col_width,
            mapping=mapping_str,
        )

        # Backing memory model — preloadable + inspectable. One line == one
        # DFI beat = bytes_per_beat bytes.
        num_lines = num_ranks * num_banks * (1 << row_width) * (1 << col_width)
        self.memory = MemoryModel(
            num_lines=num_lines,
            bytes_per_line=self.dram_device_bytes,
            log=self.log,
        )

        # Single source of truth for DRAM burst length. The controller's
        # MR0 default is BL=4 for DDR2 (see init_sequencer's
        # DDR2_MR0_DEFAULT). We drive the SAME value into:
        #   * wr_beat_sequencer.bl_i — so the controller pads short AXI
        #     bursts to BL DRAM beats with masked padding
        #   * DFISlavePHY.beats_per_burst — so the slave queues the same
        #     number of pending writes per WR command
        # Both knobs MUST match; if they diverge the slave drops or
        # over-queues beats and writes get corrupted.
        # MUST match the RTL's DRAM_BL: it sizes the DFI model's burst
        # (beats_per_burst below), so a mismatch makes the model return a
        # different number of words than the controller's read CAM waits for
        # and the read simply never completes -- an AR handshake with zero R
        # beats and no error anywhere.
        #
        # This was hardcoded to 4 and went stale when commit 72a73fe2 moved
        # DDR2 to BL8 for the on-silicon read fix. A constructor parameter is
        # the point: the TB cannot track an RTL parameter it does not take.
        self.dram_bl = dram_bl
        self.dfi_base = DFIBase(
            dfi_version=DFIVersion.V2_1,
            memory_type=MemoryType.DDR2,
            timings=self.dram_model,
            mapping=self.mapping,
            beats_per_burst=self.dram_bl,
        )

        self.apb4_master: Optional[APBMaster] = None
        self.axi_master_wr: Optional[AXI4MasterWrite] = None
        self.axi_master_rd: Optional[AXI4MasterRead] = None
        self.reg_map: Optional[RegisterMap] = None
        self.dfi_slave: Optional[DFISlavePHY] = None
        self.dfi_monitor: Optional[DFIMonitor] = None
        # AXI WR snoop — per-beat (byte_addr, data_int) records built
        # by a coroutine that watches s_axi_aw + s_axi_w. Indexed by
        # byte_addr; the test compares against peek_memory after writes
        # drain to localize AXI-WR → DFI-WR → memory corruption.
        self.axi_wr_snoop: dict = {}
        self._axi_wr_snoop_task = None
        # AXI RD snoop — list of (byte_addr, data_int) for every AXI R
        # beat the controller returns. Built by snooping s_axi_ar +
        # s_axi_r and pairing by id (AXI4 same-id in-order semantics).
        # verify_axi_rd_matches_memory() compares against the DFI
        # MemoryModel at each byte addr — snarfing/OOO are transparent
        # because we lookup by the actual byte addr the engine asked for.
        self.axi_rd_snoop: list = []
        self._axi_rd_snoop_task = None

    # ---- bring-up ---------------------------------------------------------

    async def reset(self, *, mem_type: str = "DDR2",
                    init_complete_delay: int = 20) -> None:
        """Apply mc_clk + pclk reset; tie off externals; release.

        Args:
            mem_type: ``"DDR2"`` (default) or ``"LPDDR2"`` — drives
                `memtype_i`. LPDDR2 selects a different MR walk in
                `init_sequencer` and the LPDDR2 CA-bus encoding in
                `dfi_cmd_formatter`.
            init_complete_delay: cycles to wait before asserting
                `phy_dfi_init_complete`. Long values can be used to
                exercise the init_sequencer's wait branches.
        """
        self.dut.memtype_i.value      = 1 if mem_type.upper() == "LPDDR2" else 0
        self.dut.t_phy_wrlat_i.value  = 4
        self.dut.t_rddata_en_i.value  = 4
        self.dut.rd_in_order_i.value  = 1
        self.dut.cap_lookahead_max_i.value = 0
        self.dut.cap_synth_mask_i.value    = 0b111

        # DFI PHY-side inputs that the BFM does NOT drive (init_complete,
        # ctrlupd_ack, phyupd_req/type). The BFM owns rddata + rddata_valid.
        self.dut.phy_dfi_init_complete.value = 0
        self.dut.phy_dfi_ctrlupd_ack.value   = 0
        self.dut.phy_dfi_phyupd_req.value    = 0
        self.dut.phy_dfi_phyupd_type.value   = 0

        # APB master signals (BFM will re-drive)
        self.dut.s_apb_PSEL.value    = 0
        self.dut.s_apb_PENABLE.value = 0
        self.dut.s_apb_PADDR.value   = 0
        self.dut.s_apb_PWRITE.value  = 0
        self.dut.s_apb_PWDATA.value  = 0
        self.dut.s_apb_PSTRB.value   = 0
        self.dut.s_apb_PPROT.value   = 0

        cocotb.start_soon(Clock(self.dut.mc_clk,
                                self.mc_period_ns, units="ns").start())
        cocotb.start_soon(Clock(self.dut.pclk,
                                self.pclk_period_ns, units="ns").start())

        self.dut.mc_rst_n.value = 0
        self.dut.presetn.value  = 0
        await Timer(80, units="ns")
        self.dut.mc_rst_n.value = 1
        self.dut.presetn.value  = 1
        await ClockCycles(self.dut.mc_clk, 10)

        # Assert dfi_init_complete a few cycles after reset (the DUT's
        # init_sequencer waits for this before promoting init_done).
        async def _init_complete_after(n: int) -> None:
            await ClockCycles(self.dut.mc_clk, n)
            self.dut.phy_dfi_init_complete.value = 1
        cocotb.start_soon(_init_complete_after(init_complete_delay))

    def init_dfi_slave(self, *,
                       strict_violations: bool = False,
                       strict_timing: bool = False,
                       read_latency: int = 0,
                       write_latency: int = 0) -> DFISlavePHY:
        """Instantiate the DFISlavePHY BFM bound to phy_dfi_* signals.

        Call AFTER reset() so the bus is live when the BFM samples it.
        The BFM owns dfi_rddata / dfi_rddata_valid and writes wrdata
        into self.memory keyed by (rank, bank, row, col) → flat index.

        `strict_violations=False` (default) demotes the BFM's HARD
        violations to SOFT so the test only fails on data mismatches.
        Flip it on to enforce full JEDEC timing checking — the
        controller and the model take their timings from the same DRAM
        point (`dram_point`).

        `strict_timing=True` makes the BFM model the REAL PHY data cadence:
        reads return exactly `read_latency` cycles after the controller
        asserts dfi_rddata_en (not self-timed off the RD command), and writes
        are captured at command + `write_latency` (not on any wrdata_en). This
        is the faithful board behavior — the lenient default self-times off the
        command and ignores the controller's data-enable cadence, which hides
        exactly the kind of cadence bug that fails on silicon but passes the
        zero-latency DFI loopback. Board-matching values: write_latency=0
        (t_phy_wrlat=0, pre-pull concurrent), read_latency≈the a7ddrphy
        rddata_en→rddata_valid delay.
        """
        # Env overrides so any existing test can be run board-faithful without
        # editing it: DFI_STRICT_TIMING=1, DFI_READ_LATENCY=N, DFI_WRITE_LATENCY=N.
        import os as _os
        from CocoTBFramework.components.dfi.dfi_timing import DFITimingProfile
        if _os.environ.get("DFI_STRICT_TIMING", "") in ("1", "true", "True"):
            strict_timing = True
        read_latency  = int(_os.environ.get("DFI_READ_LATENCY",  read_latency))
        write_latency = int(_os.environ.get("DFI_WRITE_LATENCY", write_latency))
        # PHY-agnostic timing profile (hook surface). DFI_PROFILE selects a
        # preset (ideal|a7ddrphy|strict_dram); default None => idealized loopback
        # (unless the legacy strict_timing arg/env is set). See dfi_timing.py.
        _prof = _os.environ.get("DFI_PROFILE", "").strip().lower()
        _timing = None
        if _prof in ("a7", "a7ddrphy"):
            _timing = DFITimingProfile.a7ddrphy(read_latency=read_latency,
                                                write_latency=write_latency)
        elif _prof in ("strict", "strict_dram"):
            _timing = DFITimingProfile.strict_dram(read_latency=read_latency,
                                                   write_latency=write_latency)
        elif _prof in ("ideal",):
            _timing = DFITimingProfile.ideal()
        self.dfi_slave = DFISlavePHY(
            self.dut, self.dut.mc_clk,
            base=self.dfi_base, memory=self.memory,
            timing=_timing,
            strict_read_timing=strict_timing,
            strict_write_timing=strict_timing,
            read_latency=read_latency,
            write_latency=write_latency,
            # One DFI PHASE's data slice == the pumice DRAM beat. DFISlavePHY
            # defaults this to the memory line, which is now the DEVICE word --
            # so it must be passed explicitly or a device-narrower-than-beat
            # build silently frames the DFI bus at device granularity.
            dfi_phase_bytes=self.dram_beat_bytes,
        )
        if not strict_violations:
            self.dfi_slave.dram = DramStateModel(
                timings=self.dfi_base.timings,
                num_banks=self.dfi_base.mapping.num_banks,
                policy=ViolationPolicy(hard=frozenset()),
            )
        return self.dfi_slave

    def start_axi_wr_snoop(self, axi_path=None) -> None:
        """Spawn a coroutine that watches s_axi_aw + s_axi_w + s_axi_wlast
        and records every AXI WR beat into ``self.axi_wr_snoop`` keyed
        by byte address.

        Args:
            axi_path: The scope where ``s_axi_*`` signals live. Defaults
                to ``self.dut`` (for envs where the controller's slave
                port is exposed at the top). For envs that wrap the
                controller (e.g. NexysA7's ``u_dut.u_ctrl``), pass that
                handle so the snoop reaches the real signals.

        Stop with ``stop_axi_wr_snoop()`` or just let it run until sim end.
        """
        import cocotb as _cocotb
        if self._axi_wr_snoop_task is not None:
            return
        self._axi_wr_path = axi_path if axi_path is not None else self.dut
        self._axi_wr_snoop_task = _cocotb.start_soon(self._axi_wr_snoop_loop())

    def stop_axi_wr_snoop(self) -> None:
        if self._axi_wr_snoop_task is not None:
            self._axi_wr_snoop_task.kill()
            self._axi_wr_snoop_task = None

    async def _axi_wr_snoop_loop(self) -> None:
        """Per-cycle snoop: track AW handshakes into a FIFO, walk each
        AW's burst on every W handshake, store data at the beat's byte
        addr. Pure observer, no drive."""
        from collections import deque as _dq
        from cocotb.triggers import RisingEdge as _RisingEdge
        aw_q: _dq = _dq()
        cur_aw_addr = None
        cur_beat_idx = 0
        bytes_per_beat = self.bytes_per_beat
        mask = (1 << (bytes_per_beat * 8)) - 1
        while True:
            await _RisingEdge(self.dut.mc_clk)
            # AW handshake
            try:
                awv = int(self.dut.s_axi_awvalid.value)
                awr = int(self.dut.s_axi_awready.value)
            except Exception:
                continue
            if awv and awr:
                addr = int(self.dut.s_axi_awaddr.value)
                aw_q.append(addr)
            # W handshake
            try:
                wv = int(self.dut.s_axi_wvalid.value)
                wr = int(self.dut.s_axi_wready.value)
            except Exception:
                continue
            if wv and wr:
                if cur_aw_addr is None:
                    if not aw_q:
                        continue  # W before AW — skip (early sim edge)
                    cur_aw_addr = aw_q.popleft()
                    cur_beat_idx = 0
                wd = int(self.dut.s_axi_wdata.value) & mask
                byte_addr = cur_aw_addr + cur_beat_idx * bytes_per_beat
                self.axi_wr_snoop[byte_addr] = wd
                cur_beat_idx += 1
                if int(self.dut.s_axi_wlast.value):
                    cur_aw_addr = None
                    cur_beat_idx = 0

    def start_axi_rd_snoop(self) -> None:
        """Spawn a coroutine that watches s_axi_ar + s_axi_r and
        records every AXI R beat (byte_addr, returned_data_int) into
        ``self.axi_rd_snoop``. Pair ARs to R bursts by id (AXI4 same-id
        in-order semantics).
        """
        import cocotb as _cocotb
        if self._axi_rd_snoop_task is not None:
            return
        self._axi_rd_snoop_task = _cocotb.start_soon(self._axi_rd_snoop_loop())

    def stop_axi_rd_snoop(self) -> None:
        if self._axi_rd_snoop_task is not None:
            self._axi_rd_snoop_task.kill()
            self._axi_rd_snoop_task = None

    async def _axi_rd_snoop_loop(self) -> None:
        """Per-cycle: track AR handshakes into per-id FIFOs; on each
        R handshake, peek the head pending AR for that id and compute
        this beat's byte address."""
        from collections import deque as _dq
        from cocotb.triggers import RisingEdge as _RisingEdge
        # per-id deque of pending (base_addr, len_minus_1, beats_returned)
        pending: dict = {}
        bytes_per_beat = self.bytes_per_beat
        rdata_mask = (1 << (bytes_per_beat * 8)) - 1
        while True:
            await _RisingEdge(self.dut.mc_clk)
            try:
                arv = int(self.dut.s_axi_arvalid.value)
                arr = int(self.dut.s_axi_arready.value)
            except Exception:
                continue
            if arv and arr:
                arid  = int(self.dut.s_axi_arid.value)
                addr  = int(self.dut.s_axi_araddr.value)
                alen  = int(self.dut.s_axi_arlen.value)
                pending.setdefault(arid, _dq()).append([addr, alen, 0])
            try:
                rv = int(self.dut.s_axi_rvalid.value)
                rr = int(self.dut.s_axi_rready.value)
            except Exception:
                continue
            if rv and rr:
                rid = int(self.dut.s_axi_rid.value)
                rdata = int(self.dut.s_axi_rdata.value) & rdata_mask
                q = pending.get(rid)
                if q:
                    head = q[0]
                    base, alen, beat_idx = head
                    byte_addr = base + beat_idx * bytes_per_beat
                    self.axi_rd_snoop.append((byte_addr, rdata, rid))
                    head[2] = beat_idx + 1
                    if int(self.dut.s_axi_rlast.value):
                        q.popleft()

    def verify_axi_rd_matches_memory(
        self,
    ) -> Optional[tuple]:
        """Compare every AXI R beat the controller returned (snooped on
        s_axi_r* + AR-pairing) against the DFI MemoryModel state at the
        same byte address. A mismatch means the controller delivered
        wrong data on the R channel for that byte addr — pure RD-path
        corruption (rd_cl_aligner / axi_intake R-emit / scheduler RD
        pick / wr2rd_forward).

        Note: this verifies that R data matches MEMORY, not that the
        engine got what it expected. Snarfing + OOO are transparent —
        we look up by the actual byte address the engine requested.

        Returns:
            None if every snooped AXI R beat matches memory.
            (byte_addr, expected_int, actual_int, rid) of the first
            mismatch.
        """
        bpb = self.bytes_per_beat
        for byte_addr, actual_int, rid in self.axi_rd_snoop:
            mem_bytes = bytes(self.memory.read(byte_addr, bpb))
            mem_int = int.from_bytes(mem_bytes, "little")
            if actual_int != mem_int:
                return (byte_addr, mem_int, actual_int, rid)
        return None

    def verify_memory_matches_axi_wr(
        self,
    ) -> Optional[tuple]:
        """Compare every (byte_addr, data) the AXI WR snoop captured
        against the DFISlavePHY's MemoryModel state. A mismatch means
        the controller corrupted on the way from AXI WR → DFI WR →
        memory (since the BFM is known-good, that points at the
        controller).

        Call after wr_done + a small drain delay so all DFI WR data has
        landed in memory.

        Returns:
            None if every snooped AXI WR beat matches memory.
            (byte_addr, expected_int, actual_int) of the first mismatch.
        """
        bpb = self.bytes_per_beat
        for byte_addr, expected_int in self.axi_wr_snoop.items():
            actual_bytes = bytes(self.memory.read(byte_addr, bpb))
            actual_int = int.from_bytes(actual_bytes, "little")
            if actual_int != expected_int:
                return (byte_addr, expected_int, actual_int)
        return None

    def init_dfi_monitor(self) -> DFIMonitor:
        """Passive DFIMonitor that captures every ACT / RD / WR / PRE /
        REF command and every wrdata / rddata beat into per-sub-interface
        queues (command_q, write_data_q, read_data_q). Use the verify_*
        helpers below to walk those queues post-test.

        Wires to the same `phy_dfi_*` signal cluster as the DFISlavePHY;
        purely observational, doesn't drive anything.
        """
        self.dfi_monitor = DFIMonitor(
            self.dut, self.dut.mc_clk, side="phy",
            title="dfi_phy_monitor",
        )
        return self.dfi_monitor

    # ---- BFM bring-up -----------------------------------------------------

    def init_register_map(self) -> RegisterMap:
        self.reg_map = RegisterMap(
            self.REGMAP_FILE,
            apb_data_width=32, apb_addr_width=12,
            start_address=0x0, log=self.log,
        )
        return self.reg_map

    def init_apb4_master(self) -> APBMaster:
        self.apb4_master = APBMaster(
            entity=self.dut, title="DDR2 CSR APB", prefix="s_apb",
            clock=self.dut.pclk, bus_width=32, addr_width=12, log=self.log,
        )
        return self.apb4_master

    def init_axi_masters(self) -> tuple[AXI4MasterWrite, AXI4MasterRead]:
        self.axi_master_wr = AXI4MasterWrite(
            self.dut, self.dut.mc_clk, prefix="s_axi",
            data_width=self.axi_data_width, id_width=self.axi_id_width,
            addr_width=self.axi_addr_width, log=self.log,
        )
        self.axi_master_rd = AXI4MasterRead(
            self.dut, self.dut.mc_clk, prefix="s_axi",
            data_width=self.axi_data_width, id_width=self.axi_id_width,
            addr_width=self.axi_addr_width, log=self.log,
        )
        return self.axi_master_wr, self.axi_master_rd

    def set_axi_timing_profile(self, profile_name: str = "backtoback") -> None:
        """Apply an AXI_RANDOMIZER_CONFIGS profile to every AXI channel.

        BFM default timing inserts bubbles on valid/ready, which DOESN'T
        match what real engine traffic looks like (the engine's
        axi4_master_wr_injector drives every cycle). Use 'backtoback'
        to mimic the engine. Mixing profiles per channel is a future
        extension that'll catch a much broader bug class than the
        single-profile sweep we have today — most controller-side
        scheduler / wbuf / cam tests are run with default-only timing.
        """
        from CocoTBFramework.components.shared.flex_randomizer import (
            FlexRandomizer,
        )
        from TBClasses.amba.amba_random_configs import AXI_RANDOMIZER_CONFIGS

        if self.axi_master_wr is None or self.axi_master_rd is None:
            raise RuntimeError(
                "init_axi_masters() must be called before "
                "set_axi_timing_profile()"
            )
        if profile_name not in AXI_RANDOMIZER_CONFIGS:
            raise ValueError(f"unknown profile '{profile_name}'")
        cfg = AXI_RANDOMIZER_CONFIGS[profile_name]
        # AW / W / AR — master drives valid
        self.axi_master_wr.aw_channel.randomizer = FlexRandomizer(cfg["master"])
        self.axi_master_wr.w_channel.randomizer  = FlexRandomizer(cfg["master"])
        self.axi_master_rd.ar_channel.randomizer = FlexRandomizer(cfg["master"])
        # B / R — slave drives ready
        self.axi_master_wr.b_channel.randomizer  = FlexRandomizer(cfg["slave"])
        self.axi_master_rd.r_channel.randomizer  = FlexRandomizer(cfg["slave"])
        self.log.info(f"AXI timing profile = '{profile_name}'")

    def set_axi_timing_per_channel(
        self,
        aw: str = "fast",
        w:  str = "fast",
        b:  str = "fast",
        ar: str = "fast",
        r:  str = "fast",
    ) -> None:
        """Apply a different AXI_RANDOMIZER_CONFIGS profile to each channel.

        Per-channel sweeps catch cross-channel interaction bugs that
        uniform sweeps miss — e.g. fast AW + slow_producer W can wedge
        wbuf/cam pressure differently than uniform 'slow'.
        """
        from CocoTBFramework.components.shared.flex_randomizer import (
            FlexRandomizer,
        )
        from TBClasses.amba.amba_random_configs import AXI_RANDOMIZER_CONFIGS

        if self.axi_master_wr is None or self.axi_master_rd is None:
            raise RuntimeError(
                "init_axi_masters() must be called before "
                "set_axi_timing_per_channel()"
            )
        for name in (aw, w, b, ar, r):
            if name not in AXI_RANDOMIZER_CONFIGS:
                raise ValueError(f"unknown profile '{name}'")

        m = "master"
        s = "slave"
        self.axi_master_wr.aw_channel.randomizer = FlexRandomizer(
            AXI_RANDOMIZER_CONFIGS[aw][m])
        self.axi_master_wr.w_channel.randomizer  = FlexRandomizer(
            AXI_RANDOMIZER_CONFIGS[w][m])
        self.axi_master_wr.b_channel.randomizer  = FlexRandomizer(
            AXI_RANDOMIZER_CONFIGS[b][s])
        self.axi_master_rd.ar_channel.randomizer = FlexRandomizer(
            AXI_RANDOMIZER_CONFIGS[ar][m])
        self.axi_master_rd.r_channel.randomizer  = FlexRandomizer(
            AXI_RANDOMIZER_CONFIGS[r][s])
        self.log.info(
            "AXI per-channel timing: aw=%s w=%s b=%s ar=%s r=%s",
            aw, w, b, ar, r,
        )

    # ---- Memory preload + peek -------------------------------------------

    def preload_memory(self, byte_addr: int, data: bytes | bytearray) -> None:
        """Write bytes directly into the DRAM model.

        After preload, an AXI read of `byte_addr` returns those bytes
        (assuming the controller is initialized and addr-mapped to the
        same flat index the model uses).
        """
        if not isinstance(data, (bytes, bytearray)):
            raise TypeError(f"data must be bytes/bytearray, got {type(data)}")
        self.memory.write(byte_addr, bytearray(data))

    def peek_memory(self, byte_addr: int, length: int) -> bytearray:
        """Read bytes directly from the DRAM model — verification hook."""
        return self.memory.read(byte_addr, length)

    # ---- DFI-side verification helpers -----------------------------------

    def verify_dfi_writes(
        self,
        expected: dict,
    ) -> Optional[tuple]:
        """Walk the DFI monitor's command_q for WR commands and pair
        each with the next `beats_per_burst` entries from write_data_q,
        decode each beat's byte address via the same mapping the
        DFISlavePHY uses, and compare against `expected[byte_addr]`.

        Args:
            expected: ``{byte_addr → expected_byte_value_lower_64bits}``
                — one entry per DRAM beat. Caller builds this from the
                AXI-side write data (LFSR pattern, etc.).

        Returns:
            None if every observed WR beat matches expected.
            (byte_addr, expected_int, actual_int) at the first mismatch.

        Requires ``init_dfi_monitor()`` to have been called.
        """
        if self.dfi_monitor is None:
            raise RuntimeError("verify_dfi_writes requires init_dfi_monitor()")
        from collections import deque
        wrdata_q = deque(self.dfi_monitor.write_data_q)
        open_row = {}  # bank → last-ACT row
        bpb = self.dfi_base.beats_per_burst   # DRAM beats per DFI burst
        bytes_per_beat = self.bytes_per_beat
        dfi_data_bits = self.dfi_base.field_config_for(  # 64 / 128 etc.
            __import__("CocoTBFramework.components.dfi.dfi_signals",
                       fromlist=["SubInterface"]).SubInterface.WRITE_DATA,
        ).get_field("wrdata").bit_width
        bits_per_dfi_cycle = dfi_data_bits   # 128 typical
        bits_per_beat = bytes_per_beat * 8   # 64
        dfi_rate = bits_per_dfi_cycle // bits_per_beat
        for cmd_pkt in self.dfi_monitor.command_q:
            if cmd_pkt.cmd == DRAMCommand.ACT:
                open_row[cmd_pkt.bank] = cmd_pkt.address
                continue
            if cmd_pkt.cmd != DRAMCommand.WR:
                continue
            bank = cmd_pkt.bank
            row = open_row.get(bank, 0)
            base_col = cmd_pkt.address & ((1 << self.col_width) - 1)
            for k in range(bpb):
                col_k = base_col + k
                if col_k >= self.mapping.num_cols:
                    break
                flat = self.mapping.tuple_to_flat(0, bank, row, col_k)
                byte_addr = flat * bytes_per_beat
                # Pop the next DRAM beat from write_data_q. Each DFI
                # cycle carries dfi_rate beats packed in wrdata.
                dfi_phase_in_cycle = k % dfi_rate
                if dfi_phase_in_cycle == 0:
                    if not wrdata_q:
                        return (byte_addr, expected.get(byte_addr, -1), -1)
                    cur_dfi_pkt = wrdata_q.popleft()
                # Extract this beat from the DFI cycle's packed wrdata
                shift = dfi_phase_in_cycle * bits_per_beat
                mask = (1 << bits_per_beat) - 1
                actual = (cur_dfi_pkt.wrdata >> shift) & mask
                exp = expected.get(byte_addr)
                if exp is None:
                    continue   # not in expected — skip silently
                if actual != (exp & mask):
                    return (byte_addr, exp & mask, actual)
        return None

    # ---- High-level APIs --------------------------------------------------

    async def apb_program_register(self, register: str, field: str,
                                   value: int) -> None:
        """Use the RegisterMap to encode one field-write, send via APB.

        `value` is the natural, right-justified field value
        (`page_policy_or=2`, not `2 << 2`) -- which is exactly what
        `RegisterMap.write()` wants: it shifts by the field's low bit
        itself (register_map.py:258-261).

        This method used to pre-shift by the field LSB as well. The double
        shift pushed the value clear out of the field, so the masked write
        stored ZERO and EVERY field write through here silently programmed
        0 instead of the requested value. It was invisible because nothing
        read the register back -- writing t_rp_wait=0x0B to INIT_TIMING1
        (default 0x08) left 0x00 in the field. Do not "restore" the shift.
        """
        if self.reg_map is None:
            self.init_register_map()
        if self.apb4_master is None:
            raise RuntimeError("call init_apb4_master() first")
        self.reg_map.write(register, field, value)
        cycles = self.reg_map.generate_apb_cycles()
        for c in cycles:
            await self.apb4_master.busy_send(c)
            await RisingEdge(self.dut.pclk)

    async def apb_read_register(self, address: int) -> int:
        if self.apb4_master is None:
            raise RuntimeError("call init_apb4_master() first")
        packet = APBPacket(
            pwrite=0, paddr=address, pwdata=0, pstrb=0xF, pprot=0,
            data_width=32, addr_width=12, strb_width=4,
        )
        await self.apb4_master.busy_send(packet)
        await RisingEdge(self.dut.pclk)
        return int(packet.fields.get("prdata", 0))

    async def program_defaults(self, *, dfi_rate: int = 2, dram_bl: int = 8,
                               page_policy: int = 2, t_phy_wrlat: int = 1,
                               t_rddata_en: int = 2, mem_type: str = "DDR2",
                               bank_lsb: int = 10,
                               t_refi: Optional[int] = None) -> None:
        """Program the timing / PHY / policy CSRs by name, over APB.

        This class previously programmed NOTHING -- every environment built on
        it ran pumice on CSR RESET DEFAULTS. Two of those defaults are wrong
        for a rate-2 sim and fail silently:

          * DFI_PHASE.gear_ratio resets to 2 (= 1:4, right for the board's
            fixed nphases=4). pumice computes active_rate = (RATEW'(1) <<
            gear_i) with RATEW = clog2(DFI_RATE)+1 = 2 bits, so gear_i=2
            OVERFLOWS to 0, every DFI phase reads inactive, and
            dfi_wrdata_en_o is held low. Write data and mask still appear on
            the DFI bus and the burst still returns B=OKAY -- the beats simply
            never clock into the device. A write "succeeds" and memory stays
            zero.
          * PHY_TIMING.t_rddata_en / DFI_PHASE.rd_phase likewise gate the read
            data window, and reads never return.

        The values mirror pumice_top_csr_tb.program_defaults(), which is the
        configuration the 73 passing top-level tests run under -- so an
        environment using this class now starts from the same known-good
        config instead of from whatever the RDL reset happens to be.
        """
        assert dfi_rate == self.dram_meta["ck_per_mc"], (
            f"dfi_rate {dfi_rate} against DRAM point {self.dram_meta['name']!r}, "
            f"which is 1:{self.dram_meta['ck_per_mc']}")
        assert dram_bl == self.dram_meta["BL"], (
            f"dram_bl {dram_bl} against DRAM point {self.dram_meta['name']!r}, "
            f"BL{self.dram_meta['BL']}")
        # Every timing comes from the named operating point, never typed: this
        # method used to program a tWTR without the write latency and burst
        # (memory-controllers BUG-038).
        c = self.dram_ctrl
        self.log.info("[cfg] %s", describe(self.dram_meta["name"]))
        w = self.apb_program_register
        for name in ("tRC", "tRCD", "tRP", "tRAS"):
            await w("TIMINGS_RC_RCD_RP_RAS", name, c[name])
        await w("TIMINGS_RFC_REFI", "tRFC", c["tRFC"])
        await w("TIMINGS_RFC_REFI", "tREFI", c["tREFI"] if t_refi is None else t_refi)
        for name in ("tRRD", "tFAW", "tWTR", "tCCD"):
            await w("TIMINGS_RRD_FAW_WTR_CCD", name, c[name])
        await w("TIMINGS_CL_CWL_WR", "CL", self.dram_meta["CL"])
        await w("TIMINGS_CL_CWL_WR", "CWL", self.dram_meta["CWL"])
        await w("TIMINGS_CL_CWL_WR", "tWR", c["tWR"])
        await w("TIMINGS_RTP_RTW", "tRTP", c["tRTP"])
        await w("TIMINGS_RTP_RTW", "tRTW", c["tRTW"])
        await w("DFI_PHASE", "rd_phase", 0)
        await w("DFI_PHASE", "wr_phase", 0)
        await w("DFI_PHASE", "gear_ratio", dfi_rate.bit_length() - 1)
        await w("DFI_PHASE", "bl", dram_bl)
        await w("PHY_TIMING", "t_phy_wrlat", t_phy_wrlat)
        await w("PHY_TIMING", "t_rddata_en", t_rddata_en)
        await w("PHY_TIMING", "memtype", 1 if mem_type.upper() == "LPDDR2" else 0)
        await w("PHY_TIMING", "refresh_burst", 1)
        await w("REFRESH_TUNING", "page_policy_or", page_policy)
        await w("ADDR_MAP", "bank_lsb", bank_lsb)

        # Read gear_ratio back: it is the one field whose misprogramming is
        # invisible from the AXI side (writes still get B=OKAY), so verify it
        # at the source rather than discovering it as "memory stayed zero".
        want = dfi_rate.bit_length() - 1
        rb = await self.apb_read_register(
            int(self.reg_map.registers["DFI_PHASE"]["address"], 16))
        got = (rb >> 7) & 0x3
        assert got == want, (
            f"DFI_PHASE.gear_ratio readback {got} != {want} (raw {rb:#010x})")
        self.log.info("program_defaults: gear_ratio=%d bl=%d t_rddata_en=%d",
                      got, dram_bl, t_rddata_en)

    async def wait_for_init_done(self, timeout_cycles: int = 10_000) -> None:
        for _ in range(timeout_cycles):
            val = await self.apb_read_register(0x004)  # STATUS
            if val & 0x1:
                self.log.info("init_done observed")
                return
            await ClockCycles(self.dut.pclk, 50)
        raise AssertionError("init_done never asserted within timeout")

    async def run_sequence(self, seq: AXI4Sequence) -> Sequence[dict]:
        if self.axi_master_wr is None or self.axi_master_rd is None:
            raise RuntimeError("call init_axi_masters() first")
        return await run_axi4_sequence(
            seq, master_wr=self.axi_master_wr,
            master_rd=self.axi_master_rd, log=self.log,
        )
