"""
STREAM harness testbench -- the shared UART transport.

Drives the stream_harness module through its UART interface using
the CocoTBFramework UARTMaster and UARTMonitor BFMs.  All host-visible
operations (register access, descriptor loading, CRC readback, trace dump)
are exercised through the same UART command protocol the real FPGA uses.

For simulation speed, UART_BAUD is overridden to ~12.5 MHz
(CLKS_PER_BIT=8) so each byte takes ~80 ns instead of ~87 us.

Architecture:
    UARTMaster  --> i_uart_rx  --> uart_axil_bridge
    UARTMonitor <-- o_uart_tx  <-- uart_axil_bridge
    (inside the harness: AXIL decode -> CSR / desc_ram / STREAM / debug_sram)

SHARED BY BOTH BUILDS, which is why it sits at COMPONENT level rather than in
either build's dv/. build-mon and build-perf elaborate the same stream_harness
with different parameters; the UART command protocol they speak to it is
identical, so there is one transport class and no copy to drift.

(It was previously reachable only from the pre-migration perf tree, and
build-mon's test loaded it by absolute path through a block commented
TRANSITIONAL. That hook is gone -- see [[flow-migration]].)

Author: RTL Design Sherpa
Created: 2026-04-10
"""

import os
import sys
import cocotb
from cocotb.triggers import RisingEdge, Timer
from cocotb._bridge import bridge

from TBClasses.shared.utilities import get_repo_root
from TBClasses.shared.tbbase import TBBase

repo_root = get_repo_root()
sys.path.insert(0, repo_root)
from CocoTBFramework.components.uart import UARTMaster, UARTMonitor  # noqa: F401
# The SHARED sim half of the char harness. make_uart_channel builds the one
# UARTMaster/UARTMonitor pair and presents it as a ByteChannel;
# UARTAxiBridge(channel=...) speaks the W/R ASCII protocol over it -- the SAME
# object the board's host programs drive through a serial port. See
# vault/handbook/tools/uart-harness-equivalence.md: "Don't hand-roll W/R formatting in a
# sim-only bridge -- reuse UARTAxiBridge via channel injection, or the byte
# streams drift." This tb did exactly that for four campaigns; see
# [[uart-harness]] in the vault for what it cost.
from TBClasses.harness.cocotb_axil_bridge import make_uart_channel
from TBClasses.harness.byte_channel import TracingChannel

# The area's path authority puts bin/ (descriptor_builder, stream_addrs,
# harness_addrs) on sys.path. This used to be a hand-built absolute path into
# projects/NexysA7/.../flows-stream-bridge/host, which is precisely the kind of
# reach that survives a relocation and then compiles the wrong tree.
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                '..', '..', 'bin'))
import stream_env  # noqa: F401  (import side effect: sys.path setup)
# The SAME bridge class the board's host programs use (projects/fpga-systems/bin/).
# stream_env put that dir on sys.path.
from uart_axi_bridge import UARTAxiBridge  # noqa: E402
from descriptor_builder import DescriptorBuilder, CharConfig
# STREAM register addresses resolved BY NAME from stream_regmap.py -- never
# hardcode addresses (a hardcoded copy drifting from the regmap is exactly what
# broke the perf path when the monitors relocated to 0x1000+).
from stream_addrs import A, compose as _scompose
from harness_addrs import H, compose  # by-name harness CSR access (never hardcode offsets)
from bridge_windows import monbus_capture_window, monbus_err_window  # comp_sram / stream_err windows, by name
import obs_addrs as _obs  # observer regblock, by name (both observers share it)


# =========================================================================
# Memory map constants (must match stream_harness parameters)
# =========================================================================
STREAM_APB_BASE    = 0x0000_0000
HARNESS_CSR_BASE   = 0x0001_0000
DESC_RAM_BASE      = 0x0002_0000

# Harness CSR offsets
CSR_CTRL              = H("CTRL")
CSR_STATUS            = H("STATUS")
CSR_DBG_WR_PTR        = H("DBG_WR_PTR")
CSR_DBG_OVERFLOW      = H("DBG_OVERFLOW")
CSR_CRC_RD_EXPECTED   = H("CRC_RD_EXPECTED")
CSR_CRC_WR_EXPECTED   = H("CRC_WR_EXPECTED")
CSR_CRC_WR_COMPUTED   = H("CRC_WR_COMPUTED")
CSR_CRC_MATCH         = H("CRC_MATCH")

# Per-channel CRC verification (multi-channel). Up to 8 channels supported
# in the layout; only NUM_CHANNELS slots are populated by the harness.
CSR_CRC_RD_PER_CH_BASE= H("CRC_RD_PER_CH0")   # 0x60+4*ch
CSR_CRC_WR_PER_CH_BASE= H("CRC_WR_PER_CH0")   # 0x80+4*ch
CSR_CRC_VALID_MASK    = H("CRC_VALID_MASK")   # [NC-1:0]
CSR_CRC_MATCH_MASK    = H("CRC_MATCH_MASK")   # [NC-1:0]

# Channel launch. STREAM owns both halves now: stage each channel's 64-bit
# descriptor address in CHx_CTRL_{LOW,HIGH} (0x000-0x03F, ordinary stored
# registers -- writing them does NOT kick), then write KICK_ENABLE once with a
# channel bitmask. Every selected channel starts on the same aclk cycle, so a
# multi-channel run measures real concurrency instead of a staggered start.
#
# This replaces the harness KICK_GO CSR, which shadowed descriptor addresses in
# harness_csr and pulsed STREAM's i_kick_burst_* ports. That existed only to
# dodge the per-channel APB kick latency (a UART round trip each); with the
# launch inside STREAM there is nothing to dodge, and harness_csr carries no
# kick state at all. KICK_GO and CH_KICK_ADDR are gone from the harness regmap.

CSR_TIMER_CTRL        = H("TIMER_CTRL")   # W: bit 0 = clear pulse
CSR_TIMER_STATUS      = H("TIMER_STATUS")   # R: [0]=done [1]=running [2]=pass
CSR_TIMER_EXPECTED_BEATS= H("TIMER_EXPECTED_BEATS")   # RW: stop when sink beat >= this


def kick_addr_csr(ch: int) -> int:
    """Address of a channel's staged descriptor address (LOW word).

    A STREAM register now (CHx_CTRL_LOW), not a harness shadow. The HIGH word
    is the next 32-bit slot; use stage_and_launch() rather than poking these
    directly, so the launch is never forgotten.
    """
    return A(f"CH{ch}_CTRL_LOW")


CSR_SCRATCH           = H("SCRATCH")
CSR_BUILD_ID          = H("BUILD_ID")

EXPECTED_BUILD_ID  = 0x5354_5243  # "STRC"

# STREAM APB registers — addresses from projects/components/dma-ip/stream/rtl/stream_regmap.py
# (generated by PeakRDL, routed via cmdrsp_router)
APB_GLOBAL_CTRL         = A("GLOBAL_CTRL")
APB_GLOBAL_STATUS       = A("GLOBAL_STATUS")
APB_CHANNEL_ENABLE      = A("CHANNEL_ENABLE")
APB_CHANNEL_RESET       = A("CHANNEL_RESET")
APB_SCHED_TIMEOUT_CYC   = A("SCHED_TIMEOUT_CYCLES")
APB_SCHED_CONFIG        = A("SCHED_CONFIG")
APB_DESCENG_CONFIG      = A("DESCENG_CONFIG")
APB_DESCENG_ADDR0_BASE  = A("DESCENG_ADDR0_BASE")
APB_DESCENG_ADDR0_LIMIT = A("DESCENG_ADDR0_LIMIT")
APB_DESCENG_ADDR1_BASE  = A("DESCENG_ADDR1_BASE")
APB_DESCENG_ADDR1_LIMIT = A("DESCENG_ADDR1_LIMIT")
APB_AXI_XFER_CONFIG     = A("AXI_XFER_CONFIG")

# Monitor configuration registers (stream_regs.rdl).
# stream_irq == monbus_axil4_group_1wr.irq_out: one pulse per whole error
# record landed in the MON_GROUP_ERR_* window (counted in MON_ERR_REC_COUNT).
# A packet only takes the error path if ALL of the following are true:
#   1. PKT_MASK[pkt_type] == 0     — packet not dropped at monbus entry
#                                      (RDL default is 16'hFFFF = drop everything!)
#   2. <MON>_ENABLE bit set         — monitor is allowed to emit that pkt type
#   3. <MON>_MASK[event_code] == 0  — event code not masked (defaults OK)
#   4. ERR_CFG.ERR_SELECT[pkt_type]==1 — route that type to the error window (default 0!)
# Steps 1 and 4 were silently blocking everything.
# Monitor CSRs were RELOCATED to the 0x1000+ MON regfile (STREAM APB space is
# now 8 KB / APB_ADDR_WIDTH=13). Addresses from stream_regmap.py; the char
# harness stream_apb window was widened to 8 KB to reach them (previously 4 KB,
# which truncated these and made every perf read return 0).
APB_DAXMON_ENABLE       = A("DAXMON_ENABLE")
APB_DAXMON_PKT_MASK     = A("DAXMON_PKT_MASK")   # [15:0] per-type drop mask
APB_DAXMON_ERR_CFG      = A("DAXMON_ERR_CFG")    # [3:0]=ERR_SELECT, [15:8]=ERR_MASK
APB_RDMON_ENABLE        = A("RDMON_ENABLE")
APB_RDMON_PKT_MASK      = A("RDMON_PKT_MASK")
APB_RDMON_ERR_CFG       = A("RDMON_ERR_CFG")
APB_WRMON_ENABLE        = A("WRMON_ENABLE")
APB_WRMON_PKT_MASK      = A("WRMON_PKT_MASK")
APB_WRMON_ERR_CFG       = A("WRMON_ERR_CFG")
# MASK3.ADDR_MASK[7:0]: per-event-code drop mask for PktTypeAddrMatch (RDL
# default 0xFF = mask all addr event codes). Clear to observe AddrMatch.
APB_DAXMON_MASK3        = A("DAXMON_MASK3")
APB_RDMON_MASK3         = A("RDMON_MASK3")
APB_WRMON_MASK3         = A("WRMON_MASK3")

# Monbus GROUP master-write config. These WERE harness-driven cfg_mon_* ports;
# they are now internal MON CSRs, so the HOST programs them by name like every
# other stream config (the harness no longer drives them). Watermark 0 = flush
# every complete record; the capture window is resolved per flavour below.
APB_MON_GROUP_BASE      = A("MON_GROUP_BASE_ADDR")
APB_MON_GROUP_LIMIT     = A("MON_GROUP_LIMIT_ADDR")
APB_MON_GROUP_WM        = A("MON_GROUP_FLUSH_WATERMARK")
APB_MON_GROUP_ERR_BASE  = A("MON_GROUP_ERR_BASE_ADDR")
APB_MON_GROUP_ERR_LIMIT = A("MON_GROUP_ERR_LIMIT_ADDR")
APB_MON_GROUP_ERR_WM    = A("MON_GROUP_ERR_FLUSH_WATERMARK")
# Capture window: resolved BY NAME per build flavour, not hardcoded. The two
# flows do NOT share an address here. Perf writes into debug_sram @ 0x40000;
# the monitor build writes into comp_sram @ 0x1A0000, because in that bridge
# 0x40000 is the stream tally -- and the tally is now fed DIRECTLY by the
# master observer, with no path from this master at all. A single hardcoded
# 0x40000 pointed the monitor build's records at a slave it can no longer
# reach, which reads back as "compression captured nothing".

# Descriptor AXI Monitor perf-window CSRs (RFC Stage E CSR route). RUN=1 opens
# the window (rising edge clears counters); RUN=0 closes/freezes. PROD/BP/STARV/
# IDLE sum to WINDOW_CYCLES.
APB_DAXMON_PERF_CTRL          = A("DAXMON_PERF_CTRL")    # RUN[0]
APB_DAXMON_PERF_STATUS        = A("DAXMON_PERF_STATUS")  # WIN_ACTIVE[0]
APB_DAXMON_PERF_WINDOW_CYCLES = A("DAXMON_PERF_WINDOW_CYCLES")
APB_DAXMON_PERF_PROD_CYCLES   = A("DAXMON_PERF_PROD_CYCLES")
APB_DAXMON_PERF_BP_CYCLES     = A("DAXMON_PERF_BP_CYCLES")
APB_DAXMON_PERF_STARV_CYCLES  = A("DAXMON_PERF_STARV_CYCLES")
APB_DAXMON_PERF_IDLE_CYCLES   = A("DAXMON_PERF_IDLE_CYCLES")
APB_DAXMON_PERF_BEAT_COUNT    = A("DAXMON_PERF_BEAT_COUNT")
APB_DAXMON_PERF_BYTE_COUNT_LO = A("DAXMON_PERF_BYTE_COUNT_LO")
APB_DAXMON_PERF_BYTE_COUNT_HI = A("DAXMON_PERF_BYTE_COUNT_HI")
APB_DAXMON_PERF_BURST_COUNT   = A("DAXMON_PERF_BURST_COUNT")

# Datapath monitor perf-window CSRs (RFC Stage E option 2, CSR route). Same RUN-
# bit protocol as DAXMON_PERF. RDMON measures the data-read R bus, WRMON the
# data-write W bus -- the in-core replacement for the FPGA-char axi_bus_meter.
# The block layout is identical to DAXMON_PERF (11 regs, 0x04 stride), so a
# single base + offset table reads any of the three. See _read_perf_window().
APB_RDMON_PERF_BASE = A("RDMON_PERF_CTRL")   # perf-window block base = CTRL reg
APB_WRMON_PERF_BASE = A("WRMON_PERF_CTRL")
PERF_OFF_CTRL          = 0x00  # RUN[0]
PERF_OFF_STATUS        = 0x04  # WIN_ACTIVE[0]
PERF_OFF_WINDOW_CYCLES = 0x08
PERF_OFF_PROD_CYCLES   = 0x0C
PERF_OFF_BP_CYCLES     = 0x10
PERF_OFF_STARV_CYCLES  = 0x14
PERF_OFF_IDLE_CYCLES   = 0x18
PERF_OFF_BEAT_COUNT    = 0x1C
PERF_OFF_BYTE_COUNT_LO = 0x20
PERF_OFF_BYTE_COUNT_HI = 0x24
PERF_OFF_BURST_COUNT   = 0x28

# NOTE: the legacy harness axi_bus_meter readback (HARNESS_CSR_BASE + 0x100 /
# 0x180) was retired in RFC Stage E.4. The 0x100-0x128 region has been reclaimed
# by the RFC Stage E external DMA observer readback (see below) -- the in-core
# monitor CSRs further down remain the primary datapath-utilization source, with
# the observer providing an independent, host-readable cross-check.
#
# RFC Stage E external DMA observer readback (host-readable over CSR). The
# observer runs inline in parallel with the in-core monitors; the host reads its
# aggregate buckets and indexed latency histogram entirely over CSR so observer-
# vs-in-core equivalence can be checked on the real bus (no hierarchy probe).
# Indexed histogram readout. HIST_SEL packs {bin[5:2], metric[1], bus[0]}:
#   bus=0 read-side / bus=1 write-side; metric selects AR->firstR vs AR->RLAST
#   (read) or AW->B (write); bin indexes the 16-entry log2 histogram.

# Per-channel datapath perf buckets (RFC Stage C, indexed readout). Select a
# channel via PERF_CH_SEL, then read the packed {bp,prod}/{idle,starv} regs.
# PERF_CH_SEL / PERF_CONFIG stay in the main regfile (0x2B0/0x35C); the
# per-channel READOUTS relocated to the 0x1000+ MON block.
APB_PERF_CH_SEL              = A("PERF_CH_SEL")              # CH_SEL[2:0]
APB_RDMON_PERF_CH_PROD_BP    = A("RDMON_PERF_CH_PROD_BP")   # {bp[31:16], prod[15:0]}
APB_RDMON_PERF_CH_STARV_IDLE = A("RDMON_PERF_CH_STARV_IDLE")  # {idle[31:16], starv[15:0]}
APB_WRMON_PERF_CH_PROD_BP    = A("WRMON_PERF_CH_PROD_BP")
APB_WRMON_PERF_CH_STARV_IDLE = A("WRMON_PERF_CH_STARV_IDLE")
APB_RDMON_PERF_CH_OVERFLOW   = A("RDMON_PERF_CH_OVERFLOW")
APB_WRMON_PERF_CH_OVERFLOW   = A("WRMON_PERF_CH_OVERFLOW")

# Datapath latency histograms (RFC Stage D, indexed readout). HIST_SEL packs
# {BUS[0], METRIC[1], BIN[5:2]}; read HIST_DATA for the selected bin and
# HIST_TOTAL for the selected bus+metric total (= sum over bins = txn count).
APB_HIST_SEL   = A("HIST_SEL")
APB_HIST_DATA  = A("HIST_DATA")
APB_HIST_TOTAL = A("HIST_TOTAL")
HIST_NUM_BINS  = 16

# Value to enable MON + ERR + COMPL + TIMEOUT events (PERF stays off to avoid
# packet congestion). Matches <MON>_ENABLE bit layout: [0]=MON_EN, [1]=ERR_EN,
# [2]=COMPL_EN, [3]=TIMEOUT_EN, [4]=PERF_EN.
MON_ENABLE_COMPL_IRQ    = 0x0F
# WRMON_ENABLE.COMPRESS_EN (bit 5): runtime monbus compression enable, exactly
# as run_characterization.py sets it for "--compression on". Without it
# w_use_comp=0 and the raw expander is selected -- the compressor is NOT
# exercised (this is why earlier sims never caught the pipelined-CAM bug).
WRMON_COMPRESS_EN_BIT   = 1 << 5

# Per-type drop mask: clear bits 0..3 so Error/Completion/Threshold/Timeout
# packets are NOT dropped at monbus entry. Keep bits 4..15 masked to avoid
# traffic we don't care about.
MON_PKT_MASK_ALLOW_BASIC = 0x0000_FFF0

# ERR_CFG value: route packet types 0..3 (Error, Completion, Threshold, Timeout)
# to the error window so irq_out fires on each of them. ERR_MASK[15:8] cleared to 0
# (default is 0xFF = "mask all error codes 0-7"; we want them to pass through).
MON_ERR_CFG_ROUTE_ALL   = 0x0000_000F
# ERR_SELECT=0 routes every packet type to the trace window
# (-> m_axil_mon -> comp_sram, through the compressor) instead of the
# error window / IRQ path. Used by the compression-characterization workload.
MON_ERR_CFG_BULK_TRACE  = 0x0000_0000


class StreamHarnessTB(TBBase):
    """
    Testbench for stream_harness.

    Drives the full characterization harness through UART. Uses fast baud
    rate for simulation (CLKS_PER_BIT from RTL parameter, typically 8 for sim).
    """

    def __init__(self, dut):
        super().__init__(dut)

        self.clk = dut.aclk
        self.clk_name = 'aclk'
        self.rst_n = dut.aresetn

        # Hierarchy path (relative to dut) to the axi4_dma_slaves instance that
        # holds the LFSR pattern-gen and CRC-check beat counters we probe by
        # backdoor.
        #
        # None = RESOLVE IT (see _dma_slaves). A hardcoded default is what broke
        # here: the default was ('u_dma_slaves',), correct when the perf harness
        # instantiated the slaves bare, and the monitor harness overrode it to go
        # one level deeper through its dma_slave_monitors wrapper. Unifying on
        # ONE harness made the wrapper unconditional, so the un-overriding perf
        # tests silently probed a handle that was not the slaves -- every beat
        # count read as garbage and five DMA tests failed with no hint that a
        # hierarchy path was the cause.
        #
        # Resolving instead of defaulting means the next re-wrap costs nothing.
        # Set explicitly only to force a path.
        self.dma_slaves_path = None

        self.TEST_LEVEL = os.environ.get('TEST_LEVEL', 'gate').lower()
        self.SEED = self.convert_to_int(os.environ.get('SEED', '12345'))

        # CLKS_PER_BIT must match the RTL parameterisation
        fpga_clk_hz = self.convert_to_int(os.environ.get('FPGA_CLK_HZ', '100000000'))
        uart_baud = self.convert_to_int(os.environ.get('UART_BAUD', '12500000'))
        self.clks_per_bit = fpga_clk_hz // uart_baud

        # UART transport -- ONE pair of BFMs, owned by the shared channel.
        # self.uart_master / self.uart_monitor are views onto that pair, kept
        # so the ~129 in-tb async call sites and the harness probes still work.
        # They are NOT a second pair: two UARTMasters on i_uart_rx would be a
        # multi-driver conflict and two monitors would race for the same bytes.
        self._raw_channel = make_uart_channel(
            dut, self.clk, self.clks_per_bit,
            rx_signal="i_uart_rx", tx_signal="o_uart_tx", log=self.log,
        )
        self.uart_master = self._raw_channel.master
        self.uart_monitor = self._raw_channel.monitor

        # TracingChannel records the wire. This is the equivalence check the
        # whole abstraction exists for: the board can run the same program
        # through a TracingChannel over pyserial and the two byte logs diff
        # directly. Without it, "sim passes / board fails" has no shared
        # artifact to compare -- which is exactly the position this flow was
        # in while a board moved zero beats. Off by default (STREAM_UART_TRACE=1)
        # because it retains every byte of a multi-hour run.
        self.uart_trace = None
        if os.environ.get('STREAM_UART_TRACE', '0') == '1':
            self.uart_trace = TracingChannel(self._raw_channel)
            self.channel = self.uart_trace
            self.log.info("UART wire tracing ENABLED (STREAM_UART_TRACE=1)")
        else:
            self.channel = self._raw_channel

        # THE bridge. Synchronous, and identical to what host_characterize.py
        # constructs with port=... on silicon -- only the channel differs. Hand
        # this to host programs under bridge; never wrap tb.uart_write
        # in a private shim class (that hooks in ABOVE the ASCII protocol, so
        # the UART framing the board actually speaks goes untested).
        self.bridge = UARTAxiBridge(channel=self.channel)

        # THE campaign runner -- the same class the board's host_characterize.py
        # constructs, over the same bridge. Built lazily via the `runner`
        # property so importing this module costs nothing.
        self._runner = None

        # Statistics
        self.writes_ok = 0
        self.reads_ok = 0
        self.errors = 0

        self.log.info(
            f"StreamHarnessTB: TEST_LEVEL={self.TEST_LEVEL} "
            f"CLKS_PER_BIT={self.clks_per_bit}")

    # =====================================================================
    # Mandatory methods
    # =====================================================================

    async def setup_clocks_and_reset(self):
        await self.start_clock(self.clk_name, freq=10, units='ns')
        # Drive UART idle (high) before reset
        self.dut.i_uart_rx.value = 1
        await self.assert_reset()
        await self.wait_clocks(self.clk_name, 20)
        await self.deassert_reset()
        await self.wait_clocks(self.clk_name, 20)

    async def assert_reset(self):
        self.rst_n.value = 0

    async def deassert_reset(self):
        self.rst_n.value = 1

    # =====================================================================
    # Low-level UART command helpers
    # =====================================================================

    def _uart_byte_clocks(self, num_bytes: int) -> int:
        """Clock cycles for num_bytes over UART (10 bits/byte)."""
        return num_bytes * 10 * self.clks_per_bit

    async def uart_write(self, addr: int, data: int) -> bool:
        """Send 'W addr data\\n', wait for 'OK\\n'. Return True on success."""
        cmd = f"W {addr:08X} {data:08X}\n"
        self.uart_monitor._recvQ.clear()
        await self.uart_master.send_string(cmd)

        # Wait for command TX + bridge latency + response TX
        wait = self._uart_byte_clocks(len(cmd) + 4) + 500
        await self.wait_clocks(self.clk_name, wait)

        resp = self._drain_response()
        if resp == "OK\n":
            self.writes_ok += 1
            return True
        self.log.error(f"uart_write(0x{addr:08X}, 0x{data:08X}): "
                       f"expected 'OK\\n', got {resp!r}")
        self.errors += 1
        return False

    async def uart_read(self, addr: int) -> int | None:
        """Send 'R addr\\n', return 32-bit value or None."""
        cmd = f"R {addr:08X}\n"
        self.uart_monitor._recvQ.clear()
        await self.uart_master.send_string(cmd)

        # Response is "0xHHHHHHHH\n" = 11 chars
        wait = self._uart_byte_clocks(len(cmd) + 12) + 500
        await self.wait_clocks(self.clk_name, wait)

        resp = self._drain_response()
        if resp and resp.startswith("0x") and resp.endswith("\n"):
            try:
                val = int(resp[2:].strip(), 16)
                self.reads_ok += 1
                return val
            except ValueError:
                pass
        self.log.error(f"uart_read(0x{addr:08X}): bad response {resp!r}")
        self.errors += 1
        return None

    def _drain_response(self) -> str:
        """Collect all bytes currently in the UART monitor queue."""
        chars = []
        while self.uart_monitor._recvQ:
            pkt = self.uart_monitor._recvQ.popleft()
            chars.append(chr(pkt.data))
        return ''.join(chars)

    # =====================================================================
    # High-level harness operations
    # =====================================================================

    async def ping_scratch(self, value: int = 0xDEAD_BEEF) -> bool:
        """Write scratch register and read it back."""
        ok = await self.uart_write(CSR_SCRATCH, value)
        if not ok:
            return False
        rb = await self.uart_read(CSR_SCRATCH)
        if rb != value:
            self.log.error(
                f"Scratch mismatch: wrote 0x{value:08X}, read 0x{rb:08X}"
                if rb is not None else "Scratch read failed")
            return False
        self.log.info(f"Scratch ping OK: 0x{value:08X}")
        return True

    async def check_build_id(self) -> bool:
        """Read BUILD_ID and verify."""
        val = await self.uart_read(CSR_BUILD_ID)
        ok = val == EXPECTED_BUILD_ID
        if ok:
            self.log.info(f"Build ID OK: 0x{val:08X}")
        else:
            self.log.error(
                f"Build ID mismatch: expected 0x{EXPECTED_BUILD_ID:08X}, "
                f"got 0x{val:08X}" if val is not None else "read failed")
        return ok

    async def load_descriptor(self, desc_index: int,
                              src_addr: int, dst_addr: int,
                              length: int, next_ptr: int = 0,
                              control: int = 0x01) -> bool:
        """
        Write one 256-bit STREAM descriptor to desc_ram.

        Descriptor layout (256 bits = 8 x 32-bit words):
          Word 0: src_addr[31:0]
          Word 1: src_addr[63:32]
          Word 2: dst_addr[31:0]
          Word 3: dst_addr[63:32]
          Word 4: length[31:0]
          Word 5: next_descriptor_ptr[31:0]
          Word 6: control (valid, last, interrupt, priority, channel_id)
          Word 7: reserved
        """
        base = DESC_RAM_BASE + desc_index * 32  # 32 bytes per descriptor
        words = [
            src_addr & 0xFFFF_FFFF,
            (src_addr >> 32) & 0xFFFF_FFFF,
            dst_addr & 0xFFFF_FFFF,
            (dst_addr >> 32) & 0xFFFF_FFFF,
            length & 0xFFFF_FFFF,
            next_ptr & 0xFFFF_FFFF,
            control & 0xFFFF_FFFF,
            0x0000_0000,  # reserved
        ]
        all_ok = True
        for i, w in enumerate(words):
            ok = await self.uart_write(base + i * 4, w)
            if not ok:
                all_ok = False
        self.log.info(
            f"Descriptor[{desc_index}]: src=0x{src_addr:08X} dst=0x{dst_addr:08X} "
            f"len={length} next=0x{next_ptr:08X} ctrl=0x{control:02X} "
            f"{'OK' if all_ok else 'FAILED'}")
        return all_ok

    async def read_crc_status(self, num_channels: int = 1) -> dict:
        """Read CRC registers and return a status dict.

        For backward compat the legacy aggregate fields (rd_expected,
        wr_expected, wr_computed, match, valid) are still returned —
        but for multi-channel runs they reflect channel 0 only and the
        aggregate match/valid reductions across all active channels.
        Per-channel arrays are returned alongside for verification.
        """
        rd_exp = await self.uart_read(CSR_CRC_RD_EXPECTED)
        wr_exp = await self.uart_read(CSR_CRC_WR_EXPECTED)
        wr_got = await self.uart_read(CSR_CRC_WR_COMPUTED)
        match  = await self.uart_read(CSR_CRC_MATCH)

        # Per-channel reads — only NUM_CHANNELS slots are populated, the
        # rest read as 0 (harness pads).
        rd_per_ch = []
        wr_per_ch = []
        for ch in range(num_channels):
            rd_per_ch.append(await self.uart_read(CSR_CRC_RD_PER_CH_BASE + 4 * ch))
            wr_per_ch.append(await self.uart_read(CSR_CRC_WR_PER_CH_BASE + 4 * ch))
        valid_mask = await self.uart_read(CSR_CRC_VALID_MASK)
        match_mask = await self.uart_read(CSR_CRC_MATCH_MASK)
        return {
            'rd_expected': rd_exp,
            'wr_expected': wr_exp,
            'wr_computed': wr_got,
            'match_reg':   match,
            'match':       (match is not None) and (match & 0x1 == 1),
            'valid':       (match is not None) and (match & 0x2 == 2),
            'rd_per_ch':   rd_per_ch,
            'wr_per_ch':   wr_per_ch,
            'valid_mask':  valid_mask if valid_mask is not None else 0,
            'match_mask':  match_mask if match_mask is not None else 0,
        }

    async def read_status(self) -> dict:
        """Read harness status register."""
        val = await self.uart_read(CSR_STATUS)
        if val is None:
            return {}
        return {
            'stream_irq':     bool(val & 0x01),
            'any_error':      bool(val & 0x02),
            'trace_overflow': bool(val & 0x04),
            'raw': val,
        }

    async def clear_stats(self):
        """Pulse clear_stats bit in CTRL."""
        await self.uart_write(CSR_CTRL, compose("CTRL", CLEAR_STATS=1))

    # =====================================================================
    # Test scenarios
    # =====================================================================

    async def run_ping_test(self) -> bool:
        """Gate-level: verify UART → decode → CSR round-trip."""
        self.log.info("=== Ping test ===")
        ok = True
        ok &= await self.ping_scratch(0xDEAD_BEEF)
        ok &= await self.ping_scratch(0x1234_5678)
        ok &= await self.ping_scratch(0x0000_0000)
        ok &= await self.ping_scratch(0xFFFF_FFFF)
        ok &= await self.check_build_id()
        self.log.info(f"Ping test: {'PASS' if ok else 'FAIL'}")
        return ok

    async def run_descriptor_load_test(self) -> bool:
        """Func-level: load descriptors into desc_ram via UART."""
        self.log.info("=== Descriptor load test ===")
        ok = True
        ok &= await self.load_descriptor(
            desc_index=0,
            src_addr=0x8000_0000,
            dst_addr=0x9000_0000,
            length=64,
            next_ptr=0,
            control=0x07,  # valid + last + interrupt
        )
        if self.TEST_LEVEL != 'gate':
            ok &= await self.load_descriptor(
                desc_index=1,
                src_addr=0x8000_1000,
                dst_addr=0x9000_1000,
                length=128,
                next_ptr=0,
                control=0x07,
            )
        self.log.info(f"Descriptor load: {'PASS' if ok else 'FAIL'}")
        return ok

    async def run_csr_readback_test(self) -> bool:
        """Func-level: read status and CRC registers."""
        self.log.info("=== CSR readback test ===")
        ok = True

        status = await self.read_status()
        if not status:
            self.log.error("Failed to read status register")
            ok = False
        else:
            self.log.info(f"Status: {status}")

        wr_ptr = await self.uart_read(CSR_DBG_WR_PTR)
        if wr_ptr is None:
            ok = False
        else:
            self.log.info(f"Debug wr_ptr: {wr_ptr}")

        crc = await self.read_crc_status()
        self.log.info(f"CRC status: {crc}")

        self.log.info(f"CSR readback: {'PASS' if ok else 'FAIL'}")
        return ok

    async def run_apb_config_test(self) -> bool:
        """Func-level: read STREAM APB register space (verify axil2apb path)."""
        self.log.info("=== APB config path test ===")
        # Read STREAM's GLOBAL_CTRL register (offset 0x100 in APB space)
        # After reset, GLOBAL_EN should be 0
        val = await self.uart_read(A("GLOBAL_CTRL"))
        if val is None:
            self.log.error("Failed to read STREAM APB GLOBAL_CTRL")
            return False
        self.log.info(f"STREAM GLOBAL_CTRL = 0x{val:08X}")
        # Write and readback
        ok = await self.uart_write(A("GLOBAL_CTRL"), 0x01)  # GLOBAL_EN=1
        if not ok:
            return False
        rb = await self.uart_read(A("GLOBAL_CTRL"))
        if rb is None:
            return False
        wrote_ok = (rb & 0x01) == 0x01
        self.log.info(
            f"APB write/readback: wrote 0x01, read 0x{rb:08X} "
            f"{'PASS' if wrote_ok else 'FAIL'}")
        return wrote_ok

    # =====================================================================
    # DMA test using descriptor_builder
    # =====================================================================

    async def _decode_packed_buckets(self, prod_bp_addr: int,
                                     starv_idle_addr: int) -> dict:
        """Decode a packed per-channel bucket pair: {bp[31:16], prod[15:0]} and
        {idle[31:16], starv[15:0]} -- the layout shared by the in-core CSRs and
        the harness axi_bus_meter. Returns 16-bit prod/bp/starv/idle."""
        pb = await self.uart_read(prod_bp_addr) or 0
        si = await self.uart_read(starv_idle_addr) or 0
        return {
            'prod':  pb & 0xFFFF,
            'bp':    (pb >> 16) & 0xFFFF,
            'starv': si & 0xFFFF,
            'idle':  (si >> 16) & 0xFFFF,
        }

    async def _read_histogram(self, bus: int, metric: int) -> dict:
        """Read one latency histogram (RFC Stage D) via HIST_SEL indexed readout.

        bus: 0=read, 1=write; metric: 0=AR->firstR/AW->B, 1=AR->RLAST (read).
        Returns {'bins': [count per bin], 'total': metric total}.
        """
        bins = []
        for b in range(HIST_NUM_BINS):
            sel = (bus & 0x1) | ((metric & 0x1) << 1) | ((b & 0xF) << 2)
            await self.uart_write(APB_HIST_SEL, sel)
            bins.append(await self.uart_read(APB_HIST_DATA) or 0)
        total = await self.uart_read(APB_HIST_TOTAL) or 0
        return {'bins': bins, 'total': total}

    async def _read_observer_perf(self) -> dict:
        """Read the observer's telemetry from ITS OWN register window.

        These used to be observer output ports mirrored into harness_csr at
        0x100. The observer owns its telemetry now: write OBS_STAT_SEL to
        address a counter, read OBS_STAT_DATA. Still the host path -- no RTL
        hierarchy probing.

        OBS_STAT_SEL layout: TAP[7:0], CHANNEL[15:8], METRIC[23:16],
        IS_WRITE[24], BIN[30:25], HIST_METRIC[31]. IS_WRITE picks the read- or
        write-side array; HIST_METRIC picks WHICH latency metric the histogram
        reports. They are separate fields -- conflating them leaves half the
        histogram unreachable.
        """
        from obs_addrs import O
        SEL, DATA = O("OBS_STAT_SEL"), O("OBS_STAT_DATA")

        async def _stat(metric: int, is_write: int = 0, tap: int = 0,
                        channel: int = 0, bin_idx: int = 0,
                        hist_metric: int = 0) -> int:
            sel = ((tap & 0xFF) | ((channel & 0xFF) << 8) |
                   ((metric & 0xFF) << 16) | ((is_write & 1) << 24) |
                   ((bin_idx & 0x3F) << 25) | ((hist_metric & 1) << 31))
            await self.uart_write(SEL, sel)
            return await self.uart_read(DATA) or 0

        # METRIC ids: 0..3 aggregate meter buckets, 9 histogram bin,
        # 10 histogram total.
        async def _hist(hist_metric: int, bus: int):
            bins = [await _stat(9, is_write=bus, bin_idx=b,
                                hist_metric=hist_metric)
                    for b in range(HIST_NUM_BINS)]
            total = await _stat(10, is_write=bus, hist_metric=hist_metric)
            return bins, total

        rd0, rd0t = await _hist(0, 0)   # rd: AR->first-R
        rd1, rd1t = await _hist(1, 0)   # rd: AR->RLAST
        wr0, wr0t = await _hist(0, 1)   # wr: AW->B
        return {
            'rd_prod':  await _stat(0, 0),
            'wr_prod':  await _stat(0, 1),
            'rd_bp':    await _stat(1, 0),
            'wr_bp':    await _stat(1, 1),
            'rd_starv': await _stat(2, 0),
            'wr_starv': await _stat(2, 1),
            'rd_idle':  await _stat(3, 0),
            'wr_idle':  await _stat(3, 1),
            'rd_hist_firstr': {'bins': rd0, 'total': rd0t},
            'rd_hist_rlast':  {'bins': rd1, 'total': rd1t},
            'wr_hist_b':      {'bins': wr0, 'total': wr0t},
        }

    async def _read_perf_window(self, base: int) -> dict:
        """Read one perf-window CSR block (DAXMON/RDMON/WRMON share the layout).

        Returns the decoded buckets/counts. WINDOW_CYCLES is a LIVE counter the
        monitor zeroes on close, so the authoritative closed-window length is
        bucket_total = PROD+BP+STARV+IDLE (the buckets HOLD after close).
        """
        byte_lo = await self.uart_read(base + PERF_OFF_BYTE_COUNT_LO) or 0
        byte_hi = await self.uart_read(base + PERF_OFF_BYTE_COUNT_HI) or 0
        perf = {
            'win_active':   (await self.uart_read(base + PERF_OFF_STATUS) or 0) & 0x1,
            'window_cycles': await self.uart_read(base + PERF_OFF_WINDOW_CYCLES) or 0,
            'productive':    await self.uart_read(base + PERF_OFF_PROD_CYCLES) or 0,
            'backpressure':  await self.uart_read(base + PERF_OFF_BP_CYCLES) or 0,
            'starvation':    await self.uart_read(base + PERF_OFF_STARV_CYCLES) or 0,
            'idle':          await self.uart_read(base + PERF_OFF_IDLE_CYCLES) or 0,
            'beats':         await self.uart_read(base + PERF_OFF_BEAT_COUNT) or 0,
            'bytes':         (byte_hi << 32) | byte_lo,
            'bursts':        await self.uart_read(base + PERF_OFF_BURST_COUNT) or 0,
        }
        perf['bucket_total'] = (perf['productive'] + perf['backpressure'] +
                                perf['starvation'] + perf['idle'])
        return perf

    async def _configure_stream_for_ext(self):
        """Minimal STREAM config for the extended-addressing suite: soft-reset +
        scheduler / descriptor-engine / AXI config. No monitor/IRQ setup —
        completion is polled via CH_STATE. Mirrors run_dma_test steps 1-3d."""
        await self.uart_write(CSR_CTRL, compose("CTRL", SOFT_RESET=1))
        await self.wait_clocks(self.clk_name, 100)
        await self.clear_stats()
        await self.wait_clocks(self.clk_name, 50)
        await self.uart_write(APB_GLOBAL_CTRL, _scompose("GLOBAL_CTRL", GLOBAL_EN=1))
        await self.uart_write(APB_SCHED_CONFIG, _scompose("SCHED_CONFIG", SCHED_EN=1, TIMEOUT_EN=1, ERR_EN=1, COMPL_EN=1, RD_PREFETCH_EN=1))  # incl read-ahead (default-on)
        await self.uart_write(APB_SCHED_TIMEOUT_CYC, _scompose("SCHED_TIMEOUT_CYCLES", TIMEOUT_CYCLES=0xFFFFFFFF))
        await self.uart_write(APB_DESCENG_CONFIG, _scompose("DESCENG_CONFIG", DESCENG_EN=1, PREFETCH_EN=1, FIFO_THRESH=8))
        await self.uart_write(APB_DESCENG_ADDR0_BASE,  _scompose("DESCENG_ADDR0_BASE", ADDR0_BASE=0x0000_0000))
        await self.uart_write(APB_DESCENG_ADDR0_LIMIT, _scompose("DESCENG_ADDR0_LIMIT", ADDR0_LIMIT=0xFFFF_FFFF))
        await self.uart_write(APB_DESCENG_ADDR1_BASE,  _scompose("DESCENG_ADDR1_BASE", ADDR1_BASE=0x0000_0000))
        await self.uart_write(APB_DESCENG_ADDR1_LIMIT, _scompose("DESCENG_ADDR1_LIMIT", ADDR1_LIMIT=0xFFFF_FFFF))
        axi_cfg = (15 & 0xFF) | ((15 & 0xFF) << 8)      # rd/wr 16-beat max burst
        await self.uart_write(APB_AXI_XFER_CONFIG, axi_cfg)

    async def _enable_datapath_monitors(self):
        """Enable the RD/WR datapath monitors (proven 3-step: PKT_MASK + ENABLE +
        ERR_CFG) so their perf windows count the data bus. Matches run_dma_test's
        measure_rw_perf path."""
        for pkt_mask, en, err in (
            (APB_RDMON_PKT_MASK, APB_RDMON_ENABLE, APB_RDMON_ERR_CFG),
            (APB_WRMON_PKT_MASK, APB_WRMON_ENABLE, APB_WRMON_ERR_CFG),
        ):
            await self.uart_write(pkt_mask, MON_PKT_MASK_ALLOW_BASIC)
            await self.uart_write(en, MON_ENABLE_COMPL_IRQ)
            await self.uart_write(err, MON_ERR_CFG_ROUTE_ALL)

    async def run_ext_suite_test(self, W: int = 4, H: int = 4) -> bool:
        """TASK-101 pre-validation: run the named `Stream` extended-addressing
        suite (row/row, row/col, col/row, col/col) over the REAL bridge RTL —
        the same host program that runs on the FPGA. Requires the harness built
        with USE_ROW_COL_MAJOR_ADDRESSING=1.

        The host program is synchronous; it runs under `bridge` while a
        `resume`-wrapped bridge over the async UART steps the sim (the
        harness-methodology pattern, NOT a pump).
        """
        from stream_device import Stream
        import stream_ext_suite as ext

        await self._configure_stream_for_ext()

        tb = self

        stream = Stream(tb.bridge, "stream0",
                        regs_base=STREAM_APB_BASE, desc_ram_base=DESC_RAM_BASE,
                        data_width=128)

        def program():
            # poll_max bounded so a hang fails within the cocotb timeout budget
            # (each poll is a real UART read); a healthy transfer needs a handful.
            return ext.run_suite(stream, channel=0, W=W, H=H, poll_max=400)

        results = await bridge(program)()
        all_ok = True
        for case in ext.CASES:
            r = results[case]
            all_ok &= r["ok"]
            self.log.info(f"  {case:8s} {'PASS' if r['ok'] else 'FAIL'} "
                          f"({r['beats']} beats, {r['reason']})")
        self.log.info(f"ext_suite: {'PASS' if all_ok else 'FAIL'}")
        return all_ok

    async def run_ext_char_test(self, sizes, out_path: str) -> bool:
        """TASK-101 characterization pre-validation: sweep the four modes x sizes
        measuring RD/WR datapath perf, dump JSON for the report generator, and
        confirm the perf counters read non-zero (validates the perf plumbing in
        sim before the full board sweep). Same host code as the FPGA."""
        import json
        from stream_device import Stream
        # The ext_char sweep logic lives in the perf build's host program, so
        # the SAME code drives sim and board. Renamed to host_ext_char when
        # entry points gained the host_ prefix; the build's host/ is on
        # python_search (see the wrapper).
        import host_ext_char as ec

        await self._configure_stream_for_ext()
        await self._enable_datapath_monitors()

        tb = self

        stream = Stream(tb.bridge, "stream0",
                        regs_base=STREAM_APB_BASE, desc_ram_base=DESC_RAM_BASE,
                        data_width=128)

        def _map(pw):   # _read_perf_window keys -> report schema
            return {"prod": pw["productive"], "bp": pw["backpressure"],
                    "starv": pw["starvation"], "idle": pw["idle"],
                    "total": pw["bucket_total"], "beats": pw["beats"],
                    "bursts": pw["bursts"], "bytes": pw["bytes"]}

        # Open/read the perf windows with the TB's proven async path (rw_perf).
        # The Stream host program (host_ext_char.py) reads perf by name too and
        # is byte-identical on the board (synchronous pyserial); only in sim does
        # the perf read need the async TB path (a resume/external timing
        # artifact makes an under-external window read come back empty). The DMA
        # itself IS the board Stream program (program_case + run + wait).
        records = []
        for (W, H) in sizes:
            for case in ec.CASES:
                await self.uart_write(APB_RDMON_PERF_BASE + PERF_OFF_CTRL, 0x1)
                await self.uart_write(APB_WRMON_PERF_BASE + PERF_OFF_CTRL, 0x1)

                def dma(_c=case, _W=W, _H=H):
                    kick = ec.program_case(stream, 0, _c, _W, _H)
                    stream.enable_channel(0, True)
                    ec.batch_kick(stream.bridge, {0: kick})  # stage CHx_CTRL + one KICK_ENABLE
                    return ec.wait_done(stream, 0, poll_max=4000)

                res = await bridge(dma)()
                await self.wait_clocks(self.clk_name, 200)
                await self.uart_write(APB_RDMON_PERF_BASE + PERF_OFF_CTRL, 0x0)
                await self.uart_write(APB_WRMON_PERF_BASE + PERF_OFF_CTRL, 0x0)
                rd = await self._read_perf_window(APB_RDMON_PERF_BASE)
                wr = await self._read_perf_window(APB_WRMON_PERF_BASE)

                rec = ec._derive({
                    "case": case, "W": W, "H": H, "beats": W * H,
                    "ok": res["ok"], "reason": res["reason"],
                    "rd": _map(rd), "wr": _map(wr),
                })
                records.append(rec)
                self.log.info(
                    f"  {case:8s} {W}x{H} ok={res['ok']} "
                    f"rd(beats={rec['rd']['beats']} bursts={rec['rd']['bursts']} "
                    f"bpc={rec['rd']['bytes_per_cycle']:.2f}) "
                    f"wr(beats={rec['wr']['beats']} bpc={rec['wr']['bytes_per_cycle']:.2f})")

        with open(out_path, "w") as f:
            json.dump({"records": records, "sizes": [list(s) for s in sizes]},
                      f, indent=2)

        ok = all(r["ok"] for r in records)
        perf_ok = all(r["rd"]["total"] > 0 and r["wr"]["total"] > 0 for r in records)
        self.log.info(f"ext_char: {len(records)} records all_ok={ok} "
                      f"perf_nonzero={perf_ok} -> {out_path}")
        return ok and perf_ok

    async def run_ext_chain_test(self, W: int = 4, H: int = 4, depth: int = 4) -> bool:
        """TASK-059 aggressive regression: CHAIN `depth` strided/transpose extended
        descriptors on one channel via next_ptr -- the pre-si failure shape. Before
        the fix (run-base generator start not gated on w_is_ext), a chained strided
        descriptor read the wrong source and DROPPED write beats ("holes").

        Board-readable check: program CSR_TIMER_EXPECTED_BEATS to the chain's total
        beats; the sink-side timer asserts done ONLY when write_beat_count reaches
        it, so dropped beats -> never done -> caught over UART. Sim also asserts the
        exact rd/wr slave beat counters. Requires USE_ROW_COL_MAJOR_ADDRESSING=1."""
        from stream_device import Stream

        await self._configure_stream_for_ext()
        tb = self

        stream = Stream(tb.bridge, "stream0",
                        regs_base=STREAM_APB_BASE, desc_ram_base=DESC_RAM_BASE,
                        data_width=128)
        bs = stream.desc.bytes_per_beat
        beats_per_desc = W * H
        xfer = beats_per_desc * bs
        row_pitch = W * bs
        channel = 0
        expected_total = beats_per_desc * depth

        # Transpose: contiguous (burst) read, column-major (strided, per-beat)
        # write -- the strided side is what surfaces the bug. Chain it `depth` deep
        # so every descriptor after the first is reached via next_ptr (the shape a
        # single kicked transpose does NOT exercise).
        rd = dict(s0=bs,        s1=row_pitch, inner=W)
        wr = dict(s0=row_pitch, s1=bs,        inner=H)
        descriptors = [dict(transfer_bytes=xfer, rd=rd, wr=wr) for _ in range(depth)]

        # Sink-side expected-beat gate BEFORE the kick (board-readable completion).
        await self.uart_write(CSR_TIMER_EXPECTED_BEATS, expected_total)

        def program():
            kick = stream.load_ext_chain(channel, descriptors)
            stream.enable_channel(channel, True)
            return kick

        kick = await bridge(program)()
        self.log.info(f"ext_chain: depth={depth} {W}x{H} transpose chain, "
                      f"expected_total={expected_total} beats, kick=0x{kick:08X}")

        # Stage the descriptor address, then launch with KICK_ENABLE. LOW only:
        # this harness is 32-bit addressed and CHx_CTRL_HIGH resets to 0, so the
        # HIGH write would be a wasted UART round trip. (The old kick-block FSM
        # REQUIRED both writes to complete its handshake; stored registers do not.)
        await self.uart_write(A(f"CH{channel}_CTRL_LOW"), kick & 0xFFFF_FFFF)
        await self.uart_write(A("KICK_ENABLE"), 1 << channel)

        # Poll the sink-side timer for done (write_beat_count >= expected).
        done = False
        for _ in range(2000):
            ts = await self.uart_read(CSR_TIMER_STATUS) or 0
            if ts & 0x1:
                done = True
                break
            await self.wait_clocks(self.clk_name, 100)

        try:
            wr_beats = int(self._dma_slaves().u_wr_crc_check.write_beat_count_total.value)
            rd_beats = int(self._dma_slaves().u_rd_injector.read_beat_count_total.value)
        except Exception:
            wr_beats = rd_beats = -1

        ok = done and (wr_beats == expected_total) and (rd_beats == expected_total)
        self.log.info(f"ext_chain: done={done} rd_beats={rd_beats} wr_beats={wr_beats} "
                      f"expected={expected_total}")
        if ok:
            self.log.info("ext_chain PASS: chained strided/transpose moved ALL beats "
                          "(TASK-059 fix holds on the board flow)")
        else:
            self.log.error("ext_chain FAIL: chained strided descriptor dropped beats "
                           "or never completed -- the TASK-059 pre-si signature")
            self.errors += 1
        return ok

    async def run_ext_chain_soak(self, iterations: int = 20, seed: int = 0x5EED,
                                 max_depth: int = 6) -> bool:
        """Aggressive SOAK (TASK-059): loop `iterations` randomized MIXED chained
        extended descriptors -- transpose (strided write), reverse-transpose
        (strided read) and contiguous, at varied depth/tile-dims -- all chained
        via next_ptr (the pre-si failure shape) on channel 0. Each chain must move
        ALL its beats; a dropped beat ("hole") stalls the cumulative sink beat
        count and fails the soak. Same host program shape that runs on the board.
        Scale `iterations` (EXT_SOAK_ITERS) up for a 10-min hardware run."""
        import random
        from stream_device import Stream

        await self._configure_stream_for_ext()
        tb = self

        stream = Stream(tb.bridge, "stream0",
                        regs_base=STREAM_APB_BASE, desc_ram_base=DESC_RAM_BASE,
                        data_width=128)
        bs = stream.desc.bytes_per_beat
        rng = random.Random(seed)
        channel = 0

        def _shape(kind, W, H):
            if kind == 'transpose':      # contiguous read, column-major write
                return (dict(s0=bs,     s1=W * bs, inner=W),
                        dict(s0=H * bs, s1=bs,     inner=H))
            if kind == 'rtranspose':     # column-major read, contiguous write
                return (dict(s0=H * bs, s1=bs,     inner=H),
                        dict(s0=bs,     s1=W * bs, inner=W))
            beats = W * H                # contiguous both sides
            return (dict(s0=bs, s1=0, inner=beats), dict(s0=bs, s1=0, inner=beats))

        cum_expected = 0
        passed = 0
        for it in range(iterations):
            depth = rng.randint(2, max_depth)
            descriptors = []
            plan = []
            for _k in range(depth):
                kind = rng.choice(['transpose', 'rtranspose', 'contig'])
                W = rng.choice([2, 4, 8])
                H = rng.choice([2, 4, 8])
                rd, wr = _shape(kind, W, H)
                descriptors.append(dict(transfer_bytes=W * H * bs, rd=rd, wr=wr))
                plan.append(f"{kind}{W}x{H}")
            chain_beats = sum(d['transfer_bytes'] // bs for d in descriptors)
            cum_expected += chain_beats
            await self.uart_write(CSR_TIMER_EXPECTED_BEATS, cum_expected)

            def program(_descs=descriptors):
                kick = stream.load_ext_chain(channel, _descs)
                stream.enable_channel(channel, True)
                return kick
            kick = await bridge(program)()
            # Stage (LOW only -- 32-bit harness, HIGH resets to 0), then launch.
            await self.uart_write(A(f"CH{channel}_CTRL_LOW"), kick & 0xFFFF_FFFF)
            await self.uart_write(A("KICK_ENABLE"), 1 << channel)

            done = False
            for _ in range(4000):
                ts = await self.uart_read(CSR_TIMER_STATUS) or 0
                if ts & 0x1:
                    done = True
                    break
                await self.wait_clocks(self.clk_name, 100)
            try:
                wr = int(self._dma_slaves().u_wr_crc_check.write_beat_count_total.value)
                rd = int(self._dma_slaves().u_rd_injector.read_beat_count_total.value)
            except Exception:
                wr = rd = -1
            ok = done and (wr == cum_expected) and (rd == cum_expected)
            passed += int(ok)
            self.log.info(f"  soak[{it:03d}] depth={depth} {'+'.join(plan)} "
                          f"chain_beats={chain_beats} cum={cum_expected} "
                          f"done={done} rd={rd} wr={wr} {'PASS' if ok else 'FAIL'}")
            if not ok:
                self.log.error(f"  soak FAIL at iter {it}: dropped beats / stall "
                               f"(cum_expected={cum_expected} rd={rd} wr={wr}) -- "
                               f"the TASK-059 pre-si signature")
                self.errors += 1
                return False
        self.log.info(f"ext_chain_soak: {passed}/{iterations} mixed chained runs PASS, "
                      f"{cum_expected} total beats moved, 0 holes")
        return passed == iterations

    # Candidate hierarchy paths to axi4_dma_slaves, most-wrapped first. The
    # shared harness instantiates it inside dma_slave_monitors (also named
    # u_dma_slaves), so the nested path is the live one; the bare path is kept
    # for any harness that instantiates the slaves directly.
    _DMA_SLAVES_CANDIDATES = (('u_dma_slaves', 'u_dma_slaves'), ('u_dma_slaves',))

    def _dma_slaves(self):
        """Handle to the axi4_dma_slaves instance (LFSR pattern-gen + CRC-check
        beat counters).

        Resolved by PROBING for the beat counters rather than trusting a path,
        and cached. Verified by reaching the counters the callers actually read,
        so a handle that merely exists cannot pass -- `dma_slave_monitors` and
        the `axi4_dma_slaves` it wraps share the instance name `u_dma_slaves`,
        so a name check alone would accept the wrapper and read nonsense.
        """
        cached = getattr(self, '_dma_slaves_h', None)
        if cached is not None:
            return cached

        paths = ([tuple(self.dma_slaves_path)] if self.dma_slaves_path
                 else list(self._DMA_SLAVES_CANDIDATES))
        tried = []
        for path in paths:
            h = self.dut
            try:
                for part in path:
                    h = getattr(h, part)
                # Prove it: the counters the callers read must be reachable.
                _ = h.u_wr_crc_check.write_beat_count_total
                _ = h.u_rd_injector.read_beat_count_total
            except AttributeError as exc:
                tried.append(f"{'.'.join(path)} ({exc.__class__.__name__})")
                continue
            self._dma_slaves_h = h
            self.log.info("dma_slaves backdoor resolved to dut.%s", '.'.join(path))
            return h

        raise AttributeError(
            "could not reach axi4_dma_slaves beat counters from the DUT; tried: "
            + "; ".join(tried)
            + ". Set tb.dma_slaves_path explicitly if the harness re-wrapped them."
        )

    @property
    def runner(self):
        """`CharacterizationRunner` over the shared bridge -- the board's runner.

        Not a sim variant: this is the identical class `host_characterize.py`
        builds, given a bridge whose only difference is a cocotb ByteChannel
        instead of a serial port.
        """
        if self._runner is None:
            from characterization import CharacterizationRunner
            self._runner = CharacterizationRunner(
                self.bridge, data_width=128,
                verbose=os.environ.get('CHAR_VERBOSE', '0') == '1')
        return self._runner

    async def run_dma_via_runner(self, num_channels: int,
                                 descriptors_per_channel: int,
                                 transfer_bytes: int,
                                 name: str | None = None,
                                 channels: list | None = None) -> dict:
        """Run ONE characterization config through the board's own runner.

        This is the equivalence path. `run_dma_test` below is the tb's older
        hand-rolled orchestration of the same steps, kept because the
        monitor-validation campaigns layer instrumentation (pkt_mask,
        addr_range writes, perf-window snapshots) around the DMA that the
        runner has no notion of. Anything that just wants "move the data the
        way the board moves it" must come through HERE -- a second
        orchestration is how sim stopped predicting silicon.

        Synchronous runner in a worker thread via `bridge`; the
        channel's `resume` wrappers step the simulator. NOT a pump.
        """
        from descriptor_builder import CharConfig

        cfg = CharConfig(
            name=name or (f"{descriptors_per_channel}desc_{num_channels}ch_"
                          f"{transfer_bytes // 1024}KB"),
            num_channels=num_channels,
            descriptors_per_channel=descriptors_per_channel,
            transfer_bytes=transfer_bytes,
            channels=channels,
        )
        runner = self.runner
        # The runner reports with print(); route it into the cocotb log so a
        # sim run and a board run produce the same narrative. Without this the
        # runner's own account of the transfer lands in pytest's captured
        # stdout and the cocotb log looks like nothing happened.
        runner.log = lambda msg, _l=self.log: _l.info(f"  [runner] {msg}")

        self.log.info(f"=== runner.run_config({cfg.name}) -- board's program ===")
        result = await bridge(lambda: runner.run_config(cfg))()

        # NOTE the key is 'pass', not 'passed'. Getting this wrong reads as a
        # DUT failure: .get('passed') is None, bool(None) is False, and the
        # campaign fails while the hardware was fine.
        ok = result.get('pass')
        self.log.info(
            f"  runner result: pass={ok} error={result.get('error')} "
            f"crc={result.get('crc')} "
            f"throughput_mbps={result.get('throughput_mbps')} "
            f"dma_time_s={result.get('dma_time_s')}")
        if ok is None:
            self.log.error(
                f"  runner returned no 'pass' key -- keys were {sorted(result)}")
        return result

    async def run_dma_test(self, num_channels: int,
                           descriptors_per_channel: int,
                           transfer_bytes: int,
                           timeout_clocks: int = 50_000,
                           mon_err_cfg: int = MON_ERR_CFG_ROUTE_ALL,
                           compress_en: bool = False,
                           measure_desc_perf: bool = False,
                           measure_rw_perf: bool = False,
                           pkt_mask: int = MON_PKT_MASK_ALLOW_BASIC,
                           allow_addr_match: bool = False,
                           addr_range_writes=None) -> bool:
        # addr_range_writes: optional list of (csr_addr, value) written AFTER the
        # start-of-test soft-reset (which wipes the register block) and before the
        # kick -- e.g. the RDMON/WRMON_ADDR_RANGE* CSRs. Programming these before
        # run_dma_test does NOT work: the SOFT_RESET clears them before the DMA.
        # pkt_mask: per-type drop mask written to every <MON>_PKT_MASK (default
        # ALLOW_BASIC drops types 4..15). Pass a mask with bit 8 clear to let
        # PktTypeAddrMatch through. allow_addr_match additionally clears the
        # MASK3.ADDR_MASK event-code mask (RDL default 0xFF) so AddrMatch is not
        # dropped at the event-code stage. Both default to the historical
        # behavior, so the perf harness is unaffected.
        # compress_en=True sets WRMON_ENABLE.COMPRESS_EN (bit 5) so the
        # compressor path (w_use_comp=1) is selected at runtime -- mirrors
        # run_characterization.py "--compression on". Combined with
        # mon_err_cfg=BULK_TRACE this exercises the compressor exactly as the
        # FPGA does.
        # mon_err_cfg picks the monbus routing: ROUTE_ALL (default) sends
        # packets to the error window / IRQ path; BULK_TRACE (0) sends them to
        # the trace window through the compressor -- used by the
        # compression-characterization run.
        # timeout_clocks default = 50_000 ≈ 500 us of wait_clocks budget at a
        # 10 ns clock period. Reduced from 500_000 so failures surface fast;
        # bump it explicitly at the call site when a test legitimately needs
        # longer.
        """
        Full DMA test: load descriptors, configure STREAM, kick channels,
        poll completion, verify CRC.

        Uses the same DescriptorBuilder that the FPGA host script uses,
        so descriptor layout is identical between sim and hardware.
        """
        self.log.info(
            f"=== DMA test: {num_channels}ch x {descriptors_per_channel}desc "
            f"x {transfer_bytes}B ===")

        builder = DescriptorBuilder(data_width=128)
        config = CharConfig(
            name=f"sim_{descriptors_per_channel}desc_{num_channels}ch",
            num_channels=num_channels,
            descriptors_per_channel=descriptors_per_channel,
            transfer_bytes=transfer_bytes,
        )
        test_data = builder.build_test(config)

        # 1. Soft-reset the whole DMA + harness unit via the harness CSR
        # bit (CSR_CTRL[3]). This is the same call site as
        # run_characterization.py.reset_stream() -- a single pulse on
        # csr_soft_reset gets extended in the harness into ~16 clocks
        # of reset on unit_aresetn, which fans out to u_stream + all
        # the harness sub-blocks that hold cumulative state. Was just
        # APB_GLOBAL_CTRL bit 1 (STREAM's GLOBAL_RST), which only
        # resets per-channel state inside STREAM.
        await self.uart_write(CSR_CTRL, compose("CTRL", SOFT_RESET=1))
        await self.wait_clocks(self.clk_name, 100)
        await self.clear_stats()
        await self.wait_clocks(self.clk_name, 50)

        # 2. Load all descriptors via UART
        self.log.info(
            f"  Loading {test_data['total_descriptors']} descriptors "
            f"({len(test_data['descriptor_writes'])} UART writes)...")
        for addr, data in test_data['descriptor_writes']:
            ok = await self.uart_write(addr, data)
            if not ok:
                self.log.error(f"  Descriptor write failed at 0x{addr:08X}")
                return False

        # 3. Full STREAM configuration — matches stream_top_tb._configure_stream_top()
        # and StreamHelper sequence. All register addresses from stream_regmap.py.

        # 3a. Scheduler config: enable + timeout + error/completion reporting
        # [0]=SCHED_EN [1]=TIMEOUT_EN [2]=ERR_EN [3]=COMPL_EN [5]=RD_PREFETCH_EN
        # The BOARD runs 0x2F -- prefetch ON, which is its reset value and what
        # the Micro Architect requires (it keeps the descriptor engine fed without
        # bubbles). This TB wrote 0x0F, silently clearing prefetch, so the cosim
        # has never exercised the board's scheduler configuration.
        sched_cfg = int(os.environ.get('SCHED_CONFIG_OVERRIDE', '0x0F'), 0)
        await self.uart_write(APB_SCHED_CONFIG, sched_cfg)
        # SCHED_TIMEOUT_CYCLES is a 32-bit field; use the full width.
        # The earlier 0x0FFFFFFF (28-bit, ~2.68 s @ 100 MHz) was too tight
        # for deep descriptor chains -- the scheduler would error out on
        # cumulative inter-descriptor stall before the chain finished. The
        # 32-bit max gives ~42.9 s of per-channel inactivity budget.
        await self.uart_write(APB_SCHED_TIMEOUT_CYC, _scompose("SCHED_TIMEOUT_CYCLES", TIMEOUT_CYCLES=0xFFFFFFFF))  # ~42.9s @ 100MHz

        # 3b. Descriptor engine config: enable + prefetch (buffer descriptors ahead
        # so the datapath streams across descriptor boundaries -- avoids the
        # per-descriptor drain/refill bubble). [0]=DESCENG_EN [1]=PREFETCH_EN [5:2]=FIFO_THRESH
        desceng_cfg = 0x01 | 0x02 | (8 << 2)  # 0x23
        await self.uart_write(APB_DESCENG_CONFIG, desceng_cfg)

        # 3c. Descriptor address ranges (for chaining validation)
        await self.uart_write(APB_DESCENG_ADDR0_BASE,  _scompose("DESCENG_ADDR0_BASE", ADDR0_BASE=0x0000_0000))
        await self.uart_write(APB_DESCENG_ADDR0_LIMIT, _scompose("DESCENG_ADDR0_LIMIT", ADDR0_LIMIT=0xFFFF_FFFF))
        await self.uart_write(APB_DESCENG_ADDR1_BASE,  _scompose("DESCENG_ADDR1_BASE", ADDR1_BASE=0x0000_0000))
        await self.uart_write(APB_DESCENG_ADDR1_LIMIT, _scompose("DESCENG_ADDR1_LIMIT", ADDR1_LIMIT=0xFFFF_FFFF))

        # 3d. AXI transfer config: burst sizes (ARLEN/AWLEN)
        axi_cfg = (15 & 0xFF) | ((15 & 0xFF) << 8)  # rd=16 beats, wr=16 beats
        await self.uart_write(APB_AXI_XFER_CONFIG, axi_cfg)

        # 3e. Unblock completion events all the way to the error window so
        # the group's irq_out pulses when the DMA retires. FOUR things
        # must all be true (see register-group comment above):
        #   PKT_MASK[pkt_type]==0  ← RDL default drops EVERY type, must clear!
        #   ENABLE.COMPL_EN=1      ← monitor must emit completion packets
        #   MASK1 event_code       ← defaults are fine (COMPL_MASK=0)
        #   ERR_CFG.ERR_SELECT     ← routes pkt type to the error window (default 0)
        for pkt_mask_reg, en_reg, err_reg, mask3_reg in (
            (APB_DAXMON_PKT_MASK, APB_DAXMON_ENABLE, APB_DAXMON_ERR_CFG, APB_DAXMON_MASK3),
            (APB_RDMON_PKT_MASK,  APB_RDMON_ENABLE,  APB_RDMON_ERR_CFG,  APB_RDMON_MASK3),
            (APB_WRMON_PKT_MASK,  APB_WRMON_ENABLE,  APB_WRMON_ERR_CFG,  APB_WRMON_MASK3),
        ):
            await self.uart_write(pkt_mask_reg, pkt_mask)
            if allow_addr_match:
                await self.uart_write(mask3_reg, 0x0)   # clear ADDR_MASK -> AddrMatch passes
            en_val = MON_ENABLE_COMPL_IRQ
            if compress_en and en_reg == APB_WRMON_ENABLE:
                en_val |= WRMON_COMPRESS_EN_BIT   # runtime compression on
            await self.uart_write(en_reg,       en_val)
            await self.uart_write(err_reg,      mon_err_cfg)

        # 3a. Monbus group master-write window + flush watermark -- programmed by
        # name here like the rest of the stream config (no longer harness-driven
        # cfg_mon_* ports). Resolved BY NAME from the same bridge config the RTL
        # is generated from: comp_sram, in both builds, because both instantiate
        # the same harness and the same bridge. The old hardcoded 0x40000 is the
        # TALLY in this map, and the tally is fed directly by the observers now.
        _cap_base, _cap_limit = monbus_capture_window()
        self.log.info(f"  monbus capture window: 0x{_cap_base:08X}..0x{_cap_limit:08X} "
                      f"(comp_sram)")
        await self.uart_write(APB_MON_GROUP_BASE,  _cap_base)
        await self.uart_write(APB_MON_GROUP_LIMIT, _cap_limit)
        await self.uart_write(APB_MON_GROUP_WM,    0)
        # Error window (ERR_SELECT-routed packets, write-only group): the
        # stream_err slave, its own 4 KB SRAM (comp_sram's top 4 KB until
        # 2026-11-10). The RDL reset is a sim address that is dma_axil on this
        # bridge, so it is always programmed here. 3 beats = one record.
        _err_base, _err_limit = monbus_err_window()
        await self.uart_write(APB_MON_GROUP_ERR_BASE,  _err_base)
        await self.uart_write(APB_MON_GROUP_ERR_LIMIT, _err_limit)
        await self.uart_write(APB_MON_GROUP_ERR_WM,    3)

        # 3a-bis. Program the OBSERVERS' own regblocks. Nothing did this before,
        # so both ran entirely on reset defaults -- and the default
        # OBS_CTRL.FLUSH_WATERMARK is 16 RECORDS. A short test produces two, so
        # the group sat on them until its 1024-cycle flush timeout, which is
        # ~20x longer than the 50-cycle settle before the tally is read: the
        # records arrived, just not before anyone looked. Watermark 0 = flush
        # every complete record, matching what the in-core group is given above.
        #
        # Same register file at both windows -- the two observers share
        # obs_regs.rdl -- so one loop configures both.
        for _label, _base in (("master", _obs.OBS_APB_BASE),
                              ("slave",  _obs.SLAVE_OBS_APB_BASE)):
            await self.uart_write(_obs.O("OBS_CTRL", _base), 0)   # WM=0, no compression
            _caps0 = await self.uart_read(_obs.O("OBS_CAPS0", _base))
            _caps0 = _caps0 or 0
            self.log.info(
                f"  {_label} observer caps0=0x{_caps0:08X} "
                f"cones[err={_caps0 & 1} tmo={(_caps0 >> 1) & 1} compl={(_caps0 >> 2) & 1} "
                f"thr={(_caps0 >> 3) & 1} perf={(_caps0 >> 4) & 1} dbg={(_caps0 >> 5) & 1}] "
                f"taps_armed={(_caps0 >> 6) & 1} n_addr_ranges={(_caps0 >> 12) & 0xF}")

        # 3b. Address-range CSRs, programmed AFTER the soft-reset so they survive
        # to DMA time (the whole point — see addr_range_writes note above).
        if addr_range_writes:
            for csr_addr, value in addr_range_writes:
                await self.uart_write(csr_addr, value)
            self.log.info(f"  addr-range: wrote {len(addr_range_writes)} range CSRs post-reset")

        # 4. Enable STREAM global + channels
        ch_mask = (1 << num_channels) - 1
        await self.uart_write(APB_GLOBAL_CTRL, _scompose("GLOBAL_CTRL", GLOBAL_EN=1))
        await self.uart_write(APB_CHANNEL_ENABLE, ch_mask)  # channel mask
        self.log.info(f"  STREAM configured and enabled: ch_mask=0x{ch_mask:02X}")

        # 4z. Arm the harness timer with the expected sink-side beat count,
        # mirroring run_characterization.py.setup_timer() exactly. The FPGA
        # runner waits on TIMER_STATUS.done (which fires when write-side
        # beat counter reaches CSR_TIMER_EXPECTED_BEATS) -- if the sim
        # doesn't arm this register the completion path diverges from
        # hardware. Total expected_beats = bytes / 16 (DATA_WIDTH=128).
        expected_beats_total = (transfer_bytes * num_channels *
                                descriptors_per_channel) // 16
        await self.uart_write(CSR_TIMER_CTRL, compose("TIMER_CTRL", CLEAR=1))
        await self.uart_write(CSR_TIMER_EXPECTED_BEATS, expected_beats_total)
        self.log.info(
            f"  Timer armed: expected_beats={expected_beats_total} "
            f"(= {expected_beats_total * 16} bytes)")

        # 4a. Debug: read back key registers to confirm config took effect
        for name, addr in [
            ("GLOBAL_CTRL",       APB_GLOBAL_CTRL),
            ("GLOBAL_STATUS",     APB_GLOBAL_STATUS),
            ("CHANNEL_ENABLE",    APB_CHANNEL_ENABLE),
            ("SCHED_CONFIG",      APB_SCHED_CONFIG),
            ("DESCENG_CONFIG",    APB_DESCENG_CONFIG),
            ("ADDR0_BASE",        APB_DESCENG_ADDR0_BASE),
            ("ADDR0_LIMIT",       APB_DESCENG_ADDR0_LIMIT),
            ("AXI_XFER_CONFIG",   APB_AXI_XFER_CONFIG),
            ("CHANNEL_IDLE",      A("CHANNEL_IDLE")),
            ("DESC_ENGINE_IDLE",  A("DESC_ENGINE_IDLE")),
            ("SCHEDULER_IDLE",    A("SCHEDULER_IDLE")),
            ("SCHED_ERROR",       A("SCHED_ERROR")),
        ]:
            val = await self.uart_read(addr)
            self.log.info(f"  [DEBUG] {name:20s} @ 0x{addr:03X} = 0x{val:08X}" if val is not None
                          else f"  [DEBUG] {name:20s} @ 0x{addr:03X} = READ FAILED")

        # 4y. RFC Stage E: open the descriptor-monitor perf window right before
        # the kick so it captures the descriptor-fetch traffic. RUN rising edge
        # clears the counters. Decoupled from the PERF_EN packet path.
        if measure_desc_perf:
            await self.uart_write(APB_DAXMON_PERF_CTRL, _scompose("DAXMON_PERF_CTRL", RUN=1))
            self.log.info("  Desc-monitor perf window opened (RUN=1)")

        # 4y'. RFC Stage E option 2: open the data-read and data-write datapath
        # perf windows right before the kick so they enclose all R/W datapath
        # traffic. RUN rising edge clears the counters. Decoupled from the
        # RDMON/WRMON PERF_EN packet path.
        if measure_rw_perf:
            await self.uart_write(APB_RDMON_PERF_BASE + PERF_OFF_CTRL, 0x1)
            await self.uart_write(APB_WRMON_PERF_BASE + PERF_OFF_CTRL, 0x1)
            self.log.info("  RD/WR datapath perf windows opened (RUN=1)")
            # DIAG: did the RUN write actually land? Read the CTRL regs back.
            _rd_ctrl = await self.uart_read(APB_RDMON_PERF_BASE + PERF_OFF_CTRL)
            _wr_ctrl = await self.uart_read(APB_WRMON_PERF_BASE + PERF_OFF_CTRL)
            self.log.info(f"  [DIAG] RDMON_PERF_CTRL @ 0x{APB_RDMON_PERF_BASE:04X} = "
                          f"{('0x%08X' % _rd_ctrl) if _rd_ctrl is not None else 'READ FAILED'} "
                          f"| WRMON_PERF_CTRL @ 0x{APB_WRMON_PERF_BASE:04X} = "
                          f"{('0x%08X' % _wr_ctrl) if _wr_ctrl is not None else 'READ FAILED'}")

        # DIAG: reproduce the board's slow-UART arm->kick latency. On the FPGA
        # the host arms RUN (open_windows) and then issues several more 115200-
        # baud UART transactions (kick-addr shadow loads + KICK_GO) before the
        # DMA actually starts -- a multi-ms gap = millions of aclk cycles. The
        # cosim UART BFM is effectively instantaneous, so that gap collapses and
        # the bug never showed in sim. Inject the gap explicitly (idle cycles
        # with RUN already armed) to put the exact FPGA timing pattern into sim.
        _arm_gap = int(os.environ.get('DIAG_PERF_ARM_GAP_CLOCKS', '0'))
        if _arm_gap > 0:
            self.log.info(f"  [DIAG] arm->kick idle gap = {_arm_gap} clocks "
                          f"(RUN armed, scheduler idle, no DMA yet)")
            await self.wait_clocks(self.clk_name, _arm_gap)

        # 5. Stage every channel's descriptor address, then launch them all in
        # ONE write. CHx_CTRL_LOW is a stored register -- writing it does NOT
        # kick -- and CHx_CTRL_HIGH is left alone: this harness is 32-bit
        # addressed and HIGH resets to 0, so writing it would just add a UART
        # round trip per channel. KICK_ENABLE starts every selected channel on the same
        # aclk cycle, avoiding the multi-ms UART gap that would otherwise
        # serialize a multi-channel run and bias the measurement.
        kick_mask = 0
        for ch, kick_addr in sorted(test_data['kick_addresses'].items()):
            await self.uart_write(A(f"CH{ch}_CTRL_LOW"),
                                  kick_addr & 0xFFFF_FFFF)
            kick_mask |= (1 << ch)
            self.log.info(f"  Staged ch{ch} desc addr 0x{kick_addr:016X}")
        await self.uart_write(A("KICK_ENABLE"), kick_mask)
        self.log.info(f"  Launched together, mask=0x{kick_mask:02X}")

        # 5a. Debug: read status immediately after kick
        await self.wait_clocks(self.clk_name, 1000)
        for name, addr in [
            ("GLOBAL_STATUS",     APB_GLOBAL_STATUS),
            ("CHANNEL_IDLE",      A("CHANNEL_IDLE")),
            ("DESC_ENGINE_IDLE",  A("DESC_ENGINE_IDLE")),
            ("SCHEDULER_IDLE",    A("SCHEDULER_IDLE")),
            ("SCHED_ERROR",       A("SCHED_ERROR")),
            ("AXI_RD_COMPLETE",   A("AXI_RD_COMPLETE")),
            ("AXI_WR_COMPLETE",   A("AXI_WR_COMPLETE")),
        ]:
            val = await self.uart_read(addr)
            self.log.info(f"  [POST-KICK] {name:20s} @ 0x{addr:03X} = 0x{val:08X}" if val is not None
                          else f"  [POST-KICK] {name:20s} @ 0x{addr:03X} = READ FAILED")

        # 6. Poll for completion the same way run_characterization.py does:
        # watch TIMER_STATUS.done (bit 0), TIMER_STATUS.running (bit 1) and
        # any_error in CSR_STATUS. The harness timer fires "done" when the
        # sink-side beat counter hits CSR_TIMER_EXPECTED_BEATS. If the DMA
        # is short by even one beat the FPGA hangs here forever -- exactly
        # the failure signature of the deep-chain regression we're chasing.
        self.log.info(f"  Waiting for harness timer.done (up to {timeout_clocks} clocks)...")
        completed = False
        timer_pass = False
        any_error  = False
        for _ in range(timeout_clocks // 100):
            await self.wait_clocks(self.clk_name, 100)
            ts = await self.uart_read(CSR_TIMER_STATUS) or 0
            st = await self.read_status() or {}
            done    = bool(ts & 0x01)
            running = bool(ts & 0x02)
            tpass   = bool(ts & 0x04)
            err     = bool(st.get('any_error'))
            if done or err:
                completed = True
                timer_pass = tpass
                any_error  = err
                self.log.info(
                    f"  Timer fired: done={done} running={running} "
                    f"pass={tpass} any_error={err}")
                break

        if not completed:
            # Match the FPGA "TIMEOUT after Ns" report and dump enough
            # diagnostic state to localize the wedge.
            self.log.error("  DMA timeout — TIMER_STATUS.done never asserted")
            ts = await self.uart_read(CSR_TIMER_STATUS) or 0
            st = await self.read_status() or {}
            try:
                wr_beats = int(self._dma_slaves().u_wr_crc_check.write_beat_count_total.value)
                rd_beats = int(self._dma_slaves().u_rd_injector.read_beat_count_total.value)
            except Exception:
                wr_beats = -1
                rd_beats = -1
            self.log.error(
                f"  Final timer_status=0x{ts:08X} read_beats={rd_beats} "
                f"write_beats={wr_beats} expected={expected_beats_total}")

            # Dump desc_ram observation counters (0xD4/0xD8 + 0xE0..0xFC).
            # The pair (DESC_AR_HS, DESC_SRAM_AR_HS) bisects the wedge:
            #   DESC_AR_HS > 0 & DESC_SRAM_AR_HS == 0  → bridge converter
            #                                            stalled (256→64
            #                                            or AXI4→AXIL).
            #   DESC_SRAM_AR_HS > 0 & DESC_SRAM_R_HS == 0 → SRAM stuck
            #                                              on read path.
            #   DESC_SRAM_R_HS > 0 & DESC_R_HS == 0 → response packing
            #                                         (64→256) stalled.
            self.log.error("  desc_ram observation counters:")
            for name, addr in [
                ("DESC_SRAM_AR_HS", H("DESC_SRAM_AR_HS")),
                ("DESC_SRAM_R_HS",  H("DESC_SRAM_R_HS")),
                ("DESC_AR_HS",      H("DESC_AR_HS")),
                ("DESC_AR_STALL",   H("DESC_AR_STALL")),
                ("DESC_R_HS",       H("DESC_R_HS")),
                ("DESC_R_STALL",    H("DESC_R_STALL")),
                ("DESC_AW_HS",      H("DESC_AW_HS")),
                ("DESC_W_HS",       H("DESC_W_HS")),
                ("DESC_B_HS",       H("DESC_B_HS")),
                ("DESC_VR_LIVE",    H("DESC_VR_LIVE")),
            ]:
                val = await self.uart_read(addr)
                self.log.error(f"    {name:16s} @ 0x{addr:08X} = {val}"
                               if val is None
                               else f"    {name:16s} @ 0x{addr:08X} = 0x{val:08X}")

            # Peek the LATCHED first AR (harness r_first_desc_ar* regs).
            # STREAM only drives desc_arvalid for the handshake cycle, so
            # the live wires read 0; the latch holds the values captured
            # at the moment of the handshake.
            try:
                seen   = int(self.dut.r_first_desc_ar_seen.value)
                araddr = int(self.dut.r_first_desc_araddr.value)
                arlen  = int(self.dut.r_first_desc_arlen.value)
                arsize = int(self.dut.r_first_desc_arsize.value)
                arburst = int(self.dut.r_first_desc_arburst.value)
                arid    = int(self.dut.r_first_desc_arid.value)
                self.log.error(
                    f"  First STREAM m_axi_desc AR (latched): seen={seen} "
                    f"addr=0x{araddr:08X} len={arlen} size={arsize} "
                    f"burst={arburst} id={arid}")
                in_desc_range = 0x00020000 <= araddr <= 0x0002FFFF
                self.log.error(
                    f"  Routes to desc_ram (0x00020000..0x0002FFFF)? "
                    f"{in_desc_range}"
                    + ("" if in_desc_range
                       else " — bridge skid will wedge until AR drains"))
            except Exception as e:
                self.log.error(f"  Could not peek latched first AR: {e}")

            # SRAM-side obs peeks. The SRAM module's o_dbg_vr is the
            # external AXIL bus (should equal s2_* mirror); o_dbg_fub_vr
            # is the SRAM-INTERNAL fub side, between the axil4_slave_*
            # wrappers and the BRAM glue. If the SRAM's wrapper has an
            # AR queued but the BRAM glue hasn't fired, the fub-side AR
            # would be valid; if the wrapper itself never received an
            # AR, all SRAM-side bits stay 0.
            def _decode_dbg_vr(v: int) -> str:
                names = [
                    "awvalid", "awready", "wvalid", "wready",
                    "bvalid",  "bready",
                    "arvalid", "arready", "rvalid", "rready",
                ]
                return " ".join(f"{n}={(v >> i) & 1}"
                                for i, n in enumerate(names))
            try:
                sram_axil   = int(self.dut.w_desc_ram_dbg_vr_axil.value)
                sram_fub    = int(self.dut.w_desc_ram_dbg_fub_vr.value)
                sram_busyrd = int(self.dut.w_desc_ram_dbg_busy_rd.value)
                sram_busywr = int(self.dut.w_desc_ram_dbg_busy_wr.value)
                self.log.error(
                    f"  SRAM o_dbg_vr     (external AXIL bus): 0x{sram_axil:03X} "
                    f"[{_decode_dbg_vr(sram_axil)}]")
                self.log.error(
                    f"  SRAM o_dbg_fub_vr (post-skid fub side): 0x{sram_fub:03X} "
                    f"[{_decode_dbg_vr(sram_fub)}]")
                self.log.error(
                    f"  SRAM busy_rd={sram_busyrd} busy_wr={sram_busywr} "
                    "(wrapper-internal AR/R/AW/W in flight)")
            except Exception as e:
                self.log.error(f"  Could not peek SRAM obs: {e}")

            # Peek the SRAM's r_mem to see the actual descriptor bytes.
            # If the host 32->256 upsize is misaligning byte strobes, the
            # bytes will be at the wrong positions in the 256-bit word
            # and STREAM's descriptor parser will see CTRL_VALID=0.
            # Index 1 = descriptor 0 for ch0 (DESC_INDEX_OFFSET=1).
            try:
                mem = self.dut.u_desc_ram.r_mem
                for i in [0, 1, 2]:
                    word = int(mem[i].value)
                    # Decode fields per STREAM descriptor layout
                    src    = word & ((1 << 64) - 1)
                    dst    = (word >> 64) & ((1 << 64) - 1)
                    length = (word >> 128) & ((1 << 32) - 1)
                    nxt    = (word >> 160) & ((1 << 32) - 1)
                    ctrl   = (word >> 192) & ((1 << 32) - 1)
                    valid  = (ctrl >> 0) & 1
                    irq    = (ctrl >> 1) & 1
                    last   = (ctrl >> 2) & 1
                    chid   = (ctrl >> 4) & 0xF
                    self.log.error(
                        f"  SRAM r_mem[{i}] = 0x{word:064X}")
                    self.log.error(
                        f"    src=0x{src:016X} dst=0x{dst:016X} "
                        f"len={length} next=0x{nxt:08X}")
                    self.log.error(
                        f"    ctrl=0x{ctrl:08X} valid={valid} "
                        f"irq={irq} last={last} ch={chid}")
            except Exception as e:
                self.log.error(f"  Could not peek SRAM r_mem: {e}")

            # Bridge stream_desc_adapter internals. fub_axi_ar* are the
            # wrapper-skid HEAD signals (what the adapter sees AFTER the
            # external arvalid/arready handshake has stowed the AR into
            # the skid). If fub_axi_arvalid=1 here but xbar arready=0
            # AND comb_slave_select_ar=0, the address decode is missing
            # slave 2 → wedged forever.
            try:
                adp = self.dut.u_bridge.u_stream_desc_adapter
                fub_arvalid = int(adp.fub_axi_arvalid.value)
                fub_arready = int(adp.fub_axi_arready.value)
                fub_araddr  = int(adp.fub_axi_araddr.value)
                fub_arsize  = int(adp.fub_axi_arsize.value)
                fub_arlen   = int(adp.fub_axi_arlen.value)
                ss_ar = int(adp.comb_slave_select_ar.value)
                xbar_arvalid = int(adp.stream_desc_256b_arvalid.value)
                xbar_arready = int(adp.stream_desc_256b_arready.value)
                self.log.error(
                    f"  bridge stream_desc_adapter fub_axi: "
                    f"arvalid={fub_arvalid} arready={fub_arready} "
                    f"araddr=0x{fub_araddr:08X} size={fub_arsize} "
                    f"len={fub_arlen}")
                self.log.error(
                    f"  comb_slave_select_ar=0b{ss_ar:06b} "
                    f"(bit2=slave 2 desc_ram)")
                self.log.error(
                    f"  xbar-side stream_desc_256b_ar: "
                    f"valid={xbar_arvalid} ready={xbar_arready}")
            except Exception as e:
                self.log.error(
                    f"  Could not peek bridge stream_desc_adapter: {e}")

            # STREAM internal status (CHANNEL_IDLE/DESC_ENGINE_IDLE/SCHED_ERROR)
            # tells us whether the scheduler is stuck or has flagged an error.
            self.log.error("  STREAM status registers:")
            for name, addr in [
                ("GLOBAL_STATUS",    APB_GLOBAL_STATUS),
                ("CHANNEL_IDLE",     A("CHANNEL_IDLE")),
                ("DESC_ENGINE_IDLE", A("DESC_ENGINE_IDLE")),
                ("SCHEDULER_IDLE",   A("SCHEDULER_IDLE")),
                ("SCHED_ERROR",      A("SCHED_ERROR")),
                ("AXI_RD_COMPLETE",  A("AXI_RD_COMPLETE")),
                ("AXI_WR_COMPLETE",  A("AXI_WR_COMPLETE")),
            ]:
                val = await self.uart_read(addr)
                self.log.error(f"    {name:18s} @ 0x{addr:08X} = {val}"
                               if val is None
                               else f"    {name:18s} @ 0x{addr:08X} = 0x{val:08X}")
            return False

        if any_error:
            self.log.error(f"  DMA error flagged: status={st}")
            return False

        self.log.info("  DMA completed (IRQ received)")

        # 6z. RFC Stage E: close + read the descriptor-monitor perf window.
        # The four buckets must sum to window_cycles by construction, and a
        # real descriptor fetch must have produced bursts/beats/productive
        # cycles. Stashed on self._desc_perf for the desc_perf test assertions.
        if measure_desc_perf:
            await self.uart_write(APB_DAXMON_PERF_CTRL, _scompose("DAXMON_PERF_CTRL", RUN=0))  # close + freeze
            await self.wait_clocks(self.clk_name, 20)
            byte_lo = await self.uart_read(APB_DAXMON_PERF_BYTE_COUNT_LO) or 0
            byte_hi = await self.uart_read(APB_DAXMON_PERF_BYTE_COUNT_HI) or 0
            perf = {
                'win_active':    (await self.uart_read(APB_DAXMON_PERF_STATUS) or 0) & 0x1,
                'window_cycles':  await self.uart_read(APB_DAXMON_PERF_WINDOW_CYCLES) or 0,
                'productive':     await self.uart_read(APB_DAXMON_PERF_PROD_CYCLES) or 0,
                'backpressure':   await self.uart_read(APB_DAXMON_PERF_BP_CYCLES) or 0,
                'starvation':     await self.uart_read(APB_DAXMON_PERF_STARV_CYCLES) or 0,
                'idle':           await self.uart_read(APB_DAXMON_PERF_IDLE_CYCLES) or 0,
                'beats':          await self.uart_read(APB_DAXMON_PERF_BEAT_COUNT) or 0,
                'bytes':          (byte_hi << 32) | byte_lo,
                'bursts':         await self.uart_read(APB_DAXMON_PERF_BURST_COUNT) or 0,
            }
            perf['bucket_total'] = (perf['productive'] + perf['backpressure'] +
                                    perf['starvation'] + perf['idle'])
            self._desc_perf = perf
            self.log.info(f"  Desc-monitor perf window (RUN=0, frozen): {perf}")

        # 6z'. RFC Stage E option 2: close + read the data-read and data-write
        # datapath perf windows from the in-core monitor CSRs. (The legacy
        # harness axi_bus_meter was retired in Stage E.4; the in-core monitor is
        # now the source of truth.) Stashed on self._rd_perf / self._wr_perf.
        if measure_rw_perf:
            # The window must close in HARDWARE when the datapath goes idle, NOT
            # when software clears RUN -- on the board the host clears RUN ~ms
            # after the transfer, and that post-transfer idle must NOT inflate
            # the buckets. Emulate that here: idle a long time with RUN still
            # HIGH, then confirm the window already closed itself (WIN_ACTIVE=0)
            # and that the idle was NOT counted (buckets unchanged).
            # Drain length is a KNOB so 'the in-core total is short' can be
            # told apart from 'the in-core total is not drained yet'.
            await self.wait_clocks(self.clk_name,
                                   int(os.environ.get('PERF_DRAIN_CLK', '2000')))
            self._rd_win_preclose = (await self.uart_read(
                APB_RDMON_PERF_BASE + PERF_OFF_STATUS) or 0) & 0x1
            self._wr_win_preclose = (await self.uart_read(
                APB_WRMON_PERF_BASE + PERF_OFF_STATUS) or 0) & 0x1
            self.log.info(f"  Window auto-close (RUN still high after 2000-cyc "
                          f"idle): rd_win_active={self._rd_win_preclose} "
                          f"wr_win_active={self._wr_win_preclose}")
            # Now disarm (RUN=0) and read the frozen counters.
            await self.uart_write(APB_RDMON_PERF_BASE + PERF_OFF_CTRL, 0x0)
            await self.uart_write(APB_WRMON_PERF_BASE + PERF_OFF_CTRL, 0x0)
            await self.wait_clocks(self.clk_name, 20)
            self._rd_perf = await self._read_perf_window(APB_RDMON_PERF_BASE)
            self._wr_perf = await self._read_perf_window(APB_WRMON_PERF_BASE)
            self.log.info(f"  RD datapath perf (RUN=0): {self._rd_perf}")
            self.log.info(f"  WR datapath perf (RUN=0): {self._wr_perf}")

            # RFC Stage C: per-channel buckets for the active channel(s), read
            # from the in-core indexed CSRs.
            self._rd_ch = []
            self._wr_ch = []
            for ch in range(num_channels):
                await self.uart_write(APB_PERF_CH_SEL, ch)
                self._rd_ch.append(await self._decode_packed_buckets(
                    APB_RDMON_PERF_CH_PROD_BP, APB_RDMON_PERF_CH_STARV_IDLE))
                self._wr_ch.append(await self._decode_packed_buckets(
                    APB_WRMON_PERF_CH_PROD_BP, APB_WRMON_PERF_CH_STARV_IDLE))
            self._rd_ch_overflow = await self.uart_read(APB_RDMON_PERF_CH_OVERFLOW) or 0
            self._wr_ch_overflow = await self.uart_read(APB_WRMON_PERF_CH_OVERFLOW) or 0
            self.log.info(f"  RD per-channel (in-core): {self._rd_ch}")
            self.log.info(f"  WR per-channel (in-core): {self._wr_ch}")

            # RFC Stage D: latency histograms. Read read-bus first-R + RLAST and
            # write-bus AW->B. The total per metric must equal the burst count.
            self._rd_hist_firstr = await self._read_histogram(bus=0, metric=0)
            self._rd_hist_rlast = await self._read_histogram(bus=0, metric=1)
            self._wr_hist_b = await self._read_histogram(bus=1, metric=0)
            self.log.info(f"  RD latency hist AR->firstR: {self._rd_hist_firstr}")
            self.log.info(f"  RD latency hist AR->RLAST:  {self._rd_hist_rlast}")
            self.log.info(f"  WR latency hist AW->B:      {self._wr_hist_b}")

        # 6a. Diagnostic: wait until injector + crc_check beat counts match
        # the descriptor total before checking CRCs. The IRQ fires on the very
        # first per-burst completion packet, which is *much* earlier than the
        # final beat — so reading CRCs immediately after IRQ samples them
        # mid-flight and gives a spurious mismatch on long transfers.
        expected_total = (transfer_bytes // 16) * num_channels * descriptors_per_channel
        prev_rd = -1
        prev_wr = -1
        stuck_for = 0
        max_extra_clocks = max(timeout_clocks, expected_total * 4)
        elapsed = 0
        while elapsed < max_extra_clocks:
            rd_beats = int(self._dma_slaves().u_rd_injector.read_beat_count_total.value)
            wr_beats = int(self._dma_slaves().u_wr_crc_check.write_beat_count_total.value)
            if wr_beats >= expected_total and rd_beats >= expected_total:
                self.log.info(f"  Beats reached expected ({expected_total}) after {elapsed} extra clocks")
                break
            # Detect a true hang: counts are not advancing
            if rd_beats == prev_rd and wr_beats == prev_wr:
                stuck_for += 200
                if stuck_for >= 20000:  # 20k cycles with no progress = hung
                    self.log.error(
                        f"  HANG: read={rd_beats} write={wr_beats} expected={expected_total} "
                        f"(stuck for {stuck_for} clocks)")
                    # Probe the write engine to see why it isn't issuing AW.
                    # Verilator flattens generate-block labels, so try several
                    # hierarchical variants and report which ones exist.
                    try:
                        candidates = [
                            'u_stream.u_stream_core',
                            'u_stream.g_stream_core_mon.u_stream_core',
                            'u_stream.g_stream_core_mon_u_stream_core',
                        ]
                        for c in candidates:
                            try:
                                obj = self.dut
                                for part in c.split('.'):
                                    obj = getattr(obj, part)
                                self.log.error(f"  Found path: {c}")
                            except Exception as ex:
                                self.log.error(f"  Path {c} fails: {ex}")
                        # Dump available children of u_stream — only sub-instances
                        try:
                            children = [n for n in dir(self.dut.u_stream) if not n.startswith('_')]
                            interesting = [n for n in children if 'core' in n.lower() or 'engine' in n.lower() or 'sched' in n.lower() or 'sram' in n.lower() or 'g_' in n.lower() or n.startswith('u_')]
                            self.log.error(f"  u_stream interesting children ({len(interesting)}): {interesting}")
                        except Exception as ex:
                            self.log.error(f"  Could not list u_stream children: {ex}")
                        wr_eng = self.dut.u_stream.g_stream_core_mon.u_stream_core.u_axi_write_engine
                        sched = self.dut.u_stream.g_stream_core_mon.u_stream_core.u_scheduler_group_array.gen_scheduler_groups[0].u_scheduler_group.u_scheduler
                        sram = self.dut.u_stream.g_stream_core_mon.u_stream_core.u_sram_controller.gen_units[0].u_sram_unit
                        self.log.error(
                            f"  WR ENGINE probes:\n"
                            f"    sched_wr_valid[0]      = {int(wr_eng.sched_wr_valid.value) & 1}\n"
                            f"    sched_wr_beats[0]      = {int(wr_eng.sched_wr_beats[0].value)}\n"
                            f"    drain_data_avail[0]    = {int(wr_eng.axi_wr_drain_data_avail[0].value)}\n"
                            f"    drain_data_avail (raw) = {int(sram.drain_data_available.value)}\n"
                            f"    bridge_occupancy       = {int(sram.bridge_occupancy.value)}\n"
                            f"    fifo_count             = {int(sram.fifo_count.value)}\n"
                            f"    w_has_data[0]          = {int(wr_eng.w_has_data.value) & 1}\n"
                            f"    w_final_burst[0]       = {int(wr_eng.w_final_burst.value) & 1}\n"
                            f"    w_data_ok[0]           = {int(wr_eng.w_data_ok.value) & 1}\n"
                            f"    w_no_outstanding[0]    = {int(wr_eng.w_no_outstanding.value) & 1}\n"
                            f"    w_arb_request[0]       = {int(wr_eng.w_arb_request.value) & 1}\n"
                            f"    w_transfer_size[0]     = {int(wr_eng.w_transfer_size[0].value)}\n"
                            f"    r_write_beats_remaining = {int(sched.r_write_beats_remaining.value)}\n"
                            f"    r_read_beats_remaining  = {int(sched.r_read_beats_remaining.value)}\n"
                        )
                    except Exception as e:
                        self.log.error(f"  Probe failed: {e}")
                    break
            else:
                stuck_for = 0
            prev_rd, prev_wr = rd_beats, wr_beats
            await self.wait_clocks(self.clk_name, 200)
            elapsed += 200

        # 6b. CRC verification (now post-completion or post-hang)
        crc = await self.read_crc_status(num_channels=num_channels)
        self.log.info(
            f"  CRC: rd_exp=0x{crc.get('rd_expected', 0):08X} "
            f"wr_comp=0x{crc.get('wr_computed', 0):08X} "
            f"match={crc.get('match')} valid={crc.get('valid')}")
        # Per-channel CRC readout (multi-channel verification)
        valid_mask = crc.get('valid_mask', 0) or 0
        match_mask = crc.get('match_mask', 0) or 0
        for ch in range(num_channels):
            rd_v = (crc.get('rd_per_ch') or [None])[ch] if ch < len(crc.get('rd_per_ch') or []) else None
            wr_v = (crc.get('wr_per_ch') or [None])[ch] if ch < len(crc.get('wr_per_ch') or []) else None
            self.log.info(
                f"    ch{ch}: rd=0x{(rd_v or 0):08X} wr=0x{(wr_v or 0):08X} "
                f"valid={(valid_mask >> ch) & 1} match={(match_mask >> ch) & 1}")

        # Diagnostic: directly probe the harness-side beat counters so we
        # can tell beat-loss from reordering when CRCs mismatch. Both signals
        # are now per-channel packed arrays — read the aggregate `_total`
        # outputs instead of treating the array as a scalar.
        try:
            rd_beats = int(self._dma_slaves().u_rd_injector.read_beat_count_total.value)
            wr_beats = int(self._dma_slaves().u_wr_crc_check.write_beat_count_total.value)
            expected_beats = transfer_bytes // 16  # DATA_WIDTH=128 → 16 B/beat
            self.log.info(
                f"  Beat counts: read={rd_beats} write={wr_beats} "
                f"expected={expected_beats * num_channels * descriptors_per_channel}")
        except Exception as e:
            self.log.warning(f"  Beat count probe failed: {e}")

        # Read the harness timer's cycle counts (same path characterize.py
        # uses on FPGA). Lets us directly compare sim vs FPGA cycles/beat
        # for the same workload.
        try:
            tcyc = int(self.dut.timer_cycles.value)
            r_first = int(self.dut.timer_r_first.value)
            r_last  = int(self.dut.timer_r_last.value)
            w_first = int(self.dut.timer_w_first.value)
            w_last  = int(self.dut.timer_w_last.value)
            r2r = max(r_last - r_first, 0)
            w2w = max(w_last - w_first, 0)
            beats_total = expected_total
            self.log.info(
                f"  Timer cycles: total={tcyc} r2r={r2r} w2w={w2w} "
                f"  beats={beats_total}  "
                f"  cyc/beat: tot={tcyc / max(beats_total,1):.2f} "
                f"r2r={r2r / max(beats_total,1):.2f} "
                f"w2w={w2w / max(beats_total,1):.2f}")
        except Exception as e:
            self.log.warning(f"  Timer cycles probe failed: {e}")

        # MonBus bulk-trace summary: words written to debug_sram plus the
        # compressor tier stats (live only on a USE_MON_COMPRESSION=1
        # build; 0 otherwise). Lets the compression characterization compare
        # records-out with vs without compression for the same workload.
        try:
            wr_words = await self.uart_read(CSR_DBG_WR_PTR)
            t1a = await self.uart_read(H("COMP_TIER1_A"))
            t1b = await self.uart_read(H("COMP_TIER1_B"))
            t1c = await self.uart_read(H("COMP_TIER1_C"))
            t0  = await self.uart_read(H("COMP_TIER0"))
            cam = await self.uart_read(H("COMP_CAM_MISS"))
            recs = t1a + t1b + t1c + t0
            self.log.info(
                f"  MonBus trace: dbg_wr_ptr={wr_words} words "
                f"(~{wr_words // 6} raw-equiv records); "
                f"compressor tier1={t1a}/{t1b}/{t1c} tier0={t0} "
                f"cam_miss={cam} compressed_recs={recs}")
            self._trace_summary = {
                'dbg_wr_ptr_words': wr_words,
                'tier1_a': t1a, 'tier1_b': t1b, 'tier1_c': t1c,
                'tier0': t0, 'cam_miss': cam, 'compressed_records': recs,
            }
        except Exception as e:
            self.log.warning(f"  MonBus trace probe failed: {e}")

        if crc.get('match') and crc.get('valid'):
            self.log.info(f"  DMA test PASSED")
            return True
        else:
            self.log.error(f"  CRC mismatch — DMA test FAILED")
            return False

    def get_report(self) -> dict:
        return {
            'writes_ok': self.writes_ok,
            'reads_ok': self.reads_ok,
            'errors': self.errors,
            'test_level': self.TEST_LEVEL,
        }
