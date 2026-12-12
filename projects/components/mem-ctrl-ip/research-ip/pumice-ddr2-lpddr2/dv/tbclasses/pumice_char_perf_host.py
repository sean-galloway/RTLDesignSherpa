# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Direct AXIL host transport for the pumice char perf suite.

The board host program (build-perf/host: ddr2_char.DDR2CharDriver ->
pumice_char.run_profile) talks to the harness through an object with two
synchronous methods, ``write(addr, data) -> bool`` and ``read(addr) -> int``.
On the board and in the ddr2_char proxy that object is UARTAxiBridge, which
serializes each access as an ASCII W/R line. Here it is :class:`DirectAxilHost`:
the same two methods, but each access is ONE AXIL transaction issued by the
RDS-DV AXIL4 master BFM on the harness's host bus (exposed by the TB-only
``uart_axil_bridge`` replacement, dv/tb/char_host_axil_port.sv).

Host timing. The UART is not only slow, it also SPACES the accesses: at the
proxy's 4 clocks per bit a write is 20 bytes in + 3 bytes out (920 cycles), a
read 11 + 11 (880). That spacing decides where each GO lands against the
refresh counter and how far apart two engine starts are. The transport pads
each access the same way, scaled by ``host_clks_per_bit`` (the AXIL beat lands
where the bridge would issue it: after the command bytes, before the reply
bytes); 4 is the proxy's budget. The pads are plain ClockCycles waits -- no
per-bit Python. A small pad (the suite uses 0.25) is the fastest wall clock:
the board host polls engine status with a 5 ms wall-clock sleep per poll, and
with no pad at all each poll advances only a handful of cycles.

Determinism. The AXIL4 BFM's default FlexRandomizer draws valid / ready
delays of 0..30 cycles from Python's `random`, which cocotb seeds from the
wall clock: every access then lands a random number of cycles later, the GO of
each phase meets the refresh counter at a random phase, and short cells moved
by up to 5 % between reruns of the same RTL. All five channels are pinned to
zero delay here, so the host schedule is a pure function of the design.
`pre_write` hooks run before the AXIL beat of a write to a given address; the
suite uses one on the chargen GO register to align every launch to the
refresh grid (see test_pumice_char_perf.py).

The synchronous host runs in a worker thread under cocotb's ``bridge``; the
methods below are ``resume`` wrappers, so each call advances simulated time
while the worker blocks (same pattern as TBClasses.harness.cocotb_axil_bridge).
"""
from __future__ import annotations

from typing import Awaitable, Callable, Dict, Optional

from cocotb._bridge import resume
from cocotb.triggers import ClockCycles

from CocoTBFramework.components.axil4.axil4_factories import create_axil4_master
from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer

# UART line lengths of UARTAxiBridge's protocol ("W AAAAAAAA DDDDDDDD\n" /
# "OK\n", "R AAAAAAAA\n" / "0xDDDDDDDD\n") and bits per UART byte (8N1).
_W_CMD_BYTES, _W_RSP_BYTES = 20, 3
_R_CMD_BYTES, _R_RSP_BYTES = 11, 11
_BITS_PER_BYTE = 10


class DirectAxilHost:
    """UARTAxiBridge-compatible host port over an AXIL4 master BFM."""

    def __init__(self, port_scope, clock, *, prefix: str = "tb_m_axil_",
                 host_clks_per_bit: float = 4, log=None) -> None:
        self.pre_write: Dict[int, Callable[[], Awaitable[None]]] = {}
        if host_clks_per_bit < 0:
            raise ValueError(f"host_clks_per_bit must be >= 0, got {host_clks_per_bit}")
        self._clock = clock
        m = create_axil4_master(port_scope, clock, prefix=prefix, log=log,
                                data_width=32, addr_width=32, multi_sig=True,
                                timeout_cycles=20000)
        self._wr = m["write_interface"]
        self._rd = m["read_interface"]
        # Fixed timing: no BFM-inserted delay on any channel (see module doc).
        for ch in (self._wr.aw_channel, self._wr.w_channel, self._rd.ar_channel):
            ch.set_randomizer(FlexRandomizer({"valid_delay": ([(0, 0)], [1])}))
        for ch in (self._wr.b_channel, self._rd.r_channel):
            ch.set_randomizer(FlexRandomizer({"ready_delay": ([(0, 0)], [1])}))
        cpb = host_clks_per_bit * _BITS_PER_BYTE
        self._pad = {"w": (round(_W_CMD_BYTES * cpb), round(_W_RSP_BYTES * cpb)),
                     "r": (round(_R_CMD_BYTES * cpb), round(_R_RSP_BYTES * cpb))}
        self.n_writes = 0
        self.n_reads = 0
        self._write = resume(self._write_coro)
        self._read = resume(self._read_coro)

    async def _wait(self, n: int) -> None:
        if n > 0:
            await ClockCycles(self._clock, n)

    async def _write_coro(self, addr: int, data: int) -> bool:
        pre, post = self._pad["w"]
        await self._wait(pre)
        hook: Optional[Callable[[], Awaitable[None]]] = self.pre_write.get(addr)
        if hook is not None:
            await hook()
        await self._wr.write_transaction(addr, data)
        await self._wait(post)
        return True

    async def _read_coro(self, addr: int) -> int:
        pre, post = self._pad["r"]
        await self._wait(pre)
        val = await self._rd.read_transaction(addr)
        await self._wait(post)
        return int(val)

    # ---- UARTAxiBridge surface (called from the host worker thread) -------
    def write(self, addr, data) -> bool:
        addr = int(addr, 16) if isinstance(addr, str) else int(addr)
        data = int(data, 16) if isinstance(data, str) else int(data)
        self.n_writes += 1
        return self._write(addr, data & 0xFFFF_FFFF)

    def read(self, addr) -> int:
        addr = int(addr, 16) if isinstance(addr, str) else int(addr)
        self.n_reads += 1
        return self._read(addr)

    def write_verify(self, addr, data) -> bool:
        return self.write(addr, data) and self.read(addr) == (int(data) & 0xFFFF_FFFF)

    def close(self) -> None:
        pass
