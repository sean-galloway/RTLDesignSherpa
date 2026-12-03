# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
"""Host driver + bring-up program for the gabbro DDR3 harness on the Genesys 2.

ONE program, two transports: `smoke()` is what `host_smoke.py` runs over the
board's UART and what dv/tests/test_gabbro_char_uart.py runs over the cocotb
UART channel (UARTAxiBridge(channel=...)). Every register is reached BY NAME
through a generated regmap: harness_csr and chargen_regs (shared framework) and
gabbro_csr (the controller).

The driver is scoria's DDR3CharDriver with the controller device swapped -- the
harness, the bridge address map and the chargen block are the same blocks, so
this subclasses rather than adds the third copy ddr3_char.py's header warns
against. The few result readers below (crc, beats_mismatched, the bounded
polls) are by-name one-liners that ddr3_char.py does not have yet; they belong
in the MemCharDriver extraction that header names.
"""
from __future__ import annotations

import os
import sys
from dataclasses import asdict, dataclass, field
from typing import Callable, Dict, Optional, Tuple

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from gabbro_device import (  # noqa: E402  (sets up the scoria host path)
    GABBRO_REGMAP, Gabbro, PhyAlignment, k7ddrphy_alignment)
from ddr3_char import (  # noqa: E402  (scoria/host, shared DDR3 harness driver)
    AXI_BURST_INCR, DDR3CharDriver, SCORIA_APB_BASE)

#: Polls, not seconds: in simulation the clock only advances while a UART
#: transaction is in flight, so a wall-clock deadline measures the host's
#: load, not the design (granite ISSUE-003). On the board each poll is ~1 ms.
INIT_POLLS = 4000
ENGINE_POLLS = 4000


class GabbroCharDriver(DDR3CharDriver):
    """DDR3CharDriver driving a gabbro controller (`self.ctrl`)."""

    def __init__(self, port: str = "/dev/ttyUSB0", baudrate: int = 115200,
                 timeout: float = 1.0, bridge=None,
                 board: Optional[str] = "genesys2"):
        super().__init__(port=port, baudrate=baudrate, timeout=timeout,
                         bridge=bridge, board=board)
        self.ctrl = Gabbro(self.bridge, "gabbro", regs_base=SCORIA_APB_BASE,
                           regmap_file=GABBRO_REGMAP)
        # The inherited delegations (init_done, set_zq, wrlvl_*, ...) target
        # self.scoria; point it at the controller actually built.
        self.scoria = self.ctrl

    # ----- build facts, read from the bitstream ----------------------------
    def clk_hz(self) -> int:
        return self.regs.read("BUILD_CLK_HZ")

    def axi_beat_bytes(self) -> int:
        return self.regs.field("BUILD_DATA_CFG", "axi_data_width") // 8

    def scratch(self, val: int) -> int:
        self.regs.write_word("SCRATCH", val)
        return self.regs.read("SCRATCH")

    def soft_reset(self) -> None:
        """harness CTRL.soft_reset (controller + engines + bridge; the UART and
        harness_csr survive), then drop the controller's write shadow, which
        the reset reverted. ddr3_char's version writes "CTRL.soft_reset" as a
        register name and fails before the bus is touched."""
        self.regs.write("CTRL", soft_reset=1)
        self.ctrl.invalidate_shadow()

    def sync_gen_config(self) -> Dict[str, int]:
        """The generator array as BUILT (ddr3_char's version reads
        "GEN_CONFIG.num_wr_gen" as a register name, which the map rejects)."""
        v = self.chargen.read("GEN_CONFIG")
        f = self.chargen.field
        cfg = {k: f("GEN_CONFIG", k, v)
               for k in ("num_wr_gen", "num_rd_gen", "num_banks")}
        self.num_gen = min(cfg["num_wr_gen"], cfg["num_rd_gen"]) or 1
        cfg["num_gen"] = self.num_gen
        return cfg

    # ----- alignment --------------------------------------------------------
    def set_dfi_tuning(self, cmd_delay: int, rddata_delay: int) -> None:
        self.regs.write("DFI_TUNING", cmd_delay=cmd_delay,
                        rddata_delay=rddata_delay)

    def program_alignment(self, a: PhyAlignment) -> Dict[str, int]:
        self.set_dfi_tuning(a.cmd_delay, a.rddata_delay)
        self.ctrl.set_phy_alignment(a)
        rb = self.ctrl.phy_alignment_readback()
        rb["cmd_delay"] = self.regs.field("DFI_TUNING", "cmd_delay")
        rb["rddata_delay"] = self.regs.field("DFI_TUNING", "rddata_delay")
        want = {k: getattr(a, k) for k in rb}
        if rb != want:
            raise RuntimeError(f"alignment readback {rb} != programmed {want}")
        return rb

    # ----- bounded polls ----------------------------------------------------
    def wait_init(self, polls: int = INIT_POLLS) -> int:
        for n in range(1, polls + 1):
            if self.ctrl.init_done():
                return n
        raise TimeoutError(f"controller STATUS.init_done not set after {polls} polls")

    def wait_gen(self, which: str, mask: int = 0x1,
                 polls: int = ENGINE_POLLS) -> int:
        idx = 0 if which == "wr" else 1
        for n in range(1, polls + 1):
            if (self.gen_done()[idx] & mask) == mask:
                return n
        raise TimeoutError(f"{which} generators 0x{mask:X} not done after {polls} polls")

    # ----- results ----------------------------------------------------------
    def crc(self, gen: int = 0) -> Tuple[int, int, bool, bool]:
        exp = self.chargen.read(f"WR_GEN{gen}_EXPECTED_CRC")
        act = self.chargen.read(f"RD_GEN{gen}_ACTUAL_CRC")
        valid = bool(self.chargen.field(f"WR_GEN{gen}_STATUS", "crc_valid")
                     and self.chargen.field(f"RD_GEN{gen}_STATUS", "crc_valid"))
        return exp, act, (exp == act and valid), valid

    def beats_mismatched(self, gen: int = 0) -> int:
        return self.chargen.read(f"RD_GEN{gen}_BEATS_MISM")


@dataclass
class SmokeResult:
    build_id: int = 0
    scratch_ok: bool = False
    ident: Dict[str, int] = field(default_factory=dict)
    init_polls: int = 0
    alignment: Dict[str, int] = field(default_factory=dict)
    mode_decode: Dict[str, int] = field(default_factory=dict)
    gen_config: Dict[str, int] = field(default_factory=dict)
    beat_bytes: int = 0
    txns: int = 0
    beats: int = 0
    wr_polls: int = 0
    rd_polls: int = 0
    errors: Tuple[int, int] = (0, 0)
    crc: Tuple[int, int, bool, bool] = (0, 0, False, False)
    beats_mismatched: int = -1

    @property
    def passed(self) -> bool:
        return (self.scratch_ok and self.crc[2] and self.crc[3]
                and self.beats_mismatched == 0 and self.errors == (0, 0)
                and self.beats > 0)


def smoke(drv: GabbroCharDriver, *, txns: int = 16, burst_len: int = 4,
          seed: int = 0xABCD1234, start_addr: int = 0x0,
          alignment: Optional[PhyAlignment] = None,
          log: Callable[[str], None] = print) -> SmokeResult:
    """Bring-up gate: identity, init, board-point alignment, write then read
    back `txns` bursts of `burst_len` beats and compare (CRC + per-beat).

    The board point is DERIVED from the bitstream's own BUILD_CLK_HZ, never
    taken from the environment of whoever runs this. `alignment` replaces it
    explicitly -- for a bring-up sweep, or a gate's mutation check.
    """
    r = SmokeResult(txns=txns)
    drv.check_build_id()
    r.build_id = drv.build_id()
    r.scratch_ok = drv.scratch(0x00C0FFEE) == 0x00C0FFEE
    drv.soft_reset()                         # deterministic start; re-runs init
    r.ident = drv.ctrl.check_identity()
    r.init_polls = drv.wait_init()
    log(f"[init] done after {r.init_polls} polls (reset-value init: the CSR "
        f"resets are the Genesys2 board point)")

    a = alignment if alignment is not None else k7ddrphy_alignment(drv.clk_hz())
    r.alignment = drv.program_alignment(a)
    r.mode_decode = drv.ctrl.check_mode_decode(a)
    log(f"[align] {Gabbro.describe(a)}; MR decode {r.mode_decode}")

    r.gen_config = drv.sync_gen_config()
    r.beat_bytes = drv.axi_beat_bytes()
    axi_size = r.beat_bytes.bit_length() - 1
    stride = burst_len * r.beat_bytes
    common = dict(start_addr=start_addr, burst_len=burst_len, txn_count=txns,
                  stride_0=stride, lfsr_seed=seed, axi_size=axi_size,
                  axi_burst=AXI_BURST_INCR, gen=0)
    drv.program_wr_engine(**common)
    drv.go(wr_mask=0x1)
    r.wr_polls = drv.wait_gen("wr")
    drv.program_rd_engine(**common)
    drv.go(rd_mask=0x1)
    r.rd_polls = drv.wait_gen("rd")

    r.errors = drv.gen_errors()
    r.crc = drv.crc(0)
    r.beats_mismatched = drv.beats_mismatched(0)
    r.beats = txns * burst_len
    log(f"[data] {txns} x {burst_len} beats of {r.beat_bytes} B: crc exp "
        f"0x{r.crc[0]:08X} act 0x{r.crc[1]:08X} match {r.crc[2]} valid "
        f"{r.crc[3]}, beats mismatched {r.beats_mismatched}, errors "
        f"{r.errors} -> {'PASS' if r.passed else 'FAIL'}")
    return r


def result_dict(r: SmokeResult) -> Dict[str, object]:
    d = asdict(r)
    d["passed"] = r.passed
    return d
