# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Host driver for the LiteDRAM DDR3 yardstick on the Genesys 2.

gabbro's driver (gabbro/host/gabbro_char.py, GabbroCharDriver, imported
unmodified) with the controller surface neutralised: the harness is
gabbro's minus gabbro (litedram_ddr3_char_harness), so harness_csr and
chargen_regs answer at the same bases with the same names, and every engine
program, timer window, bus meter and integrity check runs gabbro's (that is,
granite's DDR2CharDriver's) exact code. The controller window at 0x0 is
terminated in RTL (PREADY 1, reads 0): LiteDRAM has no controller CSRs the
host can reach -- its BIOS initialises and levels the DRAM at boot and
raises init_done, and its scheduling / paging / refresh are what the core was
generated with.

So the calls pumice_char's ControllerConfig.apply makes (PHY alignment, JEDEC
timings, address map, paging, scheduler, refresh) are no-ops here, and each
of gabbro's configs (defaults, open_page, close_page, bank_interleave) runs
LiteDRAM unchanged: the cells keep gabbro's config names so the CSVs line up
cell for cell, and the repeats measure LiteDRAM's run-to-run spread. The
controller telemetry pumice_char snapshots (page / stall counters) reads 0.

Identity: harness BUILD_ID "LDR3" (0x4C445233), never gabbro's "DDR3".
Init: harness STATUS.init_done = the core's init_done.
"""
from __future__ import annotations

import os
import sys
from dataclasses import asdict, dataclass, field
from typing import Callable, Dict, Optional, Tuple

_HERE = os.path.dirname(os.path.abspath(__file__))


def _repo_root() -> str:
    """REPO_ROOT, else the first ancestor holding the shared board layer."""
    if os.environ.get("REPO_ROOT"):
        return os.environ["REPO_ROOT"]
    d = _HERE
    while d != os.path.dirname(d):
        if os.path.isfile(os.path.join(d, "projects/fpga-systems/bin/uart_link.py")):
            return d
        d = os.path.dirname(d)
    raise RuntimeError("repo root not found (set REPO_ROOT)")


_REPO = _repo_root()
GABBRO_HOST = os.path.join(_REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/host")
for _p in (_HERE, GABBRO_HOST):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from gabbro_char import GabbroCharDriver  # noqa: E402  (gabbro's, unmodified)
from ddr3_char import AXI_BURST_INCR  # noqa: E402  (scoria/host, via gabbro's path setup)

#: harness_csr BUILD_ID of litedram_ddr3_char_harness: "LDR3".
BUILD_ID_LITEDRAM_DDR3 = 0x4C445233

#: Polls, not seconds (gabbro_char's reason: sim time only advances under a
#: UART transaction). The board BIOS finishes init + leveling + its boot
#: memtest within a second or two of configuration; in sim the BIOS runs on
#: the model and needs many more cycles than a poll is worth.
INIT_POLLS = 20000


class LiteDramCharDriver(GabbroCharDriver):
    """GabbroCharDriver with nothing behind the controller window."""

    BUILD_ID_MAGIC = BUILD_ID_LITEDRAM_DDR3
    controller = "litedram"
    phy_leveling = False

    # ----- identity / init / reset -----------------------------------------
    def check_build_id(self) -> None:
        got = self.build_id()
        if got != self.BUILD_ID_MAGIC:
            raise RuntimeError(
                f"BUILD_ID 0x{got:08X} != 0x{self.BUILD_ID_MAGIC:08X} (\"LDR3\"): this "
                f"is not the LiteDRAM DDR3 yardstick bitstream (gabbro answers "
                f"0x44445233 \"DDR3\"). Check what is programmed on the board.")

    def init_done(self) -> bool:
        return bool(self.regs.field("STATUS", "init_done"))

    def init_fail(self) -> bool:
        return bool(self.regs.field("STATUS", "init_fail"))

    def wait_init(self, polls: int = INIT_POLLS) -> int:
        for n in range(1, polls + 1):
            if self.init_fail():
                raise RuntimeError("LiteDRAM init_error: its BIOS calibration failed")
            if self.init_done():
                return n
        raise TimeoutError(f"LiteDRAM init_done not set after {polls} polls")

    def soft_reset(self) -> None:
        """harness CTRL.soft_reset: the engines and the timer (LiteDRAM keeps
        running; it has no user-side reset)."""
        self.regs.write("CTRL", soft_reset=1)

    def geometry_fields(self) -> Dict[str, int]:
        """gabbro's geometry from the harness BUILD_* words; the column width
        is the board's (10: LiteDRAM's ROW_BANK_COL puts the bank at byte
        address bit 12, exactly where gabbro's ROW_MAJOR reset map does)."""
        b = self.build()
        dev_bytes = b["dram_device_width"] // 8
        return dict(col_width=10, bank_width=b["bank_width"], row_width=b["row_width"],
                    byte_offset=dev_bytes.bit_length() - 1,
                    axi_beat_bytes=b["axi_data_width"] // 8,
                    dram_burst_bytes=b["dram_bl"] * dev_bytes)

    # ----- the controller surface: nothing to program ----------------------
    def _no_ctrl(self, what: str) -> None:
        self._say_once("noctrl", "LiteDRAM: controller configuration calls (PHY "
                       "alignment, JEDEC timings, address map, paging, scheduler, "
                       "refresh) are no-ops -- the core runs as generated")

    def set_controller_cfg(self, *_, **__) -> None:
        self._no_ctrl("cfg")

    def set_dfi_phase(self, *_, **__) -> None:
        self._no_ctrl("dfi_phase")

    def set_dfi_cmd_delay(self, *_, **__) -> None:
        pass

    def set_jedec_timings(self, *_, **__) -> Dict[str, int]:
        self._no_ctrl("jedec")
        return {}

    def program_init_timings(self, *_, **__) -> Dict[str, object]:
        return {}

    def program_alignment(self, *_, **__) -> Dict[str, int]:
        return {}

    def set_addr_map_scheme(self, *_, **__) -> None:
        pass

    def set_page_policy(self, *_, **__) -> None:
        pass

    def set_page_mode(self, *_, **__) -> None:
        pass

    def set_page_timeout_cfg(self, *_, **__) -> None:
        pass

    def set_sched_wr_wm(self, *_, **__) -> None:
        pass

    def set_sched_policy(self, *_, **__) -> None:
        pass

    def set_dir_mode(self, *_, **__) -> None:
        pass

    def set_refresh_interval(self, *_, **__) -> None:
        pass

    def set_refresh(self, *_, **__) -> None:
        pass

    def set_row_phase(self, *_, **__) -> None:
        pass

    def set_dfi_tuning(self, *_, **__) -> None:
        pass


def bring_up(drv: LiteDramCharDriver, *,
             log: Callable[[str], None] = print) -> Dict[str, object]:
    """Identity, engine reset, LiteDRAM init, the generator array: what
    gabbro_char_profiles.bring_up does, minus leveling / init timings /
    alignment (LiteDRAM's BIOS owns all three)."""
    info: Dict[str, object] = {}
    drv.check_build_id()
    drv.soft_reset()
    info["init_polls"] = drv.wait_init()
    info["clk_hz"] = drv.clk_hz()
    info["gen_config"] = drv.sync_gen_config()
    info["geometry"] = drv.geometry_fields()
    log(f"[init] LiteDRAM init_done after {info['init_polls']} polls")
    log(f"[build] {drv.describe_build()}; generators {info['gen_config']}; "
        f"geometry {info['geometry']}")
    return info


@dataclass
class SmokeResult:
    build_id: int = 0
    scratch_ok: bool = False
    init_polls: int = 0
    gen_config: Dict[str, int] = field(default_factory=dict)
    beat_bytes: int = 0
    start_addr: int = 0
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


def smoke(drv: LiteDramCharDriver, *, txns: int = 16, burst_len: int = 4,
          seed: int = 0xABCD1234, start_addr: int = 0x0,
          log: Callable[[str], None] = print) -> SmokeResult:
    """gabbro_char.smoke's data gate on LiteDRAM: identity, init, write then
    read back `txns` bursts of `burst_len` full beats and compare. Pass =
    beats_mismatched 0 AND no error flags AND the CRC (never the CRC alone:
    memory-controllers ISSUE-011)."""
    r = SmokeResult(txns=txns, start_addr=start_addr)
    drv.check_build_id()
    r.build_id = drv.build_id()
    r.scratch_ok = drv.scratch(0x00C0FFEE) == 0x00C0FFEE
    drv.soft_reset()
    r.init_polls = drv.wait_init()
    r.gen_config = drv.sync_gen_config()
    r.beat_bytes = drv.axi_beat_bytes()
    axi_size = r.beat_bytes.bit_length() - 1
    common = dict(start_addr=start_addr, burst_len=burst_len, txn_count=txns,
                  stride_0=burst_len * r.beat_bytes, lfsr_seed=seed,
                  axi_size=axi_size, axi_burst=AXI_BURST_INCR, gen=0)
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
    log(f"[data] @0x{start_addr:08X} {txns} x {burst_len} beats of {r.beat_bytes} B: "
        f"crc exp 0x{r.crc[0]:08X} act 0x{r.crc[1]:08X} match {r.crc[2]} valid "
        f"{r.crc[3]}, beats mismatched {r.beats_mismatched}, errors {r.errors} -> "
        f"{'PASS' if r.passed else 'FAIL'}")
    return r


def result_dict(r: SmokeResult) -> Dict[str, object]:
    d = asdict(r)
    d["passed"] = r.passed
    return d
