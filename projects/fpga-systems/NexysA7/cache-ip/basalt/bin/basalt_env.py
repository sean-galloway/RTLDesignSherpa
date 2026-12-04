# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Path setup for the basalt rig (b) sequence area (NexysA7/cache-ip/basalt).

The board is granite's char harness with basalt at its EXT_AXI insertion
point, so the host is granite's own stack (DDR2CharDriver, its sequences) plus
this area's: the client's regmap and libraries in ../host, the sequences and
runner here. This module is the ONE place that knows where those layers are,
so no sequence carries a sys.path.insert of its own.

Paths are found by searching upward for the shared layer's marker file, never
by counting levels ([[flow-layout]]).
"""

from __future__ import annotations

import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
_AREA = os.path.dirname(_HERE)

FPGA_BIN_REL = os.path.join("projects", "fpga-systems", "bin")
FPGA_BIN_MARKER = "uart_link.py"

# granite_ext_client's registers: the ddr2-char bridge's obs_apb slave
CLIENT_BASE = 0x0009_0000
# the MonBus tally's apertures inside that window (rtl/granite_ext_client.sv)
TALLY_CNT_BASE = CLIENT_BASE + 0x400    # the bins (count port)
TALLY_CFG_BASE = CLIENT_BASE + 0x800    # writes: cfgw port; reads: cfgr port


def _is_shared_layer(path: str) -> bool:
    return os.path.isfile(os.path.join(path, FPGA_BIN_MARKER))


def fpga_bin() -> str:
    """The shared board / UART layer, found by searching upward."""
    env = os.environ.get("REPO_ROOT")
    if env and _is_shared_layer(os.path.join(env, FPGA_BIN_REL)):
        return os.path.join(env, FPGA_BIN_REL)
    here = _HERE
    for _ in range(12):
        cand = os.path.join(here, FPGA_BIN_REL)
        if _is_shared_layer(cand):
            return cand
        parent = os.path.dirname(here)
        if parent == here:
            break
        here = parent
    raise FileNotFoundError(
        f"shared FPGA layer not found (looking for {FPGA_BIN_REL}/{FPGA_BIN_MARKER}); "
        "set REPO_ROOT to the repository root")


def repo_root() -> str:
    # fpga_bin() is <root>/projects/fpga-systems/bin
    return os.path.dirname(os.path.dirname(os.path.dirname(fpga_bin())))


def granite_seq_dir() -> str:
    """granite's board sequences (init, write_read, memtest, ...)."""
    return os.path.join(repo_root(), "projects", "fpga-systems", "NexysA7",
                        "mem-ctrl-ip-ddr2", "bin")


def area_bin() -> str:
    return _HERE


def area_host() -> str:
    return os.path.join(_AREA, "host")


def client_regmap() -> str:
    return os.path.join(area_host(), "basalt_client_regmap.py")


def tally_cnt_regmap() -> str:
    return os.path.join(area_host(), "basalt_tally_cnt_regmap.py")


def tally_cfg_regmap() -> str:
    """The tally's generated control regmap (tally_regs.rdl)."""
    return os.path.join(repo_root(), "projects", "components", "utility-ip", "misc",
                        "rtl", "regs", "generated", "tally_regs_top_regmap.py")


def _setup() -> None:
    root = repo_root()
    layers = [
        _HERE,
        area_host(),
        fpga_bin(),
        granite_seq_dir(),
        os.path.join(root, "projects", "fpga-systems", "NexysA7", "mem-ctrl-ip-ddr2",
                     "build-perf", "host"),
        os.path.join(root, "bin"),
    ]
    for p in reversed(layers):
        if p not in sys.path:
            sys.path.insert(0, p)


_setup()
