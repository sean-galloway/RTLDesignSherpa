# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Path setup for the basalt Genesys2 sequence area (Genesys2/cache-ip/basalt).

The board is gabbro's char harness with basalt at its EXT_AXI insertion
point, so the host is gabbro's own stack (GabbroCharDriver, its leveling) plus
basalt's: rig (b)'s client libraries (NexysA7/cache-ip/basalt/host:
basalt_client, basalt_mon, basalt_ab and their regmaps) and rig (b)'s
basalt_regs / basalt_ab sequences, both used by reference, and this area's
gabbro sequences (init, write_read) and runner.

This module is the ONE place that knows where those layers are. It keeps the
API of rig (b)'s basalt_env (CLIENT_BASE, the tally apertures, the regmap
paths), because rig (b)'s libraries `import basalt_env` by name and find this
one when this area's runner or sim has imported it first. The client window is
at the same base on both rigs (obs_apb, 0x0009_0000), so the libraries are
unchanged.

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

# the EXT_AXI client's registers: gabbro's bridge obs_apb slave (the rig (b)
# address, so the client's regmap carries over)
CLIENT_BASE = 0x0009_0000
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
    return os.path.dirname(os.path.dirname(os.path.dirname(fpga_bin())))


def _fpga(*parts: str) -> str:
    return os.path.join(repo_root(), "projects", "fpga-systems", *parts)


def rigb_area() -> str:
    """rig (b) (Nexys A7): the client's RTL, host libraries and sequences."""
    return _fpga("NexysA7", "cache-ip", "basalt")


def rigb_host() -> str:
    return os.path.join(rigb_area(), "host")


def rigb_bin() -> str:
    """rig (b)'s sequences: basalt_regs and basalt_ab (controller-neutral)."""
    return os.path.join(rigb_area(), "bin")


def gabbro_area() -> str:
    return _fpga("Genesys2", "mem-ctrl-ip", "gabbro")


def gabbro_host() -> str:
    return os.path.join(gabbro_area(), "host")


def area_bin() -> str:
    return _HERE


def area_root() -> str:
    return _AREA


def results_dir() -> str:
    return os.path.join(_AREA, "build-gabbro", "results")


def client_regmap() -> str:
    return os.path.join(rigb_host(), "basalt_client_regmap.py")


def tally_cnt_regmap() -> str:
    return os.path.join(rigb_host(), "basalt_tally_cnt_regmap.py")


def tally_cfg_regmap() -> str:
    """The tally's generated control regmap (tally_regs.rdl)."""
    return os.path.join(repo_root(), "projects", "components", "utility-ip", "misc",
                        "rtl", "regs", "generated", "tally_regs_top_regmap.py")


def _setup() -> None:
    layers = [
        _HERE,
        rigb_host(),
        gabbro_host(),       # gabbro_char / gabbro_device (which add scoria's
                             # host and granite's ddr2_char / pumice_master)
        fpga_bin(),
        os.path.join(repo_root(), "bin"),
    ]
    for p in reversed(layers):
        if p not in sys.path:
            sys.path.insert(0, p)


_setup()
