# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
"""scoria (rebuilt on the common-ip planes, scoria TASK-010) on the Genesys 2,
driven by gabbro's host flow.

scoria_csr now carries every register gabbro's host touches under gabbro's
names (DFI_PHASE.row_phase, PHY_TIMING.t_phy_wrdata / odt_static,
TIMINGS_CL_CWL_WR.CL / CWL / bl_dec, TIMINGS_RP_AP, INIT_TIMING*, ZQ_*,
WRLVL_*, CTRL.init_force_restart, STATUS.init_done), and its timing / MR /
init resets are the same Genesys2 board point. So the board flow is gabbro's,
imported unmodified from gabbro/host; this module changes only what differs:

  * the register map: scoria_csr's generated regmap, not gabbro_csr's;
  * the identity: ID.module_id 0xD4 (scoria's own since TASK-012; pumice and
    granite are 0xD2, gabbro 0xD3).

Everything else -- the k7ddrphy alignment derivation, smoke(), the engines,
the leveling -- is gabbro's code. gabbro's working files are not edited.
"""
from __future__ import annotations

import os
import sys
from typing import Dict, Optional

_REPO = os.environ.get("REPO_ROOT") or os.popen(
    "git rev-parse --show-toplevel").read().strip()
_GABBRO_HOST = os.path.join(
    _REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/host")
if _GABBRO_HOST not in sys.path:
    sys.path.insert(0, _GABBRO_HOST)

from gabbro_device import Gabbro  # noqa: E402  (sets up the scoria + DDR2 host paths)
from gabbro_char import GabbroCharDriver, SCORIA_APB_BASE  # noqa: E402

#: scoria controller CSR, generated from rtl/macro/scoria_csr.rdl. By NAME only.
SCORIA_REGMAP = os.path.join(
    _REPO, "projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3",
    "regs/generated/scoria_csr_regmap.py")

#: ID.module_id of a scoria build: unique since scoria TASK-012 (Micro Architect
#: 2026-12-06); pumice and granite are 0xD2, gabbro 0xD3.
SCORIA_MODULE_ID = 0xD4


class ScoriaG2(Gabbro):
    """A scoria controller on the Genesys2, addressed by name on scoria's map,
    with gabbro's by-name setters (the names are shared)."""

    def check_identity(self) -> Dict[str, int]:
        ident = self.identity()
        if ident["module_id"] != SCORIA_MODULE_ID:
            raise RuntimeError(
                f"controller ID.module_id 0x{ident['module_id']:02X} != 0x"
                f"{SCORIA_MODULE_ID:02X} (scoria). 0xD3 is a gabbro bitstream, 0xD2 a "
                f"pumice / granite one.")
        return ident


class ScoriaCharDriver(GabbroCharDriver):
    """GabbroCharDriver with the controller device on scoria's regmap."""

    controller = "scoria"

    def __init__(self, port: str = "/dev/ttyUSB0", baudrate: int = 115200,
                 timeout: float = 1.0, bridge=None,
                 board: Optional[str] = "genesys2",
                 env: Optional[Dict[str, str]] = None):
        super().__init__(port=port, baudrate=baudrate, timeout=timeout,
                         bridge=bridge, board=board, env=env)
        self.ctrl = ScoriaG2(self.bridge, "scoria", regs_base=SCORIA_APB_BASE,
                             regmap_file=SCORIA_REGMAP)
        # one controller device under every name the shared host code uses
        self.scoria = self.ctrl
        self.pumice = self.ctrl
