"""granite_ext_client's registers (basalt TASK-001 rig (b)), by name.

A Device over host/basalt_client_regmap.py at CLIENT_BASE (granite's obs_apb
window), on whatever bridge the host already has (the board's UARTAxiBridge
or the sim's). Library: imported by the sequences and the sim, never run.
"""

from __future__ import annotations

import contextlib
import io
import logging
from typing import Dict, List, Optional

import basalt_env
from TBClasses.apb.register_map import RegisterMap
from TBClasses.harness.device import Device

ID_VALUE = 0x4241_5331

# basalt MAS 4.2 order (CNT_SEL index)
CNT_NAMES = ["rd_hit", "rd_miss", "wr_alloc", "wr_hit", "wr_merge", "pass_rd",
             "pass_wr", "evict_dev", "mem_rd", "mem_wr", "mshr_full", "vict_full",
             "repl_fallback", "vict_err", "mshr_occ_sum", "mshr_occ_max"]

CACHE_WB_ALLOC = 0xF     # write-back, read/write allocate: whole lines allocate
CACHE_DEVICE = 0x0       # every access evicts a held line: the flush


class BasaltClient(Device):
    def __init__(self, bridge, base: int = basalt_env.CLIENT_BASE):
        super().__init__(bridge, "basalt_client", regs_base=base,
                         regmap_file=basalt_env.client_regmap())

    def check_id(self) -> int:
        ident = self.read("ID")
        if ident != ID_VALUE:
            raise RuntimeError(f"basalt client ID 0x{ident:08X} != 0x{ID_VALUE:08X}: "
                               "not the rig (b) bitstream")
        return ident

    def l2_selected(self) -> bool:
        """The selection in effect (STATUS.l2_active), not the request."""
        return bool(self.field("STATUS", "l2_active", self.read("STATUS")))

    def set_l2(self, on: bool, max_polls: int = 1000) -> None:
        """Request basalt (or the bypass) and wait until it is in effect: the
        client switches only with both ports quiet, so a victim drain still
        in flight after a flush completes first. Bounded by register polls,
        not wall-clock time, so the board and the sim behave alike."""
        self.write("CTRL", rmw=True, l2_en=1 if on else 0)
        for _ in range(max_polls):
            st = self.read("STATUS")
            if bool(self.field("STATUS", "l2_active", st)) == on:
                return
        raise RuntimeError(f"basalt client: selection l2={on} not in effect after "
                           f"{max_polls} polls (STATUS 0x{st:08X}: transactions still in flight)")

    def set_cache(self, value: int, override: bool = True) -> None:
        self.write("CTRL", rmw=True, cache_ovr_en=1 if override else 0,
                   cache_ovr=value & 0xF)

    SPEC_MODE_RESET = 1

    def spec_built(self) -> bool:
        """basalt's speculative memory AR is in this bitstream (GEOM2.spec_en;
        TASK-006)."""
        return bool(self.field("GEOM2", "spec_en", self.read("GEOM2")))

    def set_spec_mode(self, mode: int) -> None:
        """CTRL.spec_mode: 0 off, 1 predicted (reset), 2 always, 3 predicted
        on misses alone (the victim filter off). Set it with
        basalt idle; restore SPEC_MODE_RESET afterwards so a later register
        walk on the same programming finds the reset value."""
        if mode not in (0, 1, 2, 3):
            raise ValueError(f"spec_mode {mode}: 0 off, 1 predicted, 2 always, 3 misses only")
        self.write("CTRL", rmw=True, spec_mode=mode)

    def spec_mode(self) -> int:
        return self.field("CTRL", "spec_mode", self.read("CTRL"))

    def clear(self) -> None:
        self.write("CNT_CLEAR", clear=1)

    def counters(self) -> Dict[str, int]:
        """basalt's sixteen counters. Leaves CNT_SEL at its reset value, so
        a later register walk (which checks reset values) on a board that was
        not reprogrammed still finds the block as reset."""
        out = {}
        for i, name in enumerate(CNT_NAMES):
            self.write("CNT_SEL", sel=i)
            out[name] = self.read("CNT")
        self.write("CNT_SEL", sel=0)
        return out

    def mem_counts(self) -> Dict[str, int]:
        return {"rd": self.read("MEM_RD"), "wr": self.read("MEM_WR")}

    def walk(self, log=None) -> List[str]:
        """The house register walk over this block (RegisterMap.walk, as the
        stream builds' host_reg_walk drives it): reachability, reset values of
        the SW-owned fields, write/read-back, read-only registers holding.
        Destructive: the block is left at its reset values (the bypass)."""
        log = log or logging.getLogger("basalt_client")
        with contextlib.redirect_stdout(io.StringIO()):     # RegisterMap pprints its dict
            rm = RegisterMap(basalt_env.client_regmap(), apb_data_width=32,
                             apb_addr_width=32, start_address=self.regs.start_address,
                             log=log)
        return rm.walk(read=self.bridge.read, write=self.bridge.write)
