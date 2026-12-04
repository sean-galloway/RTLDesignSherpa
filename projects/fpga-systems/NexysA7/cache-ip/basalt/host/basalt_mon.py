"""basalt's MonBus observer on rig (b), by name: its configuration and the tally.

basalt_top is built with USE_MONITOR=1. Its observer (basalt_monlite, agent
0x00A4, PROTOCOL_CORE) feeds monbus_axil4_group_1wr -> monbus_tally_axil inside
granite_ext_client; the client's MON_* registers drive basalt's mon_cfg_*, and
TALLY_CTRL clears and freezes the tally. The bins are read through the count
aperture (host/basalt_tally_cnt_regmap.py) and the tally's legal-set CAM is
loaded through its config aperture (tally_regs_top_regmap.py, generated).

The profile bins every key basalt emits -- the eleven perf classes (codes
0x30-0x3A) and the drop report (PktTypeError, AMBER_EV_DROPPED 0x09) -- so
UNEXPECTED reads 0 on a healthy run.

Library: imported by the A/B rows and the sim, never run.
"""

from __future__ import annotations

from typing import Dict, Iterable, List, Optional, Tuple

import basalt_env
from TBClasses.harness.device import Device
from TBClasses.monbus import parse

AGENT_ID = 0x00A4           # basalt_pkg BASALT_AGENT_ID
PROTOCOL_CORE = 0x4         # ocelus_common_pkg
PKT_TYPE_ERROR = 0x0
PKT_TYPE_PERF = 0x4
EV_DROPPED = 0x09           # l1_pkg AMBER_EV_DROPPED, basalt's drop report
EV_BASE = 0x30              # basalt_pkg: class index = code[3:0]

# basalt_pkg order: class i is code 0x30 + i and MON_PERF_MASK bit i
CLASSES = ["rd_hit", "rd_miss", "wr_alloc", "wr_merge", "pass", "evict",
           "fill", "victim", "vict_err", "mshr_full", "vict_full"]
PER_TXN = CLASSES[:8]       # masked at reset (MON_PERF_MASK 0x00FF)
DROP_BIN = len(CLASSES)     # the drop report's bin

# named selections for --mon-classes
SELECTIONS = {
    "all": list(CLASSES),
    "reset": CLASSES[8:],
    "none": [],
}


def _key(agent: int, protocol: int, pkt_type: int, event: int) -> int:
    """The tally CAM key: {agent[15:0], protocol[3:0], pkt_type[3:0], event[7:0]}."""
    return ((agent & 0xFFFF) << 16) | ((protocol & 0xF) << 12) | \
           ((pkt_type & 0xF) << 8) | (event & 0xFF)


def build_profile() -> List[Tuple[int, int]]:
    """(key, bin) for every key basalt emits: class i in bin i, the drop
    report in bin DROP_BIN."""
    prof = [(_key(AGENT_ID, PROTOCOL_CORE, PKT_TYPE_PERF, EV_BASE + i), i)
            for i in range(len(CLASSES))]
    prof.append((_key(AGENT_ID, PROTOCOL_CORE, PKT_TYPE_ERROR, EV_DROPPED), DROP_BIN))
    return prof


def parse_classes(spec: str) -> List[str]:
    """A selection name (all, reset, none) or a comma list of class names."""
    if spec in SELECTIONS:
        return list(SELECTIONS[spec])
    names = [c.strip() for c in spec.split(",") if c.strip()]
    bad = [c for c in names if c not in CLASSES]
    if bad:
        raise ValueError(f"unknown basalt class(es) {bad}; have {CLASSES} "
                         f"or one of {list(SELECTIONS)}")
    return names


def perf_mask(open_classes: Iterable[str]) -> int:
    """MON_PERF_MASK for a set of open classes (bit set = dropped)."""
    mask = 0xFFFF
    for c in open_classes:
        mask &= ~(1 << CLASSES.index(c))
    return mask


class BasaltMon:
    """The observer's registers (on the client) and the tally's apertures."""

    def __init__(self, client, bridge=None):
        bridge = bridge if bridge is not None else client.bridge
        self.client = client
        self.cnt = Device(bridge, "basalt_tally_cnt", regs_base=basalt_env.TALLY_CNT_BASE,
                          regmap_file=basalt_env.tally_cnt_regmap())
        self.cfg = Device(bridge, "basalt_tally_cfg", regs_base=basalt_env.TALLY_CFG_BASE,
                          regmap_file=basalt_env.tally_cfg_regmap())

    # ---- observer configuration ------------------------------------------
    def open_classes(self, classes: Iterable[str]) -> int:
        """Open exactly these perf classes (the rest masked); returns the mask."""
        mask = perf_mask(classes)
        self.client.write("MON_PERF_MASK", mask=mask)
        return mask

    def classes_open(self) -> List[str]:
        mask = self.client.field("MON_PERF_MASK", "mask", self.client.read("MON_PERF_MASK"))
        return [c for i, c in enumerate(CLASSES) if not (mask >> i) & 1]

    def dropped(self) -> int:
        return self.client.field("MON_STATUS", "dropped", self.client.read("MON_STATUS"))

    # ---- the tally -------------------------------------------------------
    def load_profile(self, profile: Optional[List[Tuple[int, int]]] = None) -> None:
        profile = profile if profile is not None else build_profile()
        self.cfg.write("CAM_CLEAR", CLEAR=1)
        for key, idx in profile:
            self.cfg.write_word("CAM_KEY", key & 0xFFFF_FFFF)
            self.cfg.write("CAM_LOAD", VALID=1, INDEX=idx & 0xFF)

    def freeze(self, on: bool = True) -> None:
        self.client.write("TALLY_CTRL", freeze=1 if on else 0)

    def clear(self) -> None:
        """Zero the bins and re-arm the first-event latches (freeze kept)."""
        self.client.write("TALLY_CTRL", rmw=True, clear=1)

    def bins(self) -> Dict[str, int]:
        out = {c: self.cnt.read(f"COUNT{i}") for i, c in enumerate(CLASSES)}
        out["dropped_report"] = self.cnt.read(f"COUNT{DROP_BIN}")
        out["unexpected"] = self.cnt.read("UNEXPECTED")
        return out

    def first_unexpected(self) -> Optional[dict]:
        """The first latched UNEXPECTED packet, decoded (None if none)."""
        fill = self.cfg.field("LATCH_STATUS", "FILL", self.cfg.read("LATCH_STATUS"))
        if not fill:
            return None
        self.cfg.write("LATCH_SEL", SEL=0)
        words = [self.cfg.read(f"LATCH_PKT{i}") for i in range(4)]
        raw = words[0] | (words[1] << 32) | (words[2] << 64) | (words[3] << 96)
        pkt = parse(raw)
        return {"raw": f"0x{raw:032X}", "decoded": str(pkt)}

    def start_window(self, settle_reads: int = 8) -> None:
        """Open a counting window: settle, freeze, clear, unfreeze."""
        self._settle(settle_reads)
        self.freeze(True)
        self.clear()
        self.freeze(False)

    def snapshot(self, settle_reads: int = 8) -> Dict[str, object]:
        """Close the window: let the MonBus path drain (settle_reads register
        reads, each longer than the group's flush timeout), freeze, read the
        bins and the drop count, then clear and release. Leaves the tally
        counting from zero."""
        self._settle(settle_reads)
        self.freeze(True)
        snap: Dict[str, object] = {"bins": self.bins(), "mon_dropped": self.dropped(),
                                   "classes_open": self.classes_open()}
        if snap["bins"]["unexpected"]:           # type: ignore[index]
            snap["first_unexpected"] = self.first_unexpected()
        self.clear()
        self.freeze(False)
        return snap

    def _settle(self, n: int) -> None:
        for _ in range(n):
            self.client.read("MON_STATUS")
