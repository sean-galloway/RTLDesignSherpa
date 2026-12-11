# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Named gabbro settings for basalt_ab's mc_cfgs sweep (basalt TASK-007).

Each entry sets every field this table governs, so the order the configs
run in does not matter. All are runtime CSRs that gabbro documents as
static: they are written between rows, while the controller is idle. Every
row writes its region before reading it, so a changed address map never
reads data written under another one.

  base         the reset values: no bank hash, symmetric direction, hybrid
  hash         ADDR_MAP.hash_en 1: bank ^= fold(row) (seed 0). An L2 victim
               shares its fill's set index, so under the row-major map it is
               the same bank and another row; the hash moves it to another bank
  rdprio       SCHED_POLICY.dir_mode 1: read priority, writes held to
               SCHED_DIR_RP's starvation bound / hold cap (resets 512 / 128)
  hash_rdprio  both

RIG_DEFAULT is what the rig's init (seq_gabbro_bringup.py) writes after the
soft reset, and what a sweep restores at its end: the hash, from TASK-007
(the Micro Architect, 2026-12-10). gabbro's own reset stays base (row-major);
making the hash gabbro's reset is a proposal to memory-controllers, not ours.
"""

from __future__ import annotations

from typing import Callable, Dict, List, Tuple

# (ADDR_MAP.hash_en, SCHED_POLICY.dir_mode)
CFGS: Dict[str, Tuple[int, int]] = {
    "base": (0, 0),
    "hash": (1, 0),
    "rdprio": (0, 1),
    "hash_rdprio": (1, 1),
}


def _apply(hash_en: int, dir_mode: int) -> Callable:
    def apply(drv) -> None:
        drv.ctrl.write("ADDR_MAP", rmw=True, hash_en=hash_en, hash_seed=0)
        drv.ctrl.write("SCHED_POLICY", rmw=True, dir_mode=dir_mode)
    return apply


def parse(names: str) -> List[Tuple[str, Callable]]:
    """'base,hash' -> [(tag, apply(drv))]; an unknown name is a ValueError."""
    want = [n for n in names.split(",") if n]
    bad = [n for n in want if n not in CFGS]
    if bad:
        raise ValueError(f"unknown gabbro config(s) {bad}; have {list(CFGS)}")
    return [(n, _apply(*CFGS[n])) for n in want]


RIG_DEFAULT = "hash"


def one(name: str) -> Callable:
    """The apply(drv) of exactly one named setting; ValueError otherwise."""
    got = parse(name)
    if len(got) != 1:
        raise ValueError(f"want one gabbro config, got {name!r}")
    return got[0][1]


def apply_named(drv, name: str) -> None:
    one(name)(drv)


reset = _apply(*CFGS[RIG_DEFAULT])  # a sweep's finally: back to the rig default
