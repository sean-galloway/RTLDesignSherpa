"""Per-cell tuning for the characterization matrix: granite's direction
register, and ADDR_MAP.hash_en on both DDR2 controllers.

The Micro Architect, 2026-12-20: power-up stays the most generic setting (the
11-24 rule: SCHED_POLICY.dir_mode resets to 0, the symmetric direction
register), and each characterization cell is run with the best setting for
it. The host programs that setting per cell; the controller's reset is not
changed.

The table lists only the cells where read priority (dir_mode 1, SCHED_DIR_RP
wr_burst 32) beat the symmetric register by more than 0.5 % of union MB/s in
the RTL perf suite (granite + AP_SIBLING_HOLD, 285 cells, txn-scale 32,
2026-12-20: sym vs wr_starve 512 vs wr_starve 1024). Every other cell runs the
symmetric register. wr_starve is the per-cell winner of the two.

The board is the authority: a cell that gained in sim and lost on the board
(Nexys A7, 75 MHz, txn-scale 4000) comes out of the table. The board pass of
2026-12-20 (sku75celltune) removed multigen col_major_bl8; the other 14 cells
gained there as they did in sim.

Key: (shape, "<config>/<scenario>"). shape is "seq" for the sequential and
window cells (no concurrent generators) and "<n_wr>x<n_rd>" for a concurrent
run (concurrent = 1x1, multigen = 1x2). The wrbound_* sweeps run their own
dstarve* configs, which no key names, so they stay on the symmetric register.

Off switches: TEST_CELL_TUNE=0 runs every cell at the power-on register (the
A/B against this table); any of TEST_READ_PRIORITY / TEST_WR_BURST /
TEST_WR_STARVE set is a whole-run override and also disables the table.

Address hash (memory-controllers MC-054, the Micro Architect 2026-12-21):
ADDR_MAP.hash_en resets to 0 on granite and pumice; the host turns it on for
a client that strides on a bank boundary. CELL_HASH_TUNE names the cells that
do: the col_major walks, every burst in one bank. Board (Nexys A7, txn-scale
4000, 2026-12-21, hash on / off, defaults): bl4 2.13x to 2.16x, bl8 1.57x,
bl16 1.28x, bl8_multiid 1.57x to 1.59x on both controllers, at 75 and
100 MHz. col_major_bl8_gap (1.00x) and the col_major_interleaved cells
(0.98x to 1.00x) stay unhashed. TEST_CELL_TUNE=0 turns this table off too;
TEST_HASH_TUNE=0 turns off only this one.

Cache-shaped cells (basalt-wb-l2 refill + victim, 2026-12-21): free-running
they are hash-neutral on both controllers (0.996x to 1.003x). Under the pair
gate (cache_*_cp: <= 2 write-backs held, 8-cycle copy) only granite's
defaults/cache_seq_cp gains, 1.034x at 75 MHz and 1.014x at 100 MHz in both
run orders; CELL_HASH_TUNE_CTL lists it for granite alone.
"""
from __future__ import annotations

import os
from dataclasses import dataclass
from typing import Dict, Optional, Tuple

# The controllers the table applies to: the table was measured on granite,
# whose direction register resets symmetric (pumice has the dir_mode field
# since MC-063 and resets to read priority; no pumice cell is tuned).
TUNED_CONTROLLERS = ("granite",)


@dataclass(frozen=True)
class DirTune:
    """One cell's direction-register setting (SCHED_POLICY.dir_mode 1)."""
    wr_burst: int
    wr_starve: int

    @property
    def tag(self) -> str:
        return f"rd_priority wr_burst {self.wr_burst} wr_starve {self.wr_starve}"


RP_512 = DirTune(wr_burst=32, wr_starve=512)
RP_1024 = DirTune(wr_burst=32, wr_starve=1024)

# union MB/s symmetric -> tuned, from the 2026-12-20 RTL perf A/B, per row
CELL_DIR_TUNE: Dict[Tuple[str, str], DirTune] = {
    # windows: 405.5 -> 645.9 (defaults), 405.9 -> 636.3 (open, close)
    ("seq", "defaults/mixed_bl8"): RP_1024,
    ("seq", "open_page/mixed_bl8"): RP_1024,
    ("seq", "close_page/mixed_bl8"): RP_1024,
    # concurrent (1 writer + 1 reader)
    ("1x1", "defaults/col_major_bl8"): RP_512,                  # 350.8 -> 356.2
    ("1x1", "open_page/col_major_bl8"): RP_512,                 # 350.8 -> 356.2
    ("1x1", "defaults/incremental_bl8"): RP_1024,               # 549.0 -> 567.6
    ("1x1", "open_page/incremental_bl8"): RP_1024,              # 549.0 -> 569.0
    ("1x1", "defaults/row_major_bl8"): RP_1024,                 # 555.2 -> 569.6
    ("1x1", "open_page/row_major_bl8"): RP_1024,                # 555.2 -> 569.6
    ("1x1", "defaults/col_major_interleaved_bl8"): RP_1024,     # 417.4 -> 521.2
    ("1x1", "open_page/col_major_interleaved_bl8"): RP_1024,    # 419.2 -> 521.8
    # multigen (1 writer + 2 readers)
    # multigen col_major_bl8 gained in sim (361.5 -> 365.5, wr_starve 512) and lost
    # on the board (364 -> 360, sku75celltune 2026-12-20): symmetric, no entry
    ("1x2", "defaults/row_major_bl8"): RP_1024,                 # 559.3 -> 567.4
    ("1x2", "defaults/col_major_interleaved_bl8"): RP_1024,     # 428.1 -> 448.6
    ("1x2", "open_page/col_major_interleaved_bl8"): RP_1024,    # 428.4 -> 449.1
}

# The controllers whose ADDR_MAP carries hash_en (MC-054).
HASH_CONTROLLERS = ("granite", "pumice")

# The page configs share the row-major map the hash folds; bank_interleave
# writes hash_en 0 with its scheme and is not listed.
_HASH_CONFIGS = ("defaults", "open_page", "close_page")
_HASH_SCENARIOS = ("col_major_bl4", "col_major_bl8", "col_major_bl16", "col_major_bl8_multiid")
CELL_HASH_TUNE = frozenset(("seq", f"{c}/{s}") for c in _HASH_CONFIGS for s in _HASH_SCENARIOS)
# Per-controller entries: cells that gain on one controller only.
CELL_HASH_TUNE_CTL = {
    "granite": frozenset(("seq", f"defaults/cache_seq_cp_bl8_gap{g}") for g in (0, 24)),
}
HASH_SEED = 0

_WHOLE_RUN_OVERRIDES = ("TEST_READ_PRIORITY", "TEST_WR_BURST", "TEST_WR_STARVE")


def shape_of(concurrent: Optional[Tuple[int, int]]) -> str:
    """The table's shape key for a run_matrix `concurrent` argument."""
    if not concurrent:
        return "seq"
    n_wr, n_rd = concurrent
    return f"{int(n_wr)}x{int(n_rd)}"


def enabled(env: Optional[Dict[str, str]] = None) -> bool:
    """False when TEST_CELL_TUNE=0 or a whole-run direction override is set."""
    env = os.environ if env is None else env
    if env.get("TEST_CELL_TUNE", "1") == "0":
        return False
    return not any(env.get(k) not in (None, "") for k in _WHOLE_RUN_OVERRIDES)


def lookup(controller: Optional[str], shape: str, cell: str,
           env: Optional[Dict[str, str]] = None) -> Optional[DirTune]:
    """The cell's tuned setting, or None for the power-on symmetric register."""
    if controller not in TUNED_CONTROLLERS or not enabled(env):
        return None
    return CELL_DIR_TUNE.get((shape, cell))


def lookup_hash(controller: Optional[str], shape: str, cell: str,
                env: Optional[Dict[str, str]] = None) -> bool:
    """True when the cell runs with ADDR_MAP.hash_en = 1 (seed HASH_SEED)."""
    env = os.environ if env is None else env
    if controller not in HASH_CONTROLLERS or env.get("TEST_CELL_TUNE", "1") == "0":
        return False
    if env.get("TEST_HASH_TUNE", "1") == "0":
        return False
    key = (shape, cell)
    return key in CELL_HASH_TUNE or key in CELL_HASH_TUNE_CTL.get(controller, frozenset())
