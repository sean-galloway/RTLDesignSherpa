"""basalt rig (b) measurement -- granite's engines through basalt and through
the bypass, row by row (host/basalt_ab.py).

Requires init: granite's own `init` brings the controller up and levels the
read path with the client in the bypass (its reset state), so basalt never
sees the leveling traffic. Each row runs through basalt first (its counters
cleared, a flush at the end) and then through the bypass, from the same
state. Rows are appended to ctx.param("sink") as they finish, so the runner
keeps every row that ran even when a later one fails; a row whose CRC or
victim checks fail fails the step after the last row.

basalt's MonBus observer: the tally's profile (every key basalt emits) is
loaded once, and mon_classes picks the perf classes open for the run
(host/basalt_mon.py: "all", "reset" -- VICT_ERR / MSHR_FULL / VICT_FULL, the
reset masks -- "none", or a comma list of class names). Each row records the
tally bins read in the frozen window beside basalt's counters.

Params: regions ([(name, lines)], 64 B lines), depths ([read max outstanding]),
id_modes (["counter", "fixed"]: each burst its own AXI ID, or one ID),
mon_classes, seed, timeout_s, sink (a list).
"""

from __future__ import annotations

import basalt_env  # noqa: F401  (import side effect: sys.path setup)

from sequence import Sequence

from basalt_client import BasaltClient
from basalt_ab import run_row, row_failures
from basalt_mon import BasaltMon, parse_classes

DEFAULT_REGIONS = [("16k", 256), ("64k", 1024), ("128k", 2048), ("256k", 4096), ("1m", 16384)]
DEFAULT_DEPTHS = [1, 4, 16]
DEFAULT_ID_MODES = ["counter", "fixed"]
DEFAULT_SEED = 0x5EED_0001
DEFAULT_MON_CLASSES = "all"


class BasaltAB(Sequence):
    name = "basalt_ab"
    requires = ("init",)
    description = "engines through basalt vs the bypass, per region and read depth"

    def run(self, ctx):
        client = BasaltClient(ctx.bus.bridge)
        client.check_id()
        if client.l2_selected():
            raise RuntimeError("basalt selected at the start of the measurement; "
                               "init must run with the bypass")
        regions = ctx.param("regions", DEFAULT_REGIONS)
        depths = ctx.param("depths", DEFAULT_DEPTHS)
        id_modes = ctx.param("id_modes", DEFAULT_ID_MODES)
        seed = ctx.param("seed", DEFAULT_SEED)
        timeout_s = ctx.param("timeout_s", 120.0)
        sink = ctx.param("sink")
        mon = BasaltMon(client)
        mon.load_profile()
        mon.open_classes(parse_classes(ctx.param("mon_classes", DEFAULT_MON_CLASSES)))
        rows = sink if sink is not None else []
        for id_mode in id_modes:
          for rname, lines in regions:
            for depth in depths:
                name = f"{rname}_d{depth}_{id_mode}"
                row = run_row(ctx.bus, client, name=name, base=0, lines=lines,
                              seed=seed, depth=depth, timeout_s=timeout_s, id_mode=id_mode,
                              mon=mon)
                row["failures"] = row_failures(row) + list(ctx.param("row_checks", lambda r: [])(row))
                rows.append(row)
                l2, by = row["l2"], row["bypass"]
                ctx.say(f"[basalt_ab] {name:10s} rd2 cycles l2 {l2['rd2']['cycles']} "
                        f"bypass {by['rd2']['cycles']}; rd2 lat l2 {l2['rd2'].get('rd_lat_exact')} "
                        f"bypass {by['rd2'].get('rd_lat_exact')}; controller reads "
                        f"l2 {l2['rd2']['mem_rd']} bypass {by['rd2']['mem_rd']}"
                        f"{'; FAIL ' + str(row['failures']) if row['failures'] else ''}")
        bad = {r["row"]: r["failures"] for r in rows if r["failures"]}
        if bad:
            raise RuntimeError(f"basalt_ab: {len(bad)} row(s) failed: {bad}")
        return {"rows": len(rows)}
