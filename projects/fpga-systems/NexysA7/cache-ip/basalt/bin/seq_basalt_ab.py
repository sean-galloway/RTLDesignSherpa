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
mon_classes, seed, timeout_s, sink (a list), spec_modes (basalt TASK-006: a
list of CTRL.spec_mode values -- 0 off, 1 predicted, 2 always, 3 predicted on
misses alone -- each row runs
once per mode and is named <row>_sp<mode>; the bitstream must build the
speculative AR, GEOM2.spec_en. None, the default, leaves the mode alone and
names rows as before). The reset mode is restored at the end.
mc_cfgs (basalt TASK-007): a list of (tag, apply) pairs, each a controller
setting the rig's own driver knows how to make; apply(bus) programs it
while the controller is idle, between rows. Each row runs once per entry
(outermost) and is named <row>_<tag>; mc_cfg_reset(bus), if given, runs at
the end. None, the default, leaves the controller alone.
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
        spec_modes = ctx.param("spec_modes", None)
        if spec_modes and not client.spec_built():
            raise RuntimeError("spec_modes given, but this bitstream does not build basalt's "
                               "speculative AR (GEOM2.spec_en 0)")
        mc_cfgs = ctx.param("mc_cfgs", None)
        try:
            self._rows(ctx, client, mon, rows, regions, depths, id_modes, seed, timeout_s,
                       spec_modes or [None], mc_cfgs or [(None, None)])
        finally:
            if spec_modes:
                client.set_spec_mode(client.SPEC_MODE_RESET)
            reset = ctx.param("mc_cfg_reset", None)
            if mc_cfgs and reset is not None:
                reset(ctx.bus)
        bad = {r["row"]: r["failures"] for r in rows if r["failures"]}
        if bad:
            raise RuntimeError(f"basalt_ab: {len(bad)} row(s) failed: {bad}")
        return {"rows": len(rows)}

    @staticmethod
    def _rows(ctx, client, mon, rows, regions, depths, id_modes, seed, timeout_s, spec_modes,
              mc_cfgs):
        cells = [(mc, spec, id_mode, rname, lines, depth)
                 for mc in mc_cfgs for spec in spec_modes for id_mode in id_modes
                 for rname, lines in regions for depth in depths]
        cur_mc = None
        for (mc_tag, mc_apply), spec, id_mode, rname, lines, depth in cells:
            if mc_apply is not None and mc_tag != cur_mc:
                mc_apply(ctx.bus)
                cur_mc = mc_tag
            if spec is not None and client.spec_mode() != spec:
                client.set_spec_mode(spec)
            sp_tag = "" if spec is None else f"_sp{spec}"
            mc_sfx = "" if mc_tag is None else f"_{mc_tag}"
            name = f"{rname}_d{depth}_{id_mode}{sp_tag}{mc_sfx}"
            row = run_row(ctx.bus, client, name=name, base=0, lines=lines,
                          seed=seed, depth=depth, timeout_s=timeout_s, id_mode=id_mode,
                          mon=mon)
            if spec is not None:
                row["spec_mode"] = spec
            if mc_tag is not None:
                row["mc_cfg"] = mc_tag
            row["failures"] = row_failures(row) + list(ctx.param("row_checks", lambda r: [])(row))
            rows.append(row)
            l2, by = row["l2"], row["bypass"]
            ctx.say(f"[basalt_ab] {name:10s} rd2 cycles l2 {l2['rd2']['cycles']} "
                    f"bypass {by['rd2']['cycles']}; rd2 lat l2 {l2['rd2'].get('rd_lat_exact')} "
                    f"bypass {by['rd2'].get('rd_lat_exact')}; controller reads "
                    f"l2 {l2['rd2']['mem_rd']} bypass {by['rd2']['mem_rd']}"
                    f"{'; FAIL ' + str(row['failures']) if row['failures'] else ''}")
