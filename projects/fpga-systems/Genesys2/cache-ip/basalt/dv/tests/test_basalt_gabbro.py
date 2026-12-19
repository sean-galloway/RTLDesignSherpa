"""basalt TASK-002 (the Genesys2 rig) cosim: the board's own sequences against the sim.

basalt_gabbro_tb_top is build-gabbro minus the clocking, k7ddrphy and pads:
gabbro's char harness as the board builds it under GABBRO_EXT_CLIENT
(EXT_AXI on, 64-bit engines, NARROW_EN 0, gabbro_top_geared gearing 64 -> 256)
with gabbro_ext_client (rig (b)'s client: basalt and its bypass) in the path.
The transport is the shared sim UART (UartSimHarness -> UARTAxiBridge(channel=)),
and the program is the board's: the same SequenceRunner over rig (b)'s
controller-neutral sequences and this area's gabbro ones, in the board's
order -- basalt_regs (the client's ID and register walk), init, write_read,
basalt_ab ([[uart-harness]], [[sequences]]).

Sim deviations from the board, each with its reason:
  - no k7ddrphy: the DFI model is gabbro's gate's k7ddrphy contract at the
    100 MHz board point, so `init` runs without leveling (there are no taps or
    bitslips to set); everything else in init is the board's, the rig's gabbro
    setting included (gabbro_cfgs.RIG_DEFAULT, the bank hash, basalt TASK-007);
  - UART at 4 clocks per bit (only the divisor sees it);
  - smaller regions and fewer rows (transfer lengths only).

Checks, beyond what basalt_ab itself fails a row for (every read pass's CRC,
the flush's included; no victim errors) -- rig (b)'s, unchanged: in a region
that fits basalt the second read through basalt reaches the controller 0 times
and the flush evicts every line; through the bypass every read pass reaches
it once per line. basalt's MonBus observer: basalt_mon_reset (sim-only,
before basalt_ab) runs one basalt side at the RESET masks and checks no
per-transaction bin counts and UNEXPECTED is 0; basalt_ab then runs with every
class open and each row must show basalt's bins counting. gabbro's PERF_*
counters are built (GABBRO_PERF_CNT 1, the board default): every pass records
a window, hit + empty + conflict = RD, and RD (and the bypass write pass's WR)
= the lines that crossed the controller port x the DRAM bursts in a line.
REG_LEVEL selects
the cells (GATE: gate; FUNC: gate, func; FULL: all three).
Levels: gate 16 KB at read depths 1 and 8; func adds a 192 KB region (larger
than basalt); full doubles the fitting region. FULL also runs
test_basalt_gabbro_victim (basalt TASK-007): the 192 KB region at read depths
1 and 4, one cell per gabbro setting in gabbro_cfgs.py (address hash, read
priority), rows named <row>_<setting>.
FULL also runs test_basalt_gabbro_geom (basalt TASK-002): the larger-cache
bitstreams' geometry (256 KB / 8 ways, 512 KB / 16 ways), each with a region
that fits and one twice the cache, at read depth 4.
"""

from __future__ import annotations

import json
import os
import sys

import cocotb
import pytest
from cocotb._bridge import bridge
from cocotb_test.simulator import run

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_REPO = os.environ["REPO_ROOT"]
_TBC = os.path.join(_REPO, "projects/fpga-systems/Genesys2/cache-ip/basalt/dv/tbclasses")
if _TBC not in sys.path:
    sys.path.insert(0, _TBC)

from basalt_gabbro_tb import BasaltGabbroTB  # noqa: E402
import basalt_env  # noqa: E402
from sequence import Sequence, SequenceContext, SequenceRunner  # noqa: E402
import ddr2_char as dc  # noqa: E402
from basalt_client import BasaltClient  # noqa: E402
from basalt_mon import BasaltMon, PER_TXN, CLASSES as MON_CLASSES  # noqa: E402
from basalt_ab import run_side, LINE  # noqa: E402
import gabbro_perf  # noqa: E402
import gabbro_cfgs  # noqa: E402

ORDER = ["basalt_regs", "init", "write_read", "basalt_mon_reset", "basalt_ab"]
AXI_DATA_WIDTH = 64      # the board build's generic (build-gabbro/Makefile)


class MonResetMasks(Sequence):
    """sim: basalt's observer at its reset masks (rig (b)'s check) -- one
    basalt side (write, two reads, flush) with the profile loaded; no
    per-transaction class may count, UNEXPECTED must read 0. Leaves the
    bypass selected."""
    name = "basalt_mon_reset"
    requires = ("init",)
    description = "sim: basalt observer reset masks -> no per-transaction bins"

    def run(self, ctx):
        client = BasaltClient(ctx.bus.bridge)
        mon = BasaltMon(client)
        mask = client.read("MON_PERF_MASK")
        if mask != 0x00FF:
            raise RuntimeError(f"MON_PERF_MASK 0x{mask:04X} at reset, expected 0x00FF")
        mon.load_profile()
        side = run_side(ctx.bus, client, l2=True, base=0, lines=64, seed=0x5EED_0002,
                        depth=8, timeout_s=600.0, id_mode=dc.ID_MODE_COUNTER, mon=mon)
        bad = []
        for where, snap in (("rd2", side["l2_mon"]), ("flush", side["flush"]["l2_mon"])):
            bins = snap["bins"]
            bad += [f"{where}.{c} {bins[c]}" for c in PER_TXN if bins[c]]
            if bins["unexpected"]:
                bad.append(f"{where}.unexpected {bins['unexpected']} "
                           f"(first {snap.get('first_unexpected')})")
        if side["l2_counters"]["rd_hit"] == 0:
            bad.append("no read hits: the side did not exercise basalt")
        if bad:
            raise RuntimeError(f"reset masks: per-transaction bins counted: {bad}")
        ctx.say(f"[basalt_mon_reset] rd2 window bins {side['l2_mon']['bins']}; "
                f"flush window bins {side['flush']['l2_mon']['bins']}")
        return {"rd2": side["l2_mon"], "flush": side["flush"]["l2_mon"]}


LEVELS = {
    "gate": {"regions": [("16k", 256)], "depths": [1, 8]},
    "func": {"regions": [("16k", 256), ("192k", 3072)], "depths": [1, 8]},
    "full": {"regions": [("32k", 512), ("192k", 3072)], "depths": [1, 8]},
    # basalt TASK-007: the over-capacity region alone, at read depths 1 and 4,
    # one cell per gabbro setting (TEST_MC_CFG, gabbro_cfgs.py)
    "victim": {"regions": [("192k", 3072)], "depths": [1, 4]},
    # basalt TASK-002's larger-cache bitstreams (BASALT_CACHE_KB / _WAYS), one
    # region that fits and one twice the cache, at read depth 4
    "k256w8": {"regions": [("192k", 3072), ("512k", 8192)], "depths": [4]},
    "k512w16": {"regions": [("384k", 6144), ("1m", 16384)], "depths": [4]},
}
# the larger-cache cells' build geometry: (BASALT_CACHE_KB, BASALT_WAYS)
GEOMS = {"k256w8": (256, 8), "k512w16": (512, 16)}
# basalt's capacity in this build (the default geometry, 128 KB, unless the
# cell sets TEST_BASALT_KB)
BASALT_BYTES = int(os.environ.get("TEST_BASALT_KB", "128")) * 1024


def _sim_row_checks(row):
    bad = []
    l2, by, n = row["l2"], row["bypass"], row["lines"]
    for p in ("rd1", "rd2"):
        if by[p]["mem_rd"] != n:
            bad.append(f"bypass.{p}: {by[p]['mem_rd']} controller reads for {n} lines")
    if row["bytes"] <= BASALT_BYTES:
        if l2["rd2"]["mem_rd"] != 0:
            bad.append(f"l2.rd2: {l2['rd2']['mem_rd']} controller reads in a region that fits")
        ev = l2["flush"]["l2_counters"]["evict_dev"]
        if ev != n:
            bad.append(f"flush evicted {ev} of {n} lines")
    if row.get("mon_classes") != MON_CLASSES:
        bad.append(f"observer classes open {row.get('mon_classes')}, expected all")
    rd2, fl = l2["l2_mon"]["bins"], l2["flush"]["l2_mon"]["bins"]
    want = ("rd_hit", "wr_alloc") if row["bytes"] <= BASALT_BYTES else ("rd_miss", "wr_alloc")
    for c in want:
        if rd2[c] == 0:
            bad.append(f"l2.rd2 tally {c} 0 with the class open")
    if fl["evict"] == 0:
        bad.append("flush tally evict 0 with the class open")
    if rd2["unexpected"] or fl["unexpected"]:
        bad.append(f"tally UNEXPECTED rd2 {rd2['unexpected']} flush {fl['unexpected']}")
    return bad


def _perf_row_checks(cmds_per_line):
    """gabbro's PERF_* window on every pass (GABBRO_PERF_CNT 1, as the board):
    present; hit + empty + conflict = RD; RD = the reads that crossed the
    controller port x the DRAM bursts in a line. Writes the same on the bypass
    write pass (basalt's own writes reach memory later, as victims)."""
    def check(row):
        bad = []
        passes = [(s, p, row[s][p]) for s in ("l2", "bypass") for p in ("wr", "rd1", "rd2")]
        passes.append(("l2", "flush", row["l2"]["flush"]))
        for side, name, p in passes:
            c = p.get("mc_perf")
            if c is None:
                bad.append(f"{side}.{name}: no PERF window")
                continue
            rows = c["row_hit"] + c["row_empty"] + c["row_conflict"]
            if rows != c["cmd_rd"]:
                bad.append(f"{side}.{name}: hit+empty+conflict {rows} != RD {c['cmd_rd']}")
            # the flush pass has no port count (run_side counts wr/rd1/rd2)
            if (name != "wr" and "mem_rd" in p
                    and c["cmd_rd"] != p["mem_rd"] * cmds_per_line):
                bad.append(f"{side}.{name}: RD {c['cmd_rd']} for {p['mem_rd']} line reads")
        by = row["bypass"]["wr"]
        if by.get("mc_perf") is not None and by["mc_perf"]["cmd_wr"] != by["mem_wr"] * cmds_per_line:
            bad.append(f"bypass.wr: WR {by['mc_perf']['cmd_wr']} for {by['mem_wr']} line writes")
        return bad
    return check


@cocotb.test(timeout_time=20000, timeout_unit="ms")
async def cocotb_test_basalt_gabbro(dut):
    level = os.environ.get("TEST_LEVEL", "gate")
    cfg = LEVELS[level]
    tb = BasaltGabbroTB(dut)
    await tb.setup_clocks_and_reset()
    rows: list = []

    def prog():
        if tb.gabbro.axi_beat_bytes() * 8 != AXI_DATA_WIDTH:
            raise RuntimeError(f"harness BUILD_DATA_CFG says {tb.gabbro.axi_beat_bytes()} B "
                               f"beats; the basalt build is {AXI_DATA_WIDTH}-bit")
        if not gabbro_perf.built(tb.gabbro.ctrl):
            raise RuntimeError("PERF_INFO.built 0: the TB top must build gabbro's counters")
        per_line = LINE // tb.gabbro.geometry_fields()["dram_burst_bytes"]
        perf_checks = _perf_row_checks(per_line)
        ctx = SequenceContext(
            bus=tb.gabbro,
            board=None,                       # sim: no board, the same sequences
            params={
                "burst_len": 8,
                "txn_count": 8,
                "regions": cfg["regions"],
                "depths": cfg["depths"],
                "timeout_s": 600.0,
                "row_checks": lambda r: _sim_row_checks(r) + perf_checks(r),
                "mon_classes": "all",
                "sink": rows,
                "mc_cfgs": gabbro_cfgs.parse(os.environ.get("TEST_MC_CFG", "")) or None,
                "mc_cfg_reset": gabbro_cfgs.reset,
            },
            log=dut._log.info,
        )
        runner = (SequenceRunner(ctx=ctx)
                  .discover(basalt_env.rigb_bin())
                  .discover(basalt_env.area_bin())
                  .add(MonResetMasks))
        return runner.run(ORDER)

    report = await bridge(prog)()
    dut._log.info("sequence run:\n%s", report.summary())
    path = os.environ.get("RESULT_JSON")
    if path:
        with open(path, "w") as fh:
            json.dump({"level": level, "ok": report.ok, "rows": rows}, fh,
                      indent=1, default=str)
    assert report.ok, f"basalt Genesys2 sequences failed in sim:\n{report.summary()}"
    assert rows, "basalt_ab ran no rows"


def _test_levels():
    """REG_LEVEL selects the grid ([[test-runner]]): GATE runs the gate cell,
    FUNC adds func, FULL sweeps all three. Each cell's depth is its
    TEST_LEVEL, exported per cell below."""
    reg = os.environ.get("REG_LEVEL", "FUNC").upper()
    return {"GATE": ["gate"], "FUNC": ["gate", "func"],
            "FULL": ["gate", "func", "full"]}.get(reg, ["gate", "func"])


@pytest.mark.parametrize("level", _test_levels())
def test_basalt_gabbro(request, level):
    _run_rig(level)


if os.environ.get("REG_LEVEL", "FUNC").upper() == "FULL":
    # basalt TASK-007's cells, FULL only: the 192 KB region under each gabbro
    # setting, one cell apiece so they run in parallel
    @pytest.mark.parametrize("mc_cfg", list(gabbro_cfgs.CFGS))
    def test_basalt_gabbro_victim(request, mc_cfg):
        _run_rig("victim", mc_cfg)

    # basalt TASK-002's larger-cache builds: the bitstreams' BASALT_CACHE_KB /
    # BASALT_WAYS defines, at the board's other defaults
    @pytest.mark.parametrize("geom", list(GEOMS))
    def test_basalt_gabbro_geom(request, geom):
        _run_rig(geom)


def _run_rig(level, mc_cfg=""):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "basalt_gabbro_tb_top"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path="projects/fpga-systems/Genesys2/cache-ip/basalt/dv/filelists/basalt_gabbro_tb_top.f")
    tag = f"test_basalt_gabbro_{level}" + (f"_{mc_cfg}" if mc_cfg else "")
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    extra_env = {
        "DUT": dut_name,
        "TEST_LEVEL": level,
        "TEST_MC_CFG": mc_cfg,
        "COCOTB_LOG_LEVEL": "INFO",
        "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
        "RESULT_JSON": os.path.join(log_dir, f"{tag}_result.json"),
    }
    geom_defs = []
    if level in GEOMS:
        kb, ways = GEOMS[level]
        extra_env["TEST_BASALT_KB"] = str(kb)
        geom_defs = [f"+define+BASALT_CACHE_KB={kb}", f"+define+BASALT_WAYS={ways}"]
    compile_args = [
        "+define+USE_ASYNC_RESET",
        FIELD_COMBO_VLT, "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-WIDTH",
        "-Wno-CASEINCOMPLETE", "-Wno-SELRANGE", "-Wno-DECLFILENAME",
        "-Wno-UNUSEDSIGNAL", "-Wno-VARHIDDEN", "-Wno-IMPLICIT",
        "-Wno-CASEOVERLAP", "-Wno-MODDUP", "-Wno-PINMISSING",
        "-Wno-fatal", "-Werror-MULTIDRIVEN",
    ] + geom_defs
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_basalt_gabbro",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env,
        compile_args=compile_args,
        parameters={"AXI_DATA_WIDTH": str(AXI_DATA_WIDTH)},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
