# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway

"""
Beat-aligned, DRAM-burst-UNALIGNED transfers through granite_top_geared
(memory-controllers BUG-010 / MC-043 ruling NQ1, granite side). granite builds
the single axi4-plane (mc_axi4_plane) in front of the per-bank FIFO
storage-plane (mc_store_bank_fifo), memory-controllers MC-062.

Port of research-ip/pumice-ddr2-lpddr2/dv/tests/top/test_pumice_top_unaligned.py.
A host burst may start on any AXI beat, not only on a DRAM-burst boundary
(BL_WORDS beats). The axi4-plane cuts the burst into records with a
burst-aligned column and skip/keep beat windows (its write padder adds the
zero-strobe beats, its read return drops the beats outside the window); the
archived per-burst chopper issued a burst-unaligned column (R hang near a row
end, silent misplacement across a bank_lsb chunk).

Per case (start beat offset k in the burst, length L beats):
  * WRITE: an unaligned write of L beats lands on exactly those L beats. The
    4 KB window was pre-filled through the DUT with ALIGNED whole-burst writes
    and an ALIGNED superset read afterwards must match a Python reference
    memory byte for byte, so a write one beat off, or one that clobbers a
    neighbour, is caught by value.
  * READ: an unaligned read of L beats returns exactly L beats (R bus count),
    each equal to the reference.
The reference memory is the test's own dict, written only by what the test
sends through the DUT, independent of the address map (bank_lsb != 10 is not
the golden MemoryModel's identity map).

BENCH: granite has no csr tb top of its own, so dv/tb/granite_top_tb_top.sv
wraps granite_top_geared (GEAR-1) with the phy_dfi_* nets the golden
DFISlavePHY binds, and PumiceTopCsrTB (the shared pumice TB class: AXI4 BFMs,
golden DFISlavePHY + MemoryModel, by-name CSR bring-up) drives it with GRANITE's
generated regmap swapped in (GraniteTopTB below). Geometry RTL parameters and
the TB's DFI/memory model are set from ONE table (_CELLS) so they cannot
disagree (pumice BUG-037: a bench that claimed x16 and built x32).

Levels: gate = 3 lengths per offset, func = 8, full = 12 plus a second RNG
stream. TEST_LEVEL is exported per cell by level_env().
"""

import os
import sys
import random

import pytest
import cocotb
from cocotb.triggers import ClockCycles, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import level_env, reg_level_grid
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_HERE = os.path.dirname(os.path.abspath(__file__))
_PUMICE_DV = os.path.abspath(os.path.join(
    _HERE, "..", "..", "..", "..", "..", "research-ip", "pumice-ddr2-lpddr2", "dv"))
if _PUMICE_DV not in sys.path:
    sys.path.insert(0, _PUMICE_DV)
_REGMAP = os.path.abspath(os.path.join(_HERE, "..", "..", "..", "regs", "generated",
                                       "granite_csr_regmap.py"))

from CocoTBFramework.components.axi4.axi4_sequence import AXI4Sequence  # noqa: E402
from tbclasses.pumice_top_csr_tb import PumiceTopCsrTB  # noqa: E402

_FILELIST = ("projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2/"
             "dv/filelists/granite_top_tb_top.f")

# ---- geometry: set by the pytest wrapper through the environment ----------
DFI_RATE = int(os.environ.get("DFI_RATE", "2"))
DRAM_BEAT = int(os.environ.get("DRAM_BEAT_WIDTH", "64"))
BL = int(os.environ.get("DRAM_BL", "8"))
DRAM_DEV_W = int(os.environ.get("DRAM_DEVICE_WIDTH", str(DRAM_BEAT)))
NUM_BANKS, ROW_WIDTH, COL_WIDTH = 8, 14, 10
DW = DRAM_BEAT * DFI_RATE
# AXI beats per DRAM burst = (BL x device bits) / core width
BL_WORDS = max(1, (BL * DRAM_DEV_W) // DW)
BPW = DW // 8                      # bytes per AXI beat
BASE = 0x20000                     # 128 KB: clear of row 0 / bank 0
_LEVEL = os.environ.get("TEST_LEVEL", "gate").lower()


class GraniteTopTB(PumiceTopCsrTB):
    """PumiceTopCsrTB with granite_csr's generated regmap (same register and
    field names for everything bring-up programs; resolved BY NAME)."""

    _REGMAP = None

    @classmethod
    def _load_regmap(cls):
        if cls._REGMAP is None:
            import importlib.util
            spec = importlib.util.spec_from_file_location("granite_csr_regmap", _REGMAP)
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)
            cls._REGMAP = mod.top_block
        return cls._REGMAP


async def _bringup(dut):
    random.seed(int(os.environ.get("SEED", "1")))
    tb = GraniteTopTB(dut, dram_beat_width=DRAM_BEAT, dfi_rate=DFI_RATE, dram_bl=BL,
                      num_ranks=1, num_banks=NUM_BANKS, row_width=ROW_WIDTH,
                      col_width=COL_WIDTH, mem_type="DDR2", dram_device_width=DRAM_DEV_W)
    await tb.reset()
    tb.init_dfi_slave()
    await tb.program_defaults(page_policy=int(os.environ.get("PAGE_POLICY", "2")),
                              mem_type="DDR2",
                              t_refi=int(os.environ.get("T_REFI", "0x400"), 0))
    await tb.wait_for_init_done()
    tb.init_axi_masters()          # owns every s_axi signal; never poke them first
    tb.set_axi_timing_profile("backtoback")
    return tb


def _cases(rng, page_bytes):
    """(start beat offset in its DRAM burst, length in beats, start address).

    Offsets 0 (aligned control) .. BL_WORDS-1. Lengths: inside one burst,
    exactly crossing a boundary, several bursts, long enough to cross a page
    chunk. Every case stays inside one 4 KB window (an AXI burst may not cross
    4 KB)."""
    offs = list(range(BL_WORDS)) if BL_WORDS > 1 else [0]
    lens = sorted({1, 2, BL_WORDS - 1 or 1, BL_WORDS, BL_WORDS + 1,
                   2 * BL_WORDS + 1, 4 * BL_WORDS - 1, 8 * BL_WORDS + 3})
    if _LEVEL == "gate":
        lens = [1, BL_WORDS + 1, 4 * BL_WORDS - 1]
    elif _LEVEL == "full":
        lens = sorted(set(lens) | {3, 5, 7, 3 * BL_WORDS, 16 * BL_WORDS + 1})
    out, slot = [], 0
    for k in offs:
        for L in lens:
            win = BASE + slot * 0x1000       # one 4 KB window per case
            slot += 1
            chunk = page_bytes if page_bytes < 0x1000 else 0x1000
            cross_at = win + chunk
            start = cross_at - ((L // 2) * BPW)
            start -= (start % (BL_WORDS * BPW))
            start += k * BPW
            if start < win:
                start += BL_WORDS * BPW
            if start + L * BPW > win + 0x1000:
                start = win + k * BPW
            out.append((k, L, start))
    rng.shuffle(out)
    return out


@cocotb.test(timeout_time=300, timeout_unit="ms")
async def cocotb_test_granite_top_unaligned(dut):
    bank_lsb = int(os.environ.get("BANK_LSB", "10"))
    page_bytes = int(os.environ.get("PAGE_BYTES", "4096"), 0)
    tb = await _bringup(dut)
    assert tb.dram_device_width == DRAM_DEV_W and tb.axi_data_width == DW
    if bank_lsb != 10:
        await tb.csr_write_field("ADDR_MAP", "bank_lsb", bank_lsb)
        await ClockCycles(dut.aclk, 20)
    assert len(dut.s_axi_wdata) == DW, \
        f"RTL built with a {len(dut.s_axi_wdata)}-bit host port, bench assumes {DW}"
    assert len(dut.phy_dfi_wrdata) == DW and len(dut.phy_dfi_wrdata_en) == DFI_RATE
    rng = random.Random(int(os.environ.get("SEED", "1")))
    mask = (1 << DW) - 1

    r_beats = 0

    async def _count_r():
        nonlocal r_beats
        while True:
            await RisingEdge(dut.aclk)
            try:
                if int(dut.s_axi_rvalid.value) and int(dut.s_axi_rready.value):
                    r_beats += 1
            except ValueError:
                pass
    counter = cocotb.start_soon(_count_r())

    ref = {}                      # beat address -> value (the test's own memory)
    fails = []
    cases = _cases(rng, page_bytes)
    only = os.environ.get("ONLY_CASE")          # "k,L": one case (repro aid)
    if only:
        ok, ol = (int(x) for x in only.split(","))
        cases = [c for c in cases if (c[0], c[1]) == (ok, ol)][:1]
    tb.log.info("unaligned: %d cases, BL_WORDS=%d, beat=%d B, bank_lsb=%d, page chunk %#x",
                len(cases), BL_WORDS, BPW, bank_lsb, page_bytes)
    exp_r = 0
    for ci, (k, L, start) in enumerate(cases):
        win = start & ~0xFFF
        # 1. pre-fill the 4 KB window through the DUT with ALIGNED whole bursts
        pre = AXI4Sequence(name=f"pre{ci}", data_width=DW)
        nb = 0x1000 // BPW
        step = 16 if BL_WORDS <= 16 else BL_WORDS
        step = max(step - step % BL_WORDS, BL_WORDS)
        for b in range(0, nb, step):
            vals = [rng.randrange(1 << DW) & mask for _ in range(step)]
            pre.add_write(win + b * BPW, vals, axid=1)
            for i, v in enumerate(vals):
                ref[win + (b + i) * BPW] = v
        await tb.run_writes(pre, drain_cycles=200)

        # 2. the unaligned write
        vals = [rng.randrange(1 << DW) & mask for _ in range(L)]
        wr = AXI4Sequence(name=f"uw{ci}", data_width=DW)
        wr.add_write(start, vals, axid=2)
        await tb.run_writes(wr, drain_cycles=200)
        for i, v in enumerate(vals):
            ref[start + i * BPW] = v

        # 3. the unaligned read of the same span, and an aligned superset read
        lo = (start - BL_WORDS * BPW) & ~(BL_WORDS * BPW - 1)
        lo = max(lo, win)
        hi = start + L * BPW + BL_WORDS * BPW
        hi = min(hi, win + 0x1000)
        hi -= (hi - lo) % (BL_WORDS * BPW)
        n_sup = (hi - lo) // BPW
        # One read per sequence: each result is then unambiguously its own
        # (on pumice R from different ids may interleave per DRAM burst, pumice
        # CLAUDE.md trap 7; granite's return ring drains in AR order, and the
        # one-read-per-sequence form of the pumice test is kept).
        by_id = {}
        for rid, ra, rl in ((3, start, L), (4, lo, n_sup)):
            rd = AXI4Sequence(name=f"ur{ci}_{rid}", data_width=DW)
            rd.add_read(ra, rl, axid=rid)
            res = await tb.run_sequence(rd)
            if res:
                by_id[rid] = res[0]
        exp_r += L + n_sup
        for rid, base, n, what in ((3, start, L, "unaligned read"),
                                   (4, lo, n_sup, "aligned superset read")):
            d = by_id.get(rid)
            if d is None or d.get("data") is None:
                fails.append(f"case {ci} (k={k} L={L} @ {start:#x}): {what} returned nothing")
                continue
            data = d["data"]
            if len(data) != n:
                fails.append(f"case {ci} (k={k} L={L} @ {start:#x}): {what} returned "
                             f"{len(data)} beats, asked {n}")
            for i in range(min(n, len(data))):
                a = base + i * BPW
                if (data[i] & mask) != ref[a]:
                    fails.append(f"case {ci} (k={k} L={L} @ {start:#x}): {what} beat {i} "
                                 f"@ {a:#x} = {data[i] & mask:#x} != {ref[a]:#x}")
                    break
        # stop at the first failing case: a read that times out leaves its
        # beats in flight and every later read would be judged against them
        if fails:
            break
    await ClockCycles(dut.aclk, 300)
    counter.kill()
    if r_beats != exp_r and not fails:
        fails.append(f"{r_beats} R beats on the bus, expected {exp_r}")
    for f in fails:
        tb.log.error(f)
    assert not fails, f"{len(fails)} failure(s); first: {fails[0]}"
    tb.log.info("PASS unaligned: %d cases, %d R beats (exact)", len(cases), r_beats)




# ---------------------------------------------------------------------------
# pytest wrapper (Pattern B). Cells: name -> (geometry, bank_lsb, chunk bytes, page_policy)
#   geometry = (dfi_rate, dram_beat, dram_device, dram_bl) -> AXI beats per burst
#   bl4x16_*  the Nexys A7 board shape, 1 beat per burst (page/chunk crossing only)
#   bl4x32_*  BL4 on a 32-bit device, 2 beats per burst
#   bl8_*     BL8, 64-bit device, 4 beats per burst (the historical sim point)
#   *_chunk*  bank_lsb 6: (bank,row) changes every 64 columns, the axi4-plane's
#             record split point inside a transfer
# ---------------------------------------------------------------------------
_GEOM = {
    "bl4x16": (2, 32, 16, 4),
    "bl4x32": (2, 32, 32, 4),
    "bl8":    (2, 64, 64, 8),
}
_CELLS = {
    "bl4x16_page":      ("bl4x16", 10, 0x800, 2),
    "bl4x16_chunk128":  ("bl4x16", 6, 0x80, 2),
    "bl4x32_page":      ("bl4x32", 10, 0x1000, 2),
    "bl4x32_chunk256":  ("bl4x32", 6, 0x100, 2),
    "bl8_rowmajor":     ("bl8", 10, 0x2000, 2),
    "bl8_rowmajor_open": ("bl8", 10, 0x2000, 1),
    "bl8_chunk512":     ("bl8", 6, 0x200, 2),
}


@pytest.mark.parametrize("test_level", reg_level_grid())
@pytest.mark.parametrize("cell", list(_CELLS))
def test_granite_top_unaligned(request, cell, test_level):
    geom, bank_lsb, page, policy = _CELLS[cell]
    rate, beat, dev, bl = _GEOM[geom]
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "granite_top_tb_top"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=_FILELIST)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "DFI_RATE": str(rate),
              "DRAM_BEAT_WIDTH": str(beat), "DRAM_DEVICE_WIDTH": str(dev),
              "DRAM_BL": str(bl)}
    worker = os.environ.get("PYTEST_XDIST_WORKER", "")
    sim_build = sim_build_path(tests_dir, f"unaligned_{geom}" + (f"_{worker}" if worker else ""))
    os.makedirs(sim_build, exist_ok=True)
    tag = f"test_granite_top_unaligned_{cell}_{test_level}"
    env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
           "COCOTB_LOG_LEVEL": "INFO",
           "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
           "BANK_LSB": str(bank_lsb), "PAGE_BYTES": hex(page), "PAGE_POLICY": str(policy),
           **({"ONLY_CASE": os.environ["ONLY_CASE"]} if os.environ.get("ONLY_CASE") else {}),
           **level_env(test_level), **params}
    print(f"[seed] {cell} {test_level} SEED={env['SEED']}")
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_granite_top_unaligned",
        sim_build=sim_build, simulator="verilator", extra_env=env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT,
                      "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        waves=(os.environ.get("WAVES", "0") == "1"),
        plus_args=(["--trace"] if os.environ.get("WAVES", "0") == "1" else []),
        keep_files=True, timescale="1ns/1ps")
