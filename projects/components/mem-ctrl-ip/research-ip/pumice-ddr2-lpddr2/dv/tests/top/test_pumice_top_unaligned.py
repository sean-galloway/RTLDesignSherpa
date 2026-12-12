# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway

"""
Beat-aligned, DRAM-burst-UNALIGNED transfers through pumice_top (memory-
controllers MC-043, ruling NQ1).

A host burst may start on any AXI beat, not only on a DRAM-burst boundary
(BL_WORDS beats). Today the AXI plane chops it from the unaligned address
(mc_axi_burst_chopper steps AXI_BURST_BYTES from the start), so every
sub-command straddles two DRAM bursts. Nothing else in the suite starts a
transfer mid-burst; this test is the NQ1 gate for today's path and for the
record store that replaces it.

What it checks, per case (start beat offset k in the burst, length L beats):
  * WRITE: an unaligned write of L beats lands on exactly those L beats. The
    surrounding region was pre-filled through the DUT with known aligned
    writes, and an ALIGNED superset read afterwards must match a Python
    reference memory byte for byte -- so a write that lands a beat off, or
    clobbers a neighbour, is caught by value.
  * READ: an unaligned read of L beats returns exactly L beats (bus count),
    each equal to the reference.
  * Lengths cross one DRAM burst, several bursts, and a page chunk: the
    second geometry cell sets ADDR_MAP.bank_lsb small so the (bank, row)
    changes every few bursts (the record store's split point), and the
    board-geometry cell crosses its 2 KB page.

The reference memory is the test's own byte array, written only by what the
test sends through the DUT, so it is independent of the address map (the
golden MemoryModel's linear peek assumes the identity map; bank_lsb != 10
is not that).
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
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)
_TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
if _TESTS_DIR not in sys.path:
    sys.path.insert(0, _TESTS_DIR)

from CocoTBFramework.components.axi4.axi4_sequence import AXI4Sequence  # noqa: E402
from test_pumice_top import (  # noqa: E402
    _bringup, _geom_params, _FILELIST, DW, BL_WORDS, NUM_BANKS, ROW_WIDTH, COL_WIDTH,
)

BPW = DW // 8                      # bytes per AXI beat
BASE = 0x20000                     # 128 KB: clear of row 0 / bank 0
_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()


def _cases(rng, page_bytes):
    """(start beat offset in its DRAM burst, length in beats, start address).

    Offsets 1..BL_WORDS-1 (burst-unaligned) plus 0 as the control. Lengths:
    inside one burst, exactly crossing one boundary, several bursts, and long
    enough to cross a page chunk. Every case stays inside one 4 KB window
    (an AXI burst may not cross 4 KB)."""
    offs = list(range(BL_WORDS)) if BL_WORDS > 1 else [0]
    lens = sorted({1, 2, BL_WORDS - 1 or 1, BL_WORDS, BL_WORDS + 1,
                   2 * BL_WORDS + 1, 4 * BL_WORDS - 1, 8 * BL_WORDS + 3})
    if _LEVEL == "GATE":
        lens = [1, BL_WORDS + 1, 4 * BL_WORDS - 1]
    out, slot = [], 0
    for k in offs:
        for L in lens:
            # one 4 KB window per case, so cases never overlap
            win = BASE + slot * 0x1000
            slot += 1
            # place the start so the transfer crosses the window's first page
            # chunk boundary when it is long enough (chunk < 4 KB); otherwise
            # start near the window base
            chunk = page_bytes if page_bytes < 0x1000 else 0x1000
            cross_at = win + chunk
            start = cross_at - ((L // 2) * BPW)
            start -= (start % (BL_WORDS * BPW))          # burst-align ...
            start += k * BPW                             # ... then offset k beats
            if start < win:
                start += BL_WORDS * BPW
            if start + L * BPW > win + 0x1000:           # keep inside 4 KB
                start = win + k * BPW
            out.append((k, L, start))
    rng.shuffle(out)
    return out


@cocotb.test(timeout_time=300, timeout_unit="ms")
async def cocotb_test_pumice_top_unaligned(dut):
    bank_lsb = int(os.environ.get("BANK_LSB", "10"))
    page_bytes = int(os.environ.get("PAGE_BYTES", "4096"), 0)
    tb = await _bringup(dut, mem_type="DDR2", page_policy=int(os.environ.get("PAGE_POLICY", "2")))
    if bank_lsb != 10:
        await tb.csr_write_field("ADDR_MAP", "bank_lsb", bank_lsb)
        await ClockCycles(dut.aclk, 20)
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
        # (R from different ids may interleave per DRAM burst at the default
        # RD_PER_ID, pumice CLAUDE.md trap 7).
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
# pytest wrapper (Pattern B). Cells:
#   bl8_rowmajor  -- 4 AXI beats per DRAM burst, ROW_MAJOR (8 KB page): crosses bursts
#   bl8_chunk512  -- same geometry, bank_lsb 6: the (bank,row) changes every 512 B
#   bl4x16_page   -- the board geometry (1 beat per burst, 2 KB page): crosses the page
# ---------------------------------------------------------------------------
_CELLS = {
    "bl8_rowmajor": ("bl8", 10, 0x2000),
    "bl8_chunk512": ("bl8", 6, 0x200),
    "bl4x16_page":  ("bl4x16", 10, 0x800),
}


@pytest.mark.parametrize("cell", list(_CELLS))
def test_pumice_top_unaligned(request, cell):
    geom, bank_lsb, page = _CELLS[cell]
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_top_csr_tb_top"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=_FILELIST)
    os.makedirs(log_dir, exist_ok=True)
    gp, genv = _geom_params(geom)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "NUM_ENTRIES": "8", "N_SRAM_SLOTS": "8", **gp}
    worker = os.environ.get("PYTEST_XDIST_WORKER", "")
    sim_build = sim_build_path(tests_dir, f"unaligned_{geom}" + (f"_{worker}" if worker else ""))
    os.makedirs(sim_build, exist_ok=True)
    seed = os.environ.get("PUMICE_SEED", str(random.randint(0, 100000)))
    print(f"[seed] {cell} PUMICE_SEED={seed}")
    tag = f"test_pumice_top_unaligned_{cell}"
    env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
           "COCOTB_LOG_LEVEL": "INFO",
           "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
           "SEED": seed, "BANK_LSB": str(bank_lsb), "PAGE_BYTES": hex(page),
           **({"ONLY_CASE": os.environ["ONLY_CASE"]} if os.environ.get("ONLY_CASE") else {}),
           "DFI_RATE": params["DFI_RATE"], "DRAM_BEAT_WIDTH": params["DRAM_BEAT_WIDTH"],
           "DRAM_BL": params["DRAM_BL"], "NUM_RANKS": params["NUM_RANKS"], **genv}
    env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_pumice_top_unaligned",
        sim_build=sim_build, simulator="verilator", extra_env=env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT],
        waves=(os.environ.get("WAVES", "0") == "1"),
        plus_args=(["--trace"] if os.environ.get("WAVES", "0") == "1" else []),
        keep_files=True, timescale="1ns/1ps")
