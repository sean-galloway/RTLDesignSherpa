# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""
Beat-aligned, DRAM-burst-UNALIGNED transfers through gabbro_top_geared
(memory-controllers BUG-010, ruling NQ1, gabbro side).

A host burst may start on any host beat, not only on a DRAM-burst boundary.
Before the fix (959490acf) mc_axi_burst_chopper kept the start's offset in
every sub-command it cut, so one DRAM command straddled two DRAM bursts: an R
hang near a row end, silent misplacement across a bank_lsb chunk.

Same cases as granite's test_granite_top_unaligned.py, on gabbro's own bench
(GabbroTopTB: AXI4 BFMs, DFISlavePHY + DDR3 state model, CSRs by name).

Per case (start beat offset k in the DRAM burst, length L host beats), in a
4 KB window pre-filled through the DUT with aligned bursts:
  * an unaligned write of L beats, then an unaligned read of the same span,
    then an aligned superset read: every beat against the test's own reference
    dict, so a beat one off, or a clobbered neighbour, is caught by value.
Then rounds of 8 unaligned writes beside 8 unaligned reads, all outstanding
together: the splitter's skip queue holds more than one entry only here.
At the end every byte of every window is looked up in the DRAM model at the
(bank, row, col) its address should decode to (a write and a read that are
wrong the same way agree with each other), the R bus beat count must be exact,
and the wire JEDEC audit clean.

GEOMETRY. gabbro's default (32-bit DQ, 256-bit DFI word) is one core beat per
DRAM burst, so the chopper never sees an offset there: those cells cover page
and chunk crossings and, with a narrower host, starts in the middle of a DFI
word through the width converters. The x64 cells (64-bit DQ) are two core beats
per burst: the ones that fail without the fix.

Levels: gate = up to 3 lengths per offset and 1 concurrent round, func = up to 8
and 4, full = up to 13 and 12; every level adds the two page-end spans per offset.
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb.triggers import RisingEdge, with_timeout
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import current_level, level_env, reg_level_grid
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.gabbro_top_tb import GabbroTopTB  # noqa: E402

ROW_WIDTH, COL_WIDTH, NUM_BANKS = 15, 10, 8
DFI_RATE, DRAM_BL, DRAM_BEAT_WIDTH = 4, 8, 64
WINDOW = 0x1000             # an AXI burst may not cross 4 KB: one case each
BASE = 0x20000              # clear of row 0 / bank 0
_BOARD = {"dual_issue": 1, "rd_phase": 2, "wr_phase": 3, "row_phase": 0}

# name -> DQ bits, host bits, DFI_CDC_EN, bank_lsb, knobs
#   *_page / *_rowmajor  bank_lsb 10: [row|bank|col], pages of 4 KB / 8 KB
#   *_chunk*             bank_lsb 6: the bank changes every 64 columns
_CELLS = {
    "x32_h256_board":    (32, 256, 0, 10, _BOARD),        # the Genesys2 point
    "x32_h128_page":     (32, 128, 0, 10, {}),
    "x32_h128_chunk256": (32, 128, 0, 6, {}),
    "x32_h64_page":      (32, 64, 1, 10, {}),
    "x64_h256_rowmajor": (64, 256, 1, 10, {}),
    "x64_h256_open":     (64, 256, 1, 10, {"page_mode": 1}),
    "x64_h256_chunk512": (64, 256, 1, 6, {}),
    "x64_h128_rowmajor": (64, 128, 0, 10, {}),
    "x64_h128_chunk512": (64, 128, 0, 6, {}),
}


def decode(addr, dq_bytes, bank_lsb):
    """(bank, row, col) of a byte address, from the address map's definition:
    the bank field sits at column bit `bank_lsb`, the row above everything."""
    word = addr // dq_bytes
    bkw = (NUM_BANKS - 1).bit_length()
    lo = word & ((1 << bank_lsb) - 1)
    bank = (word >> bank_lsb) & (NUM_BANKS - 1)
    hi = (word >> (bank_lsb + bkw)) & ((1 << (COL_WIDTH - bank_lsb)) - 1)
    row = (word >> (COL_WIDTH + bkw)) & ((1 << ROW_WIDTH) - 1)
    return bank, row, (hi << bank_lsb) | lo


def make_cases(rng, level, bpb, hb, chunk_bytes):
    """(k, L, start): k = 0 (the aligned control) .. bpb-1, each case in its own
    window, every window ending on a page / chunk end. Two kinds of span:
    across the window's first chunk boundary (or up to its end when the chunk is
    a window or more), and flush with the window's end -- the last DRAM burst of
    a page, where a column that keeps the start's offset runs off the row."""
    lens = sorted({1, 2, max(1, bpb - 1), bpb, bpb + 1, 2 * bpb + 1,
                   4 * bpb - 1, 8 * bpb + 3})
    if level == "gate":
        lens = sorted({1, bpb + 1, 4 * bpb - 1})
    elif level == "full":
        lens = sorted(set(lens) | {3, 5, 7, 3 * bpb, 16 * bpb + 1})
    stride = max(WINDOW, chunk_bytes)
    out = []

    def add(k, ln, offset):
        win = BASE + (len(out) + 1) * stride - WINDOW
        assert 0 <= offset and offset + ln * hb <= WINDOW
        assert (offset // hb) % bpb == k
        out.append((k, ln, win + offset))
    burst = bpb * hb
    for k in range(bpb):
        for ln in lens:
            off = (min(chunk_bytes, WINDOW) - (ln // 2) * hb) // burst * burst + k * hb
            while off + ln * hb > WINDOW:
                off -= burst
            add(k, ln, off)
        for ln in (bpb - k, 3 * bpb - k):
            add(k, ln, WINDOW - ln * hb)
    rng.shuffle(out)
    return out


@cocotb.test(timeout_time=60, timeout_unit="ms")
async def cocotb_test_gabbro_top_unaligned(dut):
    name = os.environ["TEST_TYPE"]
    dq, host, _cdc, bank_lsb, knobs = _CELLS[name]
    level = current_level()
    seed = int(os.environ.get("SEED", "1"))
    rng = random.Random(seed)
    tb = GabbroTopTB(dut, host_width=host, row_width=ROW_WIDTH,
                     col_width=COL_WIDTH, num_banks=NUM_BANKS,
                     dram_beat_width=DRAM_BEAT_WIDTH, dram_device_width=dq,
                     dfi_rate=DFI_RATE, dram_bl=DRAM_BL, overrides=knobs)
    hb, dq_bytes = host // 8, dq // 8
    bpb = DRAM_BL * dq_bytes // hb                    # host beats per DRAM burst
    chunk = (1 << bank_lsb) * dq_bytes
    await tb.start()
    csr = tb.attach_csr()
    await tb.program_csrs(tb.mr)
    await csr.write("ADDR_MAP", bank_lsb=bank_lsb)
    assert await csr.read_field("ADDR_MAP", "bank_lsb") == bank_lsb
    assert await tb.complete_init(), "init_done never rose"
    assert len(dut.s_axi_wdata) == host
    tb.log.info(f"{name} {level} seed {seed}: {bpb} host beats of {hb} B per DRAM "
                f"burst, chunk {chunk:#x}")

    r_seen = [0]
    b_seen = [0]

    async def _count():
        while True:
            await RisingEdge(dut.aclk)
            r_seen[0] += int(dut.s_axi_rvalid.value) and int(dut.s_axi_rready.value)
            b_seen[0] += int(dut.s_axi_bvalid.value) and int(dut.s_axi_bready.value)
    cocotb.start_soon(_count())

    ref = {}                   # host-beat address -> value, the test's own memory
    asked = {"r": 0, "b": 0}

    async def write(addr, n, aid):
        """Write n fresh beats; the reference takes them when B returns."""
        vals = [int.from_bytes(rng.randbytes(hb), "little") for _ in range(n)]
        asked["b"] += 1
        await with_timeout(tb.axi_wr.write_transaction(addr, vals, id=aid), 200, "us")
        ref.update({addr + i * hb: v for i, v in enumerate(vals)})

    async def read(addr, n, aid, what):
        asked["r"] += n
        got = await with_timeout(
            tb.axi_rd.read_transaction(addr, burst_len=n, id=aid), 200, "us")
        assert len(got) == n, f"{what} @ {addr:#x}: {len(got)} beats, asked {n}"
        for i, v in enumerate(got):
            a = addr + i * hb
            assert v == ref[a], (f"{what} @ {addr:#x} beat {i} (@ {a:#x}): "
                                 f"{v:#x} != {ref[a]:#x}")

    # ---- one case at a time ----
    cases = make_cases(rng, level, bpb, hb, chunk)
    fill = max(bpb, 512 // hb)                        # aligned pre-fill bursts
    for k, ln, start in cases:
        win = start & ~(WINDOW - 1)
        tag = f"k={k} L={ln}"
        for off in range(0, WINDOW, fill * hb):
            await write(win + off, fill, 1)
        await write(start, ln, 2)
        await read(start, ln, 3, f"{tag} unaligned read")
        burst = bpb * hb
        lo = max(win, start // burst * burst - burst)
        hi = min(win + WINDOW, -(-(start + ln * hb) // burst) * burst + burst)
        await read(lo, (hi - lo) // hb, 4, f"{tag} aligned superset read")

    # ---- many outstanding: writes beside reads, in different windows ----
    rounds = {"gate": 1, "func": 4, "full": 12}[level]
    wins = [c[2] & ~(WINDOW - 1) for c in cases]

    def span():
        ln = rng.randint(1, 4 * bpb + 1)
        return rng.randrange(0, WINDOW // hb - ln) * hb, ln
    for rnd in range(rounds):
        # two sets of windows, so no read races a write of the same bytes
        half = rng.sample(wins, len(wins))
        w_wins, r_wins = half[:len(half) // 2], half[len(half) // 2:]
        jobs, taken = [], set()
        for j in range(8):
            off, ln = span()
            win = w_wins[j % len(w_wins)]
            beats = {win + off + i * hb for i in range(ln)}
            if not beats & taken:                     # writes never overlap
                taken |= beats
                jobs.append(write(win + off, ln, j))
            off, ln = span()
            jobs.append(read(r_wins[j % len(r_wins)] + off, ln, j,
                             f"round {rnd} concurrent read"))
        for t in [cocotb.start_soon(c) for c in jobs]:
            await t
        for a0 in sorted({a & ~(WINDOW - 1) for a in taken}):
            for off in range(0, WINDOW, fill * hb):
                await read(a0 + off, fill, 5, f"round {rnd} read-back")

    for _ in range(300):
        await RisingEdge(dut.aclk)

    # ---- where the bytes landed, and what the wire carried ----
    misplaced = []
    for a, v in ref.items():
        for off in range(0, hb, dq_bytes):
            bank, row, col = decode(a + off, dq_bytes, bank_lsb)
            flat = tb.mapping.tuple_to_flat(0, bank, row, col)
            got = bytes(tb.memory.read(flat * dq_bytes, dq_bytes))
            if got != v.to_bytes(hb, "little")[off:off + dq_bytes]:
                misplaced.append(f"{a + off:#x} (bank {bank} row {row:#x} col {col:#x})")
    cnt, viol = tb.counts(), tb.violations()
    tb.log.info(f"UNALIGNED: {len(cases)} cases, {rounds} concurrent rounds, "
                f"{len(ref)} beats placed, R beats {r_seen[0]}/{asked['r']}, "
                f"B {b_seen[0]}/{asked['b']}, {len(viol)} JEDEC violations of "
                f"{tb.dfi_slave.jedec_checks} checks, commands {cnt}")
    assert not misplaced, f"{len(misplaced)} DQ words misplaced, first {misplaced[:4]}"
    assert r_seen[0] == asked["r"], f"{r_seen[0]} R beats on the bus, asked {asked['r']}"
    assert b_seen[0] == asked["b"], f"{b_seen[0]} B responses, {asked['b']} writes"
    assert tb.dfi_slave.jedec_checks > 0 and not viol, \
        f"{len(viol)} JEDEC violations, first {viol[:3]}"


@pytest.mark.parametrize("test_level", reg_level_grid())
@pytest.mark.parametrize("cell", list(_CELLS))
def test_gabbro_top_unaligned(request, cell, test_level):
    dq, host, cdc, _lsb, _knobs = _CELLS[cell]
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "gabbro_top_geared_tb"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/perf-efficient-ip/"
                       "gabbro-ddr3-lpddr3/dv/filelists/gabbro_top_geared_tb.f"))
    tag = f"test_gabbro_top_unaligned_{cell}_{test_level}"
    # cells of one geometry share a build; one directory per xdist worker
    worker = os.environ.get("PYTEST_XDIST_WORKER", "")
    sim_build = sim_build_path(tests_dir, f"unaligned_x{dq}_h{host}_cdc{cdc}"
                               + (f"_{worker}" if worker else ""))
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    env = {"DUT": dut_name, "TEST_TYPE": cell, "COCOTB_LOG_LEVEL": "INFO",
           "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
           "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
           **level_env(test_level)}
    print(f"[seed] {cell} {test_level} SEED={env['SEED']}")
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_gabbro_top_unaligned",
        sim_build=sim_build, simulator="verilator",
        parameters={"HOST_AXI_DATA_WIDTH": str(host),
                    "ROW_WIDTH": str(ROW_WIDTH), "COL_WIDTH": str(COL_WIDTH),
                    "NUM_BANKS": str(NUM_BANKS),
                    "DRAM_BEAT_WIDTH": str(DRAM_BEAT_WIDTH),
                    "DRAM_DEVICE_WIDTH": str(dq),
                    "DFI_RATE": str(DFI_RATE), "DRAM_BL": str(DRAM_BL),
                    "DFI_CDC_EN": str(cdc),
                    "FIXED_TIMINGS": os.environ.get("GABBRO_FIXED_TIMINGS", "0")},
        extra_env=env,
        compile_args=["+define+USE_ASYNC_RESET", "--assert",
                      "--public-flat-rw", FIELD_COMBO_VLT],
        keep_files=True, timescale="1ns/1ps")
