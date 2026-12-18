# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""pumice_top: DIR_ADAPT write-drain must not undo a starvation turn
(memory-controllers ISSUE-020; Micro Architect ruling 2026-12-16: "starvation
wins").

The defect. mc_cmd_arb_bank g_dir_adapt has a write-drain term in the switch
permission, `!r_dir && r_drain`, armed only when SCHED_DIR_ADAPT.wr_hi != 0
(reset 0, so shipped configs never see it). With the writes deep (r_drain 1)
and holding the bus, the reads wait SCHED_DIR_STARVE cycles and r_starved turns
the bus to them. On the NEXT cycle r_drain was still 1, so the drain term
turned the bus straight back to the writes, before the read column picked
under the old direction could fire. The reads got about one column per
starve + 2 cycles for as long as the write queue stayed above wr_lo:
SCHED_DIR_STARVE was no bound at all while the drain was armed. The fix is
r_rd_turn (set on a turn no read column paid for, cleared by a read column or
a turn back to writes; masks the drain term while set).

Stimulus (sequence axis: directed, sustained mixed traffic; timing axis:
back-to-back AXI, no randomisation -- the defect is a pure arbiter-state
race, not a protocol-timing one):
  * SCHED_DIR_ADAPT.en = 1, wr_hi = 4, wr_lo = 2; SCHED_DIR_STARVE.starve = 32.
  * N_WR_IDS write workers, one per bank, each looping single-beat writes under
    its own AXI id to row 0 of its bank. Eight writes outstanding keeps the
    write depth (bank head + head2 per bank) above wr_hi for the whole run.
  * N_RD_WORKERS read workers, each looping single reads of a preloaded,
    never-written region (columns 512.. of the same row-0 pages: row hits, so
    the read column is never held back by an ACT). Reads and writes touch
    disjoint columns, so the Python reference is exact for both.

Oracle:
  * bounces: turns to reads undone by the drain before a read column (<= 2);
  * per-read latency (AR issue -> R data back at the master), max bounded by
    MAX_LAT_PER_STARVE * starve (calibration in the comment at the constants);
  * read data against the preloaded Python reference memory;
  * every written address read back at the end against the last value written
    (reference model of the write side).
The latency bound is the starvation bound; the data checks guard the
turn-arounds themselves (a wrong read or lost write is a hard failure).

Mutation proof: against HEAD's mc_cmd_arb_bank (no r_rd_turn) the bound fails;
against the fixed RTL it holds (numbers at the constants below).
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb.triggers import RisingEdge
from cocotb.utils import get_sim_time
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.pumice_top_csr_tb import PumiceTopCsrTB  # noqa: E402

_FILELIST = ("projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/"
             "dv/filelists/pumice_top_csr_tb_top.f")
DFI_RATE, DRAM_BEAT, BL = 2, 64, 8
NUM_BANKS, ROW_WIDTH, COL_WIDTH = 8, 14, 10
DW = DRAM_BEAT * DFI_RATE
BEAT_BYTES = DW // 8
BURST_COLS = BL                      # column words per DRAM burst

N_WR_WORKERS = 24                    # three per bank: deep write backlog
N_RD_WORKERS = 4
RD_COL_BASE = 512                    # reads live in columns 512.., writes in 0..511

# The starvation bound, as two assertions (aclk cycles; measured 2026-12-16
# over the five cells below, fixed RTL vs HEAD without r_rd_turn):
#   * PRIMARY, the mechanism: BOUNCES -- turns to reads that the write drain
#     turned straight back to writes before any read column fired
#     (ISSUE-020). Fixed RTL: 1 in every cell. HEAD, gate cell: 373 of 396
#     turns. Bound: <= MAX_BOUNCES (2).
#     2026-12-18 (memory-controllers BUG-020, the starvation row yield): the
#     observer attributes each bounce to the exit term that turned the bus
#     back, and only DRAIN bounces count against the bound. The other exits
#     stay open by design (read priority's write starvation, a write column
#     fire, the reads stalling); the yield made those 2-4 per cell at starve
#     16. The observer also credited a read column that itself turned the bus
#     to the turn before it, not after it: that miscount was the "1 in every
#     cell" above. With both fixed: 0 drain bounces in every cell.
#   * SECONDARY: max read latency <= MAX_LAT_PER_STARVE * starve. Fixed-RTL
#     maxima: starve 16 -> 270, 32 -> 370 and 629, 48 -> 1783, 64 -> 784;
#     the bound (1200 / 2400 / 3600 / 4800) is >= 2x every one of them.
#     HEAD, gate cell (starve 32): max 3243, mean 826, against 2400. The max
#     is a noisy tail, so it only backs up the bounce count.
MAX_BOUNCES = 2
MAX_LAT_PER_STARVE = 75


def _addr(bank, col_word, row=0):
    """byte address of {row, bank, col} under ADDR_MAP.bank_lsb = 10."""
    word = col_word | (bank << COL_WIDTH) | (row << (COL_WIDTH + 3))
    return (word * (DRAM_BEAT // 8)) & ~(BEAT_BYTES - 1)


def _pattern(rng):
    return rng.getrandbits(DW)


def _le_bytes(v):
    return int(v).to_bytes(BEAT_BYTES, "little")


async def _wait_cycles(dut, n):
    for _ in range(n):
        await RisingEdge(dut.aclk)


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_pumice_dir_drain(dut):
    wr_hi = int(os.environ.get("WR_HI", "4"))
    wr_lo = int(os.environ.get("WR_LO", "2"))
    starve = int(os.environ.get("STARVE", "32"))
    n_reads = int(os.environ.get("N_READS", "16"))      # per read worker
    rng = random.Random(int(os.environ.get("SEED", "1")))

    tb = PumiceTopCsrTB(dut, dram_beat_width=DRAM_BEAT, dfi_rate=DFI_RATE,
                        dram_bl=BL, num_ranks=1, num_banks=NUM_BANKS,
                        row_width=ROW_WIDTH, col_width=COL_WIDTH, mem_type="DDR2")
    await tb.reset()
    tb.init_dfi_slave()
    # OPEN page policy: row 0 stays open on every bank, so both streams are row
    # hits and the only thing that can delay a read column is the direction.
    await tb.program_defaults(page_policy=1, mem_type="DDR2")
    # DIR_ADAPT knobs, by name (reset: en 1, wr_hi 0 = drain term off)
    await tb.csr_write_field("SCHED_DIR_ADAPT", "en", 1)
    await tb.csr_write_field("SCHED_DIR_ADAPT", "wr_lo", wr_lo)
    await tb.csr_write_field("SCHED_DIR_ADAPT", "wr_hi", wr_hi)
    await tb.csr_write_field("SCHED_DIR_STARVE", "starve", starve)
    await tb.wait_for_init_done()
    tb.init_axi_masters()
    tb.set_axi_timing_profile("backtoback")
    wr, rd = tb.axi_master_wr, tb.axi_master_rd
    period_ns = tb.aclk_period_ns

    fails = []

    def chk(c, m):
        if not c:
            fails.append(m)
            tb.log.error(m)

    # ---- reference memory: preload the read region -----------------------
    ref = {}
    rd_addrs = []
    for bank in range(NUM_BANKS):
        for k in range(8):
            a = _addr(bank, RD_COL_BASE + k * BURST_COLS)
            ref[a] = _pattern(rng)
            tb.preload_memory(a, _le_bytes(ref[a]))
            rd_addrs.append(a)

    wr_last = {}            # addr -> last value written (write-side reference)
    lat = []                # per-read latency, aclk cycles
    state = {"reads_done": 0}
    total_reads = N_RD_WORKERS * n_reads

    async def wr_worker(w):
        bank = w % NUM_BANKS
        i = 0
        while state["reads_done"] < total_reads:
            a = _addr(bank, ((w // NUM_BANKS) * 21 + i % 21) * BURST_COLS)   # cols < 512
            v = _pattern(rng)
            await wr.single_write(a, v, id=1 + w)
            wr_last[a] = v
            i += 1

    async def rd_worker(w):
        for _ in range(n_reads):
            a = rd_addrs[rng.randrange(len(rd_addrs))]
            t0 = get_sim_time("ns")
            got = await rd.single_read(a, id=16 + w)
            lat.append(round((get_sim_time("ns") - t0) / period_ns))
            state["reads_done"] += 1
            chk(got == ref[a], f"read 0x{a:08X}: expected 0x{ref[a]:X}, got 0x{got:X}")

    # Observer on the arbiter's own direction state (read-only probes, the
    # same style as test_pumice_close_drain): the drain armed, the turns to
    # reads, the read columns fired, and the BOUNCES -- a turn to reads that
    # the drain term turned back to writes before any read column fired.
    arb = dut.u_top.u_core.u_sched_plane.g_bank_pick.u_bank_pick
    da = arb.g_dir_adapt
    obs = {"drain_cyc": 0, "to_rd": 0, "rd_cols": 0, "wr_cols": 0, "bounce": 0}

    obs["why"] = {}

    def _why():
        # the exit terms the direction next state read in the cycle before a
        # turn back to writes: which one fired the bounce. The drain is the
        # last resort: with no other exit term set, an armed drain is what
        # turned the bus (r_rd_turn is NOT consulted -- the check must still
        # see the ISSUE-020 bug, where the drain ignores it).
        if int(arb.w_col_fire_now.value) and int(arb.w_sel_is_wr.value):
            return "wr_col_fire"
        rp = getattr(arb, "w_wr_starved", None)
        if rp is not None and int(rp.value):
            return "rp_wr_starved"
        if not int(da.w_cur_live.value):
            return "rd_dry"
        if int(da.r_stalled.value):
            return "stalled"
        if int(da.r_starved.value):
            return "wr_starved"
        if int(da.r_drain.value):
            return "drain"
        return "other(drain=%d,rd_turn=%d)" % (int(da.r_drain.value), int(da.r_rd_turn.value))

    async def observer():
        prev_dir, rd_since_turn, why, prev_rd_fire = 1, True, "", False
        while True:
            await RisingEdge(dut.aclk)
            r_dir = int(arb.r_dir.value)
            fire = int(arb.w_col_fire_now.value)
            is_wr = int(arb.w_sel_is_wr.value)
            if int(da.r_drain.value):
                obs["drain_cyc"] += 1
            # A read column fire under the write direction turns the bus at
            # that edge: it pays for the turn it causes, so the turn starts
            # "read served" (the fire is sampled one cycle before r_dir moves).
            if prev_dir == 1 and r_dir == 0:
                obs["to_rd"] += 1
                rd_since_turn = prev_rd_fire
            if fire:
                obs["wr_cols" if is_wr else "rd_cols"] += 1
                if not is_wr:
                    rd_since_turn = True
            prev_rd_fire = bool(fire and not is_wr)
            if prev_dir == 0 and r_dir == 1 and not rd_since_turn:
                obs["bounce"] += 1
                obs["why"][why] = obs["why"].get(why, 0) + 1
            prev_dir = r_dir
            why = _why() if r_dir == 0 else ""

    cocotb.start_soon(observer())
    wtasks = [cocotb.start_soon(wr_worker(w)) for w in range(N_WR_WORKERS)]
    # let the write queue fill past wr_hi before the reads start asking
    await _wait_cycles(dut, 40)
    rtasks = [cocotb.start_soon(rd_worker(w)) for w in range(N_RD_WORKERS)]
    for t in rtasks:
        await t
    for t in wtasks:
        await t

    # write-side reference: every address last written reads back so
    for a, v in wr_last.items():
        got = await rd.single_read(a, id=31)
        chk(got == v, f"write read-back 0x{a:08X}: expected 0x{v:X}, got 0x{got:X}")
    await _wait_cycles(dut, 20)

    mx, mean = max(lat), sum(lat) / len(lat)
    line = ("DIR_DRAIN stats: wr_hi=%d wr_lo=%d starve=%d reads=%d writes=%d "
            "read_lat max=%d mean=%.1f min=%d cycles sim_cycles=%d "
            "drain_cycles=%d turns_to_rd=%d bounces=%d rd_cols=%d wr_cols=%d"
            % (wr_hi, wr_lo, starve, len(lat), len(wr_last), mx, mean, min(lat),
               round(get_sim_time("ns") / period_ns),
               obs["drain_cyc"], obs["to_rd"], obs["bounce"], obs["rd_cols"],
               obs["wr_cols"]))
    line += " bounce_by=" + (",".join(f"{k}:{v}" for k, v in sorted(obs["why"].items())) or "-")
    dut._log.info(line)
    stats = os.environ.get("DIR_DRAIN_STATS")      # optional side file (calibration)
    if stats:
        with open(stats, "a") as fh:
            fh.write(line + "\n  lat=" + str(lat) + "\n")
    lat_bound = MAX_LAT_PER_STARVE * starve
    chk(obs["to_rd"] > 0, "vacuity: the bus never turned to reads")
    chk(obs["drain_cyc"] > 0, "vacuity: the write drain was never armed")
    n_drain = obs["why"].get("drain", 0)
    chk(n_drain <= MAX_BOUNCES,
        f"{n_drain} of {obs['to_rd']} turns to reads were turned straight back "
        f"to writes by the drain term before a read column fired (ISSUE-020; max {MAX_BOUNCES}; "
        f"all bounces by cause: {obs['why']})")
    chk(mx <= lat_bound,
        f"max read latency {mx} cycles > {lat_bound} (mean {mean:.1f}): reads got "
        f"about one column per starvation window while the drain was armed")
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:20])


_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
# cell = (wr_hi, wr_lo, starve, reads per worker)
_GATE = [(4, 2, 32, 16)]
_FUNC = _GATE + [(8, 2, 32, 16), (4, 2, 64, 16)]
_FULL = _FUNC + [(4, 0, 16, 32), (6, 3, 48, 32)]
_CELLS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FULL}.get(_LEVEL, _FUNC)


@pytest.mark.parametrize("wr_hi, wr_lo, starve, n_reads", _CELLS)
def test_pumice_dir_drain(request, wr_hi, wr_lo, starve, n_reads):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_top_csr_tb_top"
    test_name = f"test_pumice_dir_drain_h{wr_hi}_l{wr_lo}_s{starve}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "DFI_RATE": str(DFI_RATE),
              "DRAM_BEAT_WIDTH": str(DRAM_BEAT), "DRAM_BL": str(BL),
              "NUM_ENTRIES": "8", "N_SRAM_SLOTS": "8"}
    env = {"DUT": dut_name, "TEST_LEVEL": _LEVEL, "COCOTB_LOG_LEVEL": "INFO",
           "WR_HI": str(wr_hi), "WR_LO": str(wr_lo), "STARVE": str(starve),
           "N_READS": str(n_reads), "SEED": os.environ.get("SEED", "1"),
           "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml"),
           "DFI_RATE": str(DFI_RATE), "DRAM_BEAT_WIDTH": str(DRAM_BEAT),
           "DRAM_BL": str(BL), "NUM_RANKS": "1"}
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_pumice_dir_drain",
        sim_build=sim_build, simulator="verilator",
        extra_env=env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT],
        keep_files=True, timescale="1ns/1ps")
