# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway

"""
Macro contract test: a storage backend + a REAL pick core.

Parametrized over the two scheduler cores (tb_top SCHED_CORE) and, under the
per-bank core, the two storage backends (tb_top STORE_BACKEND: `entry` =
mc_xddr2_entry_store + records, `fifo` = mc_bank_fifo_store, granite's
default since 2026-10-23; the recovery plan's Phase 4 battery item "contract
test at max depth with > N chunks per direction"):
  bank_pick -- mc_bank_head_records + mc_cmd_arb_bank (the family core; all five
               cells must pass -- the four pipeline-acceptance cells are the
               Phase 2 gate of docs/superpowers/plans/2026-10-21-mem-ctrl-recovery.md;
               the gate-block cell was restated in Phase 3: a blocked winner
               is re-arbitrated, not held)
  frfcfs    -- mc_cmd_arb_frfcfs (research core). The baseline contract cell and
               the zero-bubble stream pass; hold-on-gate-block, post-pop
               winner and override-preempts fail by design on it and are kept
               as STRICT xfails: they document the behaviour the per-bank
               core replaces, and a research-core change that starts passing
               one is news.
The test reads the core only through the tb_top's generic observability
ports (pick_valid, cmd_*), never through core internals.

This is the regression net for the 2026-10-13/14 granite hang class: the
store's commit/issue ready must be STRUCTURAL ("sink has room"), because the
arbiter's column mask gates the entire pick pool on that one scalar term. A
slot-qualified ready closes a combinational circle that wedges the scheduler
permanently once a committed slot drains while the arbiter's slot pointer
still references it.

Escape analysis (why every other test missed it):
  - At NUM_ENTRIES=1 the next push re-validates slot 0 and the loop
    self-heals, so ALL N=1 sims pass regardless of the bug.
  - The deadlock needs MORE THAN N chunks in one direction (a slot must be
    recycled twice with no push healing the pointer in between).
  - In isolation the store's slot-qualified ready is locally well-behaved;
    the violation only exists in the closed loop with the arbiter, and it
    proved sensitive to the real command/drain pacing: this directed test
    (paced 1-in-4) does NOT reproduce the 2026-10-13 hang by itself.

Coverage split (what pins what):
  - THIS test pins the contract SURFACE at N=8 with 2xN chunks: every chunk
    must commit, drain, and return exactly one B per host burst, and every
    read must issue. A gross contract break (ready tied off, B
    mis-aggregation, drain loss) fails here in ~13 s.
  - The specific stale-pointer deadlock is pinned by the real-system cell
    test_granite_top_geared[gate n=8 m=12] (NUM_ENTRIES=8, GRANITE_MANY=12
    outstanding bursts -- the exact on-board hang reproduces there; it is
    what went red on 2026-10-13 and green with the structural-ready fix).
  - common-ip/dv carries NO RTL assertions by repo rule; checkers live in
    the testbenches.
"""

import os

import pytest
import cocotb
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge, ReadOnly, Timer, with_timeout

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT  # noqa: E402  (not -Wno-MULTIDRIVEN)

_FILELIST = ("projects/components/mem-ctrl-ip/common-ip/dv/filelists/"
             "mc_store_arbiter_macro.f")

NUM_ENTRIES = 8
N_WR_CHUNKS = 16          # > NUM_ENTRIES: forces two recycles of slot 0
N_RD_DESCS  = 16
N_HOST_BURSTS = 4
CHUNKS_PER_BURST = N_WR_CHUNKS // N_HOST_BURSTS
PHASE_TIMEOUT_NS = 200_000   # 200 us is ~15000 cycles at 75 MHz -- generous

# dram_op_e values from mc_common_pkg.sv
OP_ACT = 1
OP_RD  = 2
OP_RDA = 3
OP_WR  = 4
OP_WRA = 5
OP_PRE = 6
OP_REF = 8
OP_REFPB = 9


async def _push_aw(dut, bank, row, col, txn_id, agg, last):
    dut.aw_push_valid.value = 1
    dut.aw_push_bank.value = bank
    dut.aw_push_row.value = row
    dut.aw_push_col.value = col
    dut.aw_push_id.value = txn_id
    dut.aw_push_qos.value = 0
    dut.aw_push_agg.value = agg
    dut.aw_push_last.value = last
    while True:
        await RisingEdge(dut.aclk)
        if dut.aw_push_ready.value == 1:
            break
    dut.aw_push_valid.value = 0


async def _push_wd(dut, data, last):
    dut.wd_valid.value = 1
    dut.wd_data.value = data
    dut.wd_strb.value = 0xFF   # SW = 64/8
    dut.wd_last.value = last
    while True:
        await RisingEdge(dut.aclk)
        if dut.wd_ready.value == 1:
            break
    dut.wd_valid.value = 0


async def _push_ar(dut, bank, row, col, txn_id):
    dut.ar_push_valid.value = 1
    dut.ar_push_bank.value = bank
    dut.ar_push_row.value = row
    dut.ar_push_col.value = col
    dut.ar_push_id.value = txn_id
    dut.ar_push_qos.value = 0
    while True:
        await RisingEdge(dut.aclk)
        if dut.ar_push_ready.value == 1:
            break
    dut.ar_push_valid.value = 0


async def _run_writes(dut):
    """4 host bursts x 4 one-beat chunks; burst b uses id b, last on chunk 3."""
    for b in range(N_HOST_BURSTS):
        for c in range(CHUNKS_PER_BURST):
            await _push_aw(dut, bank=0, row=0, col=b * CHUNKS_PER_BURST + c,
                           txn_id=b, agg=1, last=(c == CHUNKS_PER_BURST - 1))
            await _push_wd(dut, data=0xA500_0000 + (b << 8) + c, last=1)


async def _run_reads(dut):
    for i in range(N_RD_DESCS):
        await _push_ar(dut, bank=0, row=0, col=i, txn_id=i % N_HOST_BURSTS)


async def _wait_for(dut, signal, target):
    while int(signal.value) < target:
        await RisingEdge(dut.aclk)


async def _reset(dut):
    cocotb.start_soon(Clock(dut.aclk, 10, unit="ns").start())
    dut.aresetn.value = 0
    dut.aw_push_valid.value = 0
    dut.wd_valid.value = 0
    dut.ar_push_valid.value = 0
    # TB-level live-gate / override ports (real inputs, not folded constants).
    dut.bank_act_ready.value = 0xFF
    dut.bank_rdwr_ready.value = 0xFF
    dut.bank_pre_ready.value = 0xFF
    dut.init_done.value = 1
    dut.init_cmd_valid.value = 0
    dut.init_cmd_op.value = 0
    dut.init_cmd_bank.value = 0
    dut.init_cmd_row.value = 0
    dut.cmd_ready_mode.value = 0
    dut.la_open.value = 0
    for _ in range(10):
        await RisingEdge(dut.aclk)
    dut.aresetn.value = 1
    for _ in range(5):
        await RisingEdge(dut.aclk)


async def _open_arbiter_gates(dut):
    """Make every JEDEC readiness input permissive so the pick pool is live.

    Only the TB-level ports are driven. The global windows (tFAW/tRRD/tWTR/
    tRTW/tCCD), refresh and maintenance requests are constant-permissive in
    the tb_top; a cocotb deposit on a constant-tied arbiter port is folded
    away by Verilator and does nothing (that is how the hold cell went
    unverifiable, 2026-10-21).
    """
    dut.bank_act_ready.value = 0xFF
    dut.bank_rdwr_ready.value = 0xFF
    dut.bank_pre_ready.value = 0xFF
    dut.init_done.value = 1
    dut.init_cmd_valid.value = 0


def _cmd_ready_every_cycle(dut):
    """Command bus ready every cycle (tb_top cmd_ready_mode = 1)."""
    dut.cmd_ready_mode.value = 1


def _cmd_ready_never(dut):
    """Hold the command bus: never ready (tb_top cmd_ready_mode = 2)."""
    dut.cmd_ready_mode.value = 2


async def _sample(dut):
    """Settle this cycle's combinational state, snapshot what the core will do
    at the coming edge, then step past it.

    Sampled in ReadOnly BEFORE the edge: `fire` is exact (cmd_valid && cmd_ready
    is the fire condition for this edge); sampling after the edge would read
    the next cycle's state."""
    await ReadOnly()
    snap = {
        "pick": int(dut.pick_valid.value),
        "fire": int(dut.cmd_valid.value) and int(dut.cmd_ready.value),
        "op": int(dut.cmd_op.value),
        "bank": int(dut.cmd_bank.value),
        "row": int(dut.cmd_row.value),
        "col": int(dut.cmd_col.value),
        "slot": int(dut.cmd_slot.value),
        # store-side context for a bubble post-mortem (not asserted on). The
        # store sits in a generate block per backend; the FR-FCFS vectors
        # (sch/pend) exist on the entry store only.
        "sch": -1, "pend": -1, "crdy": -1,
    }
    store = getattr(getattr(dut, "g_entry_store", None), "u_store", None)
    if store is not None:
        snap["sch"] = bin(int(store.wr_sch_valid_o.value)).count("1")
        snap["pend"] = bin(int(store.wr_sch_pend_o.value)).count("1")
        snap["crdy"] = int(store.wr_commit_ready_o.value)
    else:
        blk = getattr(dut, "g_fifo_store", None)
        if blk is None:
            blk = getattr(dut, "g_tagq_store", None)
        if blk is None:
            blk = dut.g_dir_store
        snap["crdy"] = int(blk.u_store.wr_commit_ready_o.value)
    await RisingEdge(dut.aclk)
    await Timer(1, "ns")
    return snap


async def _push_wr_chunk(dut, bank, row, col, txn_id=0):
    await _push_aw(dut, bank, row, col, txn_id, agg=1, last=1)
    await _push_wd(dut, data=0xA500_0000 + (bank << 16) + (row << 8) + col, last=1)


@cocotb.test()
async def cocotb_test_store_arbiter_contract(dut):
    await _reset(dut)
    # Every column command the core fires, by direction. Each descriptor is
    # one column in one bank queue (bank 0, row 0, col = its index), so the
    # fired columns must be each index exactly once: a store that re-presents
    # a popped entry, or skips one, shows as a repeat or a hole (the count
    # alone cannot see it -- a repeat and a hole cancel).
    fired = {"rd": [], "wr": []}
    rd_cyc = []
    async def _mon_cols():
        cyc = 0
        while True:
            await RisingEdge(dut.aclk)
            await ReadOnly()
            cyc += 1
            if int(dut.cmd_valid.value) and int(dut.cmd_ready.value):
                op = int(dut.cmd_op.value)
                if op in (OP_RD, OP_RDA):
                    fired["rd"].append(int(dut.cmd_col.value))
                    rd_cyc.append(cyc)
                elif op in (OP_WR, OP_WRA):
                    fired["wr"].append(int(dut.cmd_col.value))
    cocotb.start_soon(_mon_cols())

    # ---- phase 1: writes ---------------------------------------------------
    wr_task = cocotb.start_soon(_run_writes(dut))
    done_ids = []
    async def _collect_done():
        while len(done_ids) < N_HOST_BURSTS:
            await RisingEdge(dut.aclk)
            if int(dut.wr_done_valid.value) == 1:
                done_ids.append(int(dut.wr_done_id.value))
    await with_timeout(_collect_done(), PHASE_TIMEOUT_NS, "ns")

    # every host burst must report exactly one B, in order
    assert sorted(done_ids) == list(range(N_HOST_BURSTS)), \
        f"wr_done id set wrong: {done_ids} (expect one per host burst)"

    async def _wr_counters():
        await _wait_for(dut, dut.commit_count, N_WR_CHUNKS)
        await _wait_for(dut, dut.drain_count, N_WR_CHUNKS)
    await with_timeout(_wr_counters(), PHASE_TIMEOUT_NS, "ns")
    await wr_task

    # ---- phase 2: reads ----------------------------------------------------
    # Column gate closed while the reads queue up, so bank 0's read queue
    # holds a backlog (the pool's NUM_ENTRIES) when it opens and the reads
    # then issue back to back (command bus ready every cycle, not the TB's
    # 1-in-4 pace): every pop lands with entries behind it, which is where a
    # stale queue head would name the wrong slot. Arriving one at a time,
    # each read issues alone and the pick's own stale mask hides it.
    dut.bank_rdwr_ready.value = 0
    rd_task = cocotb.start_soon(_run_reads(dut))
    for _ in range(4 * NUM_ENTRIES):
        await RisingEdge(dut.aclk)
    _cmd_ready_every_cycle(dut)
    dut.bank_rdwr_ready.value = 0xFF
    await with_timeout(_wait_for(dut, dut.rd_issue_count, N_RD_DESCS),
                       PHASE_TIMEOUT_NS, "ns")
    await rd_task

    # ---- contract summary --------------------------------------------------
    commits = int(dut.commit_count.value)
    drains = int(dut.drain_count.value)
    issues = int(dut.rd_issue_count.value)
    dut._log.info("contract: commits=%d drains=%d rd_issues=%d b_count=%d",
                  commits, drains, issues, len(done_ids))
    assert commits == N_WR_CHUNKS, f"commits {commits} != {N_WR_CHUNKS}"
    assert drains == N_WR_CHUNKS, f"drains {drains} != {N_WR_CHUNKS}"
    assert issues == N_RD_DESCS, f"rd issues {issues} != {N_RD_DESCS}"
    await RisingEdge(dut.aclk)
    dut._log.info("read columns fired %s at cycles %s", fired["rd"], rd_cyc)
    assert sorted(fired["rd"]) == list(range(N_RD_DESCS)), \
        f"read columns fired {fired['rd']} (expect each of 0..{N_RD_DESCS - 1} once)"
    assert sorted(fired["wr"]) == list(range(N_WR_CHUNKS)), \
        f"write columns fired {fired['wr']} (expect each of 0..{N_WR_CHUNKS - 1} once)"


@cocotb.test()
async def cocotb_test_interleaved_banks_live(dut):
    """Two threads interleaved across banks in each direction's queue
    (A-lo B-lo A-hi B-hi, half_pair's shape), per-bank column gates toggling
    at random, command bus ready every cycle: every column fires exactly once
    and in time. A store that queues in arrival order hands the pick a gated
    successor in another bank on every entry; the cross-bank hop that serves
    it livelocked once (the successor re-speculated itself, half_pair_thr8,
    MC-051 step 2, 2026-12-23) and no bank-0-only cell could see it."""
    import random
    seed = int(os.environ.get("SEED", "51023"))
    rng = random.Random(seed)
    dut._log.info("interleaved: SEED=%d", seed)
    await _reset(dut)
    _cmd_ready_every_cycle(dut)
    fired = {"rd": [], "wr": []}
    async def _mon_cols():
        while True:
            await RisingEdge(dut.aclk)
            await ReadOnly()
            if int(dut.cmd_valid.value) and int(dut.cmd_ready.value):
                op = int(dut.cmd_op.value)
                if op in (OP_RD, OP_RDA):
                    fired["rd"].append((int(dut.cmd_bank.value), int(dut.cmd_col.value)))
                elif op in (OP_WR, OP_WRA):
                    fired["wr"].append((int(dut.cmd_bank.value), int(dut.cmd_col.value)))
    cocotb.start_soon(_mon_cols())
    # Column gates as the plane's timers behave: a bank's column readiness
    # drops only after a column to that bank (tCCD / turnaround) and reopens
    # 1..4 cycles later; nothing closes an open gate otherwise. (A gate that
    # closes at random under an open request is not physical, and an LA > 0
    # pick may rely on readiness holding: every per-bank store stalled on it.)
    gate_run = [True]
    async def _gates():
        shut = [0] * 8
        seen = {"rd": 0, "wr": 0}
        while gate_run[0]:
            await RisingEdge(dut.aclk)
            for d in ("rd", "wr"):              # the columns fired in the cycle just ended
                for b, _ in fired[d][seen[d]:]:
                    shut[b] = max(shut[b], rng.randint(1, 4))
                seen[d] = len(fired[d])
            mask = 0
            for b in range(8):
                if shut[b]:
                    shut[b] -= 1
                else:
                    mask |= 1 << b
            dut.bank_rdwr_ready.value = mask
        dut.bank_rdwr_ready.value = 0xFF
    cocotb.start_soon(_gates())
    n_pairs = 3 * NUM_ENTRIES
    order = []
    for k in range(n_pairs):            # pair k: thread A in bank 2j, thread B in bank 2j+1
        ba, bb = (2 * k) % 8, (2 * k + 1) % 8
        order += [(ba, 4 * k), (bb, 4 * k + 1), (ba, 4 * k + 2), (bb, 4 * k + 3)]
    async def _writes():
        for i, (b, c) in enumerate(order):
            await _push_wr_chunk(dut, bank=b, row=0, col=c, txn_id=i % 4)
    async def _reads():
        for i, (b, c) in enumerate(order):
            await _push_ar(dut, bank=b, row=0, col=c, txn_id=i % 4)
    wt = cocotb.start_soon(_writes())
    rt = cocotb.start_soon(_reads())
    n = len(order)
    async def _all_fired():
        while len(fired["wr"]) < n or len(fired["rd"]) < n:
            await RisingEdge(dut.aclk)
    try:
        await with_timeout(_all_fired(), PHASE_TIMEOUT_NS, "ns")
    except Exception:
        dut._log.error("interleaved: timed out with %d/%d writes, %d/%d reads fired; "
                       "last writes %s, last reads %s", len(fired["wr"]), n,
                       len(fired["rd"]), n, fired["wr"][-4:], fired["rd"][-4:])
        raise
    await wt
    await rt
    gate_run[0] = False
    for _ in range(20):
        await RisingEdge(dut.aclk)
    want = sorted(order)
    dut._log.info("interleaved: %d writes, %d reads fired", len(fired["wr"]), len(fired["rd"]))
    assert sorted(fired["wr"]) == want, f"write columns {sorted(fired['wr'])} != {want}"
    assert sorted(fired["rd"]) == want, f"read columns {sorted(fired['rd'])} != {want}"


@cocotb.test()
async def cocotb_test_hold_on_gate_block(dut):
    """A blocked live JEDEC gate must cost no bubble and no double fire.

    Two candidates in different banks; bank 0 is picked first. Bank 0's
    read/write gate is then closed for eight cycles with the command bus
    released. Required: bank 1 fires while bank 0 is blocked (the blocked
    winner is re-arbitrated, not held in front of everyone), bank 0 never
    fires through its closed gate, and bank 0 fires exactly once, within two
    cycles of the gate opening (its request is still standing).

    The old FRFCFS core drops the pick on the reject and refills a 3-stage
    pipe; the 2026-10-22 pick core before Phase 3 held the winner and the
    whole pool behind it (the hold sat on the fire cone and was the 75 MHz
    miss).
    """
    await _reset(dut)
    await _open_arbiter_gates(dut)

    _cmd_ready_never(dut)
    await _push_wr_chunk(dut, bank=0, row=0, col=10)
    await _push_wr_chunk(dut, bank=1, row=0, col=20)
    for _ in range(6):
        await RisingEdge(dut.aclk)
    await Timer(1, "ns")
    held = await _sample(dut)
    assert held["pick"] and held["bank"] == 0, f"expected bank 0 picked first, got {held}"

    # Block bank 0's gate, release the bus.
    dut.bank_rdwr_ready.value = 0xFE   # bit 0 low
    _cmd_ready_every_cycle(dut)
    fired = []
    for _ in range(8):
        sn = await _sample(dut)
        if sn["fire"]:
            fired.append((sn["bank"], sn["col"]))
    assert all(b != 0 for b, _ in fired), f"bank 0 fired through its closed gate: {fired}"
    # aplite's in-order store (STORE_BACKEND 2, MC-051): bank 1's write sits
    # behind bank 0's in the one write queue, so it may NOT pass it; the
    # bank-prepare register makes it a row candidate only (no column)
    in_order = os.environ.get("STORE_BACKEND") == "2"
    if in_order:
        assert (1, 20) not in fired, f"in-order store: bank 1 passed bank 0 in the write queue: {fired}"
    else:
        assert (1, 20) in fired, f"bank 1 did not fire while bank 0 was blocked: {fired}"

    # Open the gate: bank 0 fires exactly once, promptly.
    dut.bank_rdwr_ready.value = 0xFF
    after = []
    fire_cyc = {}
    for c in range(4):
        sn = await _sample(dut)
        if sn["fire"]:
            after.append((sn["bank"], sn["col"]))
            fire_cyc[(sn["bank"], sn["col"])] = c
    assert after.count((0, 10)) == 1, f"bank 0 fired {after.count((0, 10))} times after the gate opened: {after}"
    assert after and after[0] == (0, 10) or (len(after) > 1 and after[1] == (0, 10)), \
        f"bank 0 did not fire within two cycles of the gate opening: {after}"
    if in_order:
        # bank 1 becomes the head the cycle after bank 0's commit; its record
        # is registered one cycle later and the pick's decode stage adds one
        waited = 0
        while (1, 20) not in after and waited < 16:
            sn = await _sample(dut)
            waited += 1
            if sn["fire"]:
                after.append((sn["bank"], sn["col"]))
                fire_cyc[(sn["bank"], sn["col"])] = 3 + waited
        if (1, 20) in fire_cyc:
            dut._log.info(f"in-order store: bank 1's column {fire_cyc[(1, 20)] - fire_cyc[(0, 10)]} "
                          f"cycle(s) after bank 0's: {after}")
        assert (1, 20) in after and after.index((1, 20)) > after.index((0, 10)), \
            f"in-order store: bank 1 did not follow bank 0 once the gate opened: {after}"


@cocotb.test()
async def cocotb_test_zero_bubble_stream(dut):
    """With all gates open, a same-bank row-hit stream must fire every cycle.

    Old RTL drops a pick on any transient reject and must refill its 3-stage
    pipeline, producing at least one idle cycle. We create that reject by
    briefly closing bank_rdwr_ready_i for one cycle mid-stream while the pool
    is kept full.

    The pool is fed by two free-running streams (one AW per cycle, one W beat
    per cycle, each handshake sampled exactly in ReadOnly before the edge), so
    the store refills at the fire rate and the measurement is of the core, not
    of the stimulus: the storage -> scheduler record lags the store by one
    cycle, so a pool that runs down to one or two entries bubbles for that
    reason alone. The steady-state log carries the store depth for the
    post-mortem.
    """
    await _reset(dut)
    await _open_arbiter_gates(dut)
    # The one-cycle block below is a LIVE-gate dip only: the lookahead keeps
    # reading ready, as it would for a late reload (a timer never re-arms by
    # itself, so a dip on both would be unphysical and would starve the
    # decode for a cycle on its own).
    dut.la_open.value = 1

    # Free-running AW / W streams: same bank, same row, ascending columns.
    state = {"aw": 0, "wd": 0, "run": True}

    async def _aw_stream():
        dut.aw_push_bank.value = 0
        dut.aw_push_row.value = 0
        dut.aw_push_id.value = 0
        dut.aw_push_qos.value = 0
        dut.aw_push_agg.value = 1
        dut.aw_push_last.value = 1
        while state["run"]:
            dut.aw_push_valid.value = 1
            dut.aw_push_col.value = state["aw"] & 0x3FF
            await ReadOnly()
            took = int(dut.aw_push_ready.value) == 1
            await RisingEdge(dut.aclk)
            await Timer(1, "ns")
            if took:
                state["aw"] += 1
        dut.aw_push_valid.value = 0

    async def _wd_stream():
        dut.wd_strb.value = 0xFF
        dut.wd_last.value = 1
        while state["run"]:
            dut.wd_valid.value = 1
            dut.wd_data.value = 0xA500_0000 + (state["wd"] & 0xFFFF)
            await ReadOnly()
            took = int(dut.wd_ready.value) == 1
            await RisingEdge(dut.aclk)
            await Timer(1, "ns")
            if took:
                state["wd"] += 1
        dut.wd_valid.value = 0

    await Timer(1, "ns")
    aw_task = cocotb.start_soon(_aw_stream())
    wd_task = cocotb.start_soon(_wd_stream())

    # Prime at the TB's natural 1-in-4 pace until the store is full.
    for _ in range(32):
        await RisingEdge(dut.aclk)
    await Timer(1, "ns")

    # Run a measured steady-state window at full command-bus speed. With all
    # gates open and a fed pool, the core must fire a column every cycle.
    _cmd_ready_every_cycle(dut)
    steady_fires = 0
    steady_idle = 0
    trace = []
    for _ in range(16):
        sn = await _sample(dut)
        trace.append((sn["fire"], sn["pick"], sn["sch"], sn["pend"], sn["crdy"]))
        if sn["fire"]:
            steady_fires += 1
        else:
            steady_idle += 1
    dut._log.info("steady trace (fire, pick, schedulable, pending, commit_ready): %s", trace)

    # Inject a one-cycle gate block; new core holds, old core drops -> bubble.
    dut.bank_rdwr_ready.value = 0xFE
    blocked = await _sample(dut)
    assert not blocked["fire"], "fired through a closed rdwr gate"
    dut.bank_rdwr_ready.value = 0xFF

    # Measure recovery: with hold-on-not-fired, the blocked winner is still
    # valid the cycle the gate reopens, so the very next cycle must fire it
    # with no refill bubble.
    post_fires = 0
    post_idle = 0
    for _ in range(8):
        sn = await _sample(dut)
        if sn["fire"]:
            post_fires += 1
        else:
            post_idle += 1

    state["run"] = False
    await RisingEdge(dut.aclk)
    aw_task.cancel()
    wd_task.cancel()

    dut._log.info("zero-bubble: steady %d/%d fired, post-block %d/%d fired (aw pushed %d, wd pushed %d)",
                  steady_fires, steady_fires + steady_idle, post_fires, post_fires + post_idle,
                  state["aw"], state["wd"])
    assert steady_idle == 0, f"steady-state bubbles: {steady_idle} idle cycles; trace {trace}"
    assert post_idle == 0, f"post-gate bubbles: {post_idle} idle cycles"


@cocotb.test()
async def cocotb_test_post_pop_winner(dut):
    """The cycle after a pop must fire the next entry, not a bubble.

    A and B (same bank, same row) are loaded while the command bus is held, so
    A sits in the output stage with B behind it. When the bus is released, A
    fires; the VERY NEXT cycle must fire B (a column to a different slot). A
    core that re-reads its storage view after the pop sees A still there for
    a cycle (the storage -> scheduler record lags by one) and either re-picks
    A or produces a bubble; the new core serves the pair from its second
    record in that cycle.
    """
    await _reset(dut)
    await _open_arbiter_gates(dut)

    _cmd_ready_never(dut)
    await _push_wr_chunk(dut, bank=0, row=0, col=10)   # A
    await _push_wr_chunk(dut, bank=0, row=0, col=20)   # B
    for _ in range(6):
        await RisingEdge(dut.aclk)
    await Timer(1, "ns")
    held = await _sample(dut)
    assert held["pick"] and held["op"] in (OP_WR, OP_WRA), f"expected a held WR, got {held}"

    # Release the bus: cycle 1 fires A, cycle 2 must fire B.
    _cmd_ready_every_cycle(dut)
    fired = []
    for _ in range(2):
        sn = await _sample(dut)
        fired.append((sn["op"], sn["slot"], sn["col"]) if sn["fire"] else None)
    dut._log.info("post-pop (op, slot, col) per cycle: %s", fired)
    assert fired[0] is not None and fired[0][0] in (OP_WR, OP_WRA), f"A did not fire first: {fired}"
    assert fired[1] is not None, f"post-pop cycle was a bubble: {fired}"
    assert fired[1][0] in (OP_WR, OP_WRA), f"post-pop op {fired[1][0]} is not a column write"
    assert fired[1][1] != fired[0][1], f"post-pop re-fired the same slot {fired[0][1]}"
    assert {fired[0][2], fired[1][2]} == {10, 20}, f"post-pop columns wrong: {fired}"


@cocotb.test()
async def cocotb_test_override_preempts_speculation(dut):
    """An init-passthrough override must preempt a held speculative column pick.

    We load one write, hold cmd_ready_i low until the WR reaches the output
    register, then raise init_cmd_valid_i while init_done_i is low. The override
    must be emitted instead of the WR; the WR must not be committed as a stale
    winner. After the override drains, the live pool still contains the WR and
    it is picked cleanly.
    """
    await _reset(dut)
    await _open_arbiter_gates(dut)

    # Preload a write and let it reach the output register, but keep cmd_ready_i
    # low so it cannot fire yet.
    _cmd_ready_never(dut)
    await _push_wr_chunk(dut, bank=0, row=0, col=10)
    await Timer(1, "ns")
    held = False
    for _ in range(40):
        sn = await _sample(dut)
        held = sn["pick"] and sn["op"] in (OP_WR, OP_WRA)
        if held:
            break
    assert held, "the WR never reached the output stage"

    # Raise init-passthrough override.
    dut.init_done.value = 0
    dut.init_cmd_valid.value = 1
    dut.init_cmd_op.value = OP_ACT
    dut.init_cmd_bank.value = 0
    dut.init_cmd_row.value = 0

    # Release cmd_ready_i; the very next valid command must be the override.
    # 16 cycles covers a registered-winner core (override visible in 1-2) and
    # the old 4-stage pipe (its init passthrough takes ~5); the trace lets a
    # failure be read as "fired the WR first" vs "emitted nothing".
    saw_override = False
    speculative_fired = False
    trace = []
    _cmd_ready_every_cycle(dut)
    for i in range(16):
        sn = await _sample(dut)
        op, valid = sn["op"], sn["fire"]
        trace.append((i, valid, op))
        if valid:
            if op in (OP_WR, OP_WRA):
                speculative_fired = True
            if op == OP_ACT:
                saw_override = True
            if saw_override or speculative_fired:
                break

    dut._log.info("override window (cycle, valid, op): %s", trace)
    # Check the WR first: the old core's actual failure is the held WRA firing
    # in the cycle cmd_ready returns (trace [(0, 1, OP_WRA)]); testing
    # saw_override first mislabelled it as "nothing emitted".
    assert not speculative_fired, "speculative WR fired before/instead of override"
    assert saw_override, "init override did not preempt the speculative column"

    # Drain the override and drop init passthrough.
    dut.init_cmd_valid.value = 0
    dut.init_done.value = 1

    # Normal picking must resume from the live pool (the original WR).
    saw_wr = False
    for _ in range(8):
        sn = await _sample(dut)
        if sn["fire"] and sn["op"] in (OP_WR, OP_WRA):
            saw_wr = True
            break
    assert saw_wr, "normal picking did not resume from the live pool"


CONTRACT_TESTS = [
    "cocotb_test_store_arbiter_contract",
    "cocotb_test_interleaved_banks_live",
    "cocotb_test_hold_on_gate_block",
    "cocotb_test_zero_bubble_stream",
    "cocotb_test_post_pop_winner",
    "cocotb_test_override_preempts_speculation",
]
ACCEPTANCE_TESTS = CONTRACT_TESTS[1:]
# Cells the FRFCFS research core fails by design (strict xfail). The
# zero-bubble stream is NOT among them: once the stimulus kept the pool fed
# (free-running AW/W streams) the research core also streamed bubble-free, so
# its Phase 0 "4 idle in 16" was the old stimulus running dry, not the core.
FRFCFS_XFAIL = {
    "cocotb_test_hold_on_gate_block": "the reject drops the pick and refills the pipe: bank 1 does not fire during the block",
    "cocotb_test_post_pop_winner": "no speculative post-pop winner: the cycle after a pop is a bubble",
    "cocotb_test_override_preempts_speculation": "a held column fires before the init override",
}
CORES = {"bank_pick": "1", "bank_pick_dh": "1", "bank_pick_mc034": "1", "frfcfs": "0",
         "frfcfs_bug007": "0"}     # mc_common_pkg MC_SCHED_*
STORES = {"entry": "0", "fifo": "1", "fifo_pr": "1", "tagq1": "1", "tagq": "1", "tagq3": "1"}   # tb_top STORE_BACKEND; tagq* = mc_bank_fifo_store NUM_QUEUES 1 / 2 / 3
# the per-core / per-store parameter on top: bank_pick_dh = DIR_OWNS_ROWS +
# DIR_HOLD_IDLE 8 (the bus direction owns the banks), bank_pick_mc034 = the
# memory-controllers MC-034 knobs together (hit-first records, the armed and
# sibling-held auto-precharge, the row-fire stale mask),
# frfcfs_bug007 = the FR-FCFS core with the memory-controllers BUG-007 knobs
# (early demand PRE, conflict auto-precharge, read-priority direction
# register, early refresh turn), as pumice builds it,
# fifo_pr = the FIFO store's registered pop (POP_REG); each must keep every
# contract the plain form keeps
CORE_EXTRA = {"bank_pick_dh": {"PICK_DIR_OWNS_ROWS": "1", "PICK_DIR_HOLD_IDLE": "8"},
              "bank_pick_mc034": {"PICK_HIT_FIRST": "1", "PICK_AP_DRAIN_ARMED": "1",
                                  "PICK_AP_SIBLING_HOLD": "1", "PICK_ROW_FIRE_STALE": "1"},
              "frfcfs_bug007": {"FR_BUG007": "1"}}
STORE_EXTRA = {"fifo_pr": {"STORE_POP_REG": "1"}, "tagq1": {"STORE_QUEUES": "1"},
               "tagq": {"STORE_QUEUES": "2"}, "tagq3": {"STORE_QUEUES": "3"}}
# the interleaved cell builds the pick as granite does (LA 2): at LA 0 no
# speculation path is reachable, and the cross-bank hop's livelock passed
TEST_EXTRA = {"cocotb_test_interleaved_banks_live": {"PICK_LA": "2"}}
# the FIFO store presents head records only, so it pairs with the per-bank core
STORES_FOR_CORE = {"bank_pick": ("entry", "fifo", "fifo_pr", "tagq1", "tagq", "tagq3"), "bank_pick_dh": ("fifo", "fifo_pr"),
                   "bank_pick_mc034": ("entry", "fifo"), "frfcfs": ("entry",),
                   "frfcfs_bug007": ("entry",)}


def _cells():
    out = []
    for core in CORES:
        for store in STORES_FOR_CORE[core]:
            for tc in CONTRACT_TESTS:
                marks = []
                if core.startswith("frfcfs") and tc in FRFCFS_XFAIL:
                    marks.append(pytest.mark.xfail(
                        strict=True,
                        reason=f"FRFCFS research core, by design: {FRFCFS_XFAIL[tc]} "
                               "(Phase 0 report section 3); the per-bank core replaces it"))
                if store == "tagq1" and tc == "cocotb_test_hold_on_gate_block":
                    # the cell queues writes for two banks at once; with one
                    # queue per direction the second bank's push waits (ready
                    # low) until the queue empties, by design
                    marks.append(pytest.mark.skip(
                        reason="NUM_QUEUES 1 admits one bank at a time: the two-bank setup cannot be queued"))
                out.append(pytest.param(core, store, tc,
                                        id=f"{core}-{store}-{tc.removeprefix('cocotb_test_')}",
                                        marks=marks))
    return out


@pytest.mark.parametrize("core,store,testcase", _cells())
def test_mc_store_arbiter_contract(request, core, store, testcase):
    from cocotb_test.simulator import run
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_store_arbiter_macro_tb_top"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    tag = f"{core}_{store}_{testcase}"
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"NUM_ENTRIES": str(NUM_ENTRIES),
              "AXI_ID_WIDTH": "8", "AXI_DATA_WIDTH": "64",
              "NUM_RANKS": "1", "NUM_BANKS": "8",
              "ROW_WIDTH": "14", "COL_WIDTH": "10",
              "AXI_BEATS_PER_BURST": "1", "RD_RET_DEPTH": "32",
              "SCHED_CORE": CORES[core], "STORE_BACKEND": STORES[store]}
    params.update(CORE_EXTRA.get(core, {}))
    params.update(STORE_EXTRA.get(store, {}))
    params.update(TEST_EXTRA.get(testcase, {}))
    extra_env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
                 "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml")}
    extra_env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase=testcase,
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--assert", "--public-flat-rw",
                      FIELD_COMBO_VLT, "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
