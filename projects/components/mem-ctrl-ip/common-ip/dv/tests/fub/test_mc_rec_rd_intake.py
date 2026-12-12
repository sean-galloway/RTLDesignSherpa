# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
FUB test: mc_rec_rd_intake (common-ip) -- the MC-043 read record intake.

The intake takes a whole host AR (no chopper in front; mc_axi4_narrow_pack
ahead of it, as in the plane) and emits one record per page chunk (constant
(bank, row) under the runtime bank_lsb): burst-ALIGNED start column, bursts
covered (`left`), the first burst's `skip` and the last burst's `keep` beat
indices, first / last of the AR, id, qos. On the R side it frames the store's
returned bursts by the issue-time window (lo, hi, rlast) that rides each beat:
beats outside [lo, hi] are dropped, RLAST rides beat hi of an rlast burst.
FIXED and WRAP get no record and len + 1 SLVERR beats, after every earlier
read has finished (same-id order).

Bench (dv/tbclasses/mc_rec_intake_tb.py): AXI4 master on the host port; a
GAXI slave sinks records with a randomized ready (record back-pressure); a
GAXI master returns each record's bursts from a DRAM image addressed by the
RECEIVED record's (bank, row, col + k * stride) -- a wrong column or bank
returns wrong bytes. Every record is also compared field by field with the
reference split (dv/tbclasses/mc_rec_split_model.py) of the post-pack AR.

Phases (per cell):
  1. NQ1 sweep (BUG-010): starts 0..3 beats into a DRAM burst x lengths
     1..35 beats, alternately a few bursts before a page / chunk end so the
     read crosses it;
  2. AxLEN 0 and 255-beat bursts (some crossing);
  3. narrow sizes (every AxSIZE below the bus), through the pack;
  4. FIXED / WRAP SLVERR, also with same-id good reads in flight;
  5. concurrent multi-id reads.

Production changes that fail it: a beat-aligned (not burst-aligned) column
(BUG-010: wrong bytes and skip mismatch), a page split one burst late (the
second record's bank/row), `keep` off by one (RLAST early / late, the master
times out or frames short), no leading drop (skip beats reach the host), an
error R that overtakes a same-id read.

Cells: geometry bl8 (4 beats / burst) and bl4 (1 beat / burst), row-major and
bank_lsb 6 maps, a delay profile each; full adds bl16 (8 beats / burst) and a
hashed map. Levels: gate = a subset of the sweep, func = the whole sweep,
full = the sweep plus more random traffic.
"""
import os
import sys

import pytest
import cocotb

_TB = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "tbclasses"))
if _TB not in sys.path:
    sys.path.insert(0, _TB)

from TBClasses.shared.utilities import get_paths  # noqa: E402

from mc_rec_intake_tb import (GATE_LENGTHS, IW, level_scale,  # noqa: E402
                              rec_intake_cells, run_rec_intake_cell, setup_tb)
from mc_rec_split_model import FIXED, WRAP  # noqa: E402


def _offsets(tb):
    return range(min(4, tb.g.abpb))


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_rec_rd_intake(dut):
    tb = await setup_tb(dut)
    level = level_scale()
    rng = tb.rng
    lengths = GATE_LENGTHS if level == "gate" else list(range(1, 36))
    bad = 0

    # 1. NQ1 sweep: burst-unaligned starts x lengths, half of them crossing
    for k in _offsets(tb):
        for n, beats in enumerate(lengths):
            addr = tb.legal_addr(beats - 1, k, near_end=(n % 2 == 0))
            bad += await tb.read_check(addr, beats - 1, txn_id=rng.randrange(1 << IW))

    # 2. AxLEN 0 and 255
    for n in range(4 if level == "gate" else 12):
        addr = tb.legal_addr(0, rng.randrange(min(4, tb.g.abpb)), near_end=n % 2 == 0)
        bad += await tb.read_check(addr, 0, txn_id=n % (1 << IW))
        addr = tb.legal_addr(255, rng.randrange(min(4, tb.g.abpb)), near_end=n % 2 == 1)
        bad += await tb.read_check(addr, 255, txn_id=(n + 5) % (1 << IW))

    # 3. narrow sizes, through the pack
    full = tb.g.beat.bit_length() - 1
    for n in range(8 if level == "gate" else 40):
        size = n % full
        nb = 1 << size
        length = rng.choice([0, 1, 3, 7, rng.randint(0, 40)])
        addr = tb.legal_addr((length + 1) * nb // tb.g.beat + 1, 0, near_end=n % 2 == 0)
        addr += rng.randrange(tb.g.beat) & ~(nb - 1)
        bad += await tb.read_check(addr, length, size=size, txn_id=rng.randrange(1 << IW))

    # 4. FIXED / WRAP SLVERR, alone and behind same-id good reads
    for n in range(4 if level == "gate" else 12):
        burst = FIXED if n % 2 == 0 else WRAP
        length = rng.choice([1, 3, 7, 15]) if burst == WRAP else rng.randint(0, 7)
        span = (length + 1) * tb.g.beat
        addr = (tb.legal_addr(length, 0, near_end=False) // span) * span
        idv = rng.randrange(1 << IW)
        good = [cocotb.start_soon(tb.read_check(tb.legal_addr(31, 1, near_end=True), 31,
                                                txn_id=idv)) for _ in range(2)]
        err = cocotb.start_soon(tb.read_check(addr, length, burst=burst, txn_id=idv))
        for t in good + [err]:
            bad += await t
        bad += await tb.read_check(tb.legal_addr(5, 2, near_end=True), 5, txn_id=idv)

    # 5. concurrent multi-id reads
    rounds = {"gate": 6, "func": 25, "full": 80}[level]
    for _ in range(rounds):
        tasks = []
        for j in range(rng.randint(2, 6)):
            beats = rng.choice([1, 2, 3, 5, 8, 9, 16, 33, rng.randint(1, 64), 256])
            addr = tb.legal_addr(beats - 1, rng.randrange(min(4, tb.g.abpb)),
                                 near_end=rng.random() < 0.5)
            tasks.append(cocotb.start_soon(tb.read_check(addr, beats - 1,
                                                         txn_id=rng.randrange(1 << IW))))
        for t in tasks:
            bad += await t

    await tb.drain()
    tb.finish()
    tb.log.info(f"geom {os.environ['REC_GEOM']} map {os.environ['REC_MAP']} profile "
                f"{tb.profile}: coverage {tb.cov}; {bad} bad bytes, {len(tb.errors)} errors")
    for e in tb.errors[:12]:
        tb.log.error(e)
    assert not tb.errors, f"{len(tb.errors)} errors (first: {tb.errors[0]})"
    assert bad == 0, f"{bad} read bytes wrong"
    assert tb.cov["rrec"] > 0 and tb.cov["multi"] > 0, "no page-split read was exercised"
    if tb.g.abpb > 1:
        assert tb.cov["skip"] > 0 and tb.cov["keep"] > 0, "no partial-burst window exercised"
    assert tb.cov["slverr_r"] > 0, "no FIXED / WRAP SLVERR read exercised"
    assert tb.cov["len0"] > 0 and tb.cov["len255"] > 0 and tb.cov["narrow"] > 0
    if tb.profile != "backtoback":
        assert tb.cov["bpress"] > 0, "the record output was never back-pressured"


@pytest.mark.parametrize("geom, mapname, profile", rec_intake_cells())
def test_mc_rec_rd_intake(request, geom, mapname, profile):
    run_rec_intake_cell(get_paths({}), request, "cocotb_test_rec_rd_intake",
                        geom, mapname, profile)
