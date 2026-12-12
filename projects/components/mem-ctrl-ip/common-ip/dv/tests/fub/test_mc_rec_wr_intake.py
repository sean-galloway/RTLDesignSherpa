# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""
FUB test: mc_rec_wr_intake (common-ip) -- the MC-043 write record intake.

The intake takes a whole host AW (mc_axi4_narrow_pack ahead of it, as in the
plane) and emits one record per page chunk (mc_rec_pkg::mc_rec_wr_t), as the
read intake does, with first / last of the AW; the host's W beats unpadded in
AW order (the store, mc_rec_wr_cam, pads from each record's skip / keep
window); and one B per AW from the store's completion (bd). FIXED / WRAP get
no record, their W beats are drained, and an SLVERR B follows once every
earlier AW has been answered.

Bench (dv/tbclasses/mc_rec_intake_tb.py): AXI4 master on the host port;
GAXI slaves sink the records and the W beats with randomized ready; the
write store model pads as the CAM does -- burst m of each RECEIVED record
writes the next host beats into its window lo..hi at
unmap(bank, row, col + m * stride) -- then answers after a random drain
latency, in AW order. Checks: records against the reference split (and zero
struct padding), the W stream beat for beat against the post-pack W of the
good AWs, and finally the DRAM image against the host's own image byte for
byte (a misplaced burst or a wrong window corrupts it).

Phases: the NQ1 sweep (starts 0..3 beats into a burst x lengths 1..35,
alternately crossing a page / chunk end), AxLEN 0 and 255, narrow sizes,
FIXED / WRAP SLVERR (also with same-id good writes in flight), concurrent
multi-id writes. Cells and levels as test_mc_rec_rd_intake.

Production changes that fail it: a beat-aligned column (BUG-010), `keep` off
by one (the store consumes the wrong beat count), a page split one burst
late, an SLVERR B that overtakes a same-id write.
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


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_rec_wr_intake(dut):
    tb = await setup_tb(dut)
    level = level_scale()
    rng = tb.rng
    lengths = GATE_LENGTHS if level == "gate" else list(range(1, 36))
    offsets = range(min(4, tb.g.abpb))

    # 1. NQ1 sweep
    for k in offsets:
        for n, beats in enumerate(lengths):
            addr = tb.legal_addr(beats - 1, k, near_end=(n % 2 == 0))
            await tb.write(addr, beats - 1, txn_id=rng.randrange(1 << IW))
    await tb.drain()
    diff1 = tb.image_diff()

    # 2. AxLEN 0 and 255
    for n in range(4 if level == "gate" else 12):
        await tb.write(tb.legal_addr(0, rng.randrange(min(4, tb.g.abpb)), near_end=n % 2 == 0),
                       0, txn_id=n % (1 << IW))
        await tb.write(tb.legal_addr(255, rng.randrange(min(4, tb.g.abpb)), near_end=n % 2 == 1),
                       255, txn_id=(n + 5) % (1 << IW))

    # 3. narrow sizes, through the pack
    full = tb.g.beat.bit_length() - 1
    for n in range(8 if level == "gate" else 40):
        size = n % full
        nb = 1 << size
        length = rng.choice([0, 1, 3, 7, rng.randint(0, 40)])
        addr = tb.legal_addr((length + 1) * nb // tb.g.beat + 1, 0, near_end=n % 2 == 0)
        addr += rng.randrange(tb.g.beat) & ~(nb - 1)
        await tb.write(addr, length, size=size, txn_id=rng.randrange(1 << IW))

    # 4. FIXED / WRAP SLVERR, alone and behind same-id good writes
    for n in range(4 if level == "gate" else 12):
        burst = FIXED if n % 2 == 0 else WRAP
        length = rng.choice([1, 3, 7, 15]) if burst == WRAP else rng.randint(0, 7)
        span = (length + 1) * tb.g.beat
        addr = (tb.legal_addr(length, 0, near_end=False) // span) * span
        idv = rng.randrange(1 << IW)
        # long same-id writes ahead of the error, so their Bs are still owed
        # when the error AW's W has drained
        good = [cocotb.start_soon(tb.write(tb.legal_addr(63, 1, near_end=True), 63,
                                           txn_id=idv)) for _ in range(3)]
        err = cocotb.start_soon(tb.write(addr, length, burst=burst, txn_id=idv))
        for t in good + [err]:
            await t
        await tb.write(tb.legal_addr(5, 2, near_end=True), 5, txn_id=idv)

    # 5. concurrent multi-id writes (distinct regions per round: a same-address
    #    race between ids has no defined winner)
    rounds = {"gate": 6, "func": 25, "full": 80}[level]
    for _ in range(rounds):
        tasks, used = [], []
        for _j in range(rng.randint(2, 6)):
            beats = rng.choice([1, 2, 3, 5, 8, 9, 16, 33, rng.randint(1, 64), 256])
            for _try in range(50):
                addr = tb.legal_addr(beats - 1, rng.randrange(min(4, tb.g.abpb)),
                                     near_end=rng.random() < 0.5)
                lo, hi = addr - tb.g.burst_bytes, addr + beats * tb.g.beat + tb.g.burst_bytes
                if all(hi <= a or lo >= b for a, b in used):
                    used.append((lo, hi))
                    break
            else:
                continue
            tasks.append(cocotb.start_soon(tb.write(addr, beats - 1,
                                                    txn_id=rng.randrange(1 << IW))))
        for t in tasks:
            await t

    await tb.drain()
    diff = tb.image_diff()
    tb.finish()
    tb.log.info(f"geom {os.environ['REC_GEOM']} map {os.environ['REC_MAP']} profile "
                f"{tb.profile}: coverage {tb.cov}; {tb.wd_checked} W beats checked; "
                f"image diff after sweep {diff1}, at end {diff}; {len(tb.errors)} errors")
    for e in tb.errors[:12]:
        tb.log.error(e)
    assert not tb.errors, f"{len(tb.errors)} errors (first: {tb.errors[0]})"
    assert diff1 == 0 and diff == 0, "DRAM image differs from what the host wrote"
    assert tb.cov["wrec"] > 0 and tb.cov["multi"] > 0, "no page-split write was exercised"
    if tb.g.abpb > 1:
        assert tb.cov["skip"] > 0 and tb.cov["keep"] > 0, "no partial-burst padding exercised"
    assert tb.cov["slverr_b"] > 0, "no FIXED / WRAP SLVERR write exercised"
    assert tb.cov["len0"] > 0 and tb.cov["len255"] > 0 and tb.cov["narrow"] > 0
    if tb.profile != "backtoback":
        assert tb.cov["bpress"] > 0, "the record / padded-W outputs were never back-pressured"


@pytest.mark.parametrize("geom, mapname, profile", rec_intake_cells())
def test_mc_rec_wr_intake(request, geom, mapname, profile):
    run_rec_intake_cell(get_paths({}), request, "cocotb_test_rec_wr_intake",
                        geom, mapname, profile)
