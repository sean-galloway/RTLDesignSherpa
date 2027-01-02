#!/usr/bin/env python3
"""Check a DDR4 command log against the JEDEC constraints (memory-controllers MC-066).

The plane's `cmd_log` (char_model ModelConfig.cmd_log) writes one line per ACT / column / PRE it issues:
    <physical CK> <CK the device was told> <command> <channel> <rank> <bank group> <bank> <row> <column>
For a lane command the two clocks differ (the device is told the slot tick, the command goes out one tick later).
This is a second implementation of the constraints, written from JESD79-4 and the timing dict of the resolved preset,
not from the device class under test: tRRD_S/L, tFAW, tCCD_S/L, tRCD, tRAS, tRP, tRTP, tWR, the write-to-read and
read-to-write turnarounds, and the ACT behind an auto-precharge. `check(log, timings, clock)` returns the violations
as (constraint, earlier line, later line, needed, got); clock = "phys" or "dev".

  ddr4_cmd_check.py <log> <timing preset> [org preset]       prints the violation count per constraint
"""
import sys
from collections import defaultdict
from typing import Dict, List, Tuple

COLS = ("RD", "WR", "RDA", "WRA")


def parse(path: str) -> List[Tuple[int, int, str, tuple]]:
    out = []
    with open(path) as f:
        for ln in f:
            p = ln.split()
            if len(p) < 9:
                continue
            out.append((int(p[0]), int(p[1]), p[2], tuple(int(x) for x in p[3:9])))   # ch, rank, bg, bank, row, col
    return out


def check(log: List[Tuple[int, int, str, tuple]], t: Dict[str, int], clock: str = "phys") -> List[tuple]:
    ci = {"phys": 0, "dev": 1}[clock]
    bad: List[tuple] = []

    def need(name, a, b, gap):
        got = b[ci] - a[ci]
        if got < gap:
            bad.append((name, a, b, gap, got))

    acts: List[tuple] = []          # (phys, dev, cmd, addr) of every ACT
    last_col = None
    last_act_bank: Dict[tuple, tuple] = {}
    last_col_bank: Dict[tuple, tuple] = {}
    last_pre_bank: Dict[tuple, tuple] = {}
    wr_end: List[tuple] = []
    for cmd in log:
        _, _, name, a = cmd
        ch, rk, bg, bk, row, col = a
        bank = (rk, bg, bk)
        if name == "ACT":
            for prev in acts[-3:] if len(acts) >= 3 else acts:
                same = prev[3][2] == bg and prev[3][1] == rk
                need("tRRD_L" if same else "tRRD_S", prev, cmd, t["nRRDL"] if same else t["nRRDS"])
            if len(acts) >= 4:
                need("tFAW", acts[-4], cmd, t["nFAW"])
            if bank in last_pre_bank:
                need("tRP", last_pre_bank[bank], cmd, t["nRP"])
            if bank in last_col_bank:
                c = last_col_bank[bank]
                if c[2] == "RDA":
                    need("tRTP+tRP (RDA)", c, cmd, t["nRTP"] + t["nRP"])
                elif c[2] == "WRA":
                    need("WL+BL+tWR+tRP (WRA)", c, cmd, t["nCWL"] + t["nBL"] + t["nWR"] + t["nRP"])
            if bank in last_act_bank:
                need("tRC", last_act_bank[bank], cmd, t["nRC"])
            acts.append(cmd)
            last_act_bank[bank] = cmd
        elif name in COLS:
            if bank in last_act_bank:
                need("tRCD", last_act_bank[bank], cmd, t["nRCD"])
            if last_col is not None:
                p = last_col
                same = p[3][2] == bg and p[3][1] == rk
                pw, nw = p[2] in ("WR", "WRA"), name in ("WR", "WRA")
                if pw == nw:
                    need("tCCD_L" if same else "tCCD_S", p, cmd, t["nCCDL"] if same else t["nCCDS"])
                elif pw and not nw:
                    need("WR->RD tWTR_L" if same else "WR->RD tWTR_S", p, cmd,
                         t["nCWL"] + t["nBL"] + (t["nWTRL"] if same else t["nWTRS"]))
                else:
                    need("RD->WR", p, cmd, t["nCL"] + t["nBL"] + 2 - t["nCWL"])
            last_col = cmd
            last_col_bank[bank] = cmd
        elif name == "PREpb":
            if bank in last_act_bank:
                need("tRAS", last_act_bank[bank], cmd, t["nRAS"])
            if bank in last_col_bank:
                c = last_col_bank[bank]
                if c[2] in ("RD", "RDA"):
                    need("tRTP", c, cmd, t["nRTP"])
                elif c[2] in ("WR", "WRA"):
                    need("WL+BL+tWR", c, cmd, t["nCWL"] + t["nBL"] + t["nWR"])
            last_pre_bank[bank] = cmd
    return bad


def timings_of(timing_preset: str, org_preset: str = "DDR4_4Gb_x8_w32") -> Dict[str, int]:
    import ramulator  # the vendor build, on sys.path
    return ramulator.dram.DDR4_X32(org_preset=org_preset, timing_preset=timing_preset).resolve()[1]


def summarize(bad: List[tuple]) -> Dict[str, int]:
    out: Dict[str, int] = defaultdict(int)
    for b in bad:
        out[b[0]] += 1
    return dict(out)


if __name__ == "__main__":
    log = parse(sys.argv[1])
    tm = timings_of(sys.argv[2], *(sys.argv[3:4]))
    for clock in ("dev", "phys"):
        print(clock, len(log), "commands,", summarize(check(log, tm, clock)) or "no violations")
