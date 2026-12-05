# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
"""k7ddrphy leveling for gabbro on the Genesys 2, driven from the host.

LiteDRAM's BIOS calibrates its own k7ddrphy at every boot (liblitedram
sdram.c: write leveling, write-latency calibration, write DQ-DQS training,
read leveling). gabbro has no BIOS: the PHY's calibration CSRs reach the host
through harness_csr's PHY_CSR_* indirection, and THIS module does the job.

It is pumice's a7ddrphy flow (NexysA7/mem-ctrl-ip-ddr2/build-perf/host:
pumice_master.A7Leveling, host_train_per_lane.py) carried to the K7: the same
dly_sel-bracketed strobes, the same per-byte-lane (bitslip x IDELAY tap) search
judged by the read engine on a phase-distinct (address-hash) pattern, with
what the K7 adds:

  * 4 byte lanes on the 32-bit bus (dly_sel[3:0], m0..m3 as LiteDRAM names them)
  * ODELAYs on CK/cmd (cdly), DQ (wdly_dq) and DQS (wdly_dqs), and a write
    bitslip (wdly_dq_bitslip) that moves a lane's DQ and DQS together by
    half-tCK steps -- LiteDRAM's "write latency calibration" axis.

PASS/FAIL IS THE READ ENGINE'S beats_mismatched AND ITS ERROR FLAGS, NEVER THE
CRC: the chargen read CRC reports a match while beats mismatch
(memory-controllers ISSUE-011; the very first gabbro board smoke showed it, 64
of 64 beats wrong with crc "match").

PER-LANE SCORING. The engine counts mismatched beats over the whole bus and
the popcount of mismatched bits (RD_GENn_ERR_BITS) -- neither per lane. So a
lane is judged with the other three HELD at a point that already reads clean:
the bus totals then belong to the swept lane alone (host_train_per_lane.py's
refine step). The joint stage finds that point first, all lanes moving
together; LiteDRAM's own BIOS log for this board (results/litedram_bios_*.log)
puts every lane on one read bitslip and one write bitslip, so a joint point is
expected to exist.

BITSLIP COUNTING follows LiteDRAM's BIOS: "b02" is two increments after a
bitslip reset. The PHY's BitSlip resets to 7 (k7ddrphy.v: `<= 3'd7`), which is
also its power-up value, so "0" is both the reset and the as-programmed state.
Every knob is inc/rst only with no readback; this module tracks the absolute
value per lane and resets before going backwards.

Discipline carried over from pumice (all learned on silicon):
  * every per-lane strobe is dly_sel-bracketed: the PHY gates rdly/wdly and
    bitslip strobes by dly_sel, so an unbracketed pulse is a silent no-op;
  * the PHY's `rst` CSR is never pulsed after init (it resets the serdes under
    a live DFI link); paths are reset with their own *_rst strobes;
  * a read that never completes is a FAIL, never a zero-mismatch pass.
"""
from __future__ import annotations

import csv
import json
import os
import time
from dataclasses import asdict, dataclass, field
from typing import Callable, Dict, Iterable, List, Optional, Sequence, Tuple

from gabbro_char import ENGINE_POLLS, GabbroCharDriver  # noqa: F401 (path setup)
from gabbro_device import _REPO, k7ddrphy_alignment

#: The generated PHY's own CSR map (gen_k7ddrphy.py), shared with scoria. The
#: knobs are resolved BY NAME from it, never by hardcoded word index.
K7_CSR_MAP = os.path.join(
    _REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/build-scoria",
    "rtl/generated/k7ddrphy_csr_map.txt")

N_LANES = 4          # 32-bit DQ, one DQS per byte (2 x MT41J256M16)
N_BITSLIPS = 8       # ISERDES/OSERDES bitslip range (mod 8, half-tCK steps)
N_TAPS = 32          # IDELAYE2 / ODELAYE2 5-bit tap
ALL_LANES = (1 << N_LANES) - 1

#: Read-engine pattern: address hash, so every beat and every lane is distinct
#: and a slipped lane cannot read back an aliased-but-equal word.
LEVEL_SEED = 0x1234_5678


def parse_csr_map(path: str = K7_CSR_MAP) -> Dict[str, int]:
    """name -> CSR word index, from gen_k7ddrphy.py's map file."""
    words: Dict[str, int] = {}
    with open(path) as f:
        for line in f:
            # every line is '#'-prefixed; data rows are "# word byte_off name ..."
            parts = line.lstrip("#").split()
            if len(parts) >= 3 and parts[0].isdigit():
                words[parts[2]] = int(parts[0])
    required = ("dly_sel", "half_sys8x_taps", "cdly_rst", "cdly_inc",
                "rdly_dq_rst", "rdly_dq_inc", "rdly_dq_bitslip_rst",
                "rdly_dq_bitslip", "wdly_dq_rst", "wdly_dq_inc",
                "wdly_dqs_rst", "wdly_dqs_inc", "wdly_dq_bitslip_rst",
                "wdly_dq_bitslip", "rdphase", "wrphase")
    missing = [n for n in required if n not in words]
    if missing:
        raise RuntimeError(f"{path}: k7ddrphy CSR map lacks {missing}")
    return words


def lane_mask(lanes: Iterable[int]) -> int:
    m = 0
    for ln in lanes:
        m |= 1 << ln
    return m


def longest_run(vals: Sequence[int]) -> Tuple[int, int]:
    """(first, last) of the longest run of consecutive integers in `vals`."""
    vals = sorted(vals)
    best = cur = (vals[0], vals[0])
    for v in vals[1:]:
        cur = (cur[0], v) if v == cur[1] + 1 else (v, v)
        if cur[1] - cur[0] > best[1] - best[0]:
            best = cur
    return best


# =============================================================================
# The PHY's calibration knobs, with per-lane state tracking
# =============================================================================
@dataclass
class K7PhyState:
    """Absolute knob values. Bitslips count increments after a reset
    (LiteDRAM's b00..b07); wdly_dqs counts increments ABOVE its reset load,
    which is half_sys8x_taps (a quarter tCK, the DQ-to-DQS 90 degrees)."""
    cdly: int = 0
    rd_bitslip: List[int] = field(default_factory=lambda: [0] * N_LANES)
    rd_tap: List[int] = field(default_factory=lambda: [0] * N_LANES)
    wr_bitslip: List[int] = field(default_factory=lambda: [0] * N_LANES)
    wdly_dq: List[int] = field(default_factory=lambda: [0] * N_LANES)
    wdly_dqs: List[int] = field(default_factory=lambda: [0] * N_LANES)

    def copy(self) -> "K7PhyState":
        return K7PhyState(**json.loads(json.dumps(asdict(self))))


class K7Phy:
    """k7ddrphy calibration CSRs through harness_csr PHY_CSR_{ADDR,WDATA,CTRL}.

    The PHY powers up (and comes out of the bitstream) with every tap at its
    reset value and every bitslip at its reset value, which is what a fresh
    K7PhyState describes. Call reset_all() when the history is unknown -- a
    previous host run leaves the knobs wherever it left them.
    """

    def __init__(self, drv: GabbroCharDriver, csr_map: str = K7_CSR_MAP):
        self.drv = drv
        self.words = parse_csr_map(csr_map)
        self.state = K7PhyState()
        self._addr: Optional[int] = None      # PHY_CSR_ADDR shadow
        self._wdata: Optional[int] = None     # PHY_CSR_WDATA shadow
        self._dly_sel: Optional[int] = None

    # ---- raw indirection (shadowed: a strobe costs two UART writes) --------
    def poke(self, name: str, val: int = 1) -> None:
        w = self.words[name]
        if self._addr != w:
            self.drv.regs.write_word("PHY_CSR_ADDR", w)
            self._addr = w
        if self._wdata != val:
            self.drv.regs.write_word("PHY_CSR_WDATA", val)
            self._wdata = val
        self.drv.regs.write("PHY_CSR_CTRL", pulse=1)

    def peek(self, name: str) -> int:
        w = self.words[name]
        if self._addr != w:
            self.drv.regs.write_word("PHY_CSR_ADDR", w)
            self._addr = w
        return self.drv.regs.read("PHY_CSR_RDATA")

    def _select(self, mask: int) -> None:
        if self._dly_sel != mask:
            self.poke("dly_sel", mask)
            self._dly_sel = mask

    def strobe(self, name: str, mask: int, times: int = 1) -> None:
        """Pulse a per-lane knob `times` times with dly_sel = mask."""
        if times <= 0:
            return
        self._select(mask)
        for _ in range(times):
            self.poke(name, 1)

    def deselect(self) -> None:
        self._select(0)

    # ---- identity of the PHY build ----------------------------------------
    def check_build(self, rd_phase: int, wr_phase: int) -> Dict[str, int]:
        got = {"half_sys8x_taps": self.peek("half_sys8x_taps"),
               "rdphase": self.peek("rdphase"), "wrphase": self.peek("wrphase")}
        if (got["rdphase"], got["wrphase"]) != (rd_phase, wr_phase):
            raise RuntimeError(f"k7ddrphy rdphase/wrphase {got} != the derived "
                               f"alignment {rd_phase}/{wr_phase}")
        return got

    # ---- resets ------------------------------------------------------------
    def reset_all(self) -> None:
        """Every knob to its reset value, by the per-path *_rst strobes."""
        self.poke("cdly_rst", 1)
        for name in ("rdly_dq_rst", "rdly_dq_bitslip_rst", "wdly_dq_rst",
                     "wdly_dqs_rst", "wdly_dq_bitslip_rst"):
            self.strobe(name, ALL_LANES)
        self.deselect()
        self.state = K7PhyState()

    # ---- absolute setters (per lane, grouped when lanes share a value) ----
    def _set_tap(self, attr: str, rst: str, inc: str,
                 lanes: Iterable[int], value: int) -> None:
        if not 0 <= value < N_TAPS:
            raise ValueError(f"{attr} {value} outside 0..{N_TAPS - 1}")
        cur = getattr(self.state, attr)
        lanes = list(lanes)
        low = [ln for ln in lanes if cur[ln] > value]
        if low:
            self.strobe(rst, lane_mask(low))
            for ln in low:
                cur[ln] = 0
        for steps in sorted({value - cur[ln] for ln in lanes}):
            group = [ln for ln in lanes if value - cur[ln] == steps]
            self.strobe(inc, lane_mask(group), steps)
            for ln in group:
                cur[ln] = value

    def _set_bitslip(self, attr: str, inc: str, lanes: Iterable[int],
                     value: int) -> None:
        value %= N_BITSLIPS
        cur = getattr(self.state, attr)
        lanes = list(lanes)
        for steps in sorted({(value - cur[ln]) % N_BITSLIPS for ln in lanes}):
            group = [ln for ln in lanes
                     if (value - cur[ln]) % N_BITSLIPS == steps]
            self.strobe(inc, lane_mask(group), steps)
            for ln in group:
                cur[ln] = value

    def set_rd_tap(self, lanes: Iterable[int], v: int) -> None:
        self._set_tap("rd_tap", "rdly_dq_rst", "rdly_dq_inc", lanes, v)

    def set_wdly_dq(self, lanes: Iterable[int], v: int) -> None:
        self._set_tap("wdly_dq", "wdly_dq_rst", "wdly_dq_inc", lanes, v)

    def set_wdly_dqs(self, lanes: Iterable[int], v: int) -> None:
        """Increments ABOVE the reset load (half_sys8x_taps); the sum must
        stay inside the 32-tap ODELAY, the caller's responsibility."""
        self._set_tap("wdly_dqs", "wdly_dqs_rst", "wdly_dqs_inc", lanes, v)

    def set_rd_bitslip(self, lanes: Iterable[int], v: int) -> None:
        self._set_bitslip("rd_bitslip", "rdly_dq_bitslip", lanes, v)

    def set_wr_bitslip(self, lanes: Iterable[int], v: int) -> None:
        self._set_bitslip("wr_bitslip", "wdly_dq_bitslip", lanes, v)

    def set_cdly(self, v: int) -> None:
        if not 0 <= v < N_TAPS:
            raise ValueError(f"cdly {v} outside 0..{N_TAPS - 1}")
        if v < self.state.cdly:
            self.poke("cdly_rst", 1)
            self.state.cdly = 0
        for _ in range(v - self.state.cdly):
            self.poke("cdly_inc", 1)
        self.state.cdly = v

    def apply(self, st: K7PhyState) -> None:
        """Reset everything, then move to `st` (robust to unknown history)."""
        self.reset_all()
        self.set_cdly(st.cdly)
        for ln in range(N_LANES):
            self.set_wr_bitslip([ln], st.wr_bitslip[ln])
            self.set_wdly_dq([ln], st.wdly_dq[ln])
            self.set_wdly_dqs([ln], st.wdly_dqs[ln])
            self.set_rd_bitslip([ln], st.rd_bitslip[ln])
            self.set_rd_tap([ln], st.rd_tap[ln])
        self.deselect()


# =============================================================================
# One read-back measurement
# =============================================================================
@dataclass
class ReadScore:
    done: bool
    beats: int                # beats the engine was asked to read
    beats_mismatched: int
    err_bits: int
    data_error: bool
    rresp_error: bool
    stray_beat_error: bool

    @property
    def clean(self) -> bool:
        return (self.done and self.beats_mismatched == 0 and self.err_bits == 0
                and not (self.data_error or self.rresp_error
                         or self.stray_beat_error))

    @property
    def cost(self) -> int:
        """Ordering key: a hang is worse than any count."""
        return self.err_bits if self.done else 1 << 40


class PatternEngine:
    """Generator 0 writes an address-hash pattern once; reads re-run against it.

    The read generator is staged once; every probe is one GO plus the result
    reads, so a probe costs ~6 UART transactions. The writer runs again only
    when a WRITE-side knob moved (write bitslip, wdly, cdly).
    """

    def __init__(self, drv: GabbroCharDriver, *, base: int = 0x0,
                 burst_len: int = 8, txns: int = 8, seed: int = LEVEL_SEED,
                 polls: int = 200, errbits_accumulate: bool = False):
        self.drv = drv
        # True only for a bitstream built before memory-controllers ISSUE-011
        # was fixed (2026-12-05), whose RD_GENn_ERR_BITS never cleared on a
        # restart; see read().
        self.errbits_accumulate = errbits_accumulate
        self.base = base
        self.blen = burst_len
        self.txns = txns
        self.seed = seed
        self.polls = polls
        bb = drv.axi_beat_bytes()
        self.common = dict(start_addr=base, burst_len=burst_len, txn_count=txns,
                           stride_0=burst_len * bb, lfsr_seed=seed,
                           axi_size=bb.bit_length() - 1, data_mode=True,
                           hash_seed0=seed, gen=0)
        self.drv.program_rd_engine(**self.common)
        self.writes = 0
        self.reads = 0

    def _wait(self, idx: int) -> bool:
        for _ in range(self.polls):
            if self.drv.gen_done()[idx] & 0x1:
                return True
        return False

    def write(self) -> bool:
        self.drv.program_wr_engine(**self.common)
        self.drv.go(wr_mask=0x1)
        self.writes += 1
        return self._wait(0)

    def read(self) -> ReadScore:
        c = self.drv.chargen
        # A start clears ERR_BITS, so after the run it IS the run's bit count
        # (memory-controllers ISSUE-011 fix, 2026-12-05). A bitstream built
        # before that fix never cleared it (the unconditional accumulate
        # overrode the cfg_start clear; results/host_level_run1_errbits_
        # accumulating.log): pass errbits_accumulate=True (host_level.py
        # --errbits-accumulate) and the run's count is the delta across it.
        # A register already saturated cannot be differenced: report it as
        # all-bad unless the beat count says the run was clean.
        before = c.read("RD_GEN0_ERR_BITS") if self.errbits_accumulate else 0
        self.drv.go(rd_mask=0x1)
        self.reads += 1
        done = self._wait(1)
        st = c.read("RD_GEN0_STATUS")
        mism = c.read("RD_GEN0_BEATS_MISM")
        after = c.read("RD_GEN0_ERR_BITS")
        if before == 0xFFFF_FFFF:
            err_bits = 0 if mism == 0 else 0xFFFF_FFFF
        else:
            err_bits = after - before
        return ReadScore(
            done=done, beats=self.blen * self.txns,
            beats_mismatched=mism,
            err_bits=err_bits,
            data_error=bool(c.field("RD_GEN0_STATUS", "data_error", st)),
            rresp_error=bool(c.field("RD_GEN0_STATUS", "rresp_error", st)),
            stray_beat_error=bool(
                c.field("RD_GEN0_STATUS", "stray_beat_error", st)))


# =============================================================================
# Results
# =============================================================================
@dataclass
class LaneResult:
    wr_bitslip: int = -1
    rd_bitslip: int = -1
    rd_tap: int = -1
    rd_window: Tuple[int, int] = (-1, -1)
    wdly_dq: int = 0
    wdly_dq_window: Tuple[int, int] = (-1, -1)


@dataclass
class K7LevelingResult:
    ok: bool = False
    clk_hz: int = 0
    half_sys8x_taps: int = 0
    cdly: int = 0
    lanes: List[LaneResult] = field(
        default_factory=lambda: [LaneResult() for _ in range(N_LANES)])
    joint: Dict[str, object] = field(default_factory=dict)
    verify: Dict[str, object] = field(default_factory=dict)
    notes: List[str] = field(default_factory=list)
    probes: int = 0
    seconds: float = 0.0

    def state(self) -> K7PhyState:
        st = K7PhyState(cdly=self.cdly)
        for ln, r in enumerate(self.lanes):
            st.wr_bitslip[ln] = max(r.wr_bitslip, 0)
            st.rd_bitslip[ln] = max(r.rd_bitslip, 0)
            st.rd_tap[ln] = max(r.rd_tap, 0)
            st.wdly_dq[ln] = r.wdly_dq
        return st

    def save(self, path: str) -> None:
        os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
        with open(path, "w") as f:
            json.dump(asdict(self), f, indent=2)


def load_result(path: str) -> K7LevelingResult:
    with open(path) as f:
        d = json.load(f)
    d["lanes"] = [LaneResult(**{k: tuple(v) if isinstance(v, list) else v
                                for k, v in ln.items()}) for ln in d["lanes"]]
    return K7LevelingResult(**d)


# =============================================================================
# The leveling flow
# =============================================================================
class K7Leveling:
    """Joint search, then per-lane read eyes, then per-lane write DQ windows.

    Stage 1 (joint, LiteDRAM's write-latency calibration + read leveling with
    all lanes together): for each write bitslip in `wr_bitslips` (whole-tCK
    steps, as LiteDRAM scans them) write the pattern, then sweep read bitslip
    0..7 x read tap 0..31 (step `coarse_step`). Clean points are recorded.
    Stage 2 (per lane read eye): at the best joint point, each lane's read
    bitslip x 32 taps with the other three held -- the window and its centre.
    Stage 3 (per lane write DQ, LiteDRAM's write DQ-DQS training): each lane's
    wdly_dq 0..31 with the read side centred; centre the passing window.
    Stage 4: verify at the result with a longer pattern.
    """

    def __init__(self, drv: GabbroCharDriver, *, cdly: int,
                 wr_bitslips: Sequence[int] = (0, 2, 4, 6),
                 coarse_step: int = 2, burst_len: int = 8, txns: int = 8,
                 csv_dir: Optional[str] = None,
                 log: Callable[[str], None] = print,
                 errbits_accumulate: bool = False):
        self.drv = drv
        self.errbits_accumulate = errbits_accumulate   # see PatternEngine
        self.phy = K7Phy(drv)
        self.cdly = cdly
        self.wr_bitslips = list(wr_bitslips)
        self.step = coarse_step
        self.blen = burst_len
        self.txns = txns
        self.csv_dir = csv_dir
        self.log = log
        self.rows: List[Dict[str, object]] = []
        self.eng: Optional[PatternEngine] = None

    # ---- controller bring-up (soft reset re-runs init; the PHY survives) --
    def bring_up(self) -> Dict[str, object]:
        d = self.drv
        d.check_build_id()
        d.soft_reset()
        ident = d.ctrl.check_identity()
        polls = d.wait_init()
        a = k7ddrphy_alignment(d.clk_hz())
        d.program_alignment(a)
        decode = d.ctrl.check_mode_decode(a)
        d.sync_gen_config()
        phy = self.phy.check_build(a.rd_phase, a.wr_phase)
        return {"ident": ident, "init_polls": polls, "mode_decode": decode,
                "phy": phy, "clk_hz": d.clk_hz()}

    # ---- measurement -------------------------------------------------------
    def _probe(self, stage: str) -> ReadScore:
        s = self.eng.read()
        st = self.phy.state
        self.rows.append({
            "stage": stage, "cdly": st.cdly,
            **{f"wbs{ln}": st.wr_bitslip[ln] for ln in range(N_LANES)},
            **{f"wdq{ln}": st.wdly_dq[ln] for ln in range(N_LANES)},
            **{f"rbs{ln}": st.rd_bitslip[ln] for ln in range(N_LANES)},
            **{f"tap{ln}": st.rd_tap[ln] for ln in range(N_LANES)},
            "done": int(s.done), "beats_mism": s.beats_mismatched,
            "err_bits": s.err_bits, "data_error": int(s.data_error)})
        return s

    def _rewrite(self) -> None:
        if not self.eng.write():
            raise RuntimeError("pattern write did not complete: the write path "
                               "hangs, which no PHY knob explains")

    # ---- stage 1 -----------------------------------------------------------
    def joint_search(self) -> List[Tuple[int, int, int, ReadScore]]:
        lanes = range(N_LANES)
        taps = list(range(0, N_TAPS, self.step))
        clean: List[Tuple[int, int, int, ReadScore]] = []
        best: Optional[Tuple[int, int, int, ReadScore]] = None
        total = len(self.wr_bitslips) * N_BITSLIPS * len(taps)
        n = 0
        for wbs in self.wr_bitslips:
            self.phy.set_wr_bitslip(lanes, wbs)
            self._rewrite()
            for rbs in range(N_BITSLIPS):
                self.phy.set_rd_bitslip(lanes, rbs)
                row = []
                for tap in taps:
                    self.phy.set_rd_tap(lanes, tap)
                    s = self._probe("joint")
                    n += 1
                    row.append("1" if s.clean else ("x" if not s.done else "0"))
                    if s.clean:
                        clean.append((wbs, rbs, tap, s))
                    if best is None or s.cost < best[3].cost:
                        best = (wbs, rbs, tap, s)
                self.log(f"[joint {n:4d}/{total}] wb{wbs} rb{rbs}: |{''.join(row)}| "
                         f"min err_bits {min(r['err_bits'] for r in self.rows[-len(taps):])}")
        if best is not None:
            self.log(f"[joint] best wb{best[0]} rb{best[1]} tap {best[2]}: "
                     f"{best[3].beats_mismatched}/{best[3].beats} beats, "
                     f"{best[3].err_bits} bits")
        self._joint_best = best
        return clean

    @staticmethod
    def pick_joint(clean) -> Tuple[int, int, int]:
        """The (wbs, rbs) with the widest clean tap run; its centre tap."""
        groups: Dict[Tuple[int, int], List[int]] = {}
        for wbs, rbs, tap, _ in clean:
            groups.setdefault((wbs, rbs), []).append(tap)
        best = None
        for key, taps in groups.items():
            lo, hi = longest_run_step(taps)
            if best is None or hi - lo > best[2][1] - best[2][0]:
                best = (key[0], key[1], (lo, hi))
        wbs, rbs, (lo, hi) = best
        return wbs, rbs, (lo + hi) // 2

    # ---- stage 2 -----------------------------------------------------------
    def lane_read_eye(self, ln: int, rbs_candidates: Sequence[int]
                      ) -> Tuple[int, Tuple[int, int]]:
        """The swept lane's best (bitslip, window); the others are held."""
        best = None
        for rbs in rbs_candidates:
            self.phy.set_rd_bitslip([ln], rbs)
            passing = []
            for tap in range(N_TAPS):
                self.phy.set_rd_tap([ln], tap)
                if self._probe(f"rd_eye_m{ln}").clean:
                    passing.append(tap)
            if passing:
                lo, hi = longest_run(passing)
                self.log(f"[rd m{ln}] b{rbs:02d}: taps {lo}..{hi} "
                         f"(width {hi - lo + 1}, {len(passing)} passing)")
                if best is None or hi - lo > best[1][1] - best[1][0]:
                    best = (rbs, (lo, hi))
            else:
                self.log(f"[rd m{ln}] b{rbs:02d}: no passing tap")
        if best is None:
            raise RuntimeError(f"lane m{ln}: no read window with the other "
                               f"lanes held clean")
        return best

    # ---- stage 3 -----------------------------------------------------------
    def lane_write_dq(self, ln: int) -> Tuple[int, int]:
        passing = []
        for v in range(N_TAPS):
            self.phy.set_wdly_dq([ln], v)
            self._rewrite()
            if self._probe(f"wdq_m{ln}").clean:
                passing.append(v)
        if not passing:
            raise RuntimeError(f"lane m{ln}: no write DQ delay reads back clean")
        return longest_run(passing)

    # ---- top level ---------------------------------------------------------
    def run(self, *, refine_write: bool = True, verify_txns: int = 256
            ) -> K7LevelingResult:
        t0 = time.time()
        res = K7LevelingResult(cdly=self.cdly)
        up = self.bring_up()
        res.clk_hz = up["clk_hz"]
        res.half_sys8x_taps = up["phy"]["half_sys8x_taps"]
        self.log(f"[level] init after {up['init_polls']} polls, MR decode "
                 f"{up['mode_decode']}, PHY {up['phy']}")
        self.phy.reset_all()
        self.phy.set_cdly(self.cdly)
        self.eng = PatternEngine(self.drv, burst_len=self.blen, txns=self.txns,
                                 errbits_accumulate=self.errbits_accumulate)

        clean = self.joint_search()
        res.joint = {"clean_points": len(clean),
                     "best": None if self._joint_best is None else {
                         "wr_bitslip": self._joint_best[0],
                         "rd_bitslip": self._joint_best[1],
                         "rd_tap": self._joint_best[2],
                         "beats_mismatched": self._joint_best[3].beats_mismatched,
                         "err_bits": self._joint_best[3].err_bits}}
        if not clean:
            res.notes.append("no joint point reads clean at this cdly")
            return self._finish(res, t0)
        wbs, rbs, tap = self.pick_joint(clean)
        res.joint.update(pick={"wr_bitslip": wbs, "rd_bitslip": rbs, "rd_tap": tap})
        self.log(f"[joint] pick wb{wbs} rb{rbs} tap {tap} "
                 f"({len(clean)} clean points)")
        lanes = range(N_LANES)
        self.phy.set_wr_bitslip(lanes, wbs)
        self._rewrite()
        self.phy.set_rd_bitslip(lanes, rbs)
        self.phy.set_rd_tap(lanes, tap)

        # stage 2: per-lane read eye at the joint bitslip and its neighbour,
        # others held at the joint point (clean, so the totals are the lane's)
        for ln in lanes:
            r_bs, (lo, hi) = self.lane_read_eye(
                ln, sorted({rbs, (rbs + 1) % N_BITSLIPS}))
            centre = (lo + hi) // 2
            self.phy.set_rd_bitslip([ln], r_bs)
            self.phy.set_rd_tap([ln], centre)
            lr = res.lanes[ln]
            lr.wr_bitslip, lr.rd_bitslip = wbs, r_bs
            lr.rd_tap, lr.rd_window = centre, (lo, hi)

        # stage 3: per-lane write DQ window (DQS stays at its reset load)
        if refine_write:
            for ln in lanes:
                lo, hi = self.lane_write_dq(ln)
                centre = (lo + hi) // 2
                self.phy.set_wdly_dq([ln], centre)
                res.lanes[ln].wdly_dq = centre
                res.lanes[ln].wdly_dq_window = (lo, hi)
                self.log(f"[wr m{ln}] wdly_dq window {lo}..{hi} -> {centre}")
            self._rewrite()
        self.phy.deselect()

        # stage 4: verify with a longer run at the result
        res.verify = self.verify(verify_txns)
        res.ok = bool(res.verify["clean"])
        return self._finish(res, t0)

    def verify(self, txns: int) -> Dict[str, object]:
        eng = PatternEngine(self.drv, base=0x10_0000, burst_len=self.blen,
                            txns=txns, seed=LEVEL_SEED ^ 0xA5A5_5A5A,
                            polls=2000,
                            errbits_accumulate=self.errbits_accumulate)
        wrote = eng.write()
        s = eng.read()
        self.drv.program_rd_engine(**self.eng.common)   # restore the probe
        out = {"txns": txns, "beats": s.beats, "write_done": wrote,
               **asdict(s), "clean": bool(wrote and s.clean)}
        self.log(f"[verify] {txns} txns x {self.blen} beats: "
                 f"{s.beats_mismatched} beats mismatched, {s.err_bits} bits, "
                 f"errors data/rresp/stray {int(s.data_error)}/"
                 f"{int(s.rresp_error)}/{int(s.stray_beat_error)} -> "
                 f"{'CLEAN' if out['clean'] else 'FAIL'}")
        return out

    def _finish(self, res: K7LevelingResult, t0: float) -> K7LevelingResult:
        res.probes = len(self.rows)
        res.seconds = round(time.time() - t0, 1)
        if self.csv_dir:
            os.makedirs(self.csv_dir, exist_ok=True)
            path = os.path.join(self.csv_dir,
                                f"k7_leveling_scan_cdly{self.cdly}.csv")
            with open(path, "w", newline="") as f:
                w = csv.DictWriter(f, fieldnames=list(self.rows[0].keys()))
                w.writeheader()
                w.writerows(self.rows)
            res.notes.append(f"scan: {path}")
        return res


def longest_run_step(vals: Sequence[int]) -> Tuple[int, int]:
    """longest_run for a coarse grid: values `step` apart count as adjacent."""
    vals = sorted(vals)
    if len(vals) < 2:
        return vals[0], vals[0]
    step = min(b - a for a, b in zip(vals, vals[1:]))
    best = cur = (vals[0], vals[0])
    for v in vals[1:]:
        cur = (cur[0], v) if v == cur[1] + step else (v, v)
        if cur[1] - cur[0] > best[1] - best[0]:
            best = cur
    return best


def apply_result(drv: GabbroCharDriver, res: K7LevelingResult,
                 any_clock: bool = False) -> K7PhyState:
    """Program a saved leveling result into the PHY (reset-then-set).

    Refused when the result was levelled at another sys clock than the
    bitstream's BUILD_CLK_HZ (an 80 MHz result on a 100 MHz build): taps and
    bitslips are delays measured in that clock's periods and do not carry over.
    Re-level (host_level.py) or pass any_clock=True to force it. A result
    without a recorded clock (clk_hz 0) is applied as before."""
    hz = drv.clk_hz()
    if res.clk_hz and res.clk_hz != hz and not any_clock:
        raise RuntimeError(
            f"leveling result is for {res.clk_hz / 1e6:.2f} MHz, the bitstream "
            f"runs {hz / 1e6:.2f} MHz: re-level with host_level.py")
    phy = K7Phy(drv)
    st = res.state()
    phy.apply(st)
    return st
