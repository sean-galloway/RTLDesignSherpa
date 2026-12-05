#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
""" jet perf sweep - board-level performance analysis for the jet pair rig.

Analogous to the stream perf analysis: where stream's perf_profiler records
per-channel elapsed times and software post-processes them, this sweep
characterizes the jet MESI L1 pair on silicon from telemetry the board
already has:

  - MonBus tally bins (hit / miss / snoop / AXI read / AXI write) per run.
    harness CSR CTRL drives monbus_tally_axil directly (CTRL[0]=clear W1P,
    CTRL[1]=freeze level), so each run is a clean window: settle, freeze,
    read, clear. No before/after subtraction.
  - Injector acc/rsp counts + CRC-32s (integrity and determinism).
  - Tally first-event latch bank: re-armed by every tally_clear (the clear
    walk resets latch_fill), so any config with latch=True captures its own
    first four MonBus events with hardware (harness-clock) timestamps and full
    64-bit addresses.

The sweep matrix walks region size (working set vs the 32 KB cache
capacity), write mix, and sharing to expose the paths the fixed 4 KB smoke
never reaches: capacity/conflict misses, victim selection, dirty evictions
(AXI write monlite bin), and replacement under thrash.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from datetime import datetime, timezone

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                "..", "bin"))
import jet_env  # noqa: F401  (path setup before shared-layer imports)
sys.path.insert(0, os.path.join(jet_env.repo_root(), "bin"))

from jet_board import (JetDriver, build_jet_bridge, L2_MON_CLASSES,
                         build_default_profile, PROFILES, profile_bin_count, harness_probe,
                         open_jet_link, TALLY_CFGR_BASE, TALLY_CFGW_BASE)

SEED0 = 0x1234_5678
SEED1 = 0xDEAD_BEEF

# cfgr-aperture latch readback offsets used to be raw bridge reads; they are
# named registers in the regenerated tally_regs regmap (TASK-001 item 4).

_PROTO_NAMES = {0: "AXI", 1: "AXIS", 2: "APB", 3: "ARB",
                4: "CORE", 5: "WB", 6: "CXS"}
_CORE_EVENTS = {0x00: "hit", 0x01: "miss", 0x02: "snoop"}


def _decode_packet(words, ts):
    pkt = (words[3] << 96) | (words[2] << 64) | (words[1] << 32) | words[0]
    return {
        "pkt_type":  (pkt >> 124) & 0xF,
        "protocol":  _PROTO_NAMES.get((pkt >> 105) & 0xF, "?"),
        "event":     _CORE_EVENTS.get((pkt >> 97) & 0xFF,
                                      f"0x{(pkt >> 97) & 0xFF:02x}"),
        "agent":     f"0x{(pkt >> 72) & 0xFFFF:04x}",
        "unit":      (pkt >> 64) & 0xFF,
        "addr":      f"0x{pkt & 0xFFFFFFFFFFFFFFFF:016x}",
        "ts_cycles": ts,
    }


def _read_bins(driver, profile="jet"):
    """Every bin the profile fills (18 for jet, 26 for ref-onyx, 38 for
    ref-l2), then UNEXPECTED (bin N_PROFILE, by the driver's count regmap)."""
    tally = driver.bus["tally_cnt"]
    bins = [tally.read(f"COUNT{i}") for i in range(profile_bin_count(profile))]
    return bins, tally.read("UNEXPECTED")


def _latch_capture(driver):
    """Read back the first-event latch bank (assumes WATCH armed + filled).

    The latch readback words are named registers in the regenerated
    tally_regs regmap (formal/amber TASK-001 item 4); FILL says how many of
    the 16 slots hold events."""
    cfgw = driver.bus["tally_cfgw"]
    cfgr = driver.bus["tally_cfgr"]
    fill = cfgr.read("LATCH_STATUS") & 0xFFFF
    events = []
    for i in range(min(fill, 16)):
        cfgw.write("LATCH_SEL", SEL=i)
        words = [cfgr.read(n) for n in
                 ("LATCH_PKT0", "LATCH_PKT1", "LATCH_PKT2", "LATCH_PKT3")]
        ts = (cfgr.read("LATCH_TS_HI") << 32) | cfgr.read("LATCH_TS_LO")
        events.append(_decode_packet(words, ts))
    return {"fill": fill, "events": events}


CONFIGS = [
    # name,            mask,      base0,    base1,    we_mix, latch
    ("smoke4k_we64",   0x000FFF, 0x00000, 0x00000, 64, False),
    ("r4k_we0",        0x000FFF, 0x00000, 0x00000, 0, False),
    ("r4k_we255",      0x000FFF, 0x00000, 0x00000, 255, False),
    ("r1k_we64",       0x0003FF, 0x00000, 0x00000, 64, False),
    ("r64b_we64",      0x00003F, 0x00000, 0x00000, 64, False),
    ("r16k_we64",      0x003FFF, 0x00000, 0x00000, 64, False),
    ("r64k_we64",      0x00FFFF, 0x00000, 0x00000, 64, True),
    ("r64k_we255",     0x00FFFF, 0x00000, 0x00000, 255, False),
    ("r128k_we64",     0x01FFFF, 0x00000, 0x00000, 64, False),
    ("disjoint64k_we64", 0x00FFFF, 0x00000, 0x40000, 64, False),
    ("smoke4k_we64_repeat", 0x000FFF, 0x00000, 0x00000, 64, False),
]

# Configs run only when --configs names them, so the default sweep's cells
# keep the carried-in state earlier bins ran them from.
#
# hot16_we179, the hot set: both injectors on 16 lines -- 8 tags (address
# bits 15:13) x 2 sets (bit 6) of the 128-set, 4-way, 64 B geometry -- with
# ~70% writes (we_mix 179 of 256), so every miss evicts a dirty line and
# the peer's misses snoop lines sitting in write-back buffers: the pair
# rig's HotSetContention, the stimulus jet-prime BUG-002 and onyx BUG-001 /
# BUG-003 need.  The injector's address is base + (lfsr & mask), a bitwise
# AND, so the mask need not be contiguous.
EXTRA_CONFIGS = [
    ("hot16_we179",    0x00E07F, 0x00000, 0x00000, 179, False),
]
EXTRA_NAMES = {c[0] for c in EXTRA_CONFIGS}


# onyx's observer classes (onyx_pkg codes) and their bit in ONYX_MON_CTRL.perf_mask
ONYX_MON_CLASSES = {"TXN_START": 0x20, "GATHER_DONE": 0x22, "MEM_READ": 0x23,
                    "READ_WASTED": 0x24, "ABSORB": 0x25, "WRITEBACK": 0x26,
                    "LOCK_WAIT": 0x27}


# basalt's counters (basalt MAS 4.2 order), read through the reference rig's
# L2_CNT_SEL / L2_CNT (REF_CACHE_SEL 6; basalt TASK-001 step 6)
L2_CNT_NAMES = ("rd_hit", "rd_miss", "wr_alloc", "wr_hit", "wr_merge", "pass_rd", "pass_wr",
                "evict_dev", "mem_rd", "mem_wr", "mshr_full", "vict_full", "repl_fallback",
                "vict_err", "mshr_occ_sum", "mshr_occ_max")


def read_l2_counters(hc):
    out = {}
    for i, name in enumerate(L2_CNT_NAMES):
        hc.write("L2_CNT_SEL", sel=i)
        out[name] = hc.read("L2_CNT")
    return out


# L2_CNT_SEL 16 / 17 (the reference rig since the observer drain moved to one
# tally lane per MonBus client): basalt's and onyx's observers' lost-event
# counts, every event dropped at the observer's intake since CTRL[0].  The
# drop-report bins count reports, not events; these count events.
MON_LOST_SEL = {"l2": 16, "onyx": 17}


def read_mon_lost(hc):
    out = {}
    for name, sel in MON_LOST_SEL.items():
        hc.write("L2_CNT_SEL", sel=sel)
        out[name] = hc.read("L2_CNT")
    return out


# the reference rig's profiles (REF_CACHE_SEL 4 to 6): onyx's observer, the
# memory latency stage and basalt's counters; ref-l2 adds basalt's observer
REF_PROFILES = ("ref-onyx", "ref-l2")


def l2_perf_mask(classes):
    """basalt's L2_MON_CTRL.perf_mask transmitting exactly `classes` ('all'
    opens every class, 'none' closes them all): a set bit drops the class."""
    if classes is None or "all" in classes:
        return 0x0000
    open_bits = 0 if "none" in classes else sum(
        1 << L2_MON_CLASSES.index(c) for c in classes)
    return 0xFFFF & ~open_bits


def onyx_perf_mask(classes):
    """The perf_mask that transmits exactly `classes` ('all' opens every
    class, 'none' closes them all): a set bit drops the class."""
    if classes is None or "all" in classes:
        return 0x0000
    open_bits = 0 if "none" in classes else sum(
        1 << (ONYX_MON_CLASSES[c] & 0xF) for c in classes)
    return 0xFFFF & ~open_bits


def run_sweep(driver, *, count, configs=None, settle=0.25, say=print,
              outstanding=(1,), ci1_idle=False, profile="jet",
              onyx_classes=None, onyx_port_mask=0, onyx_window=None, mem_lat=None,
              l2_classes=None):
    """Walk CONFIGS at each injector depth in `outstanding` (TASK-002).

    The issued sequence is depth-invariant, so every config's CRCs must be
    identical across depths; run cycles, latency and the MLP counters are
    what change."""
    names = set(configs) if configs else None
    driver.clear_and_load_profile(PROFILES[profile]())
    onyx_mon = None
    mem = None
    l2_mon = None
    if profile in REF_PROFILES:
        # the reference rig's memory read latency (SEL 4 to 6) and whether
        # basalt is built (SEL 6): set once, recorded with every row
        hc = driver.bus["harness"]
        if mem_lat is not None:
            hc.write("MEM_LAT", cycles=mem_lat)
        lat_word = hc.read("MEM_LAT")
        l2_word = hc.read("L2_CNT_SEL")
        mem = {"lat_present": lat_word >> 31, "lat": lat_word & 0xFFF,
               "l2_present": l2_word >> 31}
        if mem_lat is not None and not mem["lat_present"]:
            raise SystemExit("[sweep] --mem-lat given but this bitstream has no latency stage")
        say(f"[sweep] memory: latency stage {'built' if mem['lat_present'] else 'absent'}, "
            f"MEM_LAT={mem['lat']}, basalt {'built' if mem['l2_present'] else 'absent'}")
        # the observer's masks (the ocelus layers): the MonBus is a
        # low-bandwidth event channel and the reset transmits only
        # LOCK_WAIT; the sweep opens the classes asked for ('all' by
        # default, the lower-bound reading of every bin)
        perf_mask = onyx_perf_mask(onyx_classes)
        hc = driver.bus["harness"]
        # the content filter: an inclusive address window; the events of the
        # transactions outside it are dropped at the source
        if onyx_window:
            hc.write_word("ONYX_MON_WIN_LOW", onyx_window[0])
            hc.write_word("ONYX_MON_WIN_HIGH", onyx_window[1])
        hc.write("ONYX_MON_CTRL", mon_enable=1, error_enable=1, perf_enable=1,
                 addr_win_enable=1 if onyx_window else 0,
                 port_mask=onyx_port_mask & 0xF, perf_mask=perf_mask)
        hc.write("ONYX_MON_MASK", pkt_mask=0, error_mask=0)
        onyx_mon = {"classes": sorted(onyx_classes) if onyx_classes else ["all"],
                    "perf_mask": perf_mask, "port_mask": onyx_port_mask & 0xF,
                    "window": list(onyx_window) if onyx_window else None,
                    "ctrl": hc.read("ONYX_MON_CTRL")}
        say(f"[sweep] onyx observer: classes {onyx_mon['classes']} "
            f"perf_mask=0x{perf_mask:04x} port_mask=0x{onyx_mon['port_mask']:x} "
            f"window={onyx_mon['window']} ONYX_MON_CTRL=0x{onyx_mon['ctrl']:08x}")
        if profile == "ref-l2":
            # basalt's observer (D9): the same mask layers; the window is
            # ONYX_MON_WIN_LOW / HIGH, shared with onyx's
            if not mem["l2_present"]:
                raise SystemExit("[sweep] --profile ref-l2 but this bitstream has no basalt")
            if driver.tally_bins < profile_bin_count(profile):
                raise SystemExit(f"[sweep] --profile ref-l2 needs {profile_bin_count(profile)} "
                                 f"tally bins; this bitstream's tally has {driver.tally_bins}")
            l2_mask = l2_perf_mask(l2_classes)
            hc.write("L2_MON_CTRL", mon_enable=1, error_enable=1, perf_enable=1,
                     addr_win_enable=1 if onyx_window else 0, perf_mask=l2_mask)
            hc.write("L2_MON_MASK", pkt_mask=0, error_mask=0)
            l2_mon = {"classes": sorted(l2_classes) if l2_classes else ["all"],
                      "perf_mask": l2_mask,
                      "window": list(onyx_window) if onyx_window else None,
                      "ctrl": hc.read("L2_MON_CTRL")}
            say(f"[sweep] basalt observer: classes {l2_mon['classes']} "
                f"perf_mask=0x{l2_mask:04x} window={l2_mon['window']} "
                f"L2_MON_CTRL=0x{l2_mon['ctrl']:08x}")
    driver.tally_clear()  # start from zeroed bins; each run below re-clears
    results = []
    for depth in outstanding:
        for name, mask, base0, base1, we_mix, do_latch in CONFIGS + EXTRA_CONFIGS:
            if names and name not in names:
                continue
            if not names and name in EXTRA_NAMES:
                continue
            say(f"[sweep] {name}: count={count} mask=0x{mask:06x} "
                f"bases=0x{base0:05x}/0x{base1:05x} we_mix={we_mix} "
                f"outstanding={depth}")

            if do_latch:
                driver.bus["tally_cfgw"].write("WATCH_CTRL", ARM=1, MASK=0x0001)

            driver.configure_ci("ci0", seed=SEED0, addr_base=base0,
                                addr_mask=mask, count=count, we_mix=we_mix,
                                outstanding=depth)
            # --ci1-idle: the second injector runs zero transactions (done at
            # start), so the first cache sees no peer traffic -- the single-
            # core, like-for-like point against the reference rig (TASK-003)
            driver.configure_ci("ci1", seed=SEED1, addr_base=base1,
                                addr_mask=mask, count=0 if ci1_idle else count,
                                we_mix=we_mix, outstanding=depth)
            t0 = time.monotonic()
            driver.start_all()
            ok = driver.wait_done(timeout=180.0)
            wall = time.monotonic() - t0
            time.sleep(settle)  # let the MonBus path drain into the bins

            # Freeze for a coherent snapshot, read, then clear for the next run
            # (tally_clear is RMW: the freeze level survives the clear).
            driver.tally_freeze(True)
            bins, unc = _read_bins(driver, profile)
            delta = bins
            unc_ = unc

            st0 = driver.ci_status("ci0")
            st1 = driver.ci_status("ci1")
            crc0 = driver.ci_crcs("ci0")
            crc1 = driver.ci_crcs("ci1")
            lat0 = driver.ci_latency("ci0")
            lat1 = driver.ci_latency("ci1")

            if do_latch:
                latch = _latch_capture(driver)
            onyx = None
            if profile in REF_PROFILES:
                # onyx's exact counters: cleared with the tally (CTRL[0]) and
                # frozen with it (CTRL[1]), read in the same frozen window
                hc = driver.bus["harness"]
                onyx = {k: hc.read(f"ONYX_CNT_{k.upper()}") for k in
                        ("txn", "supplied", "mem_read", "read_wasted", "absorb", "wb",
                         "cu_dt", "old_wb")}
                onyx["mon"] = onyx_mon
                # the memory port's reads and writes, and basalt's counters
                memc = {**mem, "rd": hc.read("MEM_CNT_RD"), "wr": hc.read("MEM_CNT_WR")}
                if mem["l2_present"]:
                    memc["l2"] = read_l2_counters(hc)
                    memc["mon_lost"] = read_mon_lost(hc)
                if l2_mon is not None:
                    # basalt's observer bins, by class, with the drop reports
                    memc["l2_mon"] = {**l2_mon,
                                      "bins": {c: bins[26 + i] for i, c in enumerate(L2_MON_CLASSES)},
                                      "drop_reports": bins[37],
                                      "lost": memc.get("mon_lost", {}).get("l2")}

            driver.tally_clear()
            driver.tally_freeze(False)

            rec = {
                "config": name, "count": count, "mask": f"0x{mask:06x}",
                "base0": f"0x{base0:05x}", "base1": f"0x{base1:05x}",
                "we_mix": we_mix, "outstanding": depth, "ci1_idle": ci1_idle, "done": ok,
                "wall_s": round(wall, 3),
                "bins": bins, "unexpected": unc_,
                "ci0": {**st0, **crc0, **lat0}, "ci1": {**st1, **crc1, **lat1},
            }
            if do_latch:
                rec["latch"] = latch
            if onyx is not None:
                rec["onyx"] = onyx
                rec["mem"] = memc
            results.append(rec)

            hits, misses, snoops, evicts, drops = delta[0], delta[1], delta[2], \
                delta[3], delta[4]
            fill_end, drain_end = delta[7], delta[9]
            jmon_drops = delta[17]  # jet_monlite queue-overflow drop reports
            rec["jmon_drops"] = jmon_drops
            # Hit events fire once per SERVED access (post-miss replays re-hit),
            # so bin0 = total accesses; true miss rate = miss/accesses.
            lat_mean0 = lat0["lat_sum"] / count if count else 0
            lat_mean1 = lat1["lat_sum"] / count if count else 0
            cyc0, cyc1 = lat0["run_cycles"], lat1["run_cycles"]
            mlp0 = lat0["outst_sum"] / cyc0 if cyc0 else 0
            mlp1 = lat1["outst_sum"] / cyc1 if cyc1 else 0
            say(f"  acc={hits} miss={misses} snoop={snoops} evict={evicts} "
                f"drop={drops} fill_end={fill_end} drain_end={drain_end} "
                f"jmon_drop={jmon_drops} unc={unc_} "
                f"miss%={100.0 * misses / hits if hits else 0:.1f} "
                f"lat0={lat0['lat_min']}/{lat_mean0:.1f}/{lat0['lat_max']} "
                f"lat1={lat1['lat_min']}/{lat_mean1:.1f}/{lat1['lat_max']} "
                f"cyc0={cyc0} cyc1={cyc1} "
                f"cpt0={cyc0 / count if count else 0:.2f} "
                f"mlp0={mlp0:.2f}/{lat0['outst_max']} "
                f"mlp1={mlp1:.2f}/{lat1['outst_max']} "
                f"stall0={lat0['stall_cycles']} cstall0={lat0['credit_stall']} "
                f"wall={wall:.2f}s err={st0['err_flag'] or st1['err_flag']}"
                + (f" onyx txn={onyx['txn']} supplied={onyx['supplied']} "
                   f"mem_rd={onyx['mem_read']} wasted={onyx['read_wasted']} "
                   f"absorb={onyx['absorb']} wb={onyx['wb']} "
                   f"cu_dt={onyx['cu_dt']} old_wb={onyx['old_wb']} "
                   f"mem_lat={memc['lat']} mem_rd={memc['rd']} mem_wr={memc['wr']}" if onyx else "")
                + (f" l2 hit={memc['l2']['rd_hit']} miss={memc['l2']['rd_miss']} "
                   f"wr_hit={memc['l2']['wr_hit']} wr_alloc={memc['l2']['wr_alloc']} "
                   f"pass_rd={memc['l2']['pass_rd']} pass_wr={memc['l2']['pass_wr']} "
                   f"evict_dev={memc['l2']['evict_dev']} vict_err={memc['l2']['vict_err']} "
                   f"lost l2={memc['mon_lost']['l2']} onyx={memc['mon_lost']['onyx']}"
                   if onyx and "l2" in memc else ""))
            if unc != 0 or st0["err_flag"] or st1["err_flag"] or not ok:
                say(f"[sweep] WARNING {name}: unexpected/err/timeout flag set")

    return results


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.strip().splitlines()[0])
    ap.add_argument("--port", default=None)
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--board", default="genesys2")
    ap.add_argument("--count", type=int, default=20000)
    ap.add_argument("--configs", nargs="+", default=None,
                    help="run only these named configs (the EXTRA_CONFIGS, "
                         "e.g. hot16_we179, run only when named)")
    ap.add_argument("--outstanding", nargs="+", type=int, default=[1],
                    help="injector depths to sweep (1..16); default 1")
    ap.add_argument("--ci1-idle", action="store_true",
                    help="run injector 1 with zero transactions: single-core numbers "
                         "for the reference comparison (TASK-003)")
    ap.add_argument("--out", default=None,
                    help="JSON results path (default: results/perf_sweep_*.json")
    ap.add_argument("--profile", default="jet", choices=sorted(PROFILES),
                    help="tally bin profile: 'jet' (the pair rig's), 'ref-onyx' "
                         "(the reference rig with onyx in the manager slot) or 'ref-l2' "
                         "(ref-onyx plus basalt's observer, REF_CACHE_SEL 6)")
    ap.add_argument("--onyx-mon-classes", nargs="+", default=None,
                    choices=sorted(ONYX_MON_CLASSES) + ["all", "none"],
                    help="(--profile ref-onyx) the onyx observer classes to transmit "
                         "(ONYX_MON_CTRL.perf_mask); default 'all'. The MonBus is a "
                         "low-bandwidth channel: with every class open the thrash cells' "
                         "bins are lower bounds; one class at a time fits")
    ap.add_argument("--onyx-port-mask", type=lambda v: int(v, 0), default=0,
                    help="(--profile ref-onyx) ONYX_MON_CTRL.port_mask: bit p drops the "
                         "events attributed to port p")
    ap.add_argument("--onyx-mon-window", nargs=2, type=lambda v: int(v, 0), default=None,
                    metavar=("LOW", "HIGH"),
                    help="(--profile ref-onyx) the observer's inclusive address window "
                         "(ONYX_MON_WIN_LOW/HIGH, CTRL.addr_win_enable): transmit only the "
                         "events of the transactions inside it -- the content filter that "
                         "makes a per-transaction class a low-bandwidth watch")
    ap.add_argument("--l2-mon-classes", nargs="+", default=None,
                    choices=list(L2_MON_CLASSES) + ["all", "none"],
                    help="(--profile ref-l2) basalt's observer classes to transmit "
                         "(L2_MON_CTRL.perf_mask); default 'all'. Lossy under load like "
                         "onyx's: with every class open the bins are lower bounds; the "
                         "exact counts are basalt's counters (mem.l2)")
    ap.add_argument("--mem-lat", type=int, default=None,
                    help="(--profile ref-onyx) the reference rig's memory read latency in "
                         "cycles (MEM_LAT, REF_CACHE_SEL 4 to 6), set before the sweep; "
                         "default: leave the register as it is")
    args = ap.parse_args(argv)

    link = open_jet_link(args.port, board_name=args.board,
                           baudrate=args.baud)
    bridge = build_jet_bridge(link)
    driver = JetDriver(bridge)
    try:
        results = run_sweep(driver, count=args.count,
                            configs=args.configs,
                            outstanding=tuple(args.outstanding),
                            ci1_idle=args.ci1_idle, profile=args.profile,
                            onyx_classes=args.onyx_mon_classes,
                            onyx_port_mask=args.onyx_port_mask,
                            onyx_window=args.onyx_mon_window,
                            mem_lat=args.mem_lat,
                            l2_classes=args.l2_mon_classes)
    finally:
        bridge.close()

    if args.out:
        out = args.out
    else:
        stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        out = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "..", "results", f"perf_sweep_{stamp}.json")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as fh:
        json.dump({"count": args.count, "outstanding": args.outstanding,
                   "profile": args.profile, "mem_lat": args.mem_lat,
                   "results": results}, fh, indent=2)
    print(f"[sweep] results written to {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
