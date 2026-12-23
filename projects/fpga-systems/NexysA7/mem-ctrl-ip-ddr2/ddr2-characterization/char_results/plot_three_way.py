#!/usr/bin/env python3
"""Charts for the LiteDRAM / granite / pumice comparison (compare_three_way_2026-12-22.md).

    plot_three_way.py            # writes plots/three_way_2026-12-22/*.png

One figure per knob, in the order the comparison tells it: the headline, the
single-axis sweeps (burst length, threads, idle gap, several streams, page preset,
clock), the two-axis surface (address pattern x burst length, the key result),
the profile summary, then area.

Every bandwidth comes from compare_three_way.load() or read_all() -- the loaders
the tables use -- so a chart and its table cannot disagree. The Vivado area
figures are the routed-checkpoint numbers recorded in the comparison's Area
section (the checkpoints are not committed); the ASAP7 split is
csv/asap7_area_2026-12-22.csv, written by asap7_area.py.

Colour follows the controller in every chart (LiteDRAM blue, granite orange, pumice
aqua -- slots 1-3 of the house categorical palette, validated for colour-vision
deficiency); every bar and line end carries its value, so no reading depends on
colour alone.
"""
from __future__ import annotations

import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

import compare_three_way as c3   # noqa: E402

OUT = Path(__file__).parent / "plots" / "three_way_2026-12-22"
T75 = ("sweep75", "2026-10-29", "sku75celltune", "2026-12-20", "sku75b20", "2026-12-18")
T100 = ("hx100", "2026-10-31", "sku100celltune", "2026-12-20", "-", "-")
ASAP7_CSV = c3.CSV / "asap7_area_2026-12-22.csv"

SURFACE, INK, INK2, GRID = "#fcfcfb", "#0b0b0b", "#52514e", "#e4e3df"
COLOR = {"LiteDRAM": "#2a78d6", "granite": "#eb6834", "pumice": "#1baf7a"}
MCS3 = ("LiteDRAM", "granite", "pumice")

# Controller-only area, routed checkpoints, 75 MHz builds (the comparison's Area
# section). LiteDRAM is one flat module: its controller figure is an upper bound.
AREA_TOTAL = {"LiteDRAM": (2260, 1580), "granite": (7982, 5715), "pumice": (26836, 10155)}  # (LUT, FF)
AREA_BLOCKS = ("scheduler plane", "store (record / per-bank FIFO)", "AXI intakes", "DFI plane", "init plane", "CSR")
AREA_LUT = {"granite": (2635, 3033, 1032, 421, 167, 712),
            "pumice": (5566, 19085, 960, 458, 122, 668)}

PATTERNS = (("incremental", "sequential"), ("row_major", "one row at a time"),
            ("col_major", "new row every burst, one bank"),
            ("col_major_interleaved", "new row every burst, banks in turn"))
BEATS = (4, 8, 16)


def style(ax, *, xlabel: str = "", ylabel: str = "", grid: str = "x") -> None:
    ax.set_facecolor(SURFACE)
    for s in ("top", "right", "left"):
        ax.spines[s].set_visible(False)
    ax.spines["bottom"].set_color(INK2)
    ax.tick_params(colors=INK2, labelsize=8, length=0)
    ax.grid(axis=grid, color=GRID, linewidth=0.8)
    ax.set_axisbelow(True)
    ax.set_xlabel(xlabel, color=INK2, fontsize=8)
    ax.set_ylabel(ylabel, color=INK2, fontsize=8)


def figure(n: int, title: str, sub: str, h: float, wspace: float | None = None, rows: int = 1):
    """A fixed 0.85-inch header band (title, subtitle), then rows x n panels."""
    H = h + 0.85
    fig, axes = plt.subplots(rows, n, figsize=(7.2, H), facecolor=SURFACE, squeeze=False)
    fig.text(0.01, 1 - 0.12 / H, title, ha="left", va="top", fontsize=11, color=INK, fontweight="bold")
    fig.text(0.01, 1 - 0.40 / H, sub, ha="left", va="top", fontsize=7.5, color=INK2, wrap=True)
    fig.subplots_adjust(top=1 - 0.85 / H, wspace=wspace if wspace is not None else (0.08 if n > 1 else 0.2),
                        hspace=0.55)
    return fig, (axes[0] if rows == 1 else axes)


def save(fig, name: str) -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT / name, dpi=200, facecolor=SURFACE, bbox_inches="tight")
    plt.close(fig)
    print(f"wrote {OUT / name}")


def hbars(ax, labels: list[str], series: dict[str, list[float]], fmt: str) -> None:
    """Grouped horizontal bars, first label at the top, values at the bar ends."""
    n = len(series)
    h = 0.8 / n
    for k, (name, vals) in enumerate(series.items()):
        ys = [i + (k - (n - 1) / 2) * h for i in range(len(labels))]
        ax.barh(ys, vals, height=h, color=COLOR.get(name, INK2), edgecolor=SURFACE, linewidth=1.5, label=name)
        for y, v in zip(ys, vals):
            ax.text(v, y, " " + fmt.format(v), va="center", ha="left", fontsize=6.5, color=INK,
                    bbox=dict(boxstyle="square,pad=0.05", facecolor=SURFACE, edgecolor="none"))
    ax.set_yticks(range(len(labels)), labels)
    ax.invert_yaxis()


def wr_rd_panels(tags, pick, title: str, sub: str, h: float, peak: int, name: str) -> None:
    """Write and read MB/s side by side for a list of (profile, scenario, label)."""
    labels, data = [], {m: ([], []) for m in MCS3}
    for prof, scen, label in pick:
        rows, _ = c3.load(prof, *tags)
        labels.append(label)
        for m in data:
            data[m][0].append(rows[scen][m][0])
            data[m][1].append(rows[scen][m][1])
    fig, (aw, ar) = figure(2, title, sub, h)
    for ax, idx, ttl in ((aw, 0, "Write"), (ar, 1, "Read")):
        hbars(ax, labels, {m: data[m][idx] for m in data}, "{:.0f}")
        ax.axvline(peak, color=INK2, linewidth=1, linestyle="--")
        ax.set_xlim(0, peak * 1.17)
        ax.set_title(ttl, loc="left", fontsize=9, color=INK)
        style(ax, xlabel="MB/s")
    ar.set_yticklabels([])
    aw.legend(loc="lower right", fontsize=7, frameon=False)
    save(fig, name)


HEADLINE = (("every", "incremental_bl8", "streaming, sequential"),
            ("every", "col_major_bl8", "new row every burst, one bank"),
            ("every", "col_major_interleaved_bl8", "new row every burst, banks in turn"),
            ("windows", "random_bl8", "random, 4 threads"),
            ("half_threads", "half_pair_thr4", "4 threads, half-burst transfers"),
            ("windows", "mixed_bl8", "reads and writes mixed, 4 threads"),
            ("concurrent", "col_major_interleaved_bl8", "1 writer + 1 reader, banks in turn"),
            ("multigen", "col_major_interleaved_bl8", "1 writer + 2 readers, banks in turn"))


def headline() -> None:
    wr_rd_panels(T75, HEADLINE, "Bandwidth on eight workloads, shipped defaults, 75 MHz",
                 "MB/s. The first five run one direction at a time; the last three run reads and writes "
                 "together. Dashed line: the bus peak, 600 MB/s each way.", 5.0, 600, "fig01_headline.png")


def burst_length() -> None:
    rows, _ = c3.load("every", *T75)
    fig, axes = figure(4, "Burst length, one thread, 75 MHz",
                       "MB/s against the AXI burst length (beats of 8 bytes) for each address pattern. "
                       "Solid: write; dashed: read. Dotted line: the bus peak.", 2.9, wspace=0.12)
    for ax, (pat, label) in zip(axes, PATTERNS):
        for m in MCS3:
            for idx, ls in ((0, "-"), (1, "--")):
                ys = [rows[f"{pat}_bl{b}"][m][idx] for b in BEATS]
                ax.plot(BEATS, ys, color=COLOR[m], linewidth=1.8, linestyle=ls, marker="o", markersize=3,
                        label=m if idx == 0 else None)
        ax.axhline(600, color=INK2, linewidth=0.8, linestyle=":")
        ax.set_xscale("log", base=2)
        ax.set_xticks(BEATS, [str(b) for b in BEATS])
        ax.set_ylim(0, 640)
        ax.set_title(label.replace(", ", ",\n"), loc="left", fontsize=7.5, color=INK)
        style(ax, xlabel="beats per burst", grid="y")
        if ax is not axes[0]:
            ax.set_yticklabels([])
    axes[0].set_ylabel("MB/s", color=INK2, fontsize=8)
    axes[0].legend(loc="lower left", fontsize=6.5, frameon=False)
    save(fig, "fig02_burst_length.png")


def threads() -> None:
    rows, _ = c3.load("half_threads", *T75)
    xs = list(range(1, 9))
    fig, (aw, ar) = figure(2, "Threads: half_pair on 1 to 8 threads, 75 MHz",
                           "MB/s, shipped defaults. Each thread walks its own region in 4-byte (half-burst) "
                           "transfers; with 4 injectors, 5-8 threads run as 4.", 3.2)
    for ax, idx, ttl in ((aw, 0, "Write"), (ar, 1, "Read")):
        for m in MCS3:
            ys = [rows[f"half_pair_thr{t}"][m][idx] for t in xs]
            ax.plot(xs, ys, color=COLOR[m], linewidth=2, marker="o", markersize=4, label=m)
            ax.text(8.15, ys[-1], f"{m} {ys[-1]:.0f}", color=INK, fontsize=7, va="center")
        ax.set_xlim(0.7, 10.6)
        ax.set_ylim(0, 320)
        ax.set_xticks(xs)
        ax.set_title(ttl, loc="left", fontsize=9, color=INK)
        style(ax, xlabel="threads", grid="y")
    aw.set_ylabel("MB/s", color=INK2, fontsize=8)
    save(fig, "fig03_threads.png")


def idle_gap() -> None:
    rows, _ = c3.load("half_gap", *T75)
    xs = list(range(8))
    fig, (aw, ar) = figure(2, "Idle gap between half-burst transfers, one thread, 75 MHz",
                           "MB/s against a fixed gap of 0-7 clocks between 4-byte transfers. From a gap of 1 "
                           "on, the three lie on one line.", 3.0)
    for ax, idx, ttl in ((aw, 0, "Write"), (ar, 1, "Read")):
        for m in MCS3:
            ys = [rows[f"half_pair_gap{g}"][m][idx] for g in xs]
            ax.plot(xs, ys, color=COLOR[m], linewidth=2 if m != "LiteDRAM" else 3.5,
                    alpha=1.0 if m != "LiteDRAM" else 0.45, marker="o", markersize=3, label=m)
        ax.set_ylim(0, 320)
        ax.set_xticks(xs)
        ax.set_title(ttl, loc="left", fontsize=9, color=INK)
        style(ax, xlabel="idle clocks between transfers", grid="y")
        g0 = [rows["half_pair_gap0"][m][idx] for m in MCS3]
        ax.text(0.2, max(g0) + 8, "gap 0: " + " / ".join(f"{v:.0f}" for v in g0), fontsize=6.5, color=INK)
    aw.set_ylabel("MB/s", color=INK2, fontsize=8)
    aw.legend(loc="upper right", fontsize=7, frameon=False)
    save(fig, "fig04_idle_gap.png")


STREAMS = tuple((prof, f"{pat}_bl8", f"{who}, {label}")
                for prof, who in (("concurrent", "1w + 1r"), ("multigen", "1w + 2r"))
                for pat, label in PATTERNS)


def streams() -> None:
    wr_rd_panels(T75, STREAMS, "Several streams at once, 8-beat bursts, 75 MHz",
                 "MB/s, shipped defaults, reads and writes running together. A 1w + 2r read figure is both "
                 "readers together. Dashed line: the bus peak.", 5.0, 600, "fig05_streams.png")


def read_all(name: str, tag: str, date: str) -> dict[tuple[str, str, str], float]:
    """(profile, config, scenario) -> write + read MB/s, every preset."""
    out = {}
    for prof in c3.PROFILES:
        for r in c3.read(c3.csv_path(name, tag, prof, date)):
            out[(prof, r["config"], r["scenario"])] = float(r["wr_bw_mb_s"]) + float(r["rd_bw_mb_s"])
    return out


def presets() -> None:
    pum = read_all("pumice", "sku75b20", "2026-12-18")
    runs = (("granite 12-18 (no sibling hold)", "sku75gfifo", "2026-12-18", "#f3b08f"),
            ("granite 12-20 (sibling hold)", "sku75celltune", "2026-12-20", COLOR["granite"]))
    names = ("defaults", "open_page", "bank_interleave", "close_page")
    fig, (ax,) = figure(1, "Page preset: granite as a multiple of pumice, 75 MHz",
                        "Geometric mean over each preset's cells of granite (write + read) / pumice (write + read). "
                        "1.0 = pumice.", 2.8)
    h = 0.38
    for k, (label, tag, date, col) in enumerate(runs):
        g = read_all("granite", tag, date)
        vals = [c3.geomean([g[key] / pum[key] for key in g if key[1] == p and key in pum and pum[key] > 0])
                for p in names]
        ys = [i + (k - 0.5) * h for i in range(len(names))]
        ax.barh(ys, vals, height=h, color=col, edgecolor=SURFACE, linewidth=1.5, label=label)
        for y, v in zip(ys, vals):
            ax.text(v, y, f" {v:.3f}", va="center", fontsize=6.5, color=INK)
    ax.axvline(1.0, color=COLOR["pumice"], linewidth=1.5, linestyle="--", label="pumice = 1.0")
    ax.set_yticks(range(len(names)), names)
    ax.invert_yaxis()
    ax.set_xlim(0, 1.25)
    ax.legend(loc="upper center", bbox_to_anchor=(0.45, -0.2), ncol=3, fontsize=7, frameon=False)
    style(ax, xlabel="multiple of pumice")
    save(fig, "fig06_presets.png")


def profile_gm(tags, mc: str) -> tuple[list[float], list[float]]:
    w_, r_ = [], []
    for prof in c3.PROFILES:
        rows, _ = c3.load(prof, *tags)
        w, r = c3.ratios(rows, mc)
        w_.append(c3.geomean(w))
        r_.append(c3.geomean(r))
    return w_, r_


def clock() -> None:
    g75, g100 = profile_gm(T75, "granite"), profile_gm(T100, "granite")
    fig, (aw, ar) = figure(2, "Controller clock: granite as a multiple of LiteDRAM at 75 and 100 MHz",
                           "Geometric mean over each profile's scenarios of (granite MB/s / LiteDRAM MB/s at the "
                           "same clock).", 3.6)
    for ax, idx, ttl in ((aw, 0, "Write"), (ar, 1, "Read")):
        n, h = 2, 0.4
        for k, (vals, col, lab) in enumerate(((g75[idx], COLOR["granite"], "75 MHz"),
                                               (g100[idx], "#a8461c", "100 MHz"))):
            ys = [i + (k - 0.5) * h for i in range(len(c3.PROFILES))]
            ax.barh(ys, vals, height=h, color=col, edgecolor=SURFACE, linewidth=1.5, label=lab)
            for y, v in zip(ys, vals):
                ax.text(v, y, f" {v:.2f}x", va="center", fontsize=6.5, color=INK)
        ax.axvline(1.0, color=COLOR["LiteDRAM"], linewidth=1.5, linestyle="--")
        ax.set_yticks(range(len(c3.PROFILES)), c3.PROFILES)
        ax.invert_yaxis()
        ax.set_xlim(0, 4.6)
        ax.set_title(ttl, loc="left", fontsize=9, color=INK)
        style(ax, xlabel="multiple of LiteDRAM")
    ar.set_yticklabels([])
    aw.legend(loc="lower right", fontsize=7, frameon=False)
    save(fig, "fig07_clock.png")


def surface() -> None:
    rows, _ = c3.load("every", *T75)
    fig, axes = figure(4, "Address pattern x burst length: multiple of LiteDRAM, 75 MHz (the key result)",
                       "Each cell is the controller's MB/s divided by LiteDRAM's for the same pattern and burst "
                       "length. Rows: address pattern. Columns: beats per burst.", 2.6, wspace=0.08)
    panels = [(m, idx) for m in ("granite", "pumice") for idx in (0, 1)]
    for ax, (m, idx) in zip(axes, panels):
        grid = [[rows[f"{p}_bl{b}"][m][idx] / rows[f"{p}_bl{b}"]["LiteDRAM"][idx] for b in BEATS]
                for p, _ in PATTERNS]
        ax.imshow(grid, cmap="Oranges" if m == "granite" else "Greens", vmin=0.8, vmax=3.4, aspect="auto")
        for i, row in enumerate(grid):
            for j, v in enumerate(row):
                ax.text(j, i, f"{v:.2f}", ha="center", va="center", fontsize=7,
                        color=SURFACE if v > 2.2 else INK)
        ax.set_xticks(range(3), [str(b) for b in BEATS])
        ax.set_yticks(range(len(PATTERNS)), [p for p, _ in PATTERNS] if ax is axes[0] else [])
        ax.set_title(f"{m}, {'write' if idx == 0 else 'read'}", loc="left", fontsize=8, color=INK)
        ax.tick_params(colors=INK2, labelsize=7, length=0)
        for s in ax.spines.values():
            s.set_visible(False)
        ax.set_xlabel("beats per burst", color=INK2, fontsize=7)
    save(fig, "fig08_pattern_x_burst.png")


def profiles() -> None:
    data = {m: profile_gm(T75, m) for m in ("granite", "pumice")}
    fig, (aw, ar) = figure(2, "Every profile as a multiple of LiteDRAM, 75 MHz",
                           "Geometric mean over each profile's scenarios of (controller MB/s / LiteDRAM MB/s). "
                           "1.0 = LiteDRAM; 2.0 = twice its bandwidth.", 3.6)
    top = max(max(v) for d in data.values() for v in d) * 1.18
    for ax, idx, ttl in ((aw, 0, "Write"), (ar, 1, "Read")):
        hbars(ax, list(c3.PROFILES), {m: data[m][idx] for m in data}, "{:.2f}x")
        ax.axvline(1.0, color=COLOR["LiteDRAM"], linewidth=1.5, linestyle="--", label="LiteDRAM = 1.0")
        ax.set_xlim(0, top)
        ax.set_title(ttl, loc="left", fontsize=9, color=INK)
        style(ax, xlabel="multiple of LiteDRAM")
    ar.set_yticklabels([])
    aw.legend(loc="lower right", fontsize=7, frameon=False)
    save(fig, "fig09_profiles.png")


def area() -> None:
    fig, (at, ab) = figure(2, "Controller area, 75 MHz builds (Vivado, routed checkpoints)",
                           "Left: whole controller, LUT and flip-flops. Right: granite and pumice LUT "
                           "by block (LiteDRAM is one flat module).", 3.4, wspace=0.45)
    names = list(AREA_TOTAL)
    for k, (what, idx) in enumerate((("LUT", 0), ("FF", 1))):
        ys = [i + (k - 0.5) * 0.38 for i in range(3)]
        vals = [AREA_TOTAL[n][idx] for n in names]
        at.barh(ys, vals, height=0.38, color=[COLOR[n] for n in names], edgecolor=SURFACE,
                linewidth=1.5, alpha=1.0 if what == "LUT" else 0.55)
        for y, v in zip(ys, vals):
            at.text(v, y, f" {v:,} {what}", va="center", fontsize=6.5, color=INK)
    at.set_yticks(range(3), names)
    at.invert_yaxis()
    at.set_xlim(0, 36000)
    style(at, xlabel="count (LiteDRAM is an upper bound)")
    hbars(ab, list(AREA_BLOCKS), {m: list(AREA_LUT[m]) for m in ("granite", "pumice")}, "{:,.0f}")
    ab.set_xlim(0, 22500)
    ab.legend(loc="lower right", fontsize=7, frameon=False)
    style(ab, xlabel="LUT")
    save(fig, "fig10_area_fpga.png")


def asap7() -> None:
    with open(ASAP7_CSV, newline="") as f:
        rows = [r for r in csv.DictReader(f) if r["scope"] == "core"]
    labels = [r["build"] for r in rows]
    parts = (("flop_um2", "flip-flops", "#52514e"), ("comb_um2", "combinational", "#a3a29c"),
             ("sram_um2", "SRAM macros", "#2a78d6"))
    fig, (ax,) = figure(1, "ASAP7 core area: flip-flops, combinational cells and SRAM",
                        "Cell area in um^2 (no placement or routing), the controller core without the AXI width "
                        "converters. Memories with a registered read are priced as SRAM macros.", 2.6)
    left = [0.0] * len(rows)
    for key, lab, col in parts:
        vals = [float(r[key]) for r in rows]
        ax.barh(range(len(rows)), vals, left=left, color=col, edgecolor=SURFACE, linewidth=1.2, label=lab)
        left = [a + b for a, b in zip(left, vals)]
    for i, v in enumerate(left):
        ax.text(v, i, f" {v:,.0f}", va="center", fontsize=7, color=INK)
    ax.set_yticks(range(len(rows)), labels)
    ax.invert_yaxis()
    ax.set_xlim(0, max(left) * 1.15)
    ax.legend(loc="upper center", bbox_to_anchor=(0.45, -0.22), ncol=3, fontsize=7, frameon=False)
    style(ax, xlabel="um^2")
    save(fig, "fig11_area_asap7.png")


def per_lut() -> None:
    pick = (("every", "incremental_bl8", "streaming, sequential"),
            ("every", "col_major_interleaved_bl8", "new row every burst, banks in turn"),
            ("windows", "random_bl8", "random, 4 threads"),
            ("half_threads", "half_pair_thr4", "4 threads, half-burst"))
    labels, data = [], {m: [] for m in AREA_TOTAL}
    for prof, scen, label in pick:
        rows, _ = c3.load(prof, *T75)
        labels.append(label)
        for m in data:
            data[m].append(rows[scen][m][1] / (AREA_TOTAL[m][0] / 1000))
    fig, (ax,) = figure(1, "Read bandwidth per 1,000 controller LUT, 75 MHz",
                        "Read MB/s divided by the controller's LUT count in thousands: how much bandwidth "
                        "each LUT buys. LiteDRAM's LUT is an upper bound.", 3.2)
    hbars(ax, labels, data, "{:.0f}")
    ax.set_xlim(0, max(max(v) for v in data.values()) * 1.15)
    ax.legend(loc="lower right", fontsize=7, frameon=False)
    style(ax, xlabel="read MB/s per 1,000 LUT")
    save(fig, "fig12_read_per_lut.png")


def main() -> int:
    for fn in (headline, burst_length, threads, idle_gap, streams, presets, clock, surface, profiles,
               area, asap7, per_lut):
        fn()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
