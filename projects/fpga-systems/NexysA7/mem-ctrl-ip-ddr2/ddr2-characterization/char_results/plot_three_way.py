#!/usr/bin/env python3
"""Charts for the LiteDRAM / granite / pumice comparison (compare_three_way_2026-12-20.md).

    plot_three_way.py            # writes plots/three_way_2026-12-20/*.png

Every bandwidth comes from compare_three_way.load() -- the same loader the tables
use -- so a chart and its table cannot disagree. The area figures are the routed-
checkpoint numbers recorded in the comparison's Area section (the checkpoints are not
committed).

Colour follows the controller in every chart (LiteDRAM blue, granite orange, pumice
aqua -- slots 1-3 of the house categorical palette, validated for colour-vision
deficiency); every bar and line end carries its value, so no reading depends on
colour alone.
"""
from __future__ import annotations

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

import compare_three_way as c3   # noqa: E402

OUT = Path(__file__).parent / "plots" / "three_way_2026-12-20"
T75 = ("sweep75", "2026-10-29", "sku75celltune", "2026-12-20", "sku75b20", "2026-12-18")
T100 = ("hx100", "2026-10-31", "sku100celltune", "2026-12-20", "-", "-")

SURFACE, INK, INK2, GRID = "#fcfcfb", "#0b0b0b", "#52514e", "#e4e3df"
COLOR = {"LiteDRAM": "#2a78d6", "granite": "#eb6834", "pumice": "#1baf7a"}

# Controller-only area, routed checkpoints, 75 MHz builds (the comparison's Area
# section). LiteDRAM is one flat module: its controller figure is an upper bound.
AREA_TOTAL = {"LiteDRAM": (2260, 1580), "granite": (7982, 5715), "pumice": (26836, 10155)}  # (LUT, FF)
# granite's per-bank FIFO store, head records and pick are flattened into granite_core;
# its "store" bar is that inline logic, and its scheduler plane has no pick core.
AREA_BLOCKS = ("scheduler plane", "store (record / per-bank FIFO)", "AXI intakes", "DFI plane", "init plane", "CSR")
AREA_LUT = {"granite": (2635, 3033, 1032, 421, 167, 712),
            "pumice": (5566, 19085, 960, 458, 122, 668)}


def style(ax, *, xlabel: str = "", ylabel: str = "") -> None:
    ax.set_facecolor(SURFACE)
    for s in ("top", "right", "left"):
        ax.spines[s].set_visible(False)
    ax.spines["bottom"].set_color(INK2)
    ax.tick_params(colors=INK2, labelsize=8, length=0)
    ax.grid(axis="x", color=GRID, linewidth=0.8)
    ax.set_axisbelow(True)
    ax.set_xlabel(xlabel, color=INK2, fontsize=8)
    ax.set_ylabel(ylabel, color=INK2, fontsize=8)


def figure(n: int, title: str, sub: str, h: float, wspace: float | None = None):
    # a fixed 0.85-inch header band: title, subtitle, then the panels' own titles
    fig, axes = plt.subplots(1, n, figsize=(7.2, h + 0.85), facecolor=SURFACE, squeeze=False)
    H = h + 0.85
    fig.text(0.01, 1 - 0.12 / H, title, ha="left", va="top", fontsize=11, color=INK, fontweight="bold")
    fig.text(0.01, 1 - 0.40 / H, sub, ha="left", va="top", fontsize=7.5, color=INK2, wrap=True)
    fig.subplots_adjust(top=1 - 0.85 / H, wspace=wspace if wspace is not None else (0.08 if n > 1 else 0.2))
    return fig, axes[0]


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
        ax.barh(ys, vals, height=h, color=COLOR[name], edgecolor=SURFACE, linewidth=1.5, label=name)
        for y, v in zip(ys, vals):
            ax.text(v, y, " " + fmt.format(v), va="center", ha="left", fontsize=6.5, color=INK,
                    bbox=dict(boxstyle="square,pad=0.05", facecolor=SURFACE, edgecolor="none"))
    ax.set_yticks(range(len(labels)), labels)
    ax.invert_yaxis()


def profile_multiples(tags, mcs: list[str], clk: str, name: str) -> None:
    labels, data = [], {m: ([], []) for m in mcs}
    for prof in c3.PROFILES:
        rows, _ = c3.load(prof, *tags)
        labels.append(prof)
        for m in mcs:
            w, r = c3.ratios(rows, m)
            data[m][0].append(c3.geomean(w))
            data[m][1].append(c3.geomean(r))
    fig, (aw, ar) = figure(2, f"Shipped defaults as a multiple of LiteDRAM, {clk}",
                           "Geometric mean over each profile's scenarios of (controller MB/s / LiteDRAM MB/s). "
                           "1.0 = LiteDRAM; 2.0 = twice its bandwidth.", 3.6)
    top = max(max(v) for d in data.values() for v in d) * 1.18
    for ax, idx, ttl in ((aw, 0, "Write"), (ar, 1, "Read")):
        hbars(ax, labels, {m: data[m][idx] for m in mcs}, "{:.2f}x")
        ax.axvline(1.0, color=COLOR["LiteDRAM"], linewidth=1.5, linestyle="--", label="LiteDRAM = 1.0")
        ax.set_xlim(0, top)
        ax.set_title(ttl, loc="left", fontsize=9, color=INK)
        style(ax, xlabel="multiple of LiteDRAM")
    ar.set_yticklabels([])
    aw.legend(loc="lower right", fontsize=7, frameon=False)
    save(fig, name)


HEADLINE = (("every", "incremental_bl8", "streaming, sequential"),
            ("every", "row_major_bl8", "streaming, one row at a time"),
            ("every", "col_major_bl8", "new row every burst, one bank"),
            ("every", "col_major_interleaved_bl8", "new row every burst, banks in turn"),
            ("windows", "random_bl8", "random, 4 threads"),
            ("windows", "mixed_bl8", "reads and writes mixed, 4 threads"),
            ("half_threads", "half_pair_thr4", "4 threads, half-burst transfers"),
            ("concurrent", "col_major_bl8", "1 writer + 1 reader, new row each"))


def headline(tags, mcs: list[str], clk: str, peak: int, name: str) -> None:
    labels, data = [], {m: ([], []) for m in ["LiteDRAM", *mcs]}
    for prof, scen, label in HEADLINE:
        rows, _ = c3.load(prof, *tags)
        labels.append(label)
        for m in data:
            data[m][0].append(rows[scen][m][0])
            data[m][1].append(rows[scen][m][1])
    fig, (aw, ar) = figure(2, f"Bandwidth on eight workloads, shipped defaults, {clk}",
                           f"MB/s. Each direction is measured over its own transfers; in the mixed and 1+1 rows reads "
                           f"and writes run at the same time. Dashed line: the bus peak, {peak} MB/s each way.", 5.2)
    for ax, idx, ttl in ((aw, 0, "Write"), (ar, 1, "Read")):
        hbars(ax, labels, {m: data[m][idx] for m in data}, "{:.0f}")
        ax.axvline(peak, color=INK2, linewidth=1, linestyle="--")
        ax.set_xlim(0, peak * 1.17)
        ax.set_title(ttl, loc="left", fontsize=9, color=INK)
        style(ax, xlabel="MB/s")
    ar.set_yticklabels([])
    aw.legend(loc="lower right", fontsize=7, frameon=False)
    save(fig, name)


def threads(tags, name: str) -> None:
    rows, _ = c3.load("half_threads", *tags)
    xs = list(range(1, 9))
    fig, (aw, ar) = figure(2, "The thread sweep: half_pair on 1 to 8 threads, 75 MHz",
                           "MB/s, shipped defaults. Each thread walks its own region in 4-byte (half-burst) "
                           "transfers; with 4 injectors, 5-8 threads run as 4.", 3.4)
    for ax, idx, ttl in ((aw, 0, "Write"), (ar, 1, "Read")):
        for m in ("LiteDRAM", "granite", "pumice"):
            ys = [rows[f"half_pair_thr{t}"][m][idx] for t in xs]
            ax.plot(xs, ys, color=COLOR[m], linewidth=2, marker="o", markersize=4, label=m)
            ax.text(8.15, ys[-1], f"{m} {ys[-1]:.0f}", color=INK, fontsize=7, va="center")
        ax.set_xlim(0.7, 10.6)
        ax.set_ylim(0, 320)
        ax.set_xticks(xs)
        ax.set_title(ttl, loc="left", fontsize=9, color=INK)
        style(ax, xlabel="threads")
        ax.grid(axis="y", color=GRID, linewidth=0.8)
    aw.set_ylabel("MB/s", color=INK2, fontsize=8)
    save(fig, name)


def area(name: str) -> None:
    fig, (at, ab) = figure(2, "Controller area, 75 MHz builds (routed checkpoints)",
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
    save(fig, name)


def per_lut(tags, name: str) -> None:
    pick = (("every", "incremental_bl8", "streaming, sequential"),
            ("every", "col_major_interleaved_bl8", "new row every burst, banks in turn"),
            ("windows", "random_bl8", "random, 4 threads"),
            ("half_threads", "half_pair_thr4", "4 threads, half-burst"))
    labels, data = [], {m: [] for m in AREA_TOTAL}
    for prof, scen, label in pick:
        rows, _ = c3.load(prof, *tags)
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
    save(fig, name)


def main() -> int:
    profile_multiples(T75, ["granite", "pumice"], "75 MHz", "fig4_profiles_75mhz.png")
    headline(T75, ["granite", "pumice"], "75 MHz", 600, "fig3_headline_75mhz.png")
    threads(T75, "fig5_threads_75mhz.png")
    area("fig1_area.png")
    per_lut(T75, "fig2_read_per_lut_75mhz.png")
    profile_multiples(T100, ["granite"], "100 MHz", "fig6_profiles_100mhz.png")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
