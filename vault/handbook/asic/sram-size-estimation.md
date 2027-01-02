---
title: SRAM size estimation
summary: Single-port vs dual-port SRAM, the capacity/bandwidth/area/timing/power formulas, the collision rules a spec must state, and how this repo prices SRAM in ASAP7 (fakeram7 fit, bin/asap7_area_sweep.py).
---

# SRAM size estimation

Two halves: the first-order model for sizing an SRAM before any tool has run,
and how this repo actually prices one in ASAP7. The model tells you which knob
moves the answer; the ASAP7 numbers are the ones that go in a doc
([[checkable-claims]]: a number on a page comes from a named run).

## Port organizations

| Name | Ports | Operations per cycle | Typical bitcell |
|---|---|---|---|
| Single-port (1RW) | one shared address port | one read or one write per bank | 6T |
| Simple / pseudo dual-port (1R1W) | one read port, one write port | one read and one write | 8T register-file cell, banking, or array replication |
| True dual-port (2RW) | two ports, each reads or writes | up to two operations | 8T dual-port cell |

: SRAM port organizations

**Dual-porting adds access concurrency, not storage.** It costs area, timing
margin, power and a set of collision rules that must be written down.

## Symbols

| Symbol | Meaning |
|---|---|
| D | depth, in words |
| W | word width, in bits |
| C | capacity, in bits |
| f | clock frequency |
| a_cell | layout area of one bitcell |
| eta | array efficiency (bitcell area over macro area, so periphery is in it) |
| B | number of independently accessible banks |

: Symbols used in the SRAM formulas

## Capacity and addressing

- C = D * W bits; C_bytes = D * W / 8.
- Address bits A_addr = ceil(log2(D)); for a power-of-two depth, D = 2^A_addr.

## Peak bandwidth per bank

Synchronous, no conflicts, bits per second (divide by 8 for bytes):

| Organization | Per cycle | Peak bandwidth |
|---|---|---|
| 1RW | one read or one write | BW_SP = f * W |
| 1R1W | one read and one write | BW_1R1W = f * (W_R + W_W) |
| 2RW | two reads or writes | BW_2RW = 2 * f * W (equal-width ports) |

: Peak bandwidth per SRAM bank

B conflict-free single-port banks of word width W_b give BW_banked = B * f * W_b.
Real throughput is lower by however often two accesses hit the same bank.

## Area

Array efficiency eta = C * a_cell / A_macro, so

- A_macro ~= D * W * a_cell / eta
- area per stored bit a_eff = A_macro / (D * W) = a_cell / eta

For otherwise comparable single- and dual-port macros:

A_SP / A_DP ~= (a_SP / a_DP) * (eta_DP / eta_SP)

Dual-port is bigger because of the bitcell and also the extra wordlines,
bitlines, decoders, sense amps and routing. **Do not scale single-port area by
8/6**: transistor count is not a layout-area model.

## Timing

- Bitline capacitance C_BL ~= D * C_cell,BL + C_wire.
- Sense time t_sense ~= C_BL * dV_sense / I_read.
- Read access t_acc = t_decode + t_WL + t_BL + t_sense + t_mux + t_output.
- f_max <= 1 / t_cycle, and the cycle must cover t_acc.

More depth means more bitline capacitance and a slower sense; more width means
more wordline load and routing. That is why a tall, narrow memory is usually
built as several banks or with column muxing rather than as one array.

## Power

P_total ~= E_R * f_R + E_W * f_W + P_leak.

Simultaneous dual-port activity raises dynamic energy per cycle, although it
may finish a workload sooner than a single-port memory would.

## Collision rules a spec must state

- **1RW:** none; only one operation per cycle.
- **1R1W:** same-address read-during-write returns old data, new data, or is
  undefined. Pick one and write it down.
- **2RW:** the read/write collision result, and whether a same-address
  write/write collision is prohibited or resolved (and how).

[[sram-and-memories]] has the repo's RTL rules for memories (no reset port,
`ram_style`, `[DEPTH]` syntax, read-first behaviour on the cache arrays).

## How this repo prices SRAM in ASAP7

ASAP7 has no SRAM compiler. The flow uses the ORFS `fakeram7` macro sizes,
fitted by `asap7_area.py` (mem-ctrl characterization,
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/`):

A_um2 = 0.02242 * D * W + 0.7612 * D + 5.0516 * W - 166.0, floored at 61.7 um^2
(the 64x21 macro).

The three terms are the model above: the D * W term is a_cell / eta (about
0.022 um^2 per bit), the D term is the wordline drivers and row decode, and the W
term is the sense amps, column I/O and write drivers.

**Which memories become macros.** Only a memory that yosys infers with one
read port and one write port, at least 1 kbit, with a registered (clocked)
read. Anything else is built from flops and counted in the flop and
combinational numbers. That covers small FIFOs, async-read arrays, and
multi-port register files. A design that wants a macro must register its
read (see the cache-array address-lead rule in [[sram-and-memories]]).
The fit is 1R1W only: there is no 1RW or 2RW fakeram7 fit yet, so a true
dual-port memory is priced as flops.

### Every rtl/ module: bin/asap7_area_sweep.py

```
bin/asap7_area_sweep.py run    --work <dir> [--jobs 32] [--only <module> ...]
bin/asap7_area_sweep.py report --work <dir> [--write]
```

- `run` extracts a `git archive` of HEAD into `<dir>/tree` (uncommitted edits
  do not leak in) and prices every `rtl/<area>/filelists/<module>.f` whose
  sources define a module of that name. It reuses `asap7_area.py`'s two passes
  flattened: yosys-slang, macro extraction, then dfflibmap + abc to the merged
  RVT TT library at a 1 ns target. Default parameters only; each module has a
  30-minute limit. Results go to `<dir>/results.json`. With `--only`, the new
  rows merge into an existing results file.
- `report --write` writes `docs/markdown/rtl-<area>/asap7_area.md` (one row per
  module, then the ones that failed with their first error). It also adds or
  replaces an `## ASAP7 Area` section, between generated markers, on every
  module page that exists. The section shows SRAM macro area, flip-flop cells,
  combinational cells, and area excluding SRAMs (sequential + combinational
  cell area). Re-running replaces the sections; never hand-edit between the
  markers.
- Flip-flop count is the DFF/SDF/DHL/DLL cells, the same rule as
  `asap7_area.py`, so latches count as flops. Clock gates add to
  sequential area but are not counted as flops.

### projects/components: `--scope components`

```
bin/asap7_area_sweep.py run --scope components --exclude mem-ctrl-ip --work <dir> --jobs 32
bin/asap7_area_sweep.py report --work <dir> --write
```

- Every `.f` under a component's `filelists/` dir (`dv/` lists left out)
  whose sources define a module named after the list. `report` writes one
  table per sub-component, `projects/components/<comp>/<sub>/docs/asap7_area.md`,
  with the filelist on each row. That's because the same module name can
  appear in several lists (`fub/scheduler.f` in both rapids and stream). A
  list that `-f` includes another block's list counts that block too, so a top
  row is the whole design, not a sum of the rows above it.
- **The frontend reads the list the way Verilator and Vivado do**, which the
  rtl/ run did not need. Without these changes, about 90 of 394 component
  lists failed on the tool, not the RTL (the 2026-12-28 run):
  - `read_slang --single-unit`: slang's default is one compilation unit per
    file, so a macro or `$unit` typedef that an earlier file's include defined
    (`` `ALWAYS_FF_RST``, `FIFO_BRAM` from `fifo_defs.svh`) is undeclared in
    the next file.
  - `--best-effort-hierarchy` is dropped, because the run is flat anyway. It
    rejected the jet caches' cross-module references ("hierarchical reference
    across preserved module boundary").
  - Verilator `.vlt` files listed in a `.f` are dropped.
  - `attrmap -remove init` straight after `hierarchy`. Function-local
    variables leave conflicting x/0 `init` values that stop `opt_merge`
    ("Conflicting init values"). An ASIC flop has no power-up value, so
    removing them changes nothing that is priced.
- What is left in the "Did not synthesize" tables is the RTL or the list
  itself: a `$error` in procedural code, an async-reset block whose condition
  tests another signal, a `ram_style` on an array that is not a memory, a
  list missing an include dir, or the 30-minute limit.

Numbers are at default parameters; a consumer that sets a parameter needs its
own run (`asap7_area.py -G NAME=VAL`). ASAP7 is predictive
([[rtl-to-asap7-oss-flow]]): compare these with each other, not with silicon.
