<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# Host Tools and Flow

## One program, two targets

The host program is the same on the board and in the sim: a `SequenceRunner`
over named sequences, driving the harness by register name through whatever
bridge it is handed -- the FT232R's UART on the board, the cocotb UART
channel in the sim. The board order is the rig (b) order:

| Sequence | From | What it does |
|---|---|---|
| `basalt_regs` | rig (b) `bin/seq_basalt_regs.py` (by reference) | the client's ID, then the house register walk over its regmap; leaves the bypass selected. Destructive, so it runs first |
| `init` | `bin/seq_gabbro_bringup.py` | harness and controller identity, soft reset (gabbro re-runs JEDEC init from its CSR resets, which are the board point), the k7ddrphy alignment derived from `BUILD_CLK_HZ`, the mode-register decode check; on the board, PHY leveling (below) |
| `write_read` | `bin/seq_gabbro_bringup.py` | the engines write then read back through the bypass; CRC, per-beat compare and error flags must be clean |
| `basalt_ab` | rig (b) `bin/seq_basalt_ab.py` (by reference) | the A/B rows (Figure 4.1) |

: The sequences and where they live

The client libraries (`basalt_client.py`, `basalt_mon.py`, `basalt_ab.py`)
and regmaps are rig (b)'s, unchanged. They import `basalt_env` by name, and
this area's `bin/basalt_env.py` keeps the same API (the client base 0x0009_0000,
the tally apertures, the regmap paths) and puts gabbro's host
(`GabbroCharDriver`) on the path in place of granite's. `GabbroCharDriver`
already carries the shared-block surface the A/B uses (engine programs, the
timer, the read CRC, the latency histograms), borrowed from granite's driver.

## The sim gate

`dv/tests/test_basalt_gabbro.py` runs the board's sequences against
`basalt_gabbro_tb_top`: the full `gabbro_char_harness` with `EXT_AXI` 1, 64-bit
engines and `NARROW_EN` 0, `gabbro_ext_client` at the insertion point, and the
DFI to the framework `DFISlavePHY` with gabbro's gate's k7ddrphy contract at
the 100 MHz board point (loaded from gabbro's test, so the contract has one
source). Its deviations from the board: no PHY, so `init` does no leveling;
the UART at 4 clocks per bit; smaller regions.

On top of the rows' own checks it carries rig (b)'s: in a region that fits
basalt the second read through basalt reaches the controller 0 times and the
flush evicts every line; through the bypass every read pass reaches it once
per line; `basalt_mon_reset` runs one basalt side at the observer's reset
masks and no per-transaction bin may count; `basalt_ab` then runs with every
class open and the bins must count, UNEXPECTED 0. Levels: gate 16 KB at read
depths 1 and 8 (both ID modes); func adds a 192 KB region, larger than basalt.

```bash
source $REPO_ROOT/env_python
cd projects/fpga-systems/Genesys2/cache-ip/basalt/dv/tests
make clean-all && make run-all-gate-parallel
```

### Results

The first run, on 2026-12-05, failed one row. `16k_d8_counter`'s flush read
showed a wrong CRC and 1,984 of 2,048 beats mismatched. Rig (b)'s gate failed
the same row in the same way. That was not a basalt fault. The engines'
read checker, `axi4_master_rd_crc_check`, matched each R beat to its AR in AR
order. basalt returns reads out of order across IDs, which AXI allows, so
with several counter IDs outstanding the checker compared each beat against
another burst's expected data (rtl/amba BUG-043). The checker now matches R to
AR by RID. The rows change with it:

- Fixed-ID rows keep the LFSR data and the read CRC. The CRC is refused if a
  run returned out of order.
- Counter-ID rows use address-hash data and are judged per beat. Each row
  must show 0 mismatched beats and 0 stray beats, where a stray is a beat
  whose RID matches no outstanding AR.
- Every pass, the flush included, runs on the row's own ID mode.

Re-run 2026-12-06 after `make clean-all`: gate (4 rows) and func (8 rows)
both pass, exit code 0, no reruns. Every pass of every row has 0 mismatched
beats; on the counter-ID rows the stray count is also 0.

| Row | rd2 cycles, basalt / bypass | rd2 mean read latency (cycles), basalt / bypass | rd2 controller reads, basalt / bypass | Flush data check |
|---|---|---|---|---|
| 16k_d1_counter | 5,384 / 8,875 | 11.0 / 24.64 | 0 / 256 | hash: 0 mismatched, 0 stray |
| 16k_d8_counter | 2,069 / 2,104 | 53.42 / 54.5 | 0 / 256 | hash: 0 mismatched, 0 stray |
| 192k_d1_counter | 147,283 / 106,509 | 37.88 / 24.67 | 3,072 / 3,072 | hash: 0 mismatched, 0 stray |
| 192k_d8_counter | 25,284 / 24,922 | 55.74 / 54.79 | 3,072 / 3,072 | hash: 0 mismatched, 0 stray |
| 16k_d1_fixed | 5,384 / 8,867 | 11.0 / 24.61 | 0 / 256 | CRC exact |
| 16k_d8_fixed | 3,854 / 7,298 | 66.45 / 188.98 | 0 / 256 | CRC exact |
| 192k_d1_fixed | 147,275 / 106,516 | 37.94 / 24.67 | 3,072 / 3,072 | CRC exact |
| 192k_d8_fixed | 127,355 / 87,172 | 199.14 / 190.42 | 3,072 / 3,072 | CRC exact |

: Sim func rows, 2026-12-06 (simulation, not board numbers)

The 16 KB rows fit in basalt. Its second read never reaches the controller,
and the read is faster through basalt than through the bypass at depth 1 and
on a fixed ID. The 192 KB rows are larger than basalt's 128 KiB, so the
second read misses every line. Through basalt it reaches the controller as
often as through the bypass, and it is slower except at depth 8 with counter
IDs, where it is within 2 %. The gate's 16 KB rows give the same figures as
func, except that the bypass rd2 of `16k_d8_fixed` takes 7,262 cycles.

## Lint and bitstream

```bash
cd projects/fpga-systems/Genesys2/cache-ip/basalt/build-gabbro
make lint          # verilator, -GCLK_HZ=100000000 -GAXI_DATA_WIDTH=64 -GNARROW_EN=0
make bitstream     # PREBUILD checks gabbro's bridge; needs gabbro's k7ddrphy_100mhz
```

Lint reads `basalt_gabbro_lint.f` (gabbro's lint list, PHY blackbox and
Xilinx primitive stubs, plus the client). It passes clean on the tree of
2026-12-06, which has the RID checker. `make bitstream` builds Chapter 3's bitstream.

## On the board

```bash
make program
python3 bin/run_basalt_ab.py --board genesys2 --keep-going \
    --level-json build-gabbro/results/k7_leveling.json    # under board_lock.sh
make smoke         # program; basalt_regs, init, write_read
```

`make run-basalt_ab` runs the same four sequences, but the shared `run-*`
rule forwards no `RUN_ARGS`, so `--level-json` cannot reach the runner that
way; `init` then levels again, which costs about 23 s and is otherwise
harmless. Run the script directly (inside `board_lock.sh --board genesys2`)
to reuse a leveling result.

The k7ddrphy's taps and bitslips survive the harness soft reset but not a
reprogram: level after every `make program`. `init` applies `--level-json`
when given (refusing a result taken at another clock), and otherwise runs
gabbro's `K7Leveling` itself and saves `build-gabbro/results/k7_leveling.json`.
Leveling and `write_read` run with the client in the bypass (its reset state),
so basalt never sees bring-up traffic; `init` refuses to start otherwise.

## One A/B row

### Figure 4.1: One basalt_ab row

![One basalt_ab row](../assets/graphviz/06_ab_measurement.png)

**Source:** [06_ab_measurement.dot](../assets/graphviz/06_ab_measurement.dot)

A row is a region of 64-byte lines in 8-beat bursts, a read depth (the read
engine's max outstanding), an AXI ID mode (`counter`: each burst its own ID;
`fixed`: one ID) and a seed. basalt's read table holds one read per ID, so on
a fixed ID it serves the engine's reads one at a time; how the bypass
serves them is the controller's behaviour (granite pipelines them, gabbro
does not; Board results below). Either way it is a measurement, not a
fault.

| Measurement | Source |
|---|---|
| Cycles | harness characterization timer: the direction's GO to its DONE |
| Read latency | the read histogram's exact mean / min / max (AR to first R) |
| Controller traffic | the client's `MEM_RD` / `MEM_WR` deltas per pass |
| basalt's view | its sixteen counters after rd2 and after the flush |
| Events | the tally bins, drop report, observer drop count and open classes (`l2_mon`) |

: What a row records

The cycle count here is the gabbro harness timer, GO to DONE, where rig (b)'s
granite harness counts first to last beat; compare rows within one rig, not
across the two. The default regions (16 KiB to 1 MiB) and depths (1, 4, 16)
are rig (b)'s; sizing them against larger caches comes with the larger
builds.

### Board results (2026-12-06)

First board run of the Chapter 3 bitstream (sha256 `a5052041...`, committed
as `results/board_2026-12-06/basalt_gabbro_2026-12-06.bit`). The smoke
passed (leveling at cdly 15, 256 transactions with 0 mismatched beats;
`write_read` CRC equal), then the A/B ran its 30 rows, exit code 0, and
every row passed:

- **Data:** 150 read passes (rd1, rd2 and flush through basalt; rd1 and
  rd2 through the bypass), 0 mismatched beats, 0 stray beats, every write
  response OKAY, `VICT_ERR` 0, 0 UNEXPECTED tally events.
- **Tally against counters:** the bins equal basalt's counters except in
  `256k_d16_counter` and `1m_d16_counter` (`RD_MISS`, `MSHR_FULL`), the only
  rows with drop reports (2 each): the observer dropped events under that
  load and reported them, as on rig (b).

| Rows | Depth 1 | Depth 4 | Depth 16 |
|---|---|---|---|
| Fit (16k-128k), counter IDs | 1.65x (11.0 vs 24.7) | 1.10-1.12x (22.0 vs 25.3-25.7) | 1.00-1.01x |
| Fit (16k-128k), fixed ID | 1.65x | 1.89x (49.7-50.0 vs 103.0-103.4) | 1.89x (66.5-66.9 vs 188.5-190.3) |
| Over capacity (256k, 1m), counter IDs | 0.72x (37.9 vs 24.7) | 0.74x | 0.94x |
| Over capacity (256k, 1m), fixed ID | 0.72x | 0.68x | 0.68x |

: rd2 cycles, bypass over basalt (above 1: basalt faster); in brackets the
rd2 read latency in cycles, basalt vs bypass

When the region fits, rd2 is all hits: 0 controller reads through basalt
against one per line through the bypass. Over capacity every line misses
and each miss drains a dirty victim, so basalt adds the fill and drain
to every read. Writes through basalt cost more than the bypass at depth 4
and above (0.73-0.78x when the region fits, 0.43-0.55x over capacity);
at depth 1 they are 1.09x when the region fits.

Against rig (b) on the Nexys A7 (granite, DDR2) the counter-ID rows and
every write ratio agree to within a few percent. The fixed-ID rows do not:
rig (b)'s bypass pipelines a single ID's reads and basalt, serving one read
per ID, loses there (0.55-0.64x when the region fits); gabbro's bypass
serves one ID's reads at 103-190 cycles each, so basalt's 11-cycle hits win
1.89x. That is gabbro's behaviour on a single ID, measured here as the
bypass baseline; it is not a basalt change.

### Perf pass (2026-12-06, evening)

Four bitstreams from the same clean tree, each run through all 30 rows, 0
failed rows (`build-gabbro/results/perf_2026-12-06/`). Three ran on a fresh
programming and passed every sequence. The victim-4 run reused a
programming an aborted run had left, so its register walk found
`MON_PERF_MASK` away from reset; its rows are unaffected (the directory's
README).
The baseline (victim 2) reproduces the first run's cycles exactly where the
region fits and within 0.2% over capacity.

| Build | Fit writes (16k, d4) | Over-capacity writes (1m, d4) | Over-capacity rd2 (1m, d16) |
|---|---|---|---|
| Baseline, victim 2 | 2,832 | 302,529 | 140,096 |
| Victim 4 | 2,832 | 246,191 | 140,100 |
| Copy-start trim + victim 4 (adopted) | 2,704 | 245,174 | 140,014 |
| Trim + victim 4 + MSHR 16 | 2,704 | 245,168 | 131,121 |
| Bypass (same run as the adopted build) | 2,167 | 138,169 | 131,109 |

: basalt's cycles per pass, by build (bypass shown for scale)

- **The copy-start trim** (basalt MAS 2.6) starts a write's copy at its
  verdict when nothing holds it. Every write that copies is a cycle
  shorter: the fit write passes go from 11.0 to 10.6 cycles a line, and
  depth-1 writes from 26.0 to 25.0.
- **Victim 4** removes nearly every victim-full stall over capacity
  (15,068 to 252 at 1m depth 4). Write passes there run 13-19% faster.
  Reads over capacity do not move: the fill and the victim drain both go
  to DRAM.
- **MSHR 16** brings the two over-capacity depth-16 counter-ID read rows to
  the bypass, and nothing else. It is not adopted at +4,350 LUTs.
- The write pass was still bound at about 11 cycles a line by basalt's two
  write slots (basalt ISSUE-006). The third slot below takes it to the W
  channel's 8.

### Three write slots (2026-12-06, night)

basalt TASK-003 made the write slots a parameter (`WR_SLOTS`, 2 to 4). Built
at 3 and 4 with victim 4, each on a fresh programming: all four sequences
pass, 30/30 rows, 0 failed rows (`build-gabbro/results/wrslots_2026-12-06/`).

| Rows | 2 slots | 3 slots | 4 slots | Bypass |
|---|---|---|---|---|
| Fit write pass (16k, d4) | 2,704 | 2,069 | 2,069 | 2,201 |
| Fit write pass (16k, d16) | 2,704 | 2,069 | 2,069 | 2,071 |
| Over-capacity write pass (256k, d4) | 53,477 | 38,822 | 38,086 | 34,553 |
| Over-capacity write pass (1m, d4) | 245,174 | 173,243 | 168,035 | 138,201 |

: basalt's write-pass cycles by write slots (bypass from the 3-slot run)

Where the region fits, the write pass reaches the W channel's bound, 8.08
cycles a line, and basalt is 1.00-1.06x the bypass instead of 0.73-0.78x.
Over capacity writes run 27-29% faster. Depth-1 writes and every read pass
are unchanged. The fourth slot adds 1-3% over capacity only, so the rig
builds 3.

### Writes that evict dirty lines (2026-12-07)

basalt TASK-004 removed three serial costs from an allocating write that
evicts a dirty line: the write now follows its victim's copy-out beat by
beat instead of waiting for the whole copy, the copy engine streams lines
back to back, and the drain sequencer queues the next AW under the current
W beats (basalt MAS 2.6, 2.7). Built at 3 write slots with victim 4 and 8,
each on a fresh programming: all four sequences pass, 30/30 rows, 0 failed
rows (`build-gabbro/results/dirty_2026-12-07/`).

| Rows (cycles a line) | Before (victim 4) | TASK-004, victim 4 | TASK-004, victim 8 | Bypass |
|---|---|---|---|---|
| Over-capacity write pass (256k, d4) | 9.48 | 9.04 | 8.07 | 8.44 |
| Over-capacity write pass (256k, d16) | 9.47 | 9.04 | 8.07 | 8.01 |
| Over-capacity write pass (1m, d4) | 10.57 | 9.81 | 8.12 | 8.43 |
| Over-capacity write pass (1m, d16) | 10.57 | 9.81 | 8.12 | 8.00 |
| Over-capacity write pass (1m, d1) | 33.75 | 25.88 | 25.88 | 28.36 |

: basalt's over-capacity write passes after TASK-004

With 4 entries the victim buffer bounds the new path (victim-full on 10,411
of 16,384 lines at 1m d4); with 8 the write pass sits at the W channel's
bound, 0.96-1.01x the bypass, and victim-full drops to 187. The fit rows and
every read pass are unchanged. The rig builds victim 8: basalt 9,680 LUT /
6,163 FF against 9,313 / 5,946 at victim 4 (the RTL change itself is
area-neutral). Three placements at victim 8: AltSpreadLogic_high WNS +0.230
(the board bitstream; that path is gabbro's read-converter reset fanout,
basalt's own paths are not among the 20 worst), Explore +0.737, ExtraNetDelay_high
+0.845 ns; WHS +0.015 / +0.042 / +0.049; 0 failing endpoints.

### Read misses (2026-12-08)

basalt TASK-005 took two cycles out of a read miss: a fill whose victim is
clean issues its AR the cycle after the verdict instead of three cycles
after it (basalt MAS 2.4, 3.1). One programming: all four sequences pass,
30/30 rows, 0 failed rows (`build-gabbro/results/readmiss_2026-12-08/`).

| Row (rd2, the over-capacity re-read) | Before (TASK-004) | TASK-005 | Bypass |
|---|---|---|---|
| 1m d1 counter, cycles | 785,450 | 730,272 | 567,994 |
| 1m d4 counter, cycles | 196,631 | 186,413 | 145,997 |
| 1m d16 counter, cycles | 140,094 | 139,934 | 131,109 |
| 1m d4 fixed, cycles | 679,042 | 638,974 | 464,749 |
| 1m d4 counter, mean AR to first R | 38.0 | 35.5 | 25.6 |

: basalt's over-capacity read passes after TASK-005

The ratio to the bypass at 1m d4 counter goes from 1.35x to 1.28x. Counter
rows at depth 1-4 cannot reach the bypass: basalt's lookup sits in front of
every miss. Fit rows and every write pass are unchanged.

One cost: the first over-capacity pass (rd1) on fixed-ID rows at depth 4
and 16 is 3-6% slower (1m d4 fixed 710,381 -> 755,179 cycles). basalt's
own part of each miss is shorter there too; the time is lost inside gabbro,
whose AR to first DRAM read grows when the AR arrives two cycles sooner
after the previous read (basalt TASK-005 has the trace).

Three placements: AltSpreadLogic_high WNS +0.521 (the board bitstream),
Explore +0.975, ExtraNetDelay_high +0.568 ns; WHS +0.009 / +0.032 / +0.050;
0 failing endpoints.

Rows, CSV and logs: `build-gabbro/results/basalt_ab_board_2026-12-06_20261206_185252.json`,
`build-gabbro/results/board_2026-12-06/` (`csv/`, `smoke.log`, `ab.log`,
the leveling result).
