# basalt on the Genesys 2: basalt in front of gabbro

basalt TASK-002. basalt (the cache-ip write-back L2) sits between gabbro's
characterization engines and the gabbro DDR3 controller (100 MHz, LiteDRAM
k7ddrphy) on the Digilent Genesys 2. A bypass in the same bitstream gives the
no-L2 side, so both sides run on one placement. It is rig (b)
(`../../../NexysA7/cache-ip/basalt/`, basalt in front of granite on the
Nexys A7) moved to the Kintex-7, which has the room and the margin for the
larger cache configurations.

The system book: `../docs/basalt_FPGA_System_v0.1.pdf`, in the cache-ip
group docs (sources in `docs/basalt_fpga_system/`). Method lives in the handbook, not here:

- [[uart-harness]], [[host-stack]] and [[sequences]] for the host program;
- [[build-flows]] for the build, lint, smoke and false paths;
- [[register-testing]] for the walk that runs first.

## Layout

| Path | What |
|---|---|
| `rtl/gabbro_ext_client.sv` | the name gabbro's top instantiates; a wrapper of rig (b)'s `granite_ext_client` (basalt at `basalt_top` defaults, `USE_MONITOR` 1, the bypass, the registers, the MonBus group and tally), used unchanged |
| `rtl/filelists/` | `gabbro_ext_client.f`; `basalt_gabbro.f` (the board build: `GABBRO_EXT_CLIENT` + gabbro's board list) and `basalt_gabbro_lint.f` |
| `bin/` | `run_basalt_ab.py` (runner), `seq_gabbro_bringup.py` (`init`, `write_read` on gabbro's host), `basalt_env.py` (path setup, rig (b)'s API) |
| `dv/` | `basalt_gabbro_tb_top` and `test_basalt_gabbro.py`: the board's sequences over the sim UART |
| `build-gabbro/` | the bitstream: variables-only Makefile, `fpga/tcl/create_project.tcl` (sources gabbro's, adds the generics and `basalt_client.xdc`), symlinks to gabbro's `build_all.tcl` and XDCs, `results/` |
| `docs/` | the system book sources and its generate script (the PDF/DOCX land in `../docs/`) |

: Area layout

The client's host libraries and its `basalt_regs` / `basalt_ab` sequences
are rig (b)'s, by reference (`../../../NexysA7/cache-ip/basalt/host`, `bin`).

The build is gabbro's own `gabbro_char_top` with gabbro's tcl, generated
k7ddrphy and XDCs. `GABBRO_EXT_CLIENT` makes two changes:

- **The insertion point.** The harness opens `EXT_AXI` between its engines
  and its controller and the top puts `gabbro_ext_client` there.
- **The register window.** gabbro's generated 1x4 bridge
  (`../../mem-ctrl-ip/gabbro/rtl/bridges/`) has `obs_apb` at `0x0009_0000`,
  rig (b)'s address, for the client's registers; without a client the harness
  answers it.

And three generics: `AXI_DATA_WIDTH` 64 (basalt builds only at `BUS_WIDTH`
64; `gabbro_top_geared`'s converters gear 64 to 256, on both A/B sides),
`NARROW_EN` 0 (every burst reaching the controller is full width; the
reasoning is in `build-gabbro/Makefile`) and gabbro's `CLK_HZ`.

`EXT_AXI` is 0 on every gabbro build. The client's `CTRL` configuration
fields and basalt's observer configuration are false paths in
`build-gabbro/fpga/constraints/basalt_client.xdc`, which only this build
reads.

## Client registers (`0x0009_0000`)

The same window as rig (b): its README and `granite_ext_client.sv`'s header
are the reference (ID `0x4241_5331`, `CTRL.l2_en` / `cache_ovr`, `CNT_SEL` /
`CNT`, `MEM_RD` / `MEM_WR`, `STATUS.l2_active`, `MON_*`, the tally apertures
at `0x400` and `0x800`). The selection changes only when both ports are quiet.

## Running it

Sim, then build:

```bash
cd dv/tests && make clean-all && make run-all-gate-parallel
cd build-gabbro && make lint && make bitstream
```

On the board (the k7ddrphy must be levelled after every programming):

```bash
make smoke                                    # program; basalt_regs, init, write_read
python3 bin/run_basalt_ab.py --board genesys2 --keep-going \
    --level-json build-gabbro/results/k7_leveling.json   # inside board_lock.sh
```

(`make run-basalt_ab` works too, but the shared `run-*` rule forwards no
`RUN_ARGS`, so it always re-levels.)

Without `--level-json`, `init` runs gabbro's leveling and saves
`build-gabbro/results/k7_leveling.json`. Rows go to
`build-gabbro/results/basalt_ab_*.json`; what a row records is rig (b)'s
(its README's table), with the cycle count from gabbro's harness timer
(GO to DONE).

Status (2026-12-06): the sim gate and func pass, exit code 0, 0 mismatched
beats on every row. The 2026-12-05 flush failure on `16k_d8_counter` was the
engines' read checker matching R to AR in AR order against basalt's legal
cross-ID reorder. That is rtl/amba BUG-043, now fixed by matching on RID;
basalt BUG-001 closed against it. The bitstream closes at +0.735 to +0.804 ns
over three placements (sys 100 MHz, 0.200 ns budget;
`build-gabbro/results/checker_rid_2026-12-06/`). First board run 2026-12-06
(`build-gabbro/results/board_2026-12-06/`): smoke and all 30 A/B rows pass,
0 mismatched beats; read speedups and the fixed-ID difference from rig (b)
are in the book, Chapter 4. Perf pass the same evening
(`build-gabbro/results/perf_2026-12-06/`): basalt's copy-start trim and a
4-entry victim buffer (now this rig's default; geometry is set per build with
`BASALT_CACHE_KB` / `_WAYS` / `_MSHR_COUNT` / `_VICTIM_DEPTH`, reported in
the client's `GEOM` register). Over-capacity writes -13..-19%, fit writes
-4.5%; three placements +0.565..+0.946 ns. Then basalt's third write slot
(TASK-003, `build-gabbro/results/wrslots_2026-12-06/`, now this rig's
default): fit write passes at the W channel's 8 cycles a line, over-capacity
writes -27..-29%; three placements +0.831..+0.981 ns. Then basalt TASK-004
(`build-gabbro/results/dirty_2026-12-07/`): the allocating write follows its
dirty victim's copy-out beat by beat, the copy engine streams back to back
and the drain sequencer queues the next AW under the current W, with an
8-entry victim buffer (now this rig's default): over-capacity write passes
8.12 cycles a line (10.57 before), 0.96-1.01x the bypass; 30/30 rows, 0
failed; three placements +0.230..+0.845 ns (the +0.230 path is gabbro's
read-converter reset fanout, not basalt). Then basalt TASK-005
(`build-gabbro/results/readmiss_2026-12-08/`, now this rig's build): a
clean-victim fill's AR leaves the cycle after the verdict, 2 cycles off
every read miss; over-capacity re-reads 1.28x the bypass at 1m d4 (1.35x
before); first-pass fixed-ID rows at depth 4+ 3-6% slower, lost inside
gabbro; 30/30 rows; three placements +0.521..+0.975 ns.
