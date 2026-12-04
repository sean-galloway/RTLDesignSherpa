# basalt on the Nexys A7: rig (b), basalt in front of granite

basalt TASK-001 rig (b) (basalt PRD D11, criterion 5 on real DRAM). basalt sits
between granite's own characterization engines and granite (DDR2, 75 MHz) on
the Digilent Nexys A7-100T. A bypass in the same bitstream gives the no-L2
side, so both sides run on one placement.

The traffic is granite's engines, not the onyx pair. The reference harness and
granite together synthesize at 75,724 LUTs, against the XC7A100T's 63,400
(measured 2026-12-03).

Method lives in the handbook, not here:

- [[uart-harness]], [[host-stack]] and [[sequences]] for the host program;
- [[build-flows]] for the build, lint, smoke and false paths;
- [[register-testing]] for the walk that runs first.

## Layout

| Path | What |
|---|---|
| `rtl/granite_ext_client.sv` | basalt (`basalt_top` defaults, `USE_MONITOR` 1) and its bypass; the client's registers; basalt's MonBus group and tally |
| `rtl/filelists/` | `granite_ext_client.f`; `basalt_granite.f` (the board build: `GRANITE_EXT_CLIENT` + granite's harness) |
| `bin/` | `run_basalt_ab.py` (runner), `seq_basalt_regs.py`, `seq_basalt_ab.py`, `basalt_env.py` |
| `host/` | `basalt_client_regmap.py` (the client's regmap), `basalt_tally_cnt_regmap.py` (the tally bins), `basalt_client.py`, `basalt_mon.py`, `basalt_ab.py` (libraries) |
| `dv/` | `basalt_granite_tb_top` and `test_basalt_granite.py`: the board's sequences over the sim UART |
| `build-granite/` | the bitstream: variables-only Makefile, the XDC (a symlink to granite's), `results/` |

: Area layout

The build is granite's own `granite_char_top`, with granite's tcl and
generated a7ddrphy. `GRANITE_EXT_CLIENT` makes two changes:

- **The insertion point.** The harness opens `EXT_AXI` between its engines and
  its controller and puts `granite_ext_client` there.
- **The register window.** The bridge's spare `obs_apb` window at
  `0x0009_0000` carries the client's registers.

`EXT_AXI` is 0 on every granite build. The client's `CTRL` configuration fields
and basalt's observer configuration (`MON_CTRL` .. `MON_WIN_HI`) are false
paths in granite's XDC, with `-quiet`, so a build without the client is
unaffected.

basalt's own MonBus observer is on (`USE_MONITOR` 1): block observers stay on
in board builds; only the ocelus AXI bus monitors are left out. It is
drop-and-count and never backpressures basalt, so it does not change the
measured path. Its stream goes through `monbus_axil4_group_1wr` into
`monbus_tally_axil` (the ref rig's chain, one source, no arbiter), all inside
the client, and the host reads the bins through apertures of the same window:
no bridge change.

## Client registers (`0x0009_0000`, `host/basalt_client_regmap.py`)

| Offset | Name | Access | Contents |
|---|---|---|---|
| `0x00` | ID | RO | `0x4241_5331` |
| `0x04` | CTRL | RW | `l2_en`; `cache_ovr_en` and `cache_ovr` (see below) |
| `0x08` | CNT_SEL | RW | Which basalt counter `CNT` reads (MAS 4.2 order) |
| `0x0C` | CNT | RO | That counter |
| `0x10` / `0x14` | MEM_RD / MEM_WR | RO | AR / AW handshakes at the controller, on either path |
| `0x18` | CNT_CLEAR | WO | Write 1 to clear every counter |
| `0x1C` | STATUS | RO | `[0] l2_active`, the selection in effect; `[15:8]` / `[23:16]`, transactions in flight at the engine / controller port |
| `0x20` | MON_CTRL | RW | basalt observer `[0] enable`, `[1] perf_enable`, `[2] error_enable` (reset 1), `[3] win_enable` (reset 0) |
| `0x24` | MON_PERF_MASK | RW | `[15:0]`, bit set = class dropped; reset `0x00FF` (classes 0-7 masked, 8-10 open) |
| `0x28` / `0x2C` | MON_PKT_MASK / MON_ERR_MASK | RW | `[15:0]` packet-type / error-code masks (reset 0) |
| `0x30` / `0x34` | MON_WIN_LO / MON_WIN_HI | RW | the inclusive line-base window (with `win_enable`) |
| `0x38` | MON_STATUS | RO | `[7:0]` the observer's saturating drop count |
| `0x3C` | TALLY_CTRL | RW | `[0] clear` (write 1, a pulse, reads 0), `[1] freeze` (a level) |
| `0x400` | TALLY_CNT | RO | the tally bins, 8 B apart: bins 0-15, UNEXPECTED at `0x480` (`host/basalt_tally_cnt_regmap.py`) |
| `0x800` | TALLY_CFG | RW | writes go to the tally's config-write port, reads to its config-read port, at the tally's own offsets (`tally_regs_top_regmap.py`) |

: granite_ext_client registers

The `CTRL` fields:

- **`[0] l2_en`:** the request. 1 = through basalt; 0 = the bypass, and the
  reset value. The selection changes only when both ports are quiet, with
  nothing in flight and no request waiting. A flush's Device reads return
  before the victim drains they started get their BRESP, and switching then
  would cut a drain off (found on the counter-ID rows, 2026-12-03).
  `STATUS.l2_active` shows when the change took effect, and the host waits
  on it.
- **`[4] cache_ovr_en` and `[11:8] cache_ovr`:** the AxCACHE basalt sees, reset
  to 1111. With 1111, whole-line accesses allocate. With 0000 (Device), every
  access evicts the held line and drains it if dirty; that is the flush.

Request a change with the engines idle and basalt flushed.

The tally's profile (`host/basalt_mon.py`) bins every key basalt emits: the
eleven perf classes, codes `0x30`-`0x3A` (RD_HIT, RD_MISS, WR_ALLOC, WR_MERGE,
PASS, EVICT, FILL, VICTIM, VICT_ERR, MSHR_FULL, VICT_FULL) in bins 0-10, and
the drop report (PktTypeError, code `0x09`) in bin 11. UNEXPECTED reads 0 on a
healthy run. A tally access holds PREADY low until the tally answers.

## Running it

Sim, then build:

```bash
cd dv/tests && make clean-all && make run-all-gate-parallel
cd build-granite && make lint && make bitstream
```

On the board:

```bash
make smoke            # program; basalt_regs, init, write_read, memtest
make run-basalt_ab    # basalt_regs, init, write_read, basalt_ab -> results/*.json
```

`run_basalt_ab.py --mon-classes` chooses the observer's open classes for the
rows: `all` (the default), `reset` (the reset masks), `none`, or a comma list
(`rd_hit,rd_miss,evict`).

A `basalt_ab` row is a region of 64 B lines in 8-beat bursts, a read depth (the
engine's max outstanding) and a seed. Each side writes the region and reads it
twice. basalt's side then flushes it, and its CRC checks the data basalt
drained against granite. Every read pass checks its CRC.

The measurements and their sources:

| Measurement | Source |
|---|---|
| Cycles | granite's harness timer, first to last beat |
| Read latency | granite's exact histogram statistics |
| Traffic | the client's controller-port counters and basalt's counters |
| Events | basalt's observer: the tally bins, the drop count, the open classes (`l2_mon`, beside each counter snapshot) |

: What a basalt_ab row records
