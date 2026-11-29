# ISSUE-001 — build-tetrad answered one UART read with ERR

**Status:** closed 2026-11-29 (no action: test-procedure race, not a design fault) · **Filed:** 2026-11-26 · **Area:** projects/components/riscv-ip/gatling-rv32i (board: projects/fpga-systems/NexysA7/riscv-ip/gatling/build-tetrad)

## What happened

The first `make host-gatling_tetrad` after the first `make program` of the
build-tetrad bitstream (2026-11-26 ~22:42) read the harness ID correctly,
then got `ERR` for the second command, a read of gatling_mem_bram's BUILD_ID
(`0x2_0004`) through the AXIL split. The host crashed on the `None` it
returned (a host bug, since fixed: see below).

## Why it is an issue, not noise

`uart_axil_bridge` answers `ERR` only when the AXI read or write response is
not OKAY. Nothing on that path produces one: `gatling_mem_bram`,
`gatling_tetrad_harness` and `gatling_tetrad_axil_split` all return OKAY
constants, and the bridge's own masters have no timeout. So either a response
with a non-zero RRESP reached the bridge, or the bridge sent ERR for another
reason; neither is explained.

## What has been tried

- Same two reads, six times each, right after a second `make program`: clean.
- 40 port opens (with the host's autodetect, as the failing run did) x 4
  reads alternating the two slaves: 160 reads, clean.
- Three full host runs (smoke + tetrad at N = 96 twice and N = 384): clean.
- The UART-equivalence sim of the same rig passes every run.

## Next

- Capture `m_rresp` / `s_rresp` at the split with an ILA, triggered on the
  bridge's ERR load, across repeated program-then-run cycles.
- Check the bridge parser's state after configuration (the line idles high
  only once the FPGA drives nothing on it; a framing glitch at power-on could
  leave a partial command).

## Resolution (2026-11-29)

Not gatling and not the tetrad: the host talked to the bitstream that was on
the board BEFORE the tetrad was programmed.

- The program step ran as `setsid timeout 300 make program ...; echo rc=$?`.
  Plain `setsid` forks when the caller leads its process group, so `rc=0`
  came back at 06:40:54Z while Vivado kept going in the background.
- The session transcript orders the events: the host started at 06:41:15Z
  and got `ERR` at 06:41:17Z; `program_run.log` shows the device programmed
  at 22:41:20-27 local (06:41:20-27Z), after the host had already failed.
  The direct reads at 06:41:35Z, the first after programming finished,
  were all correct, and so was every run since.
- "Read the harness ID correctly" was never established. `smoke()` read the
  ID and BUILD_ID first and compared afterwards, so the BUILD_ID read raised
  before the ID was checked.
- The failure matches the granite DDR2 char harness, which the other session
  had on this Nexys: on 2026-11-27 that bitstream answered 0x4_0100 with 0x0
  and 0x2_0004 / 0x2_0000 with `ERR`, the same pattern.
- In the tetrad RTL every response source is a constant OKAY
  (`gatling_mem_bram`, `gatling_tetrad_harness`; the split only muxes), so
  this design has no way to answer `ERR`.

Changes:
- `gatling_tetrad_programs.smoke()` checks the harness ID before any other
  read and stops with "the board is not running the tetrad bitstream".
  `test_gatling_tetrad_board_uart.py -k smoke` passes from clean (238 s).
- Handbook [[boards]] gotchas: use `setsid -w` when the next step needs the
  board, and check the ID before any other read.

The ILA soak in "Next" is not needed.
