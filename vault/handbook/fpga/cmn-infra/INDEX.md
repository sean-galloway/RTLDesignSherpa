---
title: FPGA common infrastructure
summary: Cross-cutting, board-agnostic FPGA method + the shared host py stack.
---

# FPGA -- common infrastructure

Canonical ideas and shared code used across every board and component. Anything
board- or component-specific does NOT live here -- it nests under a board (see
the [FPGA area](../INDEX.md) "Boards / components").

## Canonical patterns
- [[uart-harness]] - one host program against sim and silicon; includes the
  anti-pattern (a private bridge class in a testbench) and what it cost, and
  the rule that a bitstream property (clock plan, read-path pair, beat width)
  is read from the bitstream's registers, never carried in the environment
- [[host-stack]] - the shared py transport stack that pattern is built on
  (board/port discovery -> UARTAxiBridge -> Device/DeviceBus, registers by name)
- [[one-source-config]] - board and sim elaborate from ONE cfg package; a
  restated literal is how they drift, silently and green
- [[sequences]] - named, ordered, dependency-checked campaign steps
  (projects/fpga-systems/bin/sequence.py); one init, N tests, transport injected
- [[litedram-phy-leveling]] - our controllers on LiteDRAM's a7 / k7ddrphy have
  no BIOS: the host levels the PHY (per-lane bitslip x IDELAY); pass is
  beats_mismatched, never the read CRC
- [[launch-go]] - every environment starts all its engines with ONE GO write;
  a UART write takes >= 16 ms, so two start writes never overlap two engines
  (the cache-ip dual sweeps ran sequentially from bin 1 to bin 7)

## Where things live
- [[area-structure]] - board / component / build under projects/fpga-systems,
  and the four homes a shared thing can have (the fifth, invented one, is the
  mistake)
- [[flow-migration]] - moving a pre-migration flow in: copy never move, pin the
  roots with ':=', check source provenance before believing a build

## Build + timing process
- [[build-flows]] - Vivado batch flow, board switches, bitstream naming
- [[flow-layout]] - the shared build skeleton and the filename prefixes make
  discovers by; why paths anchor instead of counting levels
- [[timing-closure]] - the triage order when timing fails
- [[timing-triage-tool]] - bin/vivado_timing_failures.py (bucketizes fails)
- [[board-vs-rtl]] - a sweep delta is a design delta only after a from-reset
  run matches the RTL cosim (CRC and fill count); leftover cache state and a
  timing-marginal build both move counts with the data still correct

## Board handling
- [[boards]] - the projects/fpga-systems/bin/boards registry: JTAG serials, UART chips, the
  gotchas that eat an afternoon
