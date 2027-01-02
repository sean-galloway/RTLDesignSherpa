---
title: Full Ocelus is not currently amenable to FPGA optimization
summary: Measured LUT/FF-to-RAM attempts did not spend RAM or reduce cost; use monitor-lite on FPGA unless full-only behavior is mandatory.
---

# Full Ocelus is not currently amenable to FPGA optimization

The full Ocelus monitor is an ASIC-shaped structure. Its transaction CAM,
reporter snapshots, and AW/B ordering metadata require parallel reads and
per-entry updates. Those access patterns do not map to block RAM merely by
changing reset style or allocator logic. A useful RAM-backed implementation
would require a different microarchitecture: banked or serialized reads,
different allocation, and possibly replicated payload storage.

The 2026-11-22 full-observer campaign measured CAM payload reset removal,
reporter snapshot reset removal, and a lowest-set allocator on identical
Kintex-7 and Artix-7 configurations. All three were rejected. They did not move
storage into BRAM, left LUTRAM unchanged, and increased LUTs or produced
inconsistent timing. The AW/B-order correctness structures subsequently added
still more LUTs and flops. No FPGA efficiency improvement resulted, and the
full observer variants and optimization collateral were reverted.

Use monitor-lite as the FPGA default. Full Ocelus is justified only when its
unique behavior is mandatory and the integration accepts the measured area and
timing cost. Do not claim a LUT/FF-to-RAM improvement from reset removal or
allocator rewrites alone.

Any future attempt must begin with a RAM-oriented microarchitecture and prove,
at identical parameters and traffic:

- exact transaction attribution and passivity, including filtered and refused
  commands, same-ID responses, saturation, clear, and reuse;
- the actual BRAM/LUTRAM increase and LUT/FF reduction after place and route;
- timing on both FPGA families, not only simulation or synthesis estimates.

The AW/B ordering and command-refusal correctness fixes are independent of this
optimization verdict and remain in the shared monitor.

Related: [[area-measure-by-hierarchy]], [[transaction-monitor-keys]],
[[monbus-is-a-low-bandwidth-channel]].
