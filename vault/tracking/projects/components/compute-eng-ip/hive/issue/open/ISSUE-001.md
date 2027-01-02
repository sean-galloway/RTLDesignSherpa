# ISSUE-001: Packet strobes can be lost across `traffic_counter` clock domains

**Priority:** P2
**Status:** open -- 2026-12-31
**Owner:** TBD

## Anomaly

`traffic_counter.sv:66-74,95-143` synchronizes each packet strobe with a dual-flop synchronizer and then detects its rising edge. Source-domain events narrower than the monitor-clock sampling interval can coalesce or disappear, so exact per-event counts require a rate assumption or a different event-crossing mechanism.

## Expected investigation

Define the legal source/monitor clock ratios and minimum strobe widths, then exercise back-to-back events at those ratios. Replace the current assumption with an event FIFO/handshake or document why the current scheme is sufficient.

## Current evidence

The existing SM test holds strobes for multiple cycles, and the entire wrapper is skipped while `engine_monitor_top` is absent. This is an integration risk and coverage gap, not a confirmed default-configuration datapath failure. Found by the compute-eng-ip audit.
