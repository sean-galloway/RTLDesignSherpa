# ISSUE-007: axi4_master_rd_crc_check never checks RLAST against ARLEN, and its hash address is INCR-only

**Priority:** P2
**Status:** open (2026-12-06)
**Owner:** TBD

Raised by the independent review of rtl/amba BUG-043's fix (finding 5),
out of that bug's scope. Not fixed.

## Observation

`rtl/amba/shared/axi4_master_rd_crc_check.sv`:

- **RLAST position is not checked.** A burst ends at whatever beat carries
  RLAST; nothing compares that beat's index with the AR's ARLEN. A slave
  that ends a burst early (under-delivery) or late (over-delivery) passes
  silently in hash mode (1) and fill mode (2): every beat it does deliver
  compares clean, and the run completes on the count of RLASTs. In LFSR
  mode (0) the arrival-indexed LFSR usually shows it as mismatches on the
  following bursts, but only as a side effect. A beat after the outstanding
  bursts are all closed is drained as a stray; a short or long burst with
  its own ID is not.
- **The hash address assumes INCR.** The per-beat expected address is
  `base + (beat << size)` (the outstanding-AR table's base plus the slot's
  beat count, BUG-043), which is right for INCR only. `cfg_axi_burst` is
  programmable, so a WRAP or FIXED run in hash mode compares the wrong
  addresses (the pre-BUG-043 `r_beat_addr` walk had the same limit).

## Options

1. Store ARLEN per slot (8 bits; the slot already keeps its beat count)
   and flag a beat whose RLAST does not sit on beat ARLEN, and a beat
   numbered past ARLEN, as a protocol error (a new sticky + count, or
   folded into the stray pair).
2. Compute the WRAP and FIXED beat address in compare stage 2 (it already
   registers the address), or refuse hash mode for a non-INCR program
   (a config guard like BURST_LEN_MULTIPLE's).

Either touches every char harness's CSR status view if a new output is
added; decide whether the count gets its own register.
