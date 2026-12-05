## Lossless onyx and jet-prime observers on rig (a): build l2h against l2g

Build `l2h` (`build-bringup/fpga/bitstream/ref_onyxl2_l2h_2026-12-05.bit`,
ExtraTimingOpt placement, md5 803c5f233ee838e8cd8ebc1657bb3a1e, sha256
35c03c7f487c98b218a42815dfcd749667f3a9a5a6d5680f3bc85cfd24b82b24) is l2g
plus three uncommitted changes, built from a snapshot of the working tree
taken 2026-12-05T16:39:45Z:

1. onyx_monlite: per-class 32-deep queues, exact event stamps, per-requester
   LOCK_WAIT (`onyx-ace-ccu/rtl/fub/onyx_monlite.sv`, `rtl/top/onyx_top.sv`).
2. jet-prime observers: `l1_mon_group_queue` (new; per-class type/code
   parameters) behind `l1_monlite` and `jet_prime_monlite`, and
   `jet_prime_mon_merge` (new; per-client skids) in `jet_prime_top` /
   `jet_prime_ace_top`, with `jet_prime_coh_core` and the filelists.
3. A `pblock_u_mem` constraint (`fpga/constraints/ref_genesys2_top.xdc`,
   RAMB36 X3..X6 rows 0..39, IS_SOFT FALSE).

The build ran from the snapshot with `REPO_ROOT` pointed at it. The md5 of
every changed RTL file and the XDC matched the working tree, and the synth log
elaborates `onyx_monlite`, `l1_monlite`, `l1_mon_group_queue`,
`jet_prime_monlite` and `jet_prime_mon_merge` from the snapshot paths. The
only sources it read from outside the snapshot were two unchanged `vendor/`
files. Board sweeps: `perf_sweep_onyxl2_l2h_*_20261205T170024Z.json`.

### Timing, l2h (`results/budget_l2h_2026-12-05/`)

0.2 ns setup uncertainty is in the XDC. All four placements are distinct:
their placer checksums are 5a805b5a, ebc0b090, 95051de8 and 13b8b2caf, and
their routing checksums also differ.

| Placement | WNS | Failing endpoints | WHS | LUT | FF | BRAM | Worst path | u_mem worst | Worst observer endpoint (drain lane -> tally) | onyx_monlite | l1_monlite / group queue | jet_prime_monlite | jet_prime_mon_merge |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Default | +0.484 | 0 | +0.047 | 42,463 | 37,490 | 228 | u_ref1 `u_coh/u_fill/u_stage` -> `u_control/r_sn_state_reg[1]` | +1.568 | +0.939 | +1.777 | +3.083 | +3.397 | +2.809 |
| Explore | +0.447 | 0 | +0.049 | 42,463 | 37,490 | 228 | basalt `u_rtab/r_he_ptr_reg[3]` -> `u_data` way 5 BRAM ADDRB | +1.614 | +0.961 | +1.901 | +2.850 | +3.655 | +2.539 |
| ExtraTimingOpt | +0.696 | 0 | +0.053 | 42,528 | 37,490 | 228 | u_ref1 `u_control/r_lk_addr_reg[11]_rep__0` -> `u_fill/r_slot_set_reg[5][3]` CE | +1.834 | +1.185 | +1.778 | +2.811 | +3.703 | +2.948 |
| AltSpreadLogic_high | +0.766 | 0 | +0.053 | 42,528 | 37,490 | 228 | u_ref1 `u_control/r_lk_addr_reg[11]_rep__0` -> `u_cpu` rsp-stage LUTRAM WE | +1.866 | +1.107 | +1.662 | +3.340 | +2.976 | +3.088 |

Observer columns give the worst setup slack into each module's sequential
cells (`timing_observer.txt`).

- All four pass the bar: WNS > 0 with the uncertainty included, 0 failing
  endpoints, and every WNS above +0.44 ns. l2g had +0.050 / +0.082 / +0.398
  (Explore / Default / ExtraTimingOpt, which converged with
  AltSpreadLogic_high).
- u_mem is no longer the worst path in any placement. Its worst endpoint is
  +1.57 to +1.87 ns, all 128 RAMB36 sit in the pblock, and no BRAM is placed
  outside it (`umem_placement.txt`, `pblock_utilization.txt`).
- Against l2g ExtraTimingOpt (42,443 LUT / 37,969 FF), l2h ExtraTimingOpt
  has +85 LUT and -479 FF.
- **Review-flagged round trip.** The path from an observer's `r_out_valid`,
  through `jet_prime_mon_merge`'s pick and `in_ready`, back into
  `l1_mon_group_queue` / `jet_prime_monlite` (`w_out_load`, read pointer,
  `r_out_pkt`, `r_done`) has no timing path in any l2h placement. Traced
  through the merge's 479 combinational cells on each cache, it gives 0 paths
  (`timing_merge_roundtrip.txt`), so the round trip is gone after the fix.
- In the pre-fix build (`budget_l2h-pre_2026-12-05/`, ExtraTimingOpt and
  AltSpreadLogic_high, one shared placement) the same path existed. It was
  6 to 7 logic levels and crossed between the two observers in a cache; its
  worst slack was +3.949 ns, `u_jet_prime_monlite` `r_out_valid` ->
  `u_monlite` group queue `rd_empty`.

### Board, l2h against l2g

The sequence is l2g's, on the Genesys2 (JTAG 200300B818A0), under
`board_lock.sh --board genesys2` with `setsid -w`:
- program, `init`, dfirst at lat 0 / 128;
- `init smoke`;
- single / dual / hot at lat 0 / 16 / 32 / 64 / 128;
- `init smoke io`.

Every sweep used `--count 20000`, l2g's count, which the JSON headers
confirm. All 21 steps returned rc 0, and the session rc was 0.

Columns:
- **basalt exact** uses the pairing in `l2_compare_l2g_vs_l2f.md`.
- **onyx exact** means bins 11 / 12 / 14 / 15 / 16 (TXN_START, MEM_READ,
  READ_WASTED, ABSORB, WRITEBACK) equal the host's onyx counters (txn,
  mem_read, read_wasted, absorb, wb).
- **onyx lost** is `L2_CNT_SEL` 17.
- **onyx drop rpts** is bin 17.
- **L1 drop rpts** are bins 10 (core l1_monlite), 4 (AXI transport) and 25
  (J7 jet_prime_monlite).
- **errors** counts err_flag on either injector plus runs that did not finish.
- **CRC == l2g** compares rsp_crc and wdata_crc on both injectors.
- **cyc/txn == l2g** counts cells whose run cycles on both injectors equal
  l2g's.

| Sweep | MEM_LAT | Cells | basalt exact (l2h) | basalt exact (l2g) | basalt drop rpts | basalt lost | onyx exact (bins 11/12/14/15/16 = host) | onyx lost | onyx drop rpts | L1 drop rpts core/axi/j7 (l2h) | L1 drop rpts (l2g) | UNEXPECTED | errors | CRC == l2g | cyc/txn == l2g |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| dfirst | 0 | 5 | 5 | 5 | 0 | 0 | 5 | 0 | 0 | 0/0/0 | 6697/0/10695 | 0 | 0 | 5/5 | 5/5 |
| dfirst | 128 | 5 | 5 | 5 | 0 | 0 | 5 | 0 | 0 | 0/0/0 | 6695/0/10695 | 0 | 0 | 5/5 | 5/5 |
| single | 0 | 55 | 55 | 55 | 0 | 0 | 55 | 0 | 0 | 0/0/0 | 13347/0/19121 | 0 | 0 | 55/55 | 55/55 |
| single | 16 | 55 | 55 | 55 | 0 | 0 | 55 | 0 | 0 | 0/0/0 | 13347/0/19121 | 0 | 0 | 55/55 | 55/55 |
| single | 32 | 55 | 55 | 55 | 0 | 0 | 55 | 0 | 0 | 0/0/0 | 13347/0/19121 | 0 | 0 | 55/55 | 55/55 |
| single | 64 | 55 | 55 | 55 | 0 | 0 | 55 | 0 | 0 | 0/0/0 | 13347/0/19121 | 0 | 0 | 55/55 | 55/55 |
| single | 128 | 55 | 55 | 55 | 0 | 0 | 55 | 0 | 0 | 0/0/0 | 13347/0/19121 | 0 | 0 | 55/55 | 55/55 |
| dual | 0 | 55 | 55 | 55 | 0 | 0 | 55 | 0 | 0 | 0/0/0 | 29480/0/66620 | 0 | 0 | 55/55 | 55/55 |
| dual | 16 | 55 | 55 | 55 | 0 | 0 | 55 | 0 | 0 | 0/0/0 | 29387/0/66784 | 0 | 0 | 55/55 | 55/55 |
| dual | 32 | 55 | 55 | 55 | 0 | 0 | 55 | 0 | 0 | 0/0/0 | 29197/0/66852 | 0 | 0 | 55/55 | 55/55 |
| dual | 64 | 55 | 55 | 55 | 0 | 0 | 55 | 0 | 0 | 0/0/0 | 29216/0/66847 | 0 | 0 | 55/55 | 55/55 |
| dual | 128 | 55 | 55 | 55 | 0 | 0 | 55 | 0 | 0 | 0/0/0 | 29008/0/67077 | 0 | 0 | 55/55 | 55/55 |
| hot | 0 | 5 | 5 | 5 | 0 | 0 | 5 | 0 | 0 | 0/0/0 | 8632/0/13118 | 0 | 0 | 5/5 | 5/5 |
| hot | 16 | 5 | 5 | 5 | 0 | 0 | 5 | 0 | 0 | 0/0/0 | 8632/0/13118 | 0 | 0 | 5/5 | 5/5 |
| hot | 32 | 5 | 5 | 5 | 0 | 0 | 5 | 0 | 0 | 0/0/0 | 8632/0/13118 | 0 | 0 | 5/5 | 5/5 |
| hot | 64 | 5 | 5 | 5 | 0 | 0 | 5 | 0 | 0 | 0/0/0 | 8632/0/13118 | 0 | 0 | 5/5 | 5/5 |
| hot | 128 | 5 | 5 | 5 | 0 | 0 | 5 | 0 | 0 | 0/0/0 | 8632/0/13118 | 0 | 0 | 5/5 | 5/5 |
| **all** | | 585 | 585 | 585 | 0 | 0 | 585 | 0 | 0 | 0/0/0 | 269575/0/516765 | 0 | 0 | 585/585 | 585/585 |

- **Every cell is clean.** All 585 cells have:
  - basalt exact (8,640,591 events, the same total as l2g);
  - onyx bins equal to its counters;
  - 0 onyx lost and 0 onyx drop reports, against l2g's 96,194 lost and
    44,026 reports;
  - 0 L1 drop reports, against l2g's 269,575 core, 0 AXI and 516,765 J7;
  - 0 UNEXPECTED (the per-requester LOCK_WAIT still lands in bin 18) and 0
    errors.
- **The observers and the floorplan do not move the measured path.** Run
  cycles on both injectors equal l2g's in all 585 cells. Response and
  write-data CRCs equal l2g's in all 585. basalt's counters and onyx's host
  counters equal l2g's in all 585. The comparison found no difference to
  explain.
- **The new observers report every event, not just fewer drops.** In every
  cell, these per-cell identities hold:
  - L1 fill-end (bin 7) = L1 snoop-accepted (bin 2) = onyx GATHER_DONE
    (bin 13) = onyx txn;
  - L1 drain-end (bin 9) = onyx wb;
  - J7 MSHR alloc (bin 19) = MSHR retire (bin 21).
- **Where l2g dropped nothing, l2h reads the same.** l2g had 194 cells with
  no L1 drop report. In those 194, every L1 and J7 bin in l2h equals l2g's.
  In the other 391, l2h's counts are higher, because it bins the events l2g
  dropped. Summed over all cells:
  - L1 fill-start +115,997, tag-transition +248,906;
  - J7 MSHR alloc +160,382, MSHR occupancy +945,664;
  - onyx TXN_START +43,244, MEM_READ +41,109;
  - READ_WASTED, ABSORB, WRITEBACK and LOCK_WAIT are unchanged.
- **Two pairs that are not invariants.** Fill-start below fill-end
  (bins 6 / 7) and drain-start below drain-end (bins 8 / 9) are not signs of
  loss. Loss-free l2g cells show the same: fill-start < fill-end in 15 of
  l2g's 194 loss-free cells, and drain-start < drain-end in 5 of them. In
  l2h, fill-start never exceeds fill-end. The end events are the ones that
  reconcile with onyx, as above. L1 hit + miss is not one per access either:
  it equals ci0 + ci1 acc_count in only 19 of 585 cells.
