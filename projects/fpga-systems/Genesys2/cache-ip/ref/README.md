# cache-ip reference rig (Genesys 2)

The jet pair harness with ONE cache in the slot and no coherence fabric, so
the OpenHW HPDcache (`REF_CACHE_SEL=0`), the CVA6 write-back dcache
(`REF_CACHE_SEL=1`) and the house jet-prime straight onto memory
(`REF_CACHE_SEL=2`, jet-prime TASK-001: the cache without the pair fabric,
snoop port tied off -- step 1 was jet's RTL as forked, step 2 adds
`jet_prime_fill`'s concurrent fills) can be measured behind the same pipelined cycle
injector, memory, UART stack and clock as amber and jet. `REF_CACHE_SEL=3`
is the one two-cache selection: the jet-prime PAIR through the pipelined
`jet_prime_pair_fabric` (step 3), a cache behind each injector, so its
ci1-idle row against SEL 2 is the fabric's cost to a single core. SEL 4 and
5 put the pair behind onyx_ccu (onyx TASK-001); SEL 6 is SEL 4 with the
basalt L2 between onyx's memory port and the memory (basalt TASK-001 step
6). In SEL 4 to 6 the memory's reads pass through `ref_mem_lat`, a read
latency the host sets in the harness CSR (`MEM_LAT`, `jet_perf_sweep.py
--mem-lat`), so the no-L2 and L2 builds compare at the same memory latency;
`MEM_CNT_RD` / `MEM_CNT_WR` count the memory port's reads and writes in every
selection, and `L2_CNT_SEL` / `L2_CNT` read basalt's counters. Work item: cache-ip common-ip TASK-003
(`vault/tracking/projects/components/cache-ip/common-ip/task/`); results and
every place the comparison is not like-for-like:
`projects/components/cache-ip/docs/reference_l1_comparison.md`.

- `rtl/` -- `ref_harness.sv`, `ref_genesys2_top.sv` (clones of the jet rig
  minus coherence), the two wrappers `ref_hpdcache_top.sv` /
  `ref_cva6_dcache_top.sv`, the block-RAM SRAM stand-ins the vendored caches
  need on Vivado, `ref_null_cache.sv`, `ref_axil_stub.sv`, `ref_io_master.sv`
  (the IO doorbell, SEL 4 to 6), `ref_mem_lat.sv` (the memory read latency).
- `dv/tests/` -- `make clean-all && make run-all-gate-parallel`.
- `build-bringup/` -- `make bitstream smoke REF_CACHE_SEL=0..6`; `make ooc
  CACHE=hpd|cva6|jet|jetp|jetp5|jetp6|amber` for the cache-only area row (`jetp`
  is the step 2-4 jet-prime cache, `jetp5` the step-5 one, `jetp6` the
  TASK-002 one with the 2-cycle hit).
- `bin/ref_compare.py` -- the comparison tables from the sweep JSONs;
  `bin/l2_compare.py` -- basalt (SEL 6) against no L2 (SEL 4), latency by
  latency.
- Host stack: the jet rig's (`../jet/host`, `../jet/bin`); same bridge map.
- Vendored sources: `vendor/cv-hpdcache`, `vendor/cva6-dcache` (PROVENANCE.md
  in each).
