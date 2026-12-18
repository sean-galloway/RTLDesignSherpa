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

> **Common-ip block.** The RTL is `mc_xddr2_mode_register`. In pumice it is built inside `mc_init_plane` (`u_init_plane`, `pumice_core.sv:999-1035`) as `u_mode_reg` (`mc_init_plane.sv:137-158`), written only by the init sequencer beside it ([ch02/12](12_init_engine.md)). `mc_scheduler_plane` is built with `HAS_MODE_REGISTER = 0`. The plane is documented in [common_mas Chapter 10 — Init Plane](../../../../../common-ip/docs/common_mas/ch10_init_plane/01_mc_init_plane.md). This chapter keeps pumice's provenance and measured history.

# Mode Register (`mc_xddr2_mode_register`)

**Module:** `mc_xddr2_mode_register.sv`
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent macro:** `mc_init_plane` (`u_init_plane.u_mode_reg`)
**Status:** implemented (DDR2 + LPDDR2 decode)

## Purpose

Per-rank Mode Register shadow + live decode of MR-derived timing values
for use by the rest of the controller.

On `mr_we_i`, write `mr_data_i` into shadow MR[`mr_index_i`] for
`mr_rank_i` (indices `< MAX_MR_IDX` only). In pumice `mc_xddr2_init_sequencer` is the only writer (`mr_we_i` / `mr_index_i` / `mr_data_i` from its `mr_seq_*` port, `mr_rank_i` tied to 0); there is no CSR hot-update path into the shadow.

The `memtype_i` input (`memtype_e`: `MEMTYPE_DDR2` / `MEMTYPE_LPDDR2`)
selects the decode branch for every output. The live decode reads from
rank 0 (multi-rank designs must program matching MR values across ranks;
mixed-per-rank MRs are a TODO).

## Live Decoded Outputs

| Output           | Source (DDR2)    | Source (LPDDR2)                       |
|------------------|------------------|---------------------------------------|
| `cl_o`           | MR0[6:4]         | RL, from the MR2[3:0] RL&WL enum      |
| `cwl_o`          | CL − 1           | WL, from the MR2[3:0] RL&WL enum      |
| `bl_o`           | MR0[2:0]         | MR1[2:0] (4/8; BL16 clips to 8)       |
| `al_o`           | MR1[5:3]         | 0 (not used)                          |
| `drv_strength_o` | MR1[1]           | 0 (informational)                     |
| `odt_o`          | MR1[6,2]         | 0                                     |

For LPDDR2, CL and CWL are **not** independent MR fields — they are both
derived from a single MR2[3:0] "RL & WL" enum per JESD209-2F:

| MR2[3:0] | RL (`cl_o`) | WL (`cwl_o`) |
|----------|-------------|--------------|
| `0001`   | 3           | 1            |
| `0010`   | 4           | 2            |
| `0011`   | 5           | 2            |
| `0100`   | 6           | 3            |
| `0101`   | 7           | 4            |
| `0110`   | 8           | 4            |

(default / illegal codes fall back to RL3/WL1.)

For DDR2, `cl_o` is the raw MR0[6:4] field and `cwl_o` is simply `CL − 1`
(saturating at 0). `bl_o` decodes MR0[2:0] = `010` → BL4, `011` → BL8.

All outputs are strict-flop registered.

**Consumers in pumice: none.** `mc_init_plane` brings `cl_o`, `cwl_o` and `bl_o` out to `pumice_core`'s `cl_o` / `cwl_o` / `bl_o` ports (`pumice_core.sv:499`, `1032-1034`), and `pumice_top` leaves all three open (`pumice_top.sv:582-584`); `al_o`, `drv_strength_o` and `odt_o` are left open inside `mc_init_plane`. The controller's latencies and burst geometry come from CSRs instead: `PHY_TIMING.t_phy_wrlat` / `t_rddata_en` for the DFI write and read windows, and `DFI_PHASE.bl` on `pumice_core`'s `bl_i` for the burst framing. The shadow is therefore a record of what init programmed, not a timing source; software must keep those CSRs consistent with the MR values it programs.

## Burst Length: Fixed per Instance, Parameterized for Family Reuse

A memory controller supports exactly **one** DRAM burst length, chosen at init and
fixed for the life of the instance — the datapath (beat sequencing, prefetch depth,
column-stride math, tWR/tRTP-derived timing windows) is sized around that single
value. pumice does **not** switch BL per transaction; the host/AXI burst is
arbitrary and the record store's intake (`mc_axi4_rec_plane`) splits it into page-chunk records that issue fixed-BL DRAM bursts.

The burst length is therefore a **build/init constant**, not a per-command control. The design intent recorded here was to decode it from the mode register (`bl_o`) so the **same RTL retargets across the DDR family**. As built, pumice's runtime burst framing is the `DFI_PHASE.bl` CSR on `pumice_core`'s `bl_i`, and `bl_o` is not read (see above); the table below is the family mapping of the MR field:

| Family | Burst length | Source          | pumice-beat count (via `bl_dram_beats`)              |
|--------|--------------|-----------------|-----------------------------------------------------|
| DDR2   | BL4 (fixed)  | MR0[2:0]=`010`  | `bl_o >> log2(DRAM_BEAT_WIDTH/DRAM_DEVICE_WIDTH)`    |
| DDR3   | BL8 (fixed)  | MR0[1:0]        | same expression, `bl_o=8`                           |
| DDR4   | BL8 (fixed)  | MR0[1:0]        | same expression, `bl_o=8`                           |

The datapath keys off the runtime burst length (`bl_i`) and the device/beat widths, so no burst-length constants are baked into the sequencers or the address decode. `BYTE_OFFSET_WIDTH` keys off **device width, not
BL**, so the column granularity is already BL-agnostic.

**BC4 / burst-chop (DDR3/DDR4): out of scope — always issue the full fixed BL (BL8 at the RTL reset; the Nexys A7 board runs BL4).** DDR3 and
DDR4 allow BC4 and BL8-on-the-fly (A12). That is the *only* case where one instance
would see two effective burst lengths per transaction, which would break the
fixed-BL datapath invariant. The design decision is to **not** support BC4: always
transfer the full fixed BL8. Revisit only if a workload demonstrably needs the
partial-burst bandwidth (it usually does not).

## Scope

- `MAX_MR_IDX=17` (indices 0..16) covers both DDR2 (MR0..MR3) and LPDDR2
  (up to MR16). The shadow array is `[NUM_RANKS][MAX_MR_IDX]`.
- **LPDDR2 BL16 clips to BL8** because `bl_o` is 4-bit. A follow-up widens
  `bl_o` to `[4:0]` and updates the 3 downstream macros that consume it.
- `mr_req_o` is tied 0 — no hot MR updates are issued via the scheduler.
  Init does the MR loads directly through this FUB's write port. In pumice the
  `mr_req_*` outputs are left open and `mr_grant_i` is tied 0 inside
  `mc_init_plane`.

## Tests

No directed unit test for `mc_xddr2_mode_register` today (common-ip has `test_mc_xddr3_mode_register.py` for the DDR3 sibling and `test_mc_xddr2_init_sequencer.py` for the writer): `test_mode_register.py` was removed from the pumice area 2026-10-13 (pumice tests target only pumice DUTs); no common-ip replacement exists yet. It covered `smoke_ddr2`,
`ddr2_cl_sweep`, `reset_values`, `ddr2_bl_sweep`, `ddr2_al_sweep`,
`multi_rank` (plus LPDDR2 RL/WL-enum coverage as the suite is extended for
the `memtype_i` LPDDR2 branch).
