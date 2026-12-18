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

# Multi-Rank Programming

> Per HAS §2.1 (multi-rank as differentiator), HAS §3.3 / §3.4 / §3.6 (architecture). FUB-level detail in MAS §2 (`mc_bank_timers` per (rank,bank), `mc_xddr2_refresh_ctrl` round-robin, `mc_xddr2_cmd_formatter` CS_n / ODT).
>
> Note: the default board build is single-rank (`NUM_RANKS = 1`). This chapter documents the intended multi-rank programming model; the single-rank RDL declares only `*_RANK0` registers, and per-rank register generation is a follow-up (see §4.2). Multi-rank is not supported until memory-controllers MC-050 (carry the rank through the record store and BANK_PICK; ISSUE-022 closed into it on 2026-12-17) lands: today the record plane drops the rank and every access goes to rank 0.

---

## Discovery

There is no capability register, and `ID` (0xFF0) is a constant that reports nothing about the build. Software knows `NUM_RANKS` from the build parameter ([§6.1](../ch06_configuration/01_build_config.md)). Every pumice build to date is single-rank.

## Per-Rank Mode Register Loads

During init, the sequencer (intended multi-rank extension) iterates the MRS/MRW loads across ranks. Software writes MR0..MR3 once:

```c
csr_write(MR0, mr0_value);   // applied to all ranks during init
csr_write(MR1, mr1_value);
csr_write(MR2, mr2_value);
csr_write(MR3, mr3_value);
```

The `MR*` CSRs are the words the DDR2 chain issues ([§5.1](01_initialization.md)); a programmed value takes effect at the next init run. Per-rank MR variation is a future feature.

## Per-Rank PASR (LPDDR2)

The PASR registers are declared but inert: pumice has no self-refresh path ([§5.2](02_refresh_power.md)). In the single-rank build:

```c
csr_write(PASR_BANK_MASK_RANK0, mask);
```

A multi-rank build adds `PASR_BANK_MASK_RANK{N}` registers (each rank has independent MR16/MR17).

## ODT

ODT is handled inside `mc_xddr2_cmd_formatter` / `mc_xddr2_mode_register` (there is no standalone ODT control block and no `RANK_TUNING.odt_rule_or` CSR). `dfi_odt_o` is driven per command. Board-specific ODT rule selection is not a runtime CSR knob in this build; it is baked into the formatter's per-command ODT logic. For boards with non-standard impedance budgets, adjust the formatter's ODT policy at build time.

## Per-Rank Disable

There is no `RANK_TUNING` rank-enable CSR in this build. Rank enable/disable is a multi-rank feature to be added alongside per-rank register generation. In the single-rank build there is one rank and it is always active.

## Address Mapping for Multi-Rank

The rank field always sits in the high bits of the (byte-offset-stripped) word address, above the row — its position is invariant. The single `ADDR_MAP.bank_lsb` knob only slides the **bank** field within the column region (see §4.4 and `common-ip/rtl/fub/mc_addr_mapper.sv`); the rank field is unaffected by `bank_lsb`. The `hash_en` XOR-hash folds row bits into the bank index only — it does not touch the rank field.

There is no rank-interleave mode. Software-managed rank interleaving (the OS striping allocations across rank-aligned regions) is the workaround if consecutive-line rank striping is desired.

## Refresh Behavior with Multi-Rank

Per HAS §3.4 and MAS §2 (`mc_xddr2_refresh_ctrl`, intended multi-rank extension):

- REFab dispatches per-rank in round-robin (not all-rank simultaneously)
- REFpb (LPDDR2) selects (rank, bank) tuples via `REF_CTRL.mode` = 2 (round-robin), gated by the `REF_CTRL.perbank_supported` capability strap. (`REFRESH_TUNING.refpb_policy_or` was retired 2026-09-09.)
- Per-rank PASR masks are honored independently

A multi-rank system distributes refresh across the timeline so any single rank only blocks for tRFC per refresh — non-target ranks keep operating.

## Power State Per-Rank

pumice has no power-state machine. `CTRL.pwr_req_*` are not connected and `STATUS.power_state` reads 0 ([§5.2](02_refresh_power.md)); per-rank power control would come with that machine.

## Per-Rank / Per-Bank Observation

The RDL declares one per-bank observation array for rank 0: `OBS_ROW_HIT[8]`
(0x080..0x09C), driven from the issued command stream. The generated regmap
flattens it to indexed names:

```c
uint32_t get_row_hits(uint8_t bank) {
    return csr_read(OBS_ROW_HIT0_ROW_HIT + bank * 4);   // free-running
}
```

Free-running: read twice around a window and subtract, masking the 32-bit wrap.

`OBS_REF_LATENCY[8]` (0x0C0..0x0DC) was removed on 2026-09-28 -- it was never
driven and had no consumer (pumice BUG-020).

## Multi-Rank Bring-Up Checklist

| Step                                                                 | Why                                       |
|----------------------------------------------------------------------|-------------------------------------------|
| Verify the build's `NUM_RANKS` matches the expected DIMM rank count  | Build / board mismatch                    |
| Verify per-rank ZQ calibration succeeds during init                   | Each rank's drive impedance               |
| Stress-test rank-switching (read alternating ranks)                   | tRTRS / tCS timing                        |

## Open Questions / Future Work

- **Per-rank register generation.** The RDL declares only `*_RANK0`; a `NUM_RANKS` loop is needed for PASR/temp/observation and rank-enable.
- **Per-rank MR override.** Some DIMMs have rank-specific tuning (rare).
- **Power control.** No power-state machine exists; per-rank power requests would follow it.
- **Runtime ODT rule select.** ODT is currently baked into `mc_xddr2_cmd_formatter`; a runtime CSR knob could be reintroduced if board diversity needs it.
