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

# rv32_bpred

**File:** `rtl/fub/rv32_bpred.sv` (filelist `rtl/filelists/fub/rv32_bpred.f`)

## Purpose

The branch predictor (peregrine PRD §4.2, P2, P5): a direct-mapped BTB and a BHT of 2-bit saturating counters (P&H Fig 4.65). It is looked up combinationally by the fetch PC and updated once per resolved instruction: at EX resolution in peregrine, at commit in gyrfalcon's plan (its PRD G12). With `BP_EN = 0` it instantiates no storage and always predicts not taken.

`FETCH_W = 2` (gyrfalcon's fetch pair, added in common-rv32i TASK-004) adds a second read port on each table, so one lookup returns a prediction for both words of the 8-byte-aligned pair holding `lookup_pc`. Which slot ends the pair, and that a PC at offset 4 has no live slot 0, is the fetch unit's business. The update port stays one per cycle. `FETCH_W = 1` is the pre-move peregrine logic.

## Parameters

<!-- GEN:params:rv32_bpred -->

| Parameter | Kind | Type | Default | Legal range | Description |
|----------------|----------|------------|--------------|--------------|------------------------------|
| `FETCH_W` | parameter | `int` | `1` | 1 or 2 (\$error otherwise) | Lookup slots: 1, or 2 (the 8-byte-aligned pair holding lookup_pc) |
| `BP_EN` | parameter | `bit` | `1'b1` | 0 or 1 | 1: BTB + BHT prediction; 0: always not taken, no storage |
| `BTB_ENTRIES` | parameter | `int` | `32` | power of two (not checked), >= 2 | BTB entries, a power of two >= 2 |
| `BHT_ENTRIES` | parameter | `int` | `256` | power of two (not checked), >= 2; >= BTB_ENTRIES by design | BHT counters, a power of two >= BTB_ENTRIES |

: rv32_bpred parameters

<!-- /GEN -->

`FETCH_W` other than 1 or 2 is an elaboration `$error`. The power-of-two sizes are not checked: a size that is not a power of two leaves the top entries unreachable, because the index is a slice of the PC. `BTB_ENTRIES = 1` does not elaborate (a zero-width index).

## Ports

<!-- GEN:ports:rv32_bpred -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Reset (BTB valid bits only) |
| `lookup_pc` | input | `[31:0]` | Fetch PC |
| `pred_taken` | output | `[FETCH_W-1:0]` | Predicted taken, one bit per slot |
| `pred_target` | output | `[FETCH_W-1:0][31:0]` | Predicted target (meaningful when taken), one per slot |
| `upd_valid` | input | `1` | one resolved instruction, this cycle |
| `upd_pc` | input | `[31:0]` | PC of the resolved instruction |
| `upd_cond` | input | `1` | conditional branch |
| `upd_uncond` | input | `1` | JAL or JALR |
| `upd_taken` | input | `1` | Its resolved direction |
| `upd_target` | input | `[31:0]` | Its resolved target |
| `upd_pred_taken` | input | `1` | what the lookup predicted for it |

: rv32_bpred ports

<!-- /GEN -->

### Figure 2.5: rv32_bpred lookup and update

![rv32_bpred lookup and update](../assets/graphviz/rv32_bpred.png)

## Storage

With `BTB_IW = clog2(BTB_ENTRIES)`, `BHT_IW = clog2(BHT_ENTRIES)`:

| Table | Entry | Index | Implementation | Reset |
|-------|-------|-------|----------------|-------|
| BTB payload `r_btb` | `{tag = PC[31:BTB_IW+2], target = PC[31:2], uncond}` | `PC[BTB_IW+1:2]` | `ram_style = "distributed"` (LUTRAM) | None |
| BTB valid `r_btb_valid` | 1 bit | `PC[BTB_IW+1:2]` | Flops | Cleared |
| BHT `r_bht` | 2-bit counter | `PC[BHT_IW+1:2]` | `ram_style = "distributed"` (LUTRAM) | None |

: rv32_bpred storage

At the defaults (32, 256): tag PC[31:7], BTB index PC[6:2], BHT index PC[9:2]. The tag is every PC bit above the index, so a BTB hit is an exact PC match. Targets are stored as PC[31:2] (IALIGN = 32): a misaligned resolved target mispredicts against the stored one and then traps at commit.

## Lookup

For slot `i` (slot PC `lookup_pc` at `FETCH_W = 1`; `{lookup_pc[31:3], 3'b000}` and `{lookup_pc[31:3], 3'b100}` at `FETCH_W = 2`):

    w_lk_hit       = r_btb_valid[idx] & (r_btb[idx].tag == slot_pc[31:BTB_IW+2])
    pred_taken[i]  = w_lk_hit & (r_btb[idx].uncond | r_bht[bht_idx][1])
    pred_target[i] = {r_btb[idx].target, 2'b00}

- A hit on an unconditional entry (JAL, JALR) predicts taken; a hit on a conditional entry predicts the counter's high bit; a miss predicts not taken.
- `pred_target` is the entry's target whether or not it hit, and is meaningful only with `pred_taken`.
- Both reads are combinational from `lookup_pc`: the predictor adds LUTRAM read delay to the consumer's next-PC path.

## Update

    w_up_cond_hit  = r_btb_valid[idx] & ~r_btb[idx].uncond & (r_btb[idx].tag == upd_pc tag)
    w_up_ctr_next  = (upd_taken & ~w_up_cond_hit) ? 2'b01
                   : upd_taken ? sat_inc(ctr) : sat_dec(ctr)
    w_up_bht_we    = upd_valid & upd_cond
    w_up_btb_we    = upd_valid & upd_taken & (upd_cond | upd_uncond)
    w_up_btb_kill  = upd_valid & ~upd_cond & ~upd_uncond & upd_pred_taken

| Resolved instruction | BTB | BHT |
|----------------------|-----|-----|
| Taken conditional branch with no conditional hit (an install) | Write `{tag, target, uncond=0}`, set valid | Write `01` (weakly not taken) |
| Taken conditional branch, conditional hit | Write the entry (same tag; the target is refreshed) | Step toward taken, saturating at `11` |
| Not-taken conditional branch | - | Step toward not taken, saturating at `00` |
| JAL or JALR | Write `{tag, target, uncond=1}`, set valid | - |
| Not a branch, but predicted taken (a stale entry, e.g. after code was rewritten) | Clear valid | - |
| Anything else, or `upd_valid = 0` | - | - |

: rv32_bpred update rule

A write and a kill of the valid bit cannot coincide (the write needs `upd_cond | upd_uncond`, the kill needs neither); the RTL gives the write priority anyway.

**Why an install writes `01`.** The first build stepped the counter from its old value on install, which can be a value nothing wrote: X in a 4-state simulator, whatever an earlier program left on a board. An install now writes a fixed value. Weakly taken (`10`) was tried first and made an alternating branch mispredict every outcome (loop_trip2 and interlock fell below predict-not-taken); `01` is what a zeroed counter reaches after one taken step, the board's power-up behavior. The Micro Architect approved `01` on 2026-11-25.

**Why the BHT needs no reset.** A lookup reads a counter only on a hit of a conditional entry, and the update that installed that entry wrote the counter to `01`. A not-taken branch that misses the BTB does step a counter that may never have been written, but no lookup reads it until an install has written it. A different branch that aliases in the BHT (same `PC[BHT_IW+1:2]`) steps a counter that is already defined. The unit test randomizes the unreset contents to hold this rule.

**Same-cycle read and write.** The update reads the BTB and BHT through its own read ports and writes at the edge. A lookup of the same entry in the same cycle sees the old contents; the next lookup sees the new.

## Timing

- Lookup: combinational, LUTRAM read plus a tag compare (`30 - BTB_IW` bits) and a 2-input select; one read port per slot per table.
- Update: combinational read-modify-write of the counter and BTB entry, written at the edge.
- `r_btb_valid` is the only reset state.

## Consumers

peregrine only (`peregrine_core`): `FETCH_W = 1`, `BP_EN`, `BTB_ENTRIES`, `BHT_ENTRIES` from the core's parameters (defaults 1, 32, 256). `lookup_pc = pc` in IF; the update is driven as the instruction leaves EX (`upd_valid = ex_leaves`, `upd_cond = branch`, `upd_uncond = jump | jalr`). The core's write rule (once per instruction, not under `mem_wait`, not during an M hold, not for an instruction a MEM redirect kills) is in the peregrine MAS, "Branch Prediction and Recovery". gyrfalcon's front end will use `FETCH_W = 2`; no core does today.

## Verification

- `peregrine-rv32im/dv/tests/test_rv32_bpred.py`: seeded random lookups and updates over a PC pool built to alias (same BTB index with a different tag; same BHT index), checked cycle by cycle against a model, with the unreset BTB payload and BHT randomized; cells `(BP_EN, FETCH_W)` = (1, 1), (0, 1) (must never predict taken) and (1, 2).
- `peregrine-rv32im/dv/tests/test_peregrine_predictor.py`: the predictor in the core, on predictor programs, with prediction accuracy A/B against `BP_EN = 0`.
- Contracts workbook: the `pred_taken` K-map, the counter-update and the BTB write / kill tables.

---

**Last Updated:** 2026-11-29
