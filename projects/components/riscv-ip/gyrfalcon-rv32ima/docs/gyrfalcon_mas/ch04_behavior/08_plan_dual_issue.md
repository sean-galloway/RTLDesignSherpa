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

# Dual Issue and Dual Commit (Stage 3)

**Built (stage 3).** PRD §4.1-4.3, G10, G12, G18, G19. `rtl/top/gyrfalcon_core.sv` (fetch, decode, dispatch, commit and RVFI sections), `gyrfalcon_rename`, `gyrfalcon_rob`, `gyrfalcon_rs` (second insert port) and `gyrfalcon_lsu` (two store commits). `DISPATCH_W = COMMIT_W = 2` is the default; `1` builds the scalar core as the A/B.

## Decisions at review

The Micro Architect's direction (2026-11-29): "follow the choices leading to the best performance."

- **Second insert port on the ALU stations: yes.** A pair of ALU ops dispatches together even when one station is full.
- **Two store commits a cycle: yes.** The store buffer's commit pointer advances by the count.
- Traps, serializing instructions, fences and mispredicts commit from slot 0 only. They are rare, and keeping them single-slot keeps recovery and `rv32_csr` single-event.

## Front end

- **Fetch pair** (G12). `imem_rdata` is 64 bits: the 8-byte-aligned pair holding `imem_addr` (the PC). From offset 0 fetch offers two instructions; from offset 4, one.
- **Fetch buffer** (F2), two slots `r_fb_*`, slot 0 older. Each cycle the buffer keeps what dispatch did not take, and fetch fills the free slots from the pair: the PC advances by what was taken (4 or 8). A pair that dispatches only its first slot keeps the second; nothing is refetched.
- A JAL redirects at decode (decode, rename and dispatch are one stage) from whichever slot it dispatches in; the buffer empties and fetch restarts at the target. A flush empties it too.
- Decode, rename and dispatch remain one stage from the buffer: no rename register was added (G22 measures before adding one).

## Decode and rename

- Two `rv32i_decode` and `rv32i_imm_gen` instances, one per slot.
- `gyrfalcon_rename` renames both slots in a cycle:
  - **Pops.** Slot 0 takes the free-list entry at `r_head`; slot 1 the entry after slot 0's when slot 0 allocates (`r_head + has_rd[0]`), else `r_head`.
  - **Intra-pair bypass.** A slot-1 source equal to slot 0's rd takes slot 0's new register, not ready. A slot-1 rd equal to slot 0's takes slot 0's new register as its old mapping, so the commit frees the right register. Both map writes land; slot 1 wins.
  - The bypass compares use the decode's `has_rd` (rd not x0, no exception), not the dispatch decision, so it does not wait for the stall logic.
- `free_cnt` replaces the empty flag: dispatch needs one free register per allocating slot.

## Dispatch

Slot 0 dispatches under stage 2's rules. Slot 1 dispatches in the same cycle only with slot 0, and only when:

| Condition | Why |
|---|---|
| slot 0 is not a jump (JAL) | the instruction behind a JAL is off the path |
| neither slot is serializing | a serializing instruction goes alone into an empty ROB (G17) |
| not both memory operations | the LS station takes one insert a cycle; the pair splits and slot 0 goes alone |
| two free ROB entries, and enough free registers for both | resources for the pair |
| a station has room after slot 0's choice | steering below |
| slot 1 is a store and the buffer has an entry | as for slot 0 |

: Slot-1 dispatch conditions as built at stage 3

**Changed by later stages** (`w_stall1` in `gyrfalcon_core.sv` is the authority): stage 4 lets slot 1 dispatch behind a JAL the predictor followed (only a JAL that redirects at decode stops it), and adds a decode redirect in slot 0 and a second checkpointing branch in one pair as stall terms; stage 6 adds the A-op rules (MAS 4.11).

**Steering.** Slot 0 goes to ALU0 or ALU1 by free space, as before (M ops to ALU1 only). Slot 1 applies the same rule to the free counts left after slot 0's choice. A pair of ALU ops goes one to each station, or both to one when the other is full: `gyrfalcon_rs` has a second insert port, which takes the next free entry after port 0's. The LS station ties its second port off.

Two ROB entries are allocated (`alloc_idx[1]` = tail + 1). A load or store from either slot takes the LS insert; a store also takes its store-buffer entry.

## Commit

Two a cycle. Slot 1 (the entry behind the head) commits with slot 0 only if:

- slot 0 commits normally without a flush: done, no exception, not a fence or serializing instruction, not a mispredict, no interrupt pending;
- slot 1 is done, with no exception, not a fence, not serializing and not a mispredict.

Otherwise slot 1 waits to become the head. *Stage 4 changed the mispredict terms:* under `CKPT_RESTORE` slot 1 may itself be a mispredict (it was repaired when it resolved), and with the same-cycle restore it no longer waits behind a mispredicted slot 0 (the wait stays for `FLUSH_RESTART` and the registered restore). With `BP_EN`, two instructions that train the predictor (a branch, a jump, or a word predicted taken) do not commit together, since the predictor trains one a cycle (MAS 4.9; `c1_commit` is the authority). Both commits write the committed map in order (slot 1 wins on the same rd) and push their old registers to the free list in order. Two stores can commit together; the buffer's commit pointer advances by two. A flush only happens with a slot-0 commit or trap, alone.

## RVFI and observation (G19)

`NRET = COMMIT_W`. The ports are packed per slot, slot 0 in the low bits and older; `rvfi_order` of slot 1 is slot 0's + 1. Slot 1 reads its rd value through a ninth PRF read port. Per slot, the G19 extras:

- `rvfi_rob_idx`, the ROB index;
- `rvfi_iss_seq`, the issue sequence number: each station select takes the next number (ALU0, ALU1, LS within a cycle), and the ROB entry keeps its last;
- `rvfi_dsp_lat`, cycles from dispatch to commit.

## Verification

- Everything from stages 1 and 2 again at `DISPATCH_W = COMMIT_W = 2`. The TB samples both retire slots oldest first (`GyrfalconTB._sample_beats`).
- The memory side-effect check counts the store buffer's committed backlog at the stop. Two stores can commit in a cycle and the buffer drains one, so a store retired in riscv-tests' tohost loop may not have drained when the run stops.
- **Random streams (G18).** `dv/tbclasses/gyrfalcon/stream_gen.py` generates seeded constrained-random RV32IM streams that always terminate:
  - forward branches and jumps over wrong-path filler;
  - bounded loops;
  - M ops, loads and stores in the data area;
  - traps, fences and CSR reads;
  - pair shapes: a dependence, a same-rd pair, two stores.

  `test_gyrfalcon_stream.py` locks each stream against spike at retire, on the two-wide build and the scalar A/B. The two-wide cell must reach every stage-3 case: a dual dispatch, an intra-pair bypass, a same-rd pair, a dual commit, a dual store commit, both ALU ops to one station, a kept buffer slot, and a memory pair split.
- Ten planted bugs in the new logic, each caught by the two-wide stream cell and by other suites (Chapter 5).
- **Results (2026-11-30).** FULL regression 51/51 from a clean build, no reruns. On the same 40 streams, the two-wide build takes 217,618 cycles and the scalar build 256,437, for 109,658 instructions retired: IPC 0.504 against 0.428 (HAS Chapter 5).
