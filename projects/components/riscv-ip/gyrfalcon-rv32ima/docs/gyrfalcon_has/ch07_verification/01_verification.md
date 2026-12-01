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

# Verification Plan and Status

PRD §5. Directed tests reach the cases a person thinks of; an out-of-order core's bugs live in the interleavings nobody thought of, so randomized streams are the primary gate from stage 3.

| Item | What | Stage | Status |
|------|------|-------|--------|
| rv32ui, rv32mi | riscv-tests, peregrine's runner by path, spike lockstep at func and full | 1 | **Built**: 42/42, 12/12 (peregrine's four rv32mi exclusions) |
| rv32um, arch-test M | | 2 | **Built**: rv32um, arch-test M 8/8, on both multiply builds |
| arch-test I, Zifencei, privilege | The 3.10.0 pin, common-rv32i's shared harness | 2-5 | **Built**: Zifencei (stage 2); I and privilege planned |
| rv32ua, arch-test A | gyrfalcon-A | 6 | Planned |
| Rename directed | WAW, WAR, x0 as destination, chains, free-list exhaustion at the sizing invariant | 1 | **Built** (`rename_basic.s`); intra-pair dependence in the random streams' pair shapes (stage 3) |
| Memory directed | Forwarding, youngest store wins, partial overlap, load behind an unknown store address, buffer full, fence, wrong-path store squash | 1 | **Built** (`mem_basic.s`); uncached window at stage 5 |
| Recovery directed | A mispredict under every checkpoint count, during a busy M op, nested mispredicts; both modes | 2-4 | **Built** (stage 4): the stream cells must reach a restore, a checkpoint-full stall, two mispredicts in one cycle, a younger mispredict dropped, a nested older restore and a store-buffer cut; `m_basic.s` cancels a busy divide by recovery in both modes |
| Predictor streams | peregrine's stress streams and a generated program; every prediction held to the commit-trained model | 4 | **Built** (`test_gyrfalcon_predictor.py`) on `CKPT_RESTORE` (same-cycle restore), the registered variant, `FLUSH_RESTART` and no predictor |
| Trap directed | Every cause with older and younger instructions in flight; interrupts during an M op, a D\$ miss, a wrong path | 2-5 | Interrupts during an M op **built** (stage 2, peregrine's timer source on the generated M programs); the rest planned |
| gyrfalcon-A directed | LR/SC success, SC failure across a trap or interrupt, every AMO, `aq`/`rl` on RVFI | 6 | Planned |
| Random streams | House generator in `dv/`, constrained-random, always terminating, seeds logged (G18) | 3 | **Built** (`stream_gen.py`, `test_gyrfalcon_stream.py`): spike lockstep on five builds (stage 4: the default, the registered-restore variant, `FLUSH_RESTART`, the scalar build, the stage-3 machine), every stage-3 and stage-4 case reached |
| `RECOVERY_MODE` equivalence | Identical retire traces in both modes on every battery and stream | 4 | **Built**: every battery runs in both modes and is locked to spike; the predictor test compares the builds' architectural trace digests program by program |
| Targeted formal | In-order commit; precision; recovery correctness; free-list conservation; bounded liveness; SC failure and reservation granularity | after 6 | Planned |

: Verification items

## What the suite checks on every run

- **Spike lockstep** on the (pc, insn) stream and every trap's cause, epc and tval.
- **Trace checks**: retire order, x0 never written, trap beats write nothing and are followed by their target, and **every retired store written to memory exactly once, or still committed in the store buffer at the stop** (the out-of-order replacement for peregrine's "every data request belongs to a retired access": a wrong-path load may read, but no squashed store may write). From stage 3, two retirements a cycle are sampled oldest first.
- **Coverage gates on the directed programs**: each must reach its machine states, counted off internal signals; a run that never got there fails. Stage 1 reached ROB-full-with-the-free-list-empty, store-to-load forwarding, partial-overlap replay, a load held by an unknown store address, a full store buffer, mispredicts and out-of-order completion.
- **Memory stalls**: the directed programs run at 0, 10 and 25% random `mem_wait`.

Mutation (stage 1): forwarding from the oldest instead of the youngest overlapping store, no map restore on flush, and loads ignoring the older-store-address rule are each caught. Stages 2, 3 and 4 carry their own mutant lists (MAS Chapter 5).
