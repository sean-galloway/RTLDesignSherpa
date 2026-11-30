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

# Memory Contract

## Stage 1: the cacheless contract (built)

`gyrfalcon_core` keeps peregrine's cacheless contract, so `gyrfalcon_tb_top` is `peregrine_tb_top`'s memory:

- **Instruction port.** `imem_addr` is the PC register; `imem_rdata` is the 8-byte-aligned pair holding that address, 64 bits, **in the same cycle** (a combinational read): `[31:0]` the word at offset 0, `[63:32]` at offset 4 (stage 3, G12). From offset 4 the core takes one instruction.
- **Data port.** One request per cycle at most: `dmem_req` with a word address `dmem_addr`; a write when `dmem_wstrb` is nonzero, with lane-aligned `dmem_wdata`. A read's data is on `dmem_rdata` **in the next cycle** (a registered read). The memory must apply a write before it samples a read in the same cycle (the core never issues both in one cycle).
- **`mem_wait`.** While high, every register in the core holds, and `dmem_req` is low. A read issued in the cycle before `mem_wait` rises has its data held on `dmem_rdata` until the core advances (the TB memory holds its read register when no request is taken).

What the core puts on the data port:

| Request | When | Speculative? |
|---------|------|--------------|
| Load read | The load's address stage, when no older store in the buffer overlaps it | Yes: a wrong-path load may read |
| Store write (drain) | The oldest committed store-buffer entry, in a cycle with no load in the address stage | No: only committed stores |

: Data-port requests

A store therefore writes memory some cycles after it retires (it waits in the buffer). Software cannot observe the delay on a single hart: a younger load forwards from the buffer. `fence` and `fence.i` commit only once every committed store has drained.

## Stage 5: the cached build (planned)

`gyrfalcon_top` will present peregrine_top's system interface: one AXI4 master (I\$ refills, D\$ fills and write-backs, uncached accesses) through the shared `rv32_axi4_arb`, the CLINT, and the D\$ clean hook. The core side becomes:

- **Instruction side**: `rv32_icache` with `FETCH_W = 2`, returning an 8-byte pair; a fetch PC at offset 4 delivers one instruction that cycle (G12).
- **Data side**: amber, blocking, one D\$ access in flight; the store buffer drains into amber, and loads that miss the buffer read amber. A non-blocking D\$ is out of scope (G15).
- **Uncached window**: an access whose address matches `UC_BASE` / `UC_MASK` executes only at the ROB head (G15).
- **Bus errors**: peregrine TASK-005's model; an access fault is precise (taken at the head), amber's failed write-back is interrupt 16 with `mbuserr`.
