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

## Stage 5: the cached build (built)

`gyrfalcon_top` presents peregrine_top's system interface: one AXI4 master (I\$ refills, D\$ fills and write-backs, uncached accesses) through the shared `rv32_axi4_arb`, the CLINT, and the D\$ clean hook (Chapter 4.5). Stalls are per port (the stage-5 review): nothing holds the whole core.

- **Instruction side.** `rv32_icache` with `FETCH_W = 2` and `PC_FREE = 1` returns the 8-byte pair at `imem_addr`, read at the previous cycle's `imem_addr_next`. While it refills (`imem_stall`), fetch takes nothing; dispatch, execute and commit continue, and a redirect still moves the PC. A refill error delivers the fetch with `imem_fault` (an instruction access fault).
- **Data side.** The core presents a request (`dmem_req`, address, strobes, data) and keeps it presented, unchanged, until `dmem_ready`; one access is in flight, and its response (`dmem_rvalid` with `dmem_rdata`, `dmem_rerr` on a bus error) arrives any number of cycles later. A load waiting on a miss holds only the LSU: the ALUs and commit continue. amber is blocking (G15): one D\$ access at a time.
- **Uncached window** (`UC_BASE` / `UC_MASK`, default `0x1000_0000`-`0x1FFF_FFFF`; the CLINT decode wins): a load there issues only as the ROB head with every committed store drained, so it is never speculative and never repeated (G15). A store there drains after it commits, like any store.
- **Bus errors:** a load's or a fetch's is precise; a store's arrives after it committed and is imprecise, platform interrupt 16 with `mbuserr` (Chapter 4.3).

What the core puts on the data port in the cached build:

| Request | When | Speculative? |
|---------|------|--------------|
| Cacheable load | The load's address stage, when no older store overlaps it and the port can take it | Yes: a wrong-path load may read amber |
| Uncached load | Only as the drained ROB head | No |
| Store drain | The oldest committed entry, with no load in the address stage | No: only committed stores |
| CLINT load | As a cacheable load (its reads have no side effects) | Yes |

: Cached-build data requests
