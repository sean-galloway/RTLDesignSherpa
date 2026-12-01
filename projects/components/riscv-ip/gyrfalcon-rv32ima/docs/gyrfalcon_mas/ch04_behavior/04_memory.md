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

# Loads, Stores and the Store Buffer

**Built (stage 1).**

## The store buffer is the store queue

A store takes the tail entry at dispatch, in program order, so the buffer orders every store in flight: `[r_sq_head, r_sq_cmt)` committed and not yet in memory, `[r_sq_cmt, r_sq_tail)` not yet committed. A store executes (stage A writes its address, lane-aligned data and strobes, and sets `addr_v`) whenever its operands are ready, marks its ROB entry done, and becomes committed when it retires. A flush drops the uncommitted part (`r_sq_tail` returns to `r_sq_cmt`); the committed part still drains. A checkpoint restore (stage 4) drops only the stores younger than the branch: `r_sq_tail` returns to the branch's checkpoint.

## Disambiguation: conservative (G14)

A load records the buffer tail at dispatch (its `sq` field): the stores before that pointer are exactly the stores older than it. It is eligible to issue only when every one of them has its address (`ls_elig`; the loads held this way show as `w_addr_wait`). So by the time a load reaches stage A, every older store that could overlap it is in the buffer with its address and data, and no ordering violation can occur.

## Stage A for a load

The load's bytes (`w_strb` at word address `w_addr[31:2]`) are compared with every older buffer entry that has its address. The youngest overlapping entry decides:

| Youngest older overlap | Result |
|------------------------|--------|
| none | read memory: `dmem_req` this cycle, the word arrives in B |
| covers every byte of the load | forward: the entry's data goes to B |
| covers some bytes | replay: the load returns to its station (`rs_replay`), marked to wait until the buffer drains an entry |
| (misaligned address) | complete in A with `EXC_LALIGN`; no access |

: Load outcomes in stage A

Forwarding from the youngest overlap alone is correct only when it covers every byte, because then no older store contributes; that is why a partial cover waits instead of merging. Replay, not a stall in A, is deliberate: a stalled A would block the LS pipe, and an older load still in the station (not yet ready when the younger one issued) could then never issue, while the overlapping store, behind that older load in program order, could never commit to drain. Replay frees the pipe.

## Stage B

The word (forwarded, or `dmem_rdata` from the previous cycle's request) is shifted by the byte offset and sign- or zero-extended, driven on CDB1 and reported on completion port 1 with the address and word for RVFI.

## The data port and the drain

In a cycle, the port carries either the load in stage A (when it reads memory) or the drain of the oldest committed entry. The drain goes whenever stage A holds no load, decided from the A register itself, not from the load's outcome, so the decision is early. A long run of back-to-back loads can postpone the drain; loads do not depend on it except a replayed one, which waits off the pipe, so the run ends and the drain proceeds.

From stage 5 the port is a handshake (Chapter 4.10): a request is presented until it is taken, one access is in flight, and its response may come any number of cycles later. A load that cannot go to the port holds stage A (the LS station stops selecting), a load waiting on a miss waits in B, and the drain also waits for the port; nothing else in the core stops. The cacheless build answers every request the next cycle, which is the timing above.

From stage 6 (`A_EXT = 1`) the port has a third user, the head A unit (Chapter 2.1): an LR, SC or AMO at the ROB head reads and writes through it once every committed store has drained and the port is idle, ahead of the LSU's request in the mux. They never overlap: a load dispatched behind an A op is held until the A op leaves the ROB, older ones have committed, and a younger store only writes its buffer entry, so the LSU has nothing to present. The A op takes no store-buffer entry and never forwards; it waits for the drain instead, so it reads memory, and a younger load (which issues only after the A op commits) sees its write.

## fence

`fence` completes at dispatch and commits only when every committed store has drained (`sq_drained`: `r_sq_cmt == r_sq_head`). It must not wait for an empty buffer: a younger store may already hold an uncommitted entry behind the fence, and it cannot commit before the fence does. (Stage 1's first version waited for an empty buffer and deadlocked on exactly that; the memory suite found it.)
