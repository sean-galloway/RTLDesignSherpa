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

# Slave Port (from onyx)

A full AXI4 slave, `s_axi_*`, on `aclk` / `aresetn`: AR, R, AW, W, B with ID, LEN, SIZE, BURST, LOCK, CACHE, PROT, QOS, REGION and USER, at `ADDR_WIDTH` 32, `BUS_WIDTH` 64, `AXI_ID_WIDTH` 8 on the reference rig. It is the mirror of onyx's `mem_*` master (onyx HAS 4.2) and connects to it name for name.

## Behaviour

- **Reads.** Any length, size and burst type the AXI4 spec allows; a burst is never split: a regular one is looked up once, and any other burst (or a Device one) evicts the lines it touches and reaches memory whole (Chapter 3.1). Read responses on different IDs may return in any order, and their beats may interleave: the R pick stays with a read while its next beat is ready and otherwise moves to another read whose next beat is (MAS 2.5). A read whose ID matches a read still being answered waits at the front end (T3).
- **Writes.** `WR_SLOTS` bursts accepted at a time (2 to 4): `AWREADY` is high while the write slot the next AW goes to is idle, and a slot is idle again once its `BRESP` is taken. Strobes are honoured. W beats go into the W line buffer (`WR_SLOTS` lines, rounded up to a power of two); `WREADY` is high while the buffer has room and a write is still receiving beats (W follows AW order, each write until its `WLAST`). `BRESP`s return in AW order.
- **Exclusive access.** Not supported. basalt answers `OKAY`, never `EXOKAY`, and passes `AxLOCK = 0` to memory, so an exclusive through basalt always fails, as the spec allows; a master must treat that `OKAY` as a failed exclusive, not retry it forever (Chinnakonda §7.12, §14.36). onyx issues none (onyx N2 is open).
- **Responses.** `RRESP` / `BRESP` are `OKAY` for array hits and allocations; a pass-through returns memory's response; a fill that returns an error is passed to its read once and the line is not installed (Chapter 3.3). A victim drain's error is not returned on this port (its write was answered earlier); it is counted and reported on MonBus (Chapter 3.4).
- **USER.** Carried through on pass-throughs; zero on array responses.

## Timing

`ARREADY`, `AWREADY` and `WREADY` come from skid buffers (registered). `RVALID` and `BVALID` are registered. No input reaches an output combinationally (MAS Chapter 3).
