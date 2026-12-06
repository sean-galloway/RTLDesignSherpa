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

# The Harness

## The blocks

`gabbro_char_harness` is everything between the Genesys 2 pins and the
k7ddrphy's DFI. The basalt build elaborates it with `EXT_AXI` 1 and a 64-bit
engine port; the board top adds the client at the insertion point. The sim
gate wraps the same harness (Chapter 4), so the bitstream and the sim run
one design.

### Figure 2.1: The harness with the basalt client at EXT_AXI

![gabbro_char_harness with the client at EXT_AXI](../assets/graphviz/02_harness_blocks.png)

**Source:** [02_harness_blocks.dot](../assets/graphviz/02_harness_blocks.dot)

| Block | Instance | What it does on this rig |
|---|---|---|
| `uart_axil_bridge` | `u_uart` | The host UART to 32-bit AXI4-Lite, one access per ASCII line (115200 baud: 868 clocks per bit at 100 MHz) |
| `bridge_gabbro_char_axil` | `u_bridge` | gabbro's generated 1x4 configuration bridge: four 4 KB windows (Figure 2.3), DECERR and a sticky report for anything else. Outside the soft reset, so the write that pulses it completes |
| `harness_csr` | `u_harness_csr` | Build identity (`BUILD_ID` "DDR3", `BUILD_DATA_CFG.axi_data_width` 64, `BUILD_CLK_HZ`), soft reset and clears, `DFI_TUNING`, the PHY CSR window the host levels the k7ddrphy through, bus meters and latency histograms |
| characterization timer | `r_cycles` ... | Per-direction windows: the cycle each direction's GO lands and the cycle it is done (the A/B's cycle counts) |
| `char_engine_block` | `u_engines` (macro) | The shared engines: 4 write and 4 read generators configured through `chargen_regs`, LFSR data, read CRC. 64-bit AXI4 on this build |
| `gabbro_ext_client` | `u_client` (top) | basalt and its bypass, the client registers and counters, basalt's MonBus observer, group and tally (Section 2.2) |
| `gabbro_top_geared` | `u_ctrl` (macro) | The gabbro DDR3 controller, unchanged. Its `axi4_dwidth_converter_wr` / `_rd` gear the 64-bit host port to the 256-bit DFI word (Chapter 3) |
| `apb4_to_peakrdl` | `u_csr_shim` (macro) | APB to gabbro_csr's PeakRDL cpuif |
| `dfi_cmd_delay` | `u_dfi_cmd_delay` | Command-side tuning delay (0 at the board point); not the write path |
| `dfi_rddata_delay` | `u_dfi_rddata_delay` | Read-data tuning delay (0 at the board point) |
| `led_status_driver` | `u_led` | Out of reset, init done, traffic, done, data mismatch, unmapped access |

: The harness blocks

## The insertion point

`EXT_AXI` is the granite pattern, carried to gabbro's three files. In
`gabbro_char_macro` the engines' AXI4 (`wr_*` / `rd_*`) and the controller's
slave port (`c_*`) are joined by a generate: with `EXT_AXI` 0 they are wired
to each other and the insertion-point outputs are tied low; with `EXT_AXI` 1
the engines leave on `m_eng_axi_*` and the controller is fed from
`s_ext_axi_*`. `gabbro_char_harness` passes the ports through and owns the
`obs_apb` window: with a client it is the client's, without one it is
answered in the harness (PREADY 1, PRDATA 0, PSLVERR 0) so a stray host
access to 0x0009_0000 completes. `gabbro_char_top` has the hook:
`GABBRO_EXT_CLIENT` defined builds a module named `gabbro_ext_client`, which
the client's own filelist supplies, and sets `EXT_AXI` 1; undefined, every
net is tied off and the build is the gabbro build.

The insertion point sits at the host width, before the controller's width
converters. That is what makes the A/B like for like: both sides -- basalt's
fills and victims and the bypass's engine traffic -- reach gabbro through the
same converters.

## Inside the client

`gabbro_ext_client` is a wrapper of a dozen lines: it instantiates rig (b)'s
`granite_ext_client` with every port connected by name. The client was
controller-neutral already -- an AXI4 slave from the engines, an AXI4 master
to the controller, an APB register window -- so its registers, its bypass,
its quiet-switch rule and its MonBus chain are the same on both rigs, and so
are the host libraries that drive them.

### Figure 2.2: Inside gabbro_ext_client

![gabbro_ext_client internals](../assets/graphviz/03_client_internals.png)

**Source:** [03_client_internals.dot](../assets/graphviz/03_client_internals.dot)

- **The steering** is a static select on `r_l2_en`, at both ports. With 1 the
  engines' requests go to basalt (their AxCACHE replaced by the override) and
  basalt's master drives the controller port; with 0 the engine AXI passes
  to the controller unchanged and basalt's valids and readies are held low.
- **The selection changes only when both ports are quiet.** `CTRL.l2_en` is a
  request (`r_l2_req`); it takes effect (`r_l2_en`, `STATUS.l2_active`) only
  when the in-flight counters on the engine port and the controller port are
  all zero and no valid is waiting. A flush's Device reads return before the
  victim drains they started have their B, so a switch after the flush would
  otherwise cut a drain off.
- **basalt** is `basalt_top` at its own defaults (the PRD default): 128 KiB,
  8 ways, MSHR 8, a 2-entry victim buffer, 64 B lines, `BUS_WIDTH` 64,
  `USE_MONITOR` 1.
- **The counters**: basalt's sixteen (read through `CNT_SEL` / `CNT`, MAS 4.2
  order) and the client's own `MEM_RD` / `MEM_WR`, the AR and AW handshakes
  at the controller port on either path.
- **The observer chain**: basalt's MonBus observer (drop-and-count, never
  back-pressures basalt) into `monbus_axil4_group_1wr` (one source, no
  arbiter) into `monbus_tally_axil`, whose bins the host reads through the
  window's apertures. basalt's observer is a block observer and stays on in
  board builds; only the ocelus AXI bus monitors are left out.

| Offset | Name | Access | Contents |
|---|---|---|---|
| `0x00` | ID | RO | `0x4241_5331` |
| `0x04` | CTRL | RW | `[0] l2_en` (request, reset 0 = bypass); `[4] cache_ovr_en` (reset 1), `[11:8] cache_ovr` (reset 1111) |
| `0x08` / `0x0C` | CNT_SEL / CNT | RW / RO | basalt counter select and value |
| `0x10` / `0x14` | MEM_RD / MEM_WR | RO | controller-port AR / AW handshakes |
| `0x18` | CNT_CLEAR | WO | write 1: clears every counter |
| `0x1C` | STATUS | RO | `[0] l2_active`; `[15:8]` / `[23:16]` transactions in flight at the engine / controller port |
| `0x20`-`0x38` | MON_CTRL .. MON_STATUS | RW / RO | basalt observer enables, masks, address window, drop count |
| `0x3C` | TALLY_CTRL | RW | `[0] clear` (pulse), `[1] freeze` |
| `0x400` | TALLY_CNT | RO | the tally bins, 8 B apart; UNEXPECTED at `0x480` |
| `0x800` | TALLY_CFG | RW | the tally's config ports at its own offsets |

: The client registers (window 0x0009_0000; full map in rig (b)'s granite_ext_client.sv header)

## The address map

gabbro now has its own generated bridge, `bridge_gabbro_char_axil`
(`gabbro/rtl/bridges/`, regenerated by `gabbro/bin/regen_bridges.sh` from its
`.toml`; the build's PREBUILD checks it). It keeps scoria's three windows at
scoria's bases, so gabbro's host code is unchanged, and adds `obs_apb` at
0x0009_0000, rig (b)'s address, so the client's host regmap carries over.
scoria's own bridge is not changed.

### Figure 2.3: The host address map

![Host address map and the client window](../assets/graphviz/04_address_map.png)

**Source:** [04_address_map.dot](../assets/graphviz/04_address_map.dot)

| Base | Slave | Protocol | Block |
|---|---|---|---|
| 0x0000_0000 | gabbro_apb | APB | gabbro_csr |
| 0x0001_0000 | harness_csr | AXI4-Lite | harness_csr |
| 0x0009_0000 | obs_apb | APB | the client (tied off without one) |
| 0x000A_0000 | chargen_apb | APB | chargen_regs |

: The four bridge windows (4 KB each)
