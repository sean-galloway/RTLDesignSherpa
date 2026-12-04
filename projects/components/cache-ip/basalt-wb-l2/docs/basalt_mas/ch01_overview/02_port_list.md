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

# Top-Level Port List

`basalt_top`, at the reference rig's parameters.

| Port | Dir | Width | Notes |
|---|---|---|---|
| `aclk` | in | 1 | onyx's clock |
| `aresetn` | in | 1 | active low, asynchronous assert, through the `ALWAYS_FF_RST` macros |
| `s_axi_ar*` | in / out | AXI4 AR | from onyx's `mem_ar*`; `s_axi_arready` from a skid |
| `s_axi_r*` | out / in | AXI4 R | `s_axi_rvalid` registered |
| `s_axi_aw*` | in / out | AXI4 AW | `s_axi_awready` low while both write slots hold a write (an AW's take to its `BRESP`) |
| `s_axi_w*` | in / out | AXI4 W | `s_axi_wready` from the W line buffer |
| `s_axi_b*` | out / in | AXI4 B | `s_axi_bvalid` registered |
| `m_axi_ar*`, `m_axi_r*` | out / in | AXI4 AR / R | `axi4_master_rd` |
| `m_axi_aw*`, `m_axi_w*`, `m_axi_b*` | out / in | AXI4 AW / W / B | `axi4_master_wr` |
| `i_mon_time` | in | MonBus timestamp | the observer's timestamp |
| `mon_valid`, `mon_ready`, `mon_packet`, `mon_timestamp` | out / in | MonBus | `basalt_monlite`; quiet when `USE_MONITOR = 0` |
| `mon_dropped` | out | 8 | the observer's pending drop count |
| `mon_cfg_*` | in | | the observer's enables, masks and address window (Chapter 4.1) |
| `cnt_clear`, `cnt_*` | in, out | 1, 32 each | `basalt_counters` (Chapter 4.2) |

: Table 1.2: basalt_top ports

Every AXI4 field is present on both ports (ID, ADDR, LEN, SIZE, BURST, LOCK, CACHE, PROT, QOS, REGION, USER), so onyx's `mem_*` connects name for name.
