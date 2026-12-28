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

# Perf-efficient line — granite / gabbro / diorite

The high-performance, area-efficient memory-controller SKUs configured from the
[`common-ip`](../common-ip/) stack — one product per JEDEC generation the
family covers. This directory is where a controller *graduates* from the
[`research-ip/`](../research-ip/) proving ground.

## What a product is

A product is a **configuration of the common stack** — planes selected,
knobs set, rock children chosen — **not a new RTL tree**
([common_has ch5.2](../common-ip/docs/common_has/ch05_lineup/02_products_and_research.md)).
The RTL a product builds with lives in `common-ip/rtl/`; what lives here is
the product's chosen configuration, its composition core, SKU package, CSR
block and top (`rtl/`, `regs/`), its tests (`dv/`), and a short product
book: the common architecture book + the chosen configuration + the
product's own board.

## The products

| Product | Directory | Generation | Memory | DFI plane | Source rock (research-ip) | Role |
|---|---|---|---|---|---|---|
| **granite** | [`granite-ddr2-lpddr2/`](granite-ddr2-lpddr2/) | v2 | DDR2 / LPDDR2 | `mc_dfi_2p1_plane` | pumice (board-validated) | The DDR2 FPGA SKU on the Nexys A7 (75 MHz): the single axi4-plane (`mc_axi4_plane`, read return ring) + the per-bank FIFO storage-plane (`mc_store_bank_fifo`, which wraps `mc_bank_fifo_store`), no RAS plane. On the record store from MC-045 (2026-12-15) until the Micro Architect reverted it on 2026-12-18 |
| **gabbro** | [`gabbro-ddr3-lpddr3/`](gabbro-ddr3-lpddr3/) | v3 | DDR3 / LPDDR3 | `mc_dfi_3p1_plane` | scoria | The DDR3 product on the Genesys2: the same axi4-plane + `mc_store_bank_fifo`, the per-bank FIFO store it keeps (ruled 2026-12-20, MC-046 not taken); consumes scoria's elastic-refresh convergence |
| **diorite** | [`diorite-ddr4-lpddr4/`](diorite-ddr4-lpddr4/) | v4 | DDR4 / LPDDR4 | `mc_dfi_4p0_plane` | andesite (planned) | Top line; carries the v4 command surface (bank groups, gear-down, CA parity, DBI) |

The naming is igneous, ordered, and owned by the common architecture book.
Note: the family README's research table also lists "gabbro" as an informal
future DDR6 *research* codename — that collision is known docs debt; the
compound directory names disambiguate (`perf-efficient-ip/gabbro-ddr3-lpddr3/` vs a
future research rock), and the README will be reconciled.

## Rules (from common_has ch5.2)

What a product **may** leave out (granite / v2 shown — each generation's
list is in the product's own brief):

- The **CAM storage-plane** (`mc_store_cam`) — granite builds the other
  approved storage-plane, the per-bank FIFO store (`mc_store_bank_fifo`,
  16 entries per direction, one queue entry per DRAM burst), the same
  store gabbro builds. The former `mc_storage_plane` and
  `mc_xddr2_entry_store` (`STORE_BACKEND = 0`) are archived and an
  elaboration error. "Off" is not literal: some store is always present,
  never zero deep.
- **RAS plane absent** — a true bypass: no transform pair, no scrub.
- Write-data buffer at the **SKU minimum** (staging can shrink, never to
  zero).

What a product may **never** leave out: the entry store, write-data
staging, the aclk↔dfi_clk CDC, and the maintenance request/grant path — a
product that cannot refresh correctly is not a smaller product, it is a
broken one.

Products **consume proven research; they do not pioneer on the stack**. A
feature a product needs that research has not proven lands in the research
line first, because the research harnesses are where a measured number can
be produced to explain it.

## Layout

Each product directory holds:

- `README.md` — the product brief: generation scope, DFI plane, source
  rock, allowed omissions, board target, status.
- `config/product_config.md` — the chosen configuration: plane selection,
  parameters/knobs, CSR baseline, board; the single source of truth for
  "what makes this SKU this SKU".
- Built products (granite, gabbro) add `rtl/` (the composition core
  `<product>_core.sv`, the top, the SKU package and filelists), `regs/`
  (the PeakRDL CSR block) and `dv/`. Every plane and FUB they compose
  lives in `common-ip/rtl/`; the product tree holds no plane RTL.
  diorite has only its brief and configuration.

## Status

As of 2026-12-20:

- **granite** is built and board-run on the Nexys A7 at 75 MHz (tag
  `sku75celltune`, 285 characterization cells, 0 mismatched, WNS +0.536
  ns; routed controller 7,982 LUT / 5,715 FF). Its geomean against pumice
  on the same board is 0.995. A 100 MHz build also runs clean (WNS +0.023
  ns, marginal). The end-of-updates formal pass has not been run. Results:
  `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-22.md`.
- **gabbro** is built and board-run on the Genesys2
  (`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/`).
- **diorite** is a configuration document only; no RTL.
