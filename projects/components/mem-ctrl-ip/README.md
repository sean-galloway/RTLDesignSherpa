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

# Memory Controllers

Unified parameterized memory-controller families. Each family combines a
`DDR` and `LPDDR` generation (which share contemporary process node and
JEDEC era) into a single controller engine with a swappable command encoder.

## Families

Each IP carries an igneous-rock codename (felsic/light -> mafic/dense, tracking
generation and capability). The codename is the RTL identifier prefix and the
module/package prefix; the DIRECTORY is the compound `<codename>-<protocols>`
form -- `pumice-ddr2-lpddr2`, not `pumice` and not `ddr2-lpddr2`.

**That compound form is the canonical name for the IP everywhere a directory
names one**: the component directory here, the task area
(`vault/tracking/projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/`) and the knowledge-note mirror. Before
2026-09-28 the three siblings were named three different ways, so a new area had
no way to tell which was intended -- see tooling ISSUE-002. The bare codename is
still how an IP is referred to in prose ("pumice reaches 95% of peak"); it is the
DIRECTORY that takes the compound form.

| Directory | Codename | Controller scope | DFI | RTL prefix | Status |
|---|---|---|---|---|---|
| [`research-ip/pumice-ddr2-lpddr2/`](research-ip/pumice-ddr2-lpddr2/) | **pumice** | DDR2 + LPDDR2 unified | v2.1 | `pumice_*` | Built and board-validated on the Nexys A7 |
| [`research-ip/scoria-ddr3-lpddr3/`](research-ip/scoria-ddr3-lpddr3/) | **scoria** | DDR3 + LPDDR3 unified | v3.1 | `scoria_*` | Built on the single axi4-plane and `mc_store_cam`; board-run on the Genesys2 at 100 MHz (2026-12-27) |
| [`research-ip/andesite-ddr4-lpddr4/`](research-ip/andesite-ddr4-lpddr4/) | **andesite** | DDR4 + LPDDR4 unified | v4.0 | `andesite_*` | RTL on the single axi4-plane and `mc_store_cam`, sim-verified; no board run |
| (planned) | basalt | DDR5 | | `basalt_*` | Not started |
| (planned) | gabbro | DDR6 | | `gabbro_*` | Not started |

`basalt` and `gabbro` are the same magma chemistry (gabbro being the coarser,
intrusive form) -- apt for two adjacent generations; `andesite` is the
intermediate composition, i.e. the middle of the DDR2-6 range. **pumice** was
formerly `ddr2-lpddr2` / `ddr2_lpddr2_*`: only the compound IP identifier was
renamed, so the protocol words `DDR2` / `LPDDR2` still appear in comments,
memtype config and timing docs.

## Layout (2026-10-09 reorg; flavor folders 2026-12-24)

The controllers are grouped by flavor, one folder per flavor, one directory
per controller inside it. The four DDR2 flavors set the names.

| Folder | Flavor | Controllers |
|---|---|---|
| [`budget-ip/`](budget-ip/) | budget: least area for one or two active banks | aplite (DDR2, planned; MC-051) |
| [`pare-ms-ip/`](pare-ms-ip/) | PARE-MS: the PARE multi-stream scheduler | rhyolite (DDR2, planned; MC-052) |
| [`perf-efficient-ip/`](perf-efficient-ip/) | high performance at modest area | granite (DDR2), gabbro (DDR3), diorite (DDR4, not built) |
| [`research-ip/`](research-ip/) | research: the proving ground | pumice (DDR2), scoria (DDR3), andesite (DDR4, out of scope) |

- [`common-ip/`](common-ip/) holds every block the controllers share (AXI
  front end, store, scheduler, training, init, DFI, observability), one
  parameterized source per plane. Its MAS covers those shared blocks only.
  Start at [the architecture](docs/family_has/family_has_index.md).
- [`docs/`](docs/) holds the MAS for every controller: each book names
  every sub-block that controller builds, with its settings, and points
  into the common MAS for the block's internals.
- A non-research controller is a configuration of the common stack, not a
  new RTL tree
  ([common_has ch5.2](docs/family_has/ch05_lineup/02_products_and_research.md)).
  granite (Nexys A7) and gabbro (Genesys2) are built and
  board-characterized; both run the per-bank FIFO store (`mc_axi4_plane` +
  `mc_bank_fifo_store`). Current granite figures (7,982 LUT / 5,715 FF at
  75 MHz; 0.995x pumice's board geomean):
  [`compare_three_way_2026-12-22.md`](../../fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-22.md).

Shared family design and doctrine — the `mem_ctrl_pkg` shared-core design,
the family doctrine, the DFI boundary lineage, and the JEDEC generation
deltas — lives in [`common-ip/docs/`](common-ip/docs/); it
is owned by no single controller, and each controller's book references it
rather than restating it. Start at
[`common-ip/docs/INDEX.md`](common-ip/docs/INDEX.md).

Per-IP detail is in each directory's `CLAUDE.md` and `PRD.md`; the DDR3/DDR4
mode roadmap is `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/ADVANCED_MODES_ROADMAP.md`.

See [`../dma-ip/stream/README.md`](../dma-ip/stream/README.md) for the per-component
layout convention this directory follows.

## Further reading

This is an educational project, and the maintainer's calibre library holds
the books these controllers are built against. The closest companions, by
subject:

- *Cache and Memory Hierarchy Design* — Steven A. Przybylski (Morgan
  Kaufmann). The performance-directed treatment of what a memory controller
  is ultimately for.
- *The Cache Memory Book, 2nd ed.* — Jim Handy. The plain-language tour of
  SRAM/DRAM device behavior behind the JEDEC timings.
- *Embedded Memory Design for Multi-Core and Systems on Chip* — Baker
  Mohammad. On-chip memory integration, closest to the storage-plane
  questions this family keeps.
- *Computer Architecture: A Quantitative Approach* — Hennessy & Patterson.
  The quantitative habit this repo's "carry the measured number beside the
  claim" doctrine comes from.
- *Digital Design and Computer Architecture, RISC-V Edition* — Harris &
  Harris. The first-principles digital-design baseline the learning ladder
  starts from.
- *Error Correction Coding* — Todd K. Moon. The coding theory behind the
  `mc_ras_plane` transform pair, when that plane grows its first feature.
- *Principles and Practices of Interconnection Networks* — Dally & Towles.
  Ordering, flow control, and return-path thinking for any on-chip data
  movement — the read-return ring included.
- *FPGA Prototyping by SystemVerilog Examples* — Pong P. Chu. The
  FPGA-first SystemVerilog craft the boards here are built with.
- *Python for RTL Verification* — Ray Salemi. The cocotb discipline this
  repo's DV flow follows.
- *Crack the Hardware Interview — from RTL Designers' Perspective* —
  Chipressian. Architecture/micro-architecture framing a reader can hold
  this family's books up against.
