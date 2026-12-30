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

# mem-ctrl-ip Family Hardware Architecture Specification Index

**Version:** 0.1
**Date:** 2026-12-30
**Status:** First edition of the rebuilt book. It replaces the family HAS 0.4
of 2026-12-21, which described the planes as they were before the single
axi4-plane. This book is the family-level HAS: the plane stack every
controller is built from, the record interface between the planes, the rules
no single block owns, and the line-up of flavors and controllers. The
per-block microarchitecture is in the
[common MAS](../common_mas/common_mas_index.md); this book owns the shape of
the whole.

> **Read this first.** Where a controller book and this book disagree, this
> book wins and the controller book is the defect. Every claim here is read
> from the RTL at HEAD (cited `file:line`, path relative to
> `projects/components/mem-ctrl-ip/`), is a measured result cited to its
> tracker item, is a dated ruling of the Micro Architect, or is listed as an
> open question.

> **Warning:** every timing register in this family is a count of
> controller-clock cycles, correct only at the clock frequency it was
> derived for. A frequency change invalidates the whole timing set at once;
> software must re-derive and reprogram it before traffic resumes. Stale
> values present as data corruption, not errors (doctrine 6, Chapter 7).

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 3: Overview

- [What the family is, the whole unit in one figure, the flavors, what this book binds](ch01_introduction/01_purpose.md)

### Chapter 4: The Plane Stack

- [One axi4-plane, two storage-planes, one scheduler, three DFI planes](ch02_architecture/01_plane_stack.md)

### Chapter 5: The Record Seam

- [What crosses between the axi4-plane, a storage-plane and the scheduler](ch02_architecture/02_descriptor_seam.md)

### Chapter 6: The DFI Generations

- [Why `mc_dfi_2p1_plane`, `mc_dfi_3p1_plane` and `mc_dfi_4p0_plane` are separate blocks](ch03_dfi_generations/01_dfi_planes.md)

### Chapter 7: Family Doctrines

- [Doctrines 6 to 15: the rules every block and every controller follows](ch04_doctrine/01_new_doctrines.md)

### Chapter 8: The common-ip Layout

- [The directory tree, the planes and their customers, what is archived](ch05_lineup/01_common_ip_layout.md)

### Chapter 9: The Line-Up

- [Four flavors, three DRAM generations, six named controllers](ch05_lineup/02_products_and_research.md)
