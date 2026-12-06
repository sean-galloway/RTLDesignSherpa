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

# Document Conventions

## Status marking

Every block, port group and mode in this book carries one status. The marking
replaces the INHERITED / MODIFIED / NEW scheme of editions 0.1 to 0.12, which
measured scoria against a pumice that no longer exists: pumice has since moved
every leaf onto common-ip, and scoria TASK-010 has now done the same.

| Marking | Meaning | Evidence a reader can check |
|---------------|----------------------------------------------------------------|-------------------------|
| Built | in RTL today and wired in `scoria_core` (or in `pumice_core` / `gabbro_core` where they are the reference) | a `file:line` citation |
| Not built | in the TASK-010 scope but not delivered by it | the TASK-010 progress section; Chapter 6.5 |
| Planned (MC-0nn) | a DDR3 mode with no RTL anywhere | the MC tracker item |

: Status markings

**Line numbers are a snapshot.** Citations were checked against the tree on
2026-12-05. Citations into common-ip, `pumice_core` and `gabbro_core` are to
the committed files. Citations into scoria's own RTL (`scoria_core.sv`,
`scoria_top.sv`, `scoria_top_geared.sv`, `scoria_pkg.sv`, `scoria_csr.rdl`)
are to the scoria TASK-010 working-tree files as of 2026-12-05, which are not
yet committed; a later commit may move them. The retired scoria RTL
(`scoria_scheduler_plane` and the scoria-only FUBs) is named without line
numbers: it no longer exists.

**Under review** is added to a planned item whose value is in question.
MC-037 (BC4 on the fly) carries it: it saves I/O power, not bandwidth, and
the Micro Architect has not yet decided whether to keep it.

## Signal and parameter naming

Repository rules apply unchanged: `UPPER_CASE` parameters, `r_` for a flopped
signal and `w_` for a combinational one, `_i` / `_o` on ports. Two points are
load-bearing here:

- **Clock and reset names are per area.** The controller runs on
  `aclk` / `aresetn` and `dfi_clk` / `dfi_rstn`. The common-ip DDR3 FUBs name
  their controller clock `mc_clk` / `mc_rst_n`; the core connects them to
  `aclk` / `aresetn`.
- **No assertions in the RTL.** Properties live in external `formal/` areas.

## Timing values

**Every enforced timing is a runtime CSR**, counted in `aclk` cycles. A timing
compiled in cannot be swept, and a controller that cannot be swept cannot be
characterized. The FIXED_TIMINGS build option gabbro carries (compile-time
`T_*` constants) is a product area-saving choice; scoria does not use it.

**A cycle count is bound to the clock it was derived at.** Change the
controller clock and every timing CSR must be re-derived and reprogrammed
before traffic resumes. A stale value violates a real DRAM timing and shows up
as data corruption, not as an error.

Where a timing is stated in this book it is cited to a clause and its unit is
given; `nCK` means DRAM clock cycles.

## Citations

A protocol claim cites JESD79-3F (DDR3), JESD209-3C (LPDDR3) or DFI v3.1. The
JEDEC PDFs are not in the repository and are not redistributable. Where a
JEDEC fact here was taken from memory rather than the spec, it says so
(MC-037's turnaround caveat is one).

An RTL claim cites the file and line, relative to
`projects/components/mem-ctrl-ip/`.
