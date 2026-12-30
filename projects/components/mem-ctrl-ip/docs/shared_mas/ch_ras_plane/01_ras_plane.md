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

# The RAS plane: `mc_ras_plane`

`mc_ras_plane` is the place reserved in the data path for error-correcting
code: an encoder on write data and a checker on read data. Today it holds
neither. At every parameter value it wires its two data seams straight
through, and **no controller instantiates it**: not granite, gabbro, pumice,
scoria, diorite or andesite. This chapter documents the module as it stands so that
the reserved interface is on record.

The architecture context is in the family HAS
([family HAS](../../family_has/family_has_index.md)); the
knobs the plane reserves are listed in
[mc_ras_plane_knobs.md](../../../common-ip/docs/mc_ras_plane_knobs.md).

## Block diagram

### Figure RS.1: `mc_ras_plane`: two data seams wired straight through

![mc_ras_plane: two data seams wired straight through](../assets/graphviz/ras_plane.png)

**Source:** [ras_plane.dot](../assets/graphviz/ras_plane.dot)

The left column is the write-data seam, forward: valid, data, strobe and last
go down unchanged and ready comes back unchanged. The right column is the
read-return seam, backward: valid, data, response and last come up unchanged
and ready goes down unchanged. The note lists the ports that are reserved and
do nothing. There is no flop, no state and no logic in the module; every
crossing is combinational.

## About this chapter

Every statement is read from the RTL at commit e55f22837. Citations are
`file:line`, with paths relative to `projects/components/mem-ctrl-ip/`.
RP = `common-ip/rtl/macro/mc_ras_plane.sv`.

The chapter has a different chapter number in each book, so its figures and
tables are numbered `RS.n` in this source; each book's build replaces `RS.`
with that book's chapter number.

## Which controller builds it

| Controller | Builds `mc_ras_plane` | Evidence |
|---|---|---|
| granite | no | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:19` ("no mc_ras_plane"); the filelist marks it absent (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/top/granite.f:14`) |
| gabbro | no | `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:27`; `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro.f:17` |
| pumice | no | no instance in the pumice RTL |
| scoria | no | no instance in the scoria RTL |
| diorite | no | `perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_core.sv:28` ("No mc_storage_plane, no mc_ras_plane"); the filelist marks it absent (`perf-efficient-ip/diorite-ddr4-lpddr4/rtl/filelists/top/diorite.f:16`) |
| andesite | no | no instance in the andesite RTL (a search of `research-ip/andesite-ddr4-lpddr4/` finds no `mc_ras_plane`) |

: Table RS.1: `mc_ras_plane` per controller

A search of every `.sv` file under `projects/components/mem-ctrl-ip/` finds
the module name only in its own file and in the three core comments above (granite, gabbro, diorite); outside the RTL it appears in the three core filelists (as absent) and in common-ip's own filelists and lint lists. There is
no unit test and no formal proof for it. Since nothing builds it, there are
no per-controller parameter values to list.

## Parameters

| Parameter | Default | Meaning today |
|---|---|---|
| `DATA_WIDTH` | 64 | Width of both data buses |
| `STRB_WIDTH` | `DATA_WIDTH/8` | Width of the write strobe |
| `HAS_ECC` | 0 | Commented as 0 = off, 1 = detect, 2 = correct (RP:22). Selects between two generate branches that contain the same pass-through assigns (RP:71-105). No effect on behaviour |
| `ECC_MODE` | 0 | Not read |
| `ECC_CODE_WIDTH` | 8 | Not read |

: Table RS.2: `mc_ras_plane` parameters (RP:19-27)

## Ports

| Port | Dir | Width | Meaning today |
|---|---|---|---|
| `clk`, `rst_n` | in | 1 | Not used |
| `wdata_valid_i`, `wdata_i`, `wdata_strb_i`, `wdata_last_i` | in | 1, `DATA_WIDTH`, `STRB_WIDTH`, 1 | Write data from upstream |
| `wdata_ready_o` | out | 1 | = `wdata_ready_i` |
| `wdata_valid_o`, `wdata_o`, `wdata_strb_o`, `wdata_last_o` | out | as the inputs | = the upstream inputs |
| `wdata_ready_i` | in | 1 | Downstream ready |
| `rdata_valid_i`, `rdata_i`, `rdata_resp_i`, `rdata_last_i` | in | 1, `DATA_WIDTH`, 2, 1 | Read return from downstream |
| `rdata_ready_o` | out | 1 | = `rdata_ready_i` |
| `rdata_valid_o`, `rdata_o`, `rdata_resp_o`, `rdata_last_o` | out | as the inputs | = the downstream inputs |
| `rdata_ready_i` | in | 1 | Upstream ready |
| `csr_ecc_en_i`, `csr_ecc_mode_i` | in | 1, 2 | Not read |
| `csr_ecc_stat_o` | out | 32 | Constant 0 (RP:86, 103) |
| `busy_o` | out | 1 | Constant 0 (RP:87, 104) |

: Table RS.3: `mc_ras_plane` ports (RP:28-68)

## Behaviour

Ten continuous assigns per branch connect each seam's inputs to its outputs
(RP:71-105). The data widths in and out are the same: the seam carries no
check bits, so an encoder placed here would need either a wider downstream
bus or a separate check-bit path, and neither exists in the port list.

Because the module is a set of wires, it adds no latency and no
back-pressure of its own, and `busy_o` never holds anything off.

## Stale comments and open questions

Open questions for the Micro Architect:

- **Keep or archive.** The module is built by no controller, has no test and
  does nothing. Is it kept as the reserved seam, or archived until ECC is
  designed?
- **Where it would sit.** The port list fits a valid/ready data seam with a
  2-bit response on the read side. Which two planes it would sit between is
  not fixed by any RTL.
- **Check-bit transport.** The seam has no path for check bits (see
  Behaviour). `ECC_CODE_WIDTH` exists as a parameter but sizes nothing.
- **`HAS_ECC = 1` is silent.** Setting it elaborates the same wires with no
  error or warning, so a build that asks for ECC gets none and is not told.
