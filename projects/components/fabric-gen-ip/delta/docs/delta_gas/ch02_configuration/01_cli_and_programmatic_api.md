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
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# CLI and Programmatic API

## `delta_generator.py` CLI

```bash
python3 delta_generator.py --masters 2 --slaves 4 --data-width 64 --output-dir ../rtl
```

| Flag | Default | Description |
|------|---------|-------------|
| `--topology` | `flat` | `flat` (implemented), `tree` (retired scaffolding), `both` (legacy alias; retired), or `mesh` (implemented). |
| `--masters` | required | Number of master interfaces. |
| `--slaves` | required | Number of slave interfaces. |
| `--data-width` | 64 | `TDATA` width in bits. |
| `--user-width` | 1 | `TUSER` width. |
| `--strb-width` | 0 | `TSTRB` width; 0 omits `TSTRB` ports. |
| `--amba5` | False | Emit AMBA 5 `TWAKEUP`, the IHI 0051B ch. 5 odd-parity check signals and the per-port `*_parity_error` flags. Widths are fixed by the spec; requires a whole-byte `--data-width`. |
| `--output-dir` | `../rtl` | Destination directory. |
| `--nodes` | False | Also emit the `delta_split_1to2` primitive. |
| `--no-counters` | False | Disable the optional performance counters. |

: delta_generator.py CLI Flags

## `complete_tree_generator.py` CLI

| Flag | Description |
|------|-------------|
| `--type` | `merger`, `fanout`, or `fanin`. |
| `--size` | Number of inputs/outputs for fan-out/fan-in. |
| `--output` | Output directory (default `../rtl`). |

: complete_tree_generator.py CLI Flags

> **IMPLEMENTED** The mesh CLI below is implemented and exercised in regression. It is per the [2026-10-13 mesh design spec](../../../../../../../docs/superpowers/specs/2026-10-13-delta-mesh-design.md).
>
> ```bash
> python3 delta_generator.py --topology mesh \
>   --cells-x 4 --cells-y 4 --cells-z 1 \
>   [--torus-x] [--torus-y] [--torus-z] \
>   [--torus x,y,z] \
>   [--source-route] [--speculation] \
>   [--fifo-impl reg|sram] \
>   [--ifc axis|cxs] \
>   [--data-width N] [--user-width N] [--amba5] [--no-counters] \
>   --output-dir ../rtl
> ```
>
> Mesh mode emits one cell module, `delta_mesh_cell.sv`, and a fabric top, `delta_mesh_fabric_<X>x<Y>x<Z>.sv`, that instantiates the `cells-x` × `cells-y` × `cells-z` grid. The hierarchy names (cell, tile, confluence, fabric) are for placement and documentation; the generator does not emit wrapper RTL for each level. The `--fifo-impl` knob accepts only `reg` (default) in mesh mode — `sram` is rejected at validation (issue #118: the BRAM registered-read path hangs the drop FSM). `--amba5` is likewise rejected in mesh mode (flat mode only in v1).
>
> `--ifc` selects the interface plane (Micro Architect decision 2026-10-16, mirroring the rapids network-plane pattern): `axis` (default) emits the raw AXI4-Stream ports; `cxs` additionally emits `delta_mesh_cell_cxs.sv` (a wrapper around the unchanged AXIS core), four plane modules, and `delta_mesh_fabric_<X>x<Y>x<Z>_cxs.sv` with native AMBA 5 CXS flit ports (Issue D framing, credit grant/return, activation handshake) so a CXS rapids attaches without adapters. CXS mode requires `--data-width 256/512/1024/2048` — AMBA CXS multi-packet flits (`CXSMAXPKTPERFLIT >= 2`, required for TLAST framing) restrict `CXSDATAWIDTH` to those values (`cxs_pkg::config_error` rule 6); the generator rejects other widths. The §4 header content rides the flit sideband in both modes. Mesh credit sidebands remain the inter-cell flow control; CXS link credit is the plane's port-level mechanism. `axis` remains the default and the checked-in `delta_mesh.f` artifacts are unchanged; the CXS artifacts ship under `delta_mesh_cxs.f`. **Scope:** CXS mode is validated for directed traffic (the dv suite scoreboards self/1-hop/2-hop multi-beat packets end to end); concurrent-load CXS shows a duplication/loss corner tracked as issue #122 — AXIS mode carries concurrent mesh behavior until #122 lands.
>
> `--masters` and `--slaves` are not used in mesh mode; the fabric dimensions define the topology instead.

## Programmatic API

The preferred programmatic entry point is the `DeltaConfig` dataclass plus `DeltaFlatCrossbar`:

```python
from delta_generator import DeltaConfig, DeltaFlatCrossbar

cfg = DeltaConfig(
    topology="flat",
    num_masters=2,
    num_slaves=4,
    data_width=64,
    dest_width=2,
    id_width=1,
    user_width=1,
    strb_width=8,
    amba5=True,
    registered_outputs=True,
    arbiter_type="round_robin",
    add_performance_counters=True,
)

gen = DeltaFlatCrossbar(cfg)
gen.verilog("../rtl")
```

## Programmatic API for mesh

```python
from delta_mesh import DeltaMeshConfig, generate_mesh, validate_mesh

cfg = DeltaMeshConfig(
    cells_x=4,
    cells_y=4,
    cells_z=1,
    torus_x=False,
    torus_y=False,
    torus_z=False,
    source_route=False,
    speculation=False,
    fifo_impl="reg",
    data_width=64,
    user_width=44,   # must be >= 6*COORD_W + 32; here COORD_W = 2
    amba5=False,
    add_counters=True,
)
validate_mesh(cfg)
generate_mesh(cfg, "../rtl")
```

`dest_width` and `id_width` are normally calculated from `num_slaves` and `num_masters` but may be overridden if the caller supplies them explicitly.
