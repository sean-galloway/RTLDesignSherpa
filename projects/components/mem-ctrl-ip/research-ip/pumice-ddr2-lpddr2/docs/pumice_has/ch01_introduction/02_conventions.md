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

## Typographic Conventions

| Style          | Meaning                                                |
|----------------|--------------------------------------------------------|
| `monospace`    | Module names, parameter names, signal names, register names |
| **bold**       | Defined terms on first introduction; important warnings |
| *italic*       | Emphasis; placeholder values to be replaced            |
| `NUM_RANKS`    | Top-level build-time parameter (all caps)              |
| `bank_timer`   | RTL module name (lowercase with underscores)           |
| `tRC`, `tRCD`  | JEDEC timing parameters (as in JESD79-2 / JESD209-2)   |

## Numbering Conventions

- **Decimal** numbers have no prefix: `16`, `256`.
- **Hexadecimal** numbers are prefixed with `0x`: `0x800`, `0xFF`.
- **Binary** literals use Verilog notation when needed: `8'b1011_0010`.
- Bit ranges use the convention `[MSB:LSB]`, e.g., `dfi_address[19:0]`.

## Signal Direction Conventions

For DFI signals, direction is from the **memory controller's** perspective:

- **MC → PHY** — driven by the controller
- **PHY → MC** — driven by the PHY (sampled by controller)

For AXI signals, direction follows the standard AXI4 convention with the controller as the **slave**.

## Module Diagram Conventions

The whole-unit block diagram is rendered from Graphviz source
(`assets/graphviz/01_block_diagram.dot`) by `bin/render_block_diagram.py`,
which also generates the element key printed under it: the shape and fill
name the class (registered block, FSM, storage, arbiter / pick, interface)
and the line style names the flow (flow, heavy command flow, read return,
sideband). The module hierarchy is rendered from Mermaid source
(`assets/mermaid/02_module_hierarchy.mmd`). Each source file is linked
beside its rendered image so the diagram can be edited and re-rendered.
ASCII trees in the text use `+--` for a child module.

## Cross-Reference Conventions

- References to other chapters: "see Chapter 4"
- References to specific sections: "see §4.1" or "see Section 4.1"
- References to other documents: "see `pre-aspec.md`" (relative path)
- References to external standards: "per JESD79-2F §x.y"
