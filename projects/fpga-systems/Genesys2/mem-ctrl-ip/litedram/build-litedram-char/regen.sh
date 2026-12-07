#!/usr/bin/env bash
# Generate the Genesys 2 LiteDRAM DDR3 CHARACTERIZATION cores from
# litedram_genesys2_ddr3_char.yml (256-bit AXI user port), BIOS included:
#
#   gen/board/gateware/litedram_genesys2_ddr3.v       Vivado (real k7ddrphy)
#   gen/sim/gateware/litedram_genesys2_ddr3_sim.v     Verilator (SDRAMPHYModel)
#   rtl/generated/litedram_genesys2_ddr3_bb.sv        lint blackbox of the board core
#
# Both cores carry the VexRiscv BIOS: on the board it initialises and levels
# the DRAM at boot and raises init_done; in sim it initialises the model. The
# harness waits on init_done, so a core without its BIOS never starts.
#
# scoria/build-litedram/regen.sh's procedure and traps (neutral cwd, the
# software packages, VexRiscv copied beside the core), plus two of this build:
#
#  1. The sim BIOS needs gcc <= 13. LiteX's liblitedram/accessors.c calls
#     ddrphy_dly_sel_write unconditionally, which the SDRAMPHYModel has no CSR
#     for; gcc 13 warns (implicit declaration) and --gc-sections drops the
#     dead function, gcc 14 (the xpack toolchain) makes it an error. The
#     Xilinx-shipped riscv gcc 13.3 is used for both cores.
#  2. litedram_gen --sim goes on to build a Verilator sim of its own and dies
#     on a missing pythondata-misc-tapcfg AFTER writing the Verilog and the
#     ROM; that failure is expected and ignored (the ROM is checked instead).
#
#   LITEX_VENV (default /mnt/data/tools/litex-venv) -- built from git, see
#   NexysA7/.../flows-litedram-uart/2026-09-10_tooling_notes.md
#   RISCV_BIN  (default the Vivado 2025.1 riscv gcc 13.3)
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
VENV="${LITEX_VENV:-/mnt/data/tools/litex-venv}"
RISCV_BIN="${RISCV_BIN:-/tools/Xilinx/2025.1/gnu/riscv/lin/riscv64-unknown-elf/bin}"
GEN="$VENV/bin/litedram_gen"
CFG="$HERE/litedram_genesys2_ddr3_char.yml"
OUT="$HERE/gen"
SCORIA_BIN="$HERE/../../scoria/bin"

[ -x "$GEN" ] || { echo "no litedram_gen in $VENV -- set LITEX_VENV"; exit 1; }
[ -x "$RISCV_BIN/riscv64-unknown-elf-gcc" ] || { echo "no riscv gcc in $RISCV_BIN -- set RISCV_BIN"; exit 1; }
export PATH="$VENV/bin:$RISCV_BIN:$PATH"      # meson / ninja / gcc for the BIOS

SCRATCH="$(mktemp -d)"; trap 'rm -rf "$SCRATCH"' EXIT
cd "$SCRATCH"                                 # never import a migen clone

rm -rf "$OUT/board" "$OUT/sim"
echo "[regen] board core: $CFG -> $OUT/board"
"$GEN" "$CFG" --name litedram_genesys2_ddr3 --output-dir "$OUT/board" --no-compile-gateware \
    > "$SCRATCH/board.log" 2>&1 || { tail -30 "$SCRATCH/board.log"; exit 1; }
echo "[regen] sim core: $CFG -> $OUT/sim"
"$GEN" "$CFG" --sim --name litedram_genesys2_ddr3_sim --output-dir "$OUT/sim" --no-compile-gateware \
    > "$SCRATCH/sim.log" 2>&1 || grep -q "tapcfg" "$SCRATCH/sim.log" || { tail -30 "$SCRATCH/sim.log"; exit 1; }

for rom in "$OUT/board/gateware/litedram_genesys2_ddr3_rom.init" \
           "$OUT/sim/gateware/litedram_genesys2_ddr3_sim_rom.init"; do
    [ -s "$rom" ] || { echo "[regen] EMPTY BIOS ROM: $rom"; exit 1; }
done

# The cores instantiate `VexRiscv` (the plain variant) by name; its source is
# not emitted by litedram_gen. Copy it beside each core (trap 3 of scoria's).
VEX_DIR="$("$VENV/bin/python" -c 'import pythondata_cpu_vexriscv, os; print(os.path.join(os.path.dirname(pythondata_cpu_vexriscv.__file__), "verilog"))')"
cp "$VEX_DIR/VexRiscv.v" "$OUT/board/gateware/VexRiscv.v"
cp "$VEX_DIR/VexRiscv.v" "$OUT/sim/gateware/VexRiscv.v"

# Lint blackbox of the board core, derived from it (never hand-kept).
mkdir -p "$HERE/rtl/generated"
python3 "$SCORIA_BIN/gen_core_blackbox.py" \
    "$OUT/board/gateware/litedram_genesys2_ddr3.v" \
    -m litedram_genesys2_ddr3 -o "$HERE/rtl/generated/litedram_genesys2_ddr3_bb.sv"

echo "[regen] done:"
find "$OUT/board/gateware" "$OUT/sim/gateware" "$HERE/rtl/generated" -type f \
    \( -name '*.v' -o -name '*.sv' -o -name '*.init' \) | xargs ls -l | awk '{print "   "$5"B  "$NF}'
