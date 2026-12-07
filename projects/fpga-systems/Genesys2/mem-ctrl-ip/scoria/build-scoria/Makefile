#==============================================================================
# Genesys 2 scoria DDR3 -- the DDR3 research controller on real DDR3.
# All flow logic is in the global make/fpga_flow.mk; keep this file to
# variables (plus the generated-PHY rule below). `make help` lists targets.
#
#   make sim          the board gate: the host program against the harness in
#                     cocotb (dv/tests). MUST pass before anyone programs.
#   make lint         verilator --lint-only of the top against the PHY stub
#   make bitstream    Vivado synth/impl/bitgen (needs the PHY: `make phy`)
#   make program      flash the board
#
#   SYS_CLK_HZ=80000000 make phy bitstream   the 80 MHz fallback point
#
# Same clocking, XDC conventions and impl directives as build-gabbro, so a
# scoria-vs-gabbro number is a controller difference, not a build difference.
#==============================================================================

SELF_DIR  := $(patsubst %/,%,$(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
RDS_ROOT  := $(if $(REPO_ROOT),$(REPO_ROOT),$(shell git -C $(SELF_DIR) rev-parse --show-toplevel))
export REPO_ROOT := $(RDS_ROOT)

AREA_DIR  := $(patsubst %/,%,$(dir $(SELF_DIR)))

FLOW      := scoria_ddr3
TOP       := scoria_char_top
FILELIST  := $(SELF_DIR)/rtl/filelists/scoria_char_board.f
BOARD     ?= genesys2
HOST_DIR  := $(AREA_DIR)/host
SEQ_DIR   := $(AREA_DIR)/host
SIM_TESTS := $(AREA_DIR)/dv/tests/test_scoria_char_uart.py

# Lint reads the PHY's blackbox stub and the Xilinx primitive stubs.
lint flat-filelist lint-decl-order lint-call-select: FILELIST := $(SELF_DIR)/rtl/filelists/scoria_char_board_lint.f

# The controller clock: 100 MHz, the board point (4 x 100 = 400 MHz CK,
# DDR3-800, tCK 2.5 ns; LiteDRAM still picks CL6 / CWL5) -- scoria_pkg's
# SCORIA_G2_* resets are this point and also safe at 80 MHz, the fallback
# (scoria TASK-010: if 100 does not close, 80 without a design change). It
# reaches the RTL as scoria_char_top's CLK_HZ generic (Vivado:
# create_project.tcl; lint: LINT_GENERICS below), so the MMCM, the UART divisor
# and the harness's BUILD_CLK_HZ all follow it.
SYS_CLK_HZ ?= 100000000
export SYS_CLK_HZ

# CHECK the generated config bridge against its .toml before any synthesis,
# and do NOT regenerate: a board build has to be reproducible from the tree.
# Take a new bridge deliberately:  REGEN_BRIDGES=1 make bitstream
REGEN_BRIDGES ?= 0
PREBUILD      := bash $(AREA_DIR)/bin/regen_bridges.sh $(if $(filter-out 0,$(REGEN_BRIDGES)),,--check)

include $(RDS_ROOT)/make/fpga_flow.mk

# Lint the clock this build synthesizes (fpga_lint.mk: lint what is built).
LINT_GENERICS += -GCLK_HZ=$(SYS_CLK_HZ)

# ---- the generated PHY: one directory per clock -----------------------------
# bin/gen_k7ddrphy.py emits a PHY that is a function of the board and the sys
# clock only, into rtl/generated/k7ddrphy_<MHz>mhz/ (gitignored build output);
# the filelists name it through $SCORIA_PHY_DIR and every build refuses a PHY
# whose CSR map records another clock. The 80 MHz PHY of the first layout stays
# at rtl/generated/k7ddrphy.v: gabbro's host leveling reads its CSR map there.
PHY_MHZ := $(shell echo $$(( $(SYS_CLK_HZ) / 1000000 )))
export SCORIA_PHY_DIR := $(SELF_DIR)/rtl/generated/k7ddrphy_$(PHY_MHZ)mhz
PHY_V   := $(SCORIA_PHY_DIR)/k7ddrphy.v
PHY_BB  := $(SCORIA_PHY_DIR)/k7ddrphy_bb.sv
PHY_MAP := $(SCORIA_PHY_DIR)/k7ddrphy_csr_map.txt
PHY_GEN := $(AREA_DIR)/bin/gen_k7ddrphy.py

# The LiteX venv built FROM GIT. It has no litex_boards (the generator takes
# the Genesys 2 pads from it); LITEX_PYTHONPATH names a directory that does,
# e.g. one made with
#   $(LITEX_VENV)/bin/python -m pip install --no-deps --target <dir> litex-boards
LITEX_VENV       ?= /mnt/data/tools/litex-venv
LITEX_PYTHONPATH ?=

.PHONY: phy phy-gen phy-check
phy:            ## Generate scoria's k7ddrphy for SYS_CLK_HZ (if absent) and check it
	@[ -f "$(PHY_V)" ] || $(MAKE) --no-print-directory phy-gen
	@$(MAKE) --no-print-directory phy-check

phy-gen:
	@test -x "$(LITEX_VENV)/bin/python" || { \
	    echo "no LiteX venv at $(LITEX_VENV) -- set LITEX_VENV"; exit 1; }
	PYTHONPATH="$(LITEX_PYTHONPATH)" "$(LITEX_VENV)/bin/python" $(PHY_GEN) -o $(PHY_V) --sys-clk-freq $(SYS_CLK_HZ)
	$(PYTHON) $(AREA_DIR)/bin/gen_core_blackbox.py $(PHY_V) -m k7ddrphy -o $(PHY_BB)

phy-check:
	@[ -f "$(PHY_V)" ] || { echo "no PHY at $(PHY_V) -- run make phy"; exit 1; }
	@grep -q "at sys $(PHY_MHZ) MHz" $(PHY_MAP) || { \
	    echo "k7ddrphy at $(PHY_V) was not generated for $(PHY_MHZ) MHz:"; \
	    head -2 $(PHY_MAP); exit 1; }
	@echo "[phy] $(PHY_V) ($(PHY_MHZ) MHz)"

bitstream synth project lint: phy-check
