#==============================================================================
# Genesys 2 gabbro DDR3 -- the DDR3 product controller on real DDR3.
# All flow logic is in the global make/fpga_flow.mk; keep this file to
# variables (plus the PHY-by-reference rule below). `make help` lists targets.
#
#   make sim          the board gate: the host program against the harness in
#                     cocotb (dv/tests). MUST pass before anyone programs.
#   make lint         verilator --lint-only of the top against the PHY stub
#   make bitstream    Vivado synth/impl/bitgen (needs the PHY: `make phy`)
#   make program      flash the board
#==============================================================================

SELF_DIR  := $(patsubst %/,%,$(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
RDS_ROOT  := $(if $(REPO_ROOT),$(REPO_ROOT),$(shell git -C $(SELF_DIR) rev-parse --show-toplevel))
export REPO_ROOT := $(RDS_ROOT)

AREA_DIR   := $(patsubst %/,%,$(dir $(SELF_DIR)))
SCORIA_DIR := $(patsubst %/,%,$(dir $(AREA_DIR)))/scoria

FLOW      := gabbro_ddr3
TOP       := gabbro_char_top
FILELIST  := $(SELF_DIR)/rtl/filelists/gabbro_char_board.f
BOARD     ?= genesys2
HOST_DIR  := $(AREA_DIR)/host
SEQ_DIR   := $(AREA_DIR)/host
SIM_TESTS := $(AREA_DIR)/dv/tests/test_gabbro_char_uart.py

# Lint reads the PHY's blackbox stub and the Xilinx primitive stubs.
lint flat-filelist lint-decl-order lint-call-select: FILELIST := $(SELF_DIR)/rtl/filelists/gabbro_char_board_lint.f

# The controller clock: 80 MHz, the point gabbro's CSR resets and the PHY's
# CL6 / CWL5 are derived for (4 x 80 = 320 MHz CK, tCK 3.125 ns < 3.3 ns).
SYS_CLK_HZ ?= 80000000

# CHECK scoria's generated config bridge (which this harness reuses) against
# its .toml; never regenerate it from here -- it is scoria's artifact.
PREBUILD := bash $(SCORIA_DIR)/bin/regen_bridges.sh --check

include $(RDS_ROOT)/make/fpga_flow.mk

# ---- the generated PHY, BY REFERENCE ----------------------------------------
# bin/gen_k7ddrphy.py's output depends only on the board and the sys clock;
# gabbro and scoria share both, so the PHY is scoria's build output. `make phy`
# asks scoria's build for it and then refuses a PHY generated at another clock
# (the CSR map beside it records the clock it was generated for).
PHY_V   := $(SCORIA_DIR)/build-scoria/rtl/generated/k7ddrphy.v
PHY_MAP := $(SCORIA_DIR)/build-scoria/rtl/generated/k7ddrphy_csr_map.txt
PHY_MHZ := $(shell echo $$(( $(SYS_CLK_HZ) / 1000000 )))

.PHONY: phy phy-check
phy:            ## Generate (via scoria's build) and check the shared 80 MHz k7ddrphy
	@[ -f "$(PHY_V)" ] || $(MAKE) --no-print-directory -C $(SCORIA_DIR)/build-scoria phy SYS_CLK_HZ=$(SYS_CLK_HZ)
	@$(MAKE) --no-print-directory phy-check

phy-check:
	@[ -f "$(PHY_V)" ] || { echo "no PHY at $(PHY_V) -- run make phy"; exit 1; }
	@grep -q "at sys $(PHY_MHZ) MHz" $(PHY_MAP) || { \
	    echo "k7ddrphy at $(PHY_V) was not generated for $(PHY_MHZ) MHz:"; \
	    head -2 $(PHY_MAP); exit 1; }
	@echo "[phy] $(PHY_V) ($(PHY_MHZ) MHz)"

bitstream synth project: phy-check
