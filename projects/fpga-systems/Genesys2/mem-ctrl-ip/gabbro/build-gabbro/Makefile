#==============================================================================
# Genesys 2 gabbro DDR3 -- the DDR3 product controller on real DDR3.
# All flow logic is in the global make/fpga_flow.mk; keep this file to
# variables (plus the generated-PHY rule below). `make help` lists targets.
#
#   make sim          the board gate: the host program against the harness in
#                     cocotb (dv/tests). MUST pass before anyone programs.
#   make lint         verilator --lint-only of the top against the PHY stub
#   make bitstream    Vivado synth/impl/bitgen (needs the PHY: `make phy`)
#   make program      flash the board
#
#   SYS_CLK_HZ=80000000 make phy bitstream   the 80 MHz (first-silicon) point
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
SIM_TESTS := $(AREA_DIR)/dv/tests/test_gabbro_char_uart.py \
             $(AREA_DIR)/dv/tests/test_gabbro_char_profiles.py \
             $(AREA_DIR)/host/test_gabbro_char_host.py

# Lint reads the PHY's blackbox stub and the Xilinx primitive stubs.
lint flat-filelist lint-decl-order lint-call-select: FILELIST := $(SELF_DIR)/rtl/filelists/gabbro_char_board_lint.f

# The controller clock: 100 MHz, the board point (4 x 100 = 400 MHz CK,
# DDR3-800, tCK 2.5 ns; LiteDRAM still picks CL6 / CWL5). gabbro's CSR resets
# are derived here and are also safe at 80 MHz, the first-silicon point
# (SYS_CLK_HZ=80000000, 320 MHz CK, tCK 3.125 ns < 3.3 ns). It reaches the RTL
# as gabbro_char_top's CLK_HZ generic (Vivado: create_project.tcl; lint:
# LINT_GENERICS below), so the MMCM, the UART divisor and the harness's
# BUILD_CLK_HZ all follow it.
SYS_CLK_HZ ?= 100000000
export SYS_CLK_HZ

# The controller's performance counters (PERF_* CSRs, mc_perf_counters):
# built in this board build (gabbro_char_top's GABBRO_PERF_CNT generic,
# create_project.tcl; lint: LINT_GENERICS). 0 = the counter-free core.
GABBRO_PERF_CNT ?= 1
export GABBRO_PERF_CNT

# CHECK gabbro's generated config bridge (rtl/bridges, 1x4 since basalt
# TASK-002) against its .toml; never regenerate it from a build -- run
# bin/regen_bridges.sh deliberately.
PREBUILD := bash $(AREA_DIR)/bin/regen_bridges.sh --check

include $(RDS_ROOT)/make/fpga_flow.mk

# Lint the clock this build synthesizes (fpga_lint.mk: lint what is built).
LINT_GENERICS += -GCLK_HZ=$(SYS_CLK_HZ) -GGABBRO_PERF_CNT=$(GABBRO_PERF_CNT)

# ---- the generated PHY: gabbro's own, one directory per clock --------------
# bin/gen_k7ddrphy.py (scoria's generator, used by reference) emits a PHY that
# is a function of the board and the sys clock only. gabbro generates its own
# into rtl/generated/k7ddrphy_<MHz>mhz/ (gitignored build output), so the
# 100 MHz and 80 MHz points coexist and scoria's own 80 MHz PHY
# (build-scoria/rtl/generated) is never touched. The filelists name the PHY
# through $GABBRO_PHY_DIR; `make phy` generates it if absent, and every build
# refuses a PHY whose CSR map records another clock.
PHY_MHZ := $(shell echo $$(( $(SYS_CLK_HZ) / 1000000 )))
export GABBRO_PHY_DIR := $(SELF_DIR)/rtl/generated/k7ddrphy_$(PHY_MHZ)mhz
PHY_V   := $(GABBRO_PHY_DIR)/k7ddrphy.v
PHY_BB  := $(GABBRO_PHY_DIR)/k7ddrphy_bb.sv
PHY_MAP := $(GABBRO_PHY_DIR)/k7ddrphy_csr_map.txt
PHY_GEN := $(SCORIA_DIR)/bin/gen_k7ddrphy.py

# The LiteX venv built FROM GIT (build-scoria/Makefile has the recipe pointer).
# This machine's lives under /mnt/data/tools. It has no litex_boards (the
# generator takes the Genesys 2 pads from it); LITEX_PYTHONPATH names a
# directory that does, e.g. one made with
#   $(LITEX_VENV)/bin/python -m pip install --no-deps --target <dir> litex-boards
# (2023.12's digilent_genesys2 reproduces scoria's 80 MHz PHY byte for byte).
LITEX_VENV       ?= /mnt/data/tools/litex-venv
LITEX_PYTHONPATH ?=

.PHONY: phy phy-gen phy-check
phy:            ## Generate gabbro's k7ddrphy for SYS_CLK_HZ (if absent) and check it
	@[ -f "$(PHY_V)" ] || $(MAKE) --no-print-directory phy-gen
	@$(MAKE) --no-print-directory phy-check

phy-gen:
	@test -x "$(LITEX_VENV)/bin/python" || { \
	    echo "no LiteX venv at $(LITEX_VENV) -- set LITEX_VENV"; exit 1; }
	PYTHONPATH="$(LITEX_PYTHONPATH)" "$(LITEX_VENV)/bin/python" $(PHY_GEN) -o $(PHY_V) --sys-clk-freq $(SYS_CLK_HZ)
	$(PYTHON) $(SCORIA_DIR)/bin/gen_core_blackbox.py $(PHY_V) -m k7ddrphy -o $(PHY_BB)

phy-check:
	@[ -f "$(PHY_V)" ] || { echo "no PHY at $(PHY_V) -- run make phy"; exit 1; }
	@grep -q "at sys $(PHY_MHZ) MHz" $(PHY_MAP) || { \
	    echo "k7ddrphy at $(PHY_V) was not generated for $(PHY_MHZ) MHz:"; \
	    head -2 $(PHY_MAP); exit 1; }
	@echo "[phy] $(PHY_V) ($(PHY_MHZ) MHz)"

bitstream synth project lint: phy-check
