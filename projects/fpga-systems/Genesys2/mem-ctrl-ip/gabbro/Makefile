#==============================================================================
# gabbro on Genesys 2 -- area dispatcher. One build (build-gabbro); every
# target is forwarded to it. `make -C build-gabbro help` lists them.
#
#   make sim          the board gate (cocotb, the host program over a sim UART)
#   make bitstream    Vivado; `make phy` first if scoria's PHY is not generated
#==============================================================================
SELF_DIR := $(patsubst %/,%,$(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
BUILDS   := gabbro
BUILD    ?= gabbro
BUILD_DIR = $(SELF_DIR)/build-$(BUILD)

.DEFAULT_GOAL := help
.PHONY: help
help:
	@echo "gabbro on Genesys 2 (BUILD=$(BUILD)); builds: $(BUILDS)"
	@$(MAKE) --no-print-directory -C $(BUILD_DIR) help

Makefile: ;
%.mk: ;
%:
	@[ -d $(BUILD_DIR) ] || (echo "No such build: $(BUILD) (have: $(BUILDS))" && false)
	@$(MAKE) --no-print-directory -C $(BUILD_DIR) $@
