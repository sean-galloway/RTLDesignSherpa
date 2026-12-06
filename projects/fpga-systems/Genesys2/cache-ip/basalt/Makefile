#==============================================================================
# basalt on the Genesys 2 -- area dispatcher. One build (build-gabbro); every
# target is forwarded to it. `make -C build-gabbro help` lists them.
#
#   make sim          the sim gate (the board sequences over a sim UART)
#   make lint         verilator over the board top, this build's generics
#   make bitstream    Vivado (gabbro's PHY must be generated: gabbro `make phy`)
#==============================================================================
SELF_DIR := $(patsubst %/,%,$(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
BUILDS   := gabbro
BUILD    ?= gabbro
BUILD_DIR = $(SELF_DIR)/build-$(BUILD)

.DEFAULT_GOAL := help
.PHONY: help
help:
	@echo "basalt on Genesys 2 (BUILD=$(BUILD)); builds: $(BUILDS)"
	@$(MAKE) --no-print-directory -C $(BUILD_DIR) help

Makefile: ;
%.mk: ;
%:
	@[ -d $(BUILD_DIR) ] || (echo "No such build: $(BUILD) (have: $(BUILDS))" && false)
	@$(MAKE) --no-print-directory -C $(BUILD_DIR) $@
