#==============================================================================
# LiteDRAM DDR3 yardstick on Genesys 2 -- area dispatcher. One build
# (build-litedram-char); every target is forwarded to it.
#==============================================================================
SELF_DIR := $(patsubst %/,%,$(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
BUILDS   := litedram-char
BUILD    ?= litedram-char
BUILD_DIR = $(SELF_DIR)/build-$(BUILD)

.DEFAULT_GOAL := help
.PHONY: help
help:
	@echo "LiteDRAM DDR3 yardstick on Genesys 2 (BUILD=$(BUILD)); builds: $(BUILDS)"
	@$(MAKE) --no-print-directory -C $(BUILD_DIR) help

Makefile: ;
%.mk: ;
%:
	@[ -d $(BUILD_DIR) ] || (echo "No such build: $(BUILD) (have: $(BUILDS))" && false)
	@$(MAKE) --no-print-directory -C $(BUILD_DIR) $@
