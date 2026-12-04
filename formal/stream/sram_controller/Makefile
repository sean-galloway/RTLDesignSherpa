# SPDX-License-Identifier: MIT
# Formal verification Makefile for sram_controller
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

SV2V      ?= sv2v

# The flat's source list is the DUT's own filelist, flattened by
# bin/flatten_filelist.py (make/formal_flat.mk) -- never hand-listed.
FLAT            := sram_controller_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/dma-ip/stream/rtl/filelists/fub/sram_controller.f
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove cover clean

prove: sram_controller_flat.v
	sby -f sram_controller.sby prove

# Bounded fallback for the unbounded (abc pdr) task of the same name.
.PHONY: prove_bmc
prove_bmc: sram_controller_flat.v
	sby -f sram_controller.sby prove_bmc

cover: sram_controller_flat.v
	sby -f sram_controller.sby cover

clean:
	rm -rf *_flat.v *_prove *_bmc *_cover
