# SPDX-License-Identifier: MIT
# The record store's read return (memory-controllers MC-043): a plain FIFO in
# issue order -- order, the beat window, RLAST, no overflow and the credit, against
# a shadow built from the ports (formal_rec_rd_return.sv).
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FLAT            := rec_rd_return_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_rd_return.f
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove bmc bmc_mut cover all clean
all: prove cover
prove: $(FLAT)
	sby -f rec_rd_return.sby prove
# bounded twin, for mutation checks (names the failing assertion)
bmc: $(FLAT)
	sby -f rec_rd_return.sby bmc
bmc_mut: $(FLAT)
	sby -f rec_rd_return.sby bmc_mut
cover: $(FLAT)
	sby -f rec_rd_return.sby cover
clean: flat-clean
	rm -rf rec_rd_return_prove rec_rd_return_bmc rec_rd_return_bmc_mut rec_rd_return_cover $(FLAT)
