# SPDX-License-Identifier: MIT
# The record store's read intake (memory-controllers MC-043): records tile the
# good ARs; R passes the framed return; SLVERR R for FIXED / WRAP after every
# earlier RLAST (formal_rec_rd_intake.sv).
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FLAT            := rec_rd_intake_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_rd_intake.f
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove prove_bmc bmc_mut cover all clean
all: prove cover
prove: $(FLAT)
	sby -f rec_rd_intake.sby prove
# bounded twin (names the failing assertion)
prove_bmc: $(FLAT)
	sby -f rec_rd_intake.sby prove_bmc
bmc_mut: $(FLAT)
	sby -f rec_rd_intake.sby bmc_mut
cover: $(FLAT)
	sby -f rec_rd_intake.sby cover
clean: flat-clean
	rm -rf rec_rd_intake rec_rd_intake_prove rec_rd_intake_prove_bmc rec_rd_intake_bmc_mut rec_rd_intake_cover $(FLAT)
