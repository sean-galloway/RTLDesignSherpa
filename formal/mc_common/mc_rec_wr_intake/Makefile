# SPDX-License-Identifier: MIT
# The record store's write intake (memory-controllers MC-043): records tile the
# good AWs, W gated by the AW's first record, one B per AW in AW order,
# SLVERR exactly for FIXED / WRAP (formal_rec_wr_intake.sv).
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FLAT            := rec_wr_intake_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_wr_intake.f
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove prove_pdr prove_bmc bmc_mut cover all clean
all: prove cover
prove: $(FLAT)
	sby -f rec_wr_intake.sby prove
# unbounded attempt (did not converge in 10 min)
prove_pdr: $(FLAT)
	sby -f rec_wr_intake.sby prove_pdr
# bounded twin (names the failing assertion)
prove_bmc: $(FLAT)
	sby -f rec_wr_intake.sby prove_bmc
bmc_mut: $(FLAT)
	sby -f rec_wr_intake.sby bmc_mut
cover: $(FLAT)
	sby -f rec_wr_intake.sby cover
clean: flat-clean
	rm -rf rec_wr_intake rec_wr_intake_prove rec_wr_intake_prove_pdr rec_wr_intake_prove_bmc rec_wr_intake_bmc_mut rec_wr_intake_cover $(FLAT)
