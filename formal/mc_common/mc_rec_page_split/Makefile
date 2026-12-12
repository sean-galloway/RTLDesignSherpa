# SPDX-License-Identifier: MIT
# The record intakes' page split (memory-controllers MC-043): every record
# inside one page chunk, maximal, the beat window and burst count right, and a
# transfer's records tiling it exactly (formal_rec_page_split.sv).
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FLAT            := rec_page_split_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_page_split.f
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove prove_bmc bmc_mut cover all clean
all: prove cover
# the free instance unbounded (pdr), then the walk (BMC depth 20 covers
# every reachable walk state; see the harness header). One at a time: the
# tasks of one .sby share its status database.
prove: $(FLAT)
	sby -f rec_page_split.sby prove
	sby -f rec_page_split.sby prove_bmc
# bounded twin (names the failing assertion)
prove_bmc: $(FLAT)
	sby -f rec_page_split.sby prove_bmc
bmc_mut: $(FLAT)
	sby -f rec_page_split.sby bmc_mut
cover: $(FLAT)
	sby -f rec_page_split.sby cover
clean: flat-clean
	rm -rf rec_page_split rec_page_split_prove rec_page_split_prove_bmc rec_page_split_bmc_mut rec_page_split_cover $(FLAT)
