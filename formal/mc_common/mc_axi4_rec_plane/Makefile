# SPDX-License-Identifier: MIT
# The record store's host plane end to end (memory-controllers MC-043): every
# AR its beats back by address tag with RLAST on the last and same-id order;
# every AW's data drained to its own address, one B per AW in AW order
# (formal_rec_plane.sv), against an abstract scheduler and DFI.
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FLAT            := rec_plane_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_axi4_rec_plane.f
include $(REPO_ROOT)/make/formal_flat.mk

TASKS := rd wr cover_rd cover_wr
.PHONY: prove cover all clean $(TASKS)
all: prove cover
# BMC (not induction): run one task at a time
prove: rd wr
cover: cover_rd cover_wr
$(TASKS): $(FLAT)
	sby -f rec_plane.sby $@
clean: flat-clean
	rm -rf rec_plane $(addprefix rec_plane_,$(TASKS)) $(FLAT)
