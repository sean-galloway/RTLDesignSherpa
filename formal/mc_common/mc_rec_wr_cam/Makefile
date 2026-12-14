# SPDX-License-Identifier: MIT
# Formal verification Makefile for mc_rec_wr_cam (memory-controllers MC-043
# package 2: the record write CAM and its circular W pool).
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= $(shell command -v sv2v 2>/dev/null || echo /mnt/data/tools/sv2v)

# The flat's source list is the DUT's own filelist (make/formal_flat.mk).
# MC-043 c22: the reclaim properties (a_slot_reuse / a_slot_rsv) need the
# CAM's internal nets, so they are spliced into the flat's copy of the RTL
# (the RTL carries no assertions); FORMAL opens the props, --exclude=Assert
# keeps sv2v from dropping them
FLAT_SV2V_FLAGS  := --define=FORMAL --exclude=Assert
FLAT_SPLICE      := $(REPO_ROOT)/formal/mc_common/mc_rec_wr_cam/rec_wr_cam_props.svh
FLAT_SPLICE_INTO := mc_rec_wr_cam.sv
FLAT            := rec_wr_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_wr_cam.f
include $(REPO_ROOT)/make/formal_flat.mk

SHELL     := /bin/bash
TASKS     := prove_elig prove_data prove_pool prove_b

.PHONY: prove cover all clean $(TASKS)
all: prove cover
prove: $(TASKS)
$(TASKS) cover: $(FLAT)
	sby -f rec_wr_cam.sby $@
clean:
	rm -rf *_flat.v rec_wr_cam_* .flat_build
