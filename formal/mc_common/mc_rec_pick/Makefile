# SPDX-License-Identifier: MIT
# The record lock and the head records on records (memory-controllers MC-043
# package 4): mc_rec_rd_cam -> mc_bank_head_records RECORD -> mc_cmd_arb_bank
# REC_LOCK, free inputs. Properties: formal_rec_pick.sv (exactness under
# STEP, no AP mid-record) and rec_pick_arb_props.svh, spliced into the core
# (the lock's end). Each run is time-boxed (about 20 min); see the .sby.
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FLAT              := rec_pick_flat.v
FLAT_FILELIST     := $(REPO_ROOT)/formal/mc_common/mc_rec_pick/filelists/fw.f
FLAT_SV2V_FLAGS   := --define=FORMAL --exclude=Assert
FLAT_SPLICE       := $(REPO_ROOT)/formal/mc_common/mc_rec_pick/rec_pick_arb_props.svh
FLAT_SPLICE_INTO  := mc_cmd_arb_bank.sv
include $(REPO_ROOT)/make/formal_flat.mk

TASKS  := exact noap lock exact_hr noap_hr lock_hr
COVERS := cover cover_hr
.PHONY: prove cover all clean $(TASKS) $(COVERS)
all: prove cover
prove: $(TASKS)
cover: $(COVERS)
$(TASKS) $(COVERS): $(FLAT)
	timeout 1260 sby -f rec_pick.sby $@
clean: flat-clean
	rm -rf rec_pick_exact rec_pick_noap rec_pick_lock rec_pick_cover rec_pick_*_hr $(FLAT)
