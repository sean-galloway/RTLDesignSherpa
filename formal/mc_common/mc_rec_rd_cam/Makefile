# SPDX-License-Identifier: MIT
# The record store's read CAM (memory-controllers MC-043): same-id order,
# burst conservation and the issue-time return metadata, against a shadow of
# the records (formal_rec_rd_cam.sv).
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FLAT            := rec_rd_cam_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/formal/mc_common/mc_rec_rd_cam/filelists/fw.f
# the gate-soon predecessor invariants (MC-043 fix round), spliced into the CAM
FLAT_SV2V_FLAGS := --define=FORMAL --exclude=Assert
FLAT_SPLICE      := $(REPO_ROOT)/formal/mc_common/mc_rec_rd_cam/rec_rd_cam_props.svh
FLAT_SPLICE_INTO := mc_rec_rd_cam.sv
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove bmc cover prove_ts bmc_ts all clean
all: prove prove_ts cover
prove: $(FLAT)
	sby -f rec_rd_cam.sby prove
# MC-049: the CAM's TOT_SPLIT form (the insert's total from r_ahead + r_left)
prove_ts: $(FLAT)
	sby -f rec_rd_cam.sby prove_ts
bmc_ts: $(FLAT)
	sby -f rec_rd_cam.sby bmc_ts
# bounded twin, for mutation checks (names the failing assertion)
bmc: $(FLAT)
	sby -f rec_rd_cam.sby bmc
cover: $(FLAT)
	sby -f rec_rd_cam.sby cover
clean: flat-clean
	rm -rf rec_rd_cam_prove rec_rd_cam_bmc rec_rd_cam_prove_ts rec_rd_cam_bmc_ts rec_rd_cam_cover $(FLAT)
