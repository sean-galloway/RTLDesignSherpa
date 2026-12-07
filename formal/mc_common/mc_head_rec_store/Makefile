# SPDX-License-Identifier: MIT
# The head-record CAM store (scoria TASK-013), read half: the exact per-bank
# head / head2 records, the oldest-row-hit record and the per-bank count,
# proved against the CAM's own flops (mc_rd_cmd_cam + mc_bank_head_records).
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FLAT            := head_rec_store_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/formal/mc_common/mc_head_rec_store/filelists/fw.f
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove bmc cover all clean
all: prove cover
prove: $(FLAT)
	sby -f head_rec_store.sby prove
# bounded twin, for mutation checks (names the failing assertion)
bmc: $(FLAT)
	sby -f head_rec_store.sby bmc
cover: $(FLAT)
	sby -f head_rec_store.sby cover
clean: flat-clean
	rm -rf head_rec_store_prove head_rec_store_bmc head_rec_store_cover $(FLAT)
