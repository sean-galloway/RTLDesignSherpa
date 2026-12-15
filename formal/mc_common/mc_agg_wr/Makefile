# SPDX-License-Identifier: MIT
# Formal verification Makefile for mc_agg_wr (memory-controllers MC-044: the
# write side of the aggregation CAM, common-ip/docs/mc_agg_cam.md section 9.1).
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
# The properties need the block's internal nets, so they are spliced into the
# flat's copy of the RTL (the RTL carries no assertions).

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= $(shell command -v sv2v 2>/dev/null || echo /mnt/data/tools/sv2v)

FLAT_SV2V_FLAGS  := --define=FORMAL --exclude=Assert
FLAT_SPLICE      := $(REPO_ROOT)/formal/mc_common/mc_agg_wr/agg_wr_props.svh
FLAT_SPLICE_INTO := mc_agg_wr.sv
FLAT            := agg_wr_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_agg_wr.f
include $(REPO_ROOT)/make/formal_flat.mk

SHELL     := /bin/bash
TASKS     := prove bmc live

.PHONY: all cover clean $(TASKS)
all: prove live cover
$(TASKS) cover: $(FLAT)
	sby -f agg_wr.sby $@
clean: flat-clean
	rm -rf agg_wr_prove agg_wr_bmc agg_wr_live agg_wr_cover $(FLAT)
