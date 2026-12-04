# SPDX-License-Identifier: MIT
# Formal verification Makefile for drain_ctrl_beats (RAPIDS fub_beats)
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

SV2V      ?= sv2v

# The flat's source list is the DUT's own filelist, flattened by
# bin/flatten_filelist.py (make/formal_flat.mk) -- never hand-listed.
FLAT            := drain_ctrl_beats_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/dma-ip/rapids/rtl/filelists/fub_beats/drain_ctrl_beats.f
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove cover clean

prove: drain_ctrl_beats_flat.v
	sby -f drain_ctrl_beats.sby prove

# Bounded fallback for the unbounded (abc pdr) task of the same name.
.PHONY: prove_bmc
prove_bmc: drain_ctrl_beats_flat.v
	sby -f drain_ctrl_beats.sby prove_bmc

cover: drain_ctrl_beats_flat.v
	sby -f drain_ctrl_beats.sby cover

clean:
	rm -rf *_flat.v *_prove *_bmc *_cover
