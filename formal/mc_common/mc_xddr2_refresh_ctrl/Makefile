# SPDX-License-Identifier: MIT
# Formal verification Makefile for refresh_ctrl (pumice)
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
# See ../bank_timer/Makefile for why the flatten is mandatory here.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

SV2V      ?= sv2v

# The flat's source list is the DUT's own filelist, flattened by
# bin/flatten_filelist.py (make/formal_flat.mk) -- never hand-listed.
FLAT            := refresh_ctrl_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr2_refresh_ctrl.f
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove cover all clean

all: prove cover

prove: refresh_ctrl_flat.v
	sby -f refresh_ctrl.sby prove

# Bounded fallback for the unbounded (abc pdr) task of the same name.
.PHONY: prove_bmc
prove_bmc: refresh_ctrl_flat.v
	sby -f refresh_ctrl.sby prove_bmc

cover: refresh_ctrl_flat.v
	sby -f refresh_ctrl.sby cover

clean:
	rm -rf *_flat.v refresh_ctrl_prove refresh_ctrl_cover
