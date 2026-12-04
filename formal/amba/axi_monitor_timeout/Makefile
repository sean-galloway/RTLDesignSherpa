# SPDX-License-Identifier: MIT
# Formal verification Makefile for axi_monitor_timeout
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

SV2V      ?= sv2v

# The flat's source list is the DUT's own filelist, flattened by
# bin/flatten_filelist.py (make/formal_flat.mk) -- never hand-listed.
FLAT            := axi_monitor_timeout_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/rtl/amba/filelists/axi_monitor_timeout.f
# --define=FORMAL keeps the in-RTL formal blocks; --exclude=Assert keeps sv2v
# from deleting the immediate assertions (vault/handbook/dv/formal.md).
FLAT_SV2V_FLAGS := --define=FORMAL --exclude=Assert
# ocelus_pkg re-exports its sub-packages' types, which trips sv2v's
# "ambiguous identifier"; the prep strips the import and the scope prefix.
FLAT_PREP       := s/import ocelus_pkg::\*;//g;s/ocelus_pkg:://g
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove cover clean

prove: axi_monitor_timeout_flat.v
	sby -f axi_monitor_timeout.sby prove

# Bounded fallback for the unbounded (abc pdr) task of the same name.
.PHONY: prove_bmc
prove_bmc: axi_monitor_timeout_flat.v
	sby -f axi_monitor_timeout.sby prove_bmc

cover: axi_monitor_timeout_flat.v
	sby -f axi_monitor_timeout.sby cover

clean:
	rm -rf *_flat.v *_prove *_bmc *_cover
