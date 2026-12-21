# SPDX-License-Identifier: MIT
# Formal verification Makefile for l1_control
# Workflow: sv2v flattens the REAL RTL -> sby reads plain Verilog (plain prep).
#
# Closure: l1_pkg + l1_pending_fill_bypass + l1_victim (the two leaf
# sub-blocks control instantiates) + l1_control. The tag/data/repl arrays
# stay outside: the wrapper models the tag store abstractly and frees the
# rest (see formal_amber_control.sv).
# Geometry: the tiny formal configuration SETS=16 / WAYS=2 / 64B / 64b,
# DATA_SYNC_READ=1 (the amber l1_coh_core configuration: block-RAM data
# array, port-A address leads the gather by one cycle). The data port is
# free in the wrapper, so the sync-read timing is covered by the S8
# victim-CD check against the staged line, not by a data-value claim.
# Regenerate the flat file whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

SV2V      ?= sv2v

# The flat's source list is the DUT's own filelist, flattened by
# bin/flatten_filelist.py (make/formal_flat.mk) -- never hand-listed.
FLAT            := amber_control_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/cache-ip/common-ip/rtl/filelists/l1_control.f
# --define=FORMAL keeps the in-RTL formal blocks; --exclude=Assert keeps sv2v
# from deleting the immediate assertions (vault/handbook/dv/formal.md).
FLAT_SV2V_FLAGS := --define=FORMAL --exclude=Assert
# specialize_params pins the tiny formal geometry AND deletes the parameter
# declarations, so the DUT is parameterless and yosys's expose applies
# (bind silently never fires in this yosys build).
FLAT_POST       := python3 ../specialize_params.py - /dev/stdout --param ADDR_WIDTH=32 --param SETS=16 --param WAYS=2 --param LINE_BYTES=64 --param BUS_WIDTH=64 --param PF_GUARD=0 --param DATA_SYNC_READ=1 --param HIT_RUN_MAX=8 --param READ_FILL_E=0 --param BUS_ERR_EN=0 --module l1_control
# the same flat with PF_GUARD=1 (the build amber_top / amber_ace_top use):
# the _pfg tasks read it (amber TASK-009)
# ... and with READ_FILL_E=1 (peregrine's build): the _rfe tasks
FLAT_VARIANTS   := amber_control_flat_pfg.v amber_control_flat_rfe.v
FLAT_POST_amber_control_flat_pfg.v := $(subst PF_GUARD=0,PF_GUARD=1,$(FLAT_POST))
FLAT_POST_amber_control_flat_rfe.v := $(subst READ_FILL_E=0,READ_FILL_E=1,$(FLAT_POST))
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove prove-pfg prove-rfe prove-live prove-rstall cover cover-pfg cover-rfe cover-live all clean

all: prove prove-pfg prove-rfe prove-live cover cover-pfg cover-rfe cover-live

prove: amber_control_flat.v
	sby -f amber_control.sby prove

# bounded-liveness (no deadlock/livelock) -- model-free wrapper, BMC; the
# _pfg tasks and the live covers (amber TASK-009) alongside
# onyx ISSUE-006: the snoop bounds with the fill's R held anywhere
prove-rstall: amber_control_flat.v amber_control_flat_pfg.v
	sby -f amber_control_live.sby prove_rstall prove_rstall_pfg cover_rstall_pfg

prove-live: amber_control_flat.v amber_control_flat_pfg.v
	sby -f amber_control_live.sby prove prove_pfg

cover-live: amber_control_flat.v amber_control_flat_pfg.v
	sby -f amber_control_live.sby cover cover_pfg

cover: amber_control_flat.v
	sby -f amber_control.sby cover

# the safety harness on the PF_GUARD=1 flat, with the amber BUG-009
# zero-beat properties (F_PFG=1); run after prove / cover, never beside
# them (one .sby, one status database)
prove-pfg: amber_control_flat_pfg.v
	sby -f amber_control.sby prove_pfg

cover-pfg: amber_control_flat_pfg.v
	sby -f amber_control.sby cover_pfg

prove-rfe: amber_control_flat_rfe.v
	sby -f amber_control.sby prove_rfe

cover-rfe: amber_control_flat_rfe.v
	sby -f amber_control.sby cover_rfe

clean:
	rm -rf amber_control_prove amber_control_cover amber_control_prove_pfg \
	       amber_control_cover_pfg amber_control_prove_rfe \
	       amber_control_cover_rfe amber_control_live_prove \
	       amber_control_live_prove_pfg amber_control_live_cover amber_control_live_cover_pfg \
	       amber_control_live_prove_rstall amber_control_live_prove_rstall_pfg \
	       amber_control_live_cover_rstall_pfg
