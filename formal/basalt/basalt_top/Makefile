# SPDX-License-Identifier: MIT
# Formal verification Makefile for basalt_top (basalt TASK-001 step 4; MAS 5.2)
# Workflow: sv2v flattens the REAL RTL -> sby reads plain Verilog.
#
# Closure: basalt_top's own filelist (basalt units, common-ip l1_data_array
# and l1_repl, the house axi4_master_rd / axi4_master_wr skids).
# Tasks and environment: basalt_top.sby and the harness header (MAS 5.2).
# Geometry: SETS 16 (CACHE_KB 2, WAYS 2, 64-byte lines), MSHR_COUNT
# 2, VICTIM_DEPTH 1, RD_INFLIGHT 3, SLOT_PICK_T 2 (so the overtake bound is
# reachable in a short trace), AXI_ID_WIDTH 2 (MSHR_COUNT + 1 read IDs on
# the memory side), USE_MONITOR 0 (the observer is a passive tap held to its
# counters in simulation; the counters stay built). ADDR_WIDTH 32 /
# BUS_WIDTH 64 / LINE_BYTES 64 are fixed by the package; the harness keeps
# addresses on a handful of lines instead of shrinking widths.
# Regenerate the flat whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

# FWS: the write slots proven (basalt TASK-003; WR_SLOTS 2..4), 3 by default
# (the Genesys2 rig's build). It sets the flat's WR_SLOTS and the harness's
# basalt_fws.vh together; the vh is rewritten only when FWS changes, and the
# flat depends on it, so "make prove FWS=2" rebuilds both.
FWS    ?= 3
FWS_VH := basalt_fws.vh
# FSPEC: 1 builds the flat with SPEC_EN 1 (basalt TASK-006, the speculative
# memory AR) and turns on the harness's ap_sp_* properties (BASALT_FSPEC);
# cfg_spec_mode is anyconst, so one run covers every mode. Default 1, the
# shipped basalt (TASK-006 closed with SPEC_EN 1); FSPEC=0 checks a build
# without it. Like FWS it rewrites basalt_fws.vh, so "make prove FSPEC=0"
# rebuilds the flat.
FSPEC  ?= 1

FLAT            := basalt_top_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/cache-ip/basalt-wb-l2/rtl/filelists/basalt_top.f
FLAT_SV2V_FLAGS := --define=FORMAL --exclude=Assert
FLAT_PREP       := /pragma translate_off/,/pragma translate_on/d
# specialize_params pins basalt_top's formal geometry and deletes its
# parameter declarations, so the harness's instance is the one module the
# script flattens and exposes internals of (yosys expose needs a fixed module).
# sv2v writes an explicit sensitivity list for a combinational block that
# calls a function reading module-scope arrays (basalt_ctrl's f_fence, for one);
# yosys rejects a whole unpacked array in a sensitivity list, so the post
# filter turns every non-edge list back into @(*), its meaning in the RTL
# (always_comb).
FLAT_POST       := sed -e '/always @(\(pos\|neg\)edge/!s/always @([^)]*)/always @(*)/' | python3 $(REPO_ROOT)/formal/amber/specialize_params.py - /dev/stdout --param ADDR_WIDTH=32 --param BUS_WIDTH=64 --param LINE_BYTES=64 --param AXI_ID_WIDTH=2 --param AXI_USER_WIDTH=1 --param CACHE_KB=2 --param WAYS=2 --param BANKS=1 --param MSHR_COUNT=2 --param VICTIM_DEPTH=1 --param WR_SLOTS=$(FWS) --param REPL_POLICY=0 --param SLOT_PICK_T=2 --param RD_INFLIGHT=3 --param USE_MONITOR=0 --param MON_OUT_DEPTH=2 --param SPEC_EN=$(FSPEC) --module basalt_top
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove prove-bmc prove-cold prove-cold-bmc cover cover-cold init all clean FORCE

# the harness's slot-count defines, written only when they change
FWS_DEFS = `define BASALT_FWS $(FWS)\n$(if $(filter 3 4,$(FWS)),`define BASALT_FWS_GT2\n)$(if $(filter 4,$(FWS)),`define BASALT_FWS_GT3\n)$(if $(filter 1,$(FSPEC)),`define BASALT_FSPEC\n)
$(FWS_VH): FORCE
	@printf '$(FWS_DEFS)' | cmp -s - $@ || { printf '$(FWS_DEFS)' > $@; echo "[fws] $@: $(FWS) write slots"; }
FORCE:
$(FLAT): $(FWS_VH)

# Unbounded (k-induction; p_proto_exokay abc pdr). T1 data integrity is not
# proven formally (Micro Architect 2026-12-05; basalt_top.sby header). PROVE_BMC_TASKS: the bounded BMC of each converted
# group, kept as the fallback and for traces (basalt_top.sby header).
# PROVE_COLD_TASKS: unbounded on the unmodified reset (every property);
# prove_cold_bmc is the old bounded cold BMC of every property.
PROVE_TASKS := p_proto p_proto_exokay p_t2 p_verr p_t3 p_t5 p_dev p_fence p_memr p_park
PROVE_COLD_TASKS := prove_cold prove_cold_exokay
PROVE_BMC_TASKS := p_proto_bmc p_t2_bmc p_verr_bmc p_t3_bmc p_t5_bmc p_dev_bmc p_fence_bmc p_memr_bmc p_park_bmc

all: init prove cover prove-cold cover-cold

# One sby invocation for every property group: sby runs them in parallel and
# shares one status database (separate concurrent invocations race to
# create it). Each task's depth, time and exit code go in the .sby header.
prove: $(FLAT) $(FWS_VH)
	sby -f basalt_top.sby $(PROVE_TASKS)

prove-bmc: $(FLAT) $(FWS_VH)
	sby -f basalt_top.sby $(PROVE_BMC_TASKS)

init: $(FLAT) $(FWS_VH)
	sby -f basalt_top.sby init

prove-cold: $(FLAT) $(FWS_VH)
	sby -f basalt_top.sby $(PROVE_COLD_TASKS)

prove-cold-bmc: $(FLAT) $(FWS_VH)
	sby -f basalt_top.sby prove_cold_bmc

cover: $(FLAT) $(FWS_VH)
	sby -f basalt_top.sby cover

cover-cold: $(FLAT) $(FWS_VH)
	sby -f basalt_top.sby cover_cold

clean:
	rm -rf basalt_top basalt_top_*/
