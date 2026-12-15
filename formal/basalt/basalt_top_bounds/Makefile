# SPDX-License-Identifier: MIT
# Formal: basalt_top's write-response time bound (PRD criterion 3 / T6;
# basalt ISSUE-001). One bound only: an upstream write whose AW and last W
# beat have been accepted gets its BRESP within N cycles (the harness header
# and basalt_top_bounds.sby carry N, the derivation, the environment and the
# results).
#
# The harness is a data-free copy of formal/basalt/basalt_top's (its byte
# shadows of the tracked address removed; its control ghosts and every
# helper invariant kept), plus the bound section (BOUND). Same flat recipe
# and geometry as basalt_top: VICTIM_DEPTH 1 is already the proven
# geometry. BUS_WIDTH / LINE_BYTES are fixed by basalt_pkg, so the data
# path is not narrowed; no property reads data, so the solver's cone of
# influence drops it.
# Regenerate the flat whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

FWS    ?= 3
FSPEC  ?= 1
FWS_VH := basalt_fws.vh

FLAT            := basalt_top_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/cache-ip/basalt-wb-l2/rtl/filelists/basalt_top.f
FLAT_SV2V_FLAGS := --define=FORMAL --exclude=Assert
FLAT_PREP       := /pragma translate_off/,/pragma translate_on/d
FLAT_POST       := sed -e '/always @(\(pos\|neg\)edge/!s/always @([^)]*)/always @(*)/' | python3 $(REPO_ROOT)/formal/amber/specialize_params.py - /dev/stdout --param ADDR_WIDTH=32 --param BUS_WIDTH=64 --param LINE_BYTES=64 --param AXI_ID_WIDTH=2 --param AXI_USER_WIDTH=1 --param CACHE_KB=2 --param WAYS=2 --param BANKS=1 --param MSHR_COUNT=2 --param VICTIM_DEPTH=1 --param WR_SLOTS=$(FWS) --param REPL_POLICY=0 --param SLOT_PICK_T=2 --param RD_INFLIGHT=3 --param USE_MONITOR=0 --param MON_OUT_DEPTH=2 --param SPEC_EN=$(FSPEC) --module basalt_top
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove-claim prove prove-red prove-tail prove-pdr bmc cover clean FORCE

FWS_DEFS = `define BASALT_FWS $(FWS)\n$(if $(filter 3 4,$(FWS)),`define BASALT_FWS_GT2\n)$(if $(filter 4,$(FWS)),`define BASALT_FWS_GT3\n)$(if $(filter 1,$(FSPEC)),`define BASALT_FSPEC\n)
$(FWS_VH): FORCE
	@printf '$(FWS_DEFS)' | cmp -s - $@ || { printf '$(FWS_DEFS)' > $@; echo "[fws] $@: $(FWS) write slots"; }
FORCE:
$(FLAT): $(FWS_VH)

# Tasks (results and N's derivation: the .sby header):
#   b_red   k-induction: the bound from P1 (P1 assumed) -- PROVEN
#   b_tail  k-induction: P1's post-verdict stage lemmas (L_I, L_M, L_B) -- PROVEN
#   b_ind   k-induction: everything, P1 asserted -- FAILS on P1 (open)
#   b_pdr   abc pdr of the bound, the helpers assumed -- no verdict
#   b_claim k-induction: the ISSUE-001 claim lemmas (ab_claim_*) -- PROVEN
#   b_bmc   bounded trace tool; b_cover the bound's covers
prove-red: $(FLAT) $(FWS_VH)
	sby -f basalt_top_bounds.sby b_red

prove-tail: $(FLAT) $(FWS_VH)
	sby -f basalt_top_bounds.sby b_tail

prove-claim: $(FLAT) $(FWS_VH)
	sby -f basalt_top_bounds.sby b_claim

prove: $(FLAT) $(FWS_VH)
	sby -f basalt_top_bounds.sby b_ind

prove-pdr: $(FLAT) $(FWS_VH)
	sby -f basalt_top_bounds.sby b_pdr

bmc: $(FLAT) $(FWS_VH)
	sby -f basalt_top_bounds.sby b_bmc

cover: $(FLAT) $(FWS_VH)
	sby -f basalt_top_bounds.sby b_cover

clean:
	rm -rf basalt_top_bounds_*/ runs/
