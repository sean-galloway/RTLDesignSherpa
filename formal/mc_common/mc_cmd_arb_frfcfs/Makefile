# SPDX-License-Identifier: MIT
# Formal verification Makefile for pumice_cmd_arbiter COMPOSED with global_timers.
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
# Both modules are flattened together because the proof is about the LOOP
# between them -- see formal_cmd_arb_frfcfs.sv.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

SV2V      ?= sv2v

# The flat's source list is the DUT's own filelist, flattened by
# bin/flatten_filelist.py (make/formal_flat.mk) -- never hand-listed.
FLAT            := cmd_arb_frfcfs_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_global_timers.f \
                   $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_cmd_arb_frfcfs.f
# mc_cmd_arb_frfcfs's always_comb blocks read whole unpacked arrays; sv2v spells
# each as an explicit `always @(a or b ...)` list naming them, which yosys
# rejects ("Insufficient number of array indices"). A combinational list
# means nothing to yosys, so every non-edge list is rewritten to @(*).
COMB_STAR := sed -E '/(posedge|negedge)/!s/^([[:space:]]*)always @\(.*\) begin$$/\1always @(*) begin/'
FLAT_POST       := $(COMB_STAR)
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: dual_cover prove prove_pal0 prove_anre prove_rhh prove_agsr prove_fr36 prove_fr38 issue019 cover equiv equiv_pumice equiv_fast equiv_fast_board all clean
# `issue019` was the held-red reproduction for pumice BUG-021 (the tRRD/tFAW
# fire-stage gap). The gap is fixed -- w_out_safe re-checks the rank-global
# windows live at the fire -- and the .sby now arms the ISSUE019 assertions for
# every task, so `prove` (and the formal/mc_common area dispatch) guards the fix
# directly. `make issue019` stays as a named entry point to the same armed
# task.
all: prove prove_pal0 prove_anre prove_rhh prove_agsr prove_fr36 prove_fr38 cover equiv
prove: cmd_arb_frfcfs_flat.v
	sby -f cmd_arb_frfcfs.sby prove
# MC-031: the same proof with PREPICK_AP_LAST = 0 (pumice's build)
prove_pal0: cmd_arb_frfcfs_flat.v
	sby -f cmd_arb_frfcfs.sby prove_pal0
# MC-032: pumice's build (PAL 0, AP_NEXT_ROW_EARLY 1, the row lane)
prove_anre: cmd_arb_frfcfs_flat.v
	sby -f cmd_arb_frfcfs.sby prove_anre
# MC-033 cut 1: pumice's build with ROW_HIT_HELD (the hit as a held bit)
prove_rhh: cmd_arb_frfcfs_flat.v
	sby -f cmd_arb_frfcfs.sby prove_rhh
# memory-controllers BUG-007: pumice's build with AP_GUARD_SAME_ROW; the
# cover shows the back-to-back same-bank column under static close it allows
prove_agsr: cmd_arb_frfcfs_flat.v
	sby -f cmd_arb_frfcfs.sby prove_agsr cover_agsr
# memory-controllers BUG-007 gaps 1, 2, 4: pumice's build with PRE_EARLY,
# AP_ON_CONFLICT and RD_PRIO; the cover shows the early PRE, the conflict AP
# and both direction turns. Run one task at a time (the status db is shared).
prove_fr36: cmd_arb_frfcfs_flat.v
	sby -f cmd_arb_frfcfs.sby prove_fr36
	sby -f cmd_arb_frfcfs.sby cover_fr36
# memory-controllers ISSUE-012: pumice's build plus PRE_HOLD_HIT. Run one
# task at a time (the status db is shared).
prove_fr38: cmd_arb_frfcfs_flat.v
	sby -f cmd_arb_frfcfs.sby prove_fr38
	sby -f cmd_arb_frfcfs.sby cover_fr38
issue019: cmd_arb_frfcfs_flat.v
	sby -f cmd_arb_frfcfs.sby issue019

cover: cmd_arb_frfcfs_flat.v
	sby -f cmd_arb_frfcfs.sby cover

# The golden copy (mc_cmd_arb_frfcfs_gold.sv) flattened from its own filelist,
# the same way as the DUT. It instantiates the DUT flat's mc_row_lane.
GOLD_FLAT := cmd_arb_frfcfs_gold_flat.v
$(GOLD_FLAT): mc_cmd_arb_frfcfs_gold.sv filelists/gold.f
	@mkdir -p $(FLAT_BUILD)
	$(FLATTEN) filelists/gold.f --absolute-paths --resolve-env | grep -vE '^[[:space:]]*(#|$$)' \
		| grep -E '^\+incdir\+|\.(sv|v|svh|vh)$$' > $(FLAT_BUILD)/gold.f
	$(SV2V) $$(grep '^+incdir+' $(FLAT_BUILD)/gold.f | sed 's/^+incdir+/-I/') \
		$$(grep -v '^+incdir+' $(FLAT_BUILD)/gold.f) > $@.raw
	$(COMB_STAR) $@.raw > $@.tmp
	@rm -f $@.raw
	@mv $@.tmp $@

# The 2026-11-30 per-bank classify fold against the core before it, unbounded
# (equiv.ys). equiv: the module defaults at 8 entries, ~10 min. equiv_pumice:
# pumice's board build (16 entries, PAL 0, the row lane, AP_NEXT_ROW_EARLY),
# ~90 min.
EQUIV_RUN = yosys -q -l $(1).log -p "read_verilog $(FLAT); read_verilog $(GOLD_FLAT); \
	chparam $(2) mc_cmd_arb_frfcfs mc_cmd_arb_frfcfs_gold; script equiv.ys"
equiv: cmd_arb_frfcfs_flat.v $(GOLD_FLAT)
	$(call EQUIV_RUN,equiv,-set NUM_ENTRIES 8)
equiv_pumice: cmd_arb_frfcfs_flat.v $(GOLD_FLAT)
	$(call EQUIV_RUN,equiv_pumice,-set NUM_ENTRIES 16 -set PREPICK_AP_LAST 0 -set DUAL_ISSUE 1 \
		-set ROW_WIDTH 13 -set COL_WIDTH 10 -set RUNTIME_PICK_MODES 0 -set AP_NEXT_ROW_EARLY 1)

# scoria TASK-010: FAST_CLASSIFY 1 against FAST_CLASSIFY 0 of the SAME core
# (the classify restructured for 100 MHz must not move a decision). The gold
# is the DUT flat's arbiter module renamed; scoria's configuration, every
# RUNTIME_POLICY_KNOBS knob free. equiv_fast: 8 entries (~8 min);
# equiv_fast_board: 16 entries, the Genesys2 board build. Run 2026-12-06:
# equiv_fast PASS (7m53s); equiv_fast_board did not finish in a 2 h time-box
# (inconclusive, not a failure); a mutant (lane direction select inverted)
# fails 16 cells at 4 entries.
FAST_GOLD := cmd_arb_frfcfs_fast_gold_flat.v
$(FAST_GOLD): cmd_arb_frfcfs_flat.v
	awk '/^module mc_cmd_arb_frfcfs \(/{p=1; sub(/mc_cmd_arb_frfcfs \(/,"mc_cmd_arb_frfcfs_gold (")} p{print} /^endmodule/{p=0}' $< > $@
FAST_PARAMS := -set ROW_WIDTH 15 -set COL_WIDTH 10 -set HAS_ZQ 1 -set DUAL_ISSUE 1 \
	-set ROW_HIT_HELD 1 -set RUNTIME_POLICY_KNOBS 1 -set RUNTIME_PICK_MODES 1 -set RESTART_QUIESCE 1 \
	-set PREPICK_AP_LAST 0 -set AP_NEXT_ROW_EARLY 1 -set AP_GUARD_SAME_ROW 1 -set PRE_EARLY 1 \
	-set AP_ON_CONFLICT 1 -set RD_PRIO 1 -set REF_EARLY 1 -set ANRE_LANE 1 -set PRE_HOLD_HIT 1
EQUIV_FAST_RUN = yosys -q -l $(1).log -p "read_verilog $(FLAT); read_verilog $(FAST_GOLD); \
	chparam $(FAST_PARAMS) -set NUM_ENTRIES $(2) mc_cmd_arb_frfcfs mc_cmd_arb_frfcfs_gold; \
	chparam -set FAST_CLASSIFY 1 mc_cmd_arb_frfcfs; chparam -set FAST_CLASSIFY 0 mc_cmd_arb_frfcfs_gold; \
	script equiv_fast.ys"
equiv_fast: cmd_arb_frfcfs_flat.v $(FAST_GOLD)
	$(call EQUIV_FAST_RUN,equiv_fast,8)
equiv_fast_board: cmd_arb_frfcfs_flat.v $(FAST_GOLD)
	$(call EQUIV_FAST_RUN,equiv_fast_board,16)

# TASK-047 row lane (DUAL_ISSUE): bmc + cover with the lane built
dual_cover: cmd_arb_frfcfs_flat.v
	sby -f cmd_arb_frfcfs.sby dual_cover

dual: cmd_arb_frfcfs_flat.v
	sby -f cmd_arb_frfcfs.sby dual dual_cover

clean:
	rm -rf *_flat.v .flat_build equiv.log equiv_pumice.log equiv_fast.log equiv_fast_board.log cmd_arb_frfcfs_flat.v cmd_arb_frfcfs_prove cmd_arb_frfcfs_prove_pal0 cmd_arb_frfcfs_prove_anre cmd_arb_frfcfs_prove_rhh cmd_arb_frfcfs_prove_agsr cmd_arb_frfcfs_cover_agsr cmd_arb_frfcfs_prove_fr36 cmd_arb_frfcfs_cover_fr36 cmd_arb_frfcfs_prove_fr38 cmd_arb_frfcfs_cover_fr38 cmd_arb_frfcfs_issue019 cmd_arb_frfcfs_cover
