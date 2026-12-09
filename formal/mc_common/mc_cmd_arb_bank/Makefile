# SPDX-License-Identifier: MIT
# mc_cmd_arb_bank: equivalence of the resolved winner / stale-mask registers
# (memory-controllers MC-011, 2026-11-08) against the golden copy of the
# mux-resolved form -- every output, every cycle, free inputs.
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FLAT            := cmd_arb_bank_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_cmd_arb_bank.f \
                   $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_sched_blk_mask.f
include $(REPO_ROOT)/make/formal_flat.mk

# The golden copy (mc_cmd_arb_bank_gold.sv) flattened the same way from its own .f.
GOLD_FLAT := cmd_arb_bank_gold_flat.v
$(GOLD_FLAT): mc_cmd_arb_bank_gold.sv filelists/gold.f
	@mkdir -p $(FLAT_BUILD)
	$(FLATTEN) filelists/gold.f --absolute-paths --resolve-env | grep -vE '^[[:space:]]*(#|$$)' \
		| grep -E '^\+incdir\+|\.(sv|v|svh|vh)$$' > $(FLAT_BUILD)/gold.f
	$(SV2V) $$(grep '^+incdir+' $(FLAT_BUILD)/gold.f | sed 's/^+incdir+/-I/') \
		$$(grep -v '^+incdir+' $(FLAT_BUILD)/gold.f) > $@.tmp
	@mv $@.tmp $@

.PHONY: equiv equiv_n4 cover dual dual_mc034 zq dual_cover rdprio rdprio_cover restart blk_lane blk_lane_cover drain_armed drain_armed_cover all clean
all: equiv equiv_n4 cover dual dual_mc034 zq dual_cover rdprio rdprio_cover restart blk_lane blk_lane_cover drain_armed drain_armed_cover
equiv: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby equiv
equiv_n4: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby equiv_n4
cover: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby cover
# the DUAL_ISSUE row lane's word invariants (MC-014), DUT alone at DUAL_ISSUE = 1
dual: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby dual
dual_mc034: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby dual_mc034
# gabbro TASK-001: no command inside tZQCS (BANK_PICK with HAS_ZQ), + cover
zq: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby zq zq_cover
dual_cover: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby dual_cover
# the read-priority direction register (MC-024), DUT alone, mode on
rdprio: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby rdprio
rdprio_cover: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby rdprio_cover
# gabbro TASK-001: the runtime-restart quiesce, no demand while init_done is low, + cover
restart: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby restart restart_cover
# The MC-037 streak block and the pick core together (BUG-009 follow-up): a
# slot blocked W cycles never fires, lanes included
blk_lane: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby blk_lane
blk_lane_cover: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby blk_lane_cover

# pumice ISSUE-029: DRAIN_CLOSE_ARMED -- with the runtime policy off, a drain
# auto-precharge only on an armed bank
drain_armed: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby drain_armed
drain_armed_cover: $(FLAT) $(GOLD_FLAT)
	sby -f cmd_arb_bank.sby drain_armed_cover

clean:
	rm -rf *_flat.v .flat_build cmd_arb_bank_equiv cmd_arb_bank_equiv_n4 cmd_arb_bank_cover cmd_arb_bank_dual cmd_arb_bank_dual_mc034 cmd_arb_bank_zq cmd_arb_bank_zq_cover cmd_arb_bank_dual_cover cmd_arb_bank_rdprio cmd_arb_bank_rdprio_cover cmd_arb_bank_restart cmd_arb_bank_restart_cover cmd_arb_bank_blk_lane cmd_arb_bank_blk_lane_cover cmd_arb_bank_drain_armed cmd_arb_bank_drain_armed_cover
