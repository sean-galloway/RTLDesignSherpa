# SPDX-License-Identifier: MIT
# mc_cmd_arb_bank adaptive direction switch with no batch cap (memory-controllers
# MC-045, granite on the record store): the starvation bound that replaces the
# batch cap. Properties: dir_adapt_props.svh, spliced into the core. Each run is
# time-boxed (about 20 min); see dir_adapt.sby.
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FLAT              := dir_adapt_flat.v
FLAT_FILELIST     := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_cmd_arb_bank.f \
                     $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_sched_blk_mask.f
FLAT_SV2V_FLAGS   := --define=FORMAL --exclude=Assert
FLAT_SPLICE       := $(REPO_ROOT)/formal/mc_common/mc_dir_adapt/dir_adapt_props.svh
FLAT_SPLICE_INTO  := mc_cmd_arb_bank.sv
include $(REPO_ROOT)/make/formal_flat.mk

# The mutant: the starvation term removed from the switch (w_adapt_go loses
# r_starved), on a copy of the flat -- never the RTL.
MUT_FLAT := dir_adapt_mut_flat.v
$(MUT_FLAT): $(FLAT)
	sed -E 's/(\|\| *)r_starved\b/\1 1'"'"'b0/' $< > $@
	@if cmp -s $< $@; then echo "mutant: no r_starved term found in $<"; exit 1; fi

# The SERVE mutant: the same mutant with DA_STARVE (spliced, always in the
# flat) turned into a cover, so the kill is the serve bound's own, not the
# turn bound's (which fails first, at the shorter bound).
SRV_MUT_FLAT := dir_adapt_srvmut_flat.v
$(SRV_MUT_FLAT): $(MUT_FLAT)
	sed -E 's/assert \(f_da_wait <=/cover (f_da_wait <=/' $< > $@
	@if cmp -s $< $@; then echo "serve mutant: no DA_STARVE assert found in $<"; exit 1; fi

# The ISSUE-020 mutant: the read-turn guard dropped from the drain term
DR_MUT_FLAT := dir_adapt_drmut_flat.v
$(DR_MUT_FLAT): $(FLAT)
	sed -E 's/ && !r_rd_turn\)/)/' $< > $@
	@if cmp -s $< $@; then echo "drain mutant: no r_rd_turn guard found in $<"; exit 1; fi

# The BUG-020 mutant: the starved row-only side's row yield removed
ROW_MUT_FLAT := dir_adapt_rowmut_flat.v
$(ROW_MUT_FLAT): $(FLAT)
	sed -E 's/(assign w_row_yield = w_dir_batch_done) \|\|.*;/\1;/' $< > $@
	@if cmp -s $< $@; then echo "row mutant: no w_row_yield term found in $<"; exit 1; fi

TASKS := starve cover serve serve_cover serve_rp serve_drain serve_drain_cover serve_row serve_row_rp serve_row_cover serve_row2
.PHONY: all mutant clean $(TASKS)
all: $(TASKS) mutant
$(TASKS): $(FLAT)
	timeout 5400 sby -f dir_adapt.sby $@   # serve / serve_rp / serve_drain: 60-71 min on a loaded machine (2026-12-21)
mutant: $(MUT_FLAT) $(SRV_MUT_FLAT) $(DR_MUT_FLAT) $(ROW_MUT_FLAT)
	timeout 1260 sby -f dir_adapt.sby da_mutant; test $$? -eq 2   # a mutant must FAIL (sby rc 2)
	timeout 1260 sby -f dir_adapt.sby serve_mutant; test $$? -eq 2   # a mutant must FAIL (sby rc 2)
	timeout 1260 sby -f dir_adapt.sby serve_drain_mutant; test $$? -eq 2   # a mutant must FAIL (sby rc 2)
	timeout 1260 sby -f dir_adapt.sby serve_row_mutant; test $$? -eq 2   # a mutant must FAIL (sby rc 2)
	timeout 1260 sby -f dir_adapt.sby serve_row_rp_mutant; test $$? -eq 2   # a mutant must FAIL (sby rc 2)
	timeout 1260 sby -f dir_adapt.sby serve_row2_mutant; test $$? -eq 2   # a mutant must FAIL (sby rc 2)
clean: flat-clean
	rm -rf dir_adapt_serve_row dir_adapt_serve_row_rp dir_adapt_serve_row_cover dir_adapt_serve_row_mutant dir_adapt_serve_row_rp_mutant dir_adapt_serve_row2 dir_adapt_serve_row2_mutant dir_adapt_starve dir_adapt_cover dir_adapt_da_mutant dir_adapt_serve dir_adapt_serve_cover dir_adapt_serve_mutant dir_adapt_serve_rp dir_adapt_serve_drain dir_adapt_serve_drain_cover dir_adapt_serve_drain_mutant $(FLAT) $(DR_MUT_FLAT) $(MUT_FLAT) $(SRV_MUT_FLAT) $(ROW_MUT_FLAT)
