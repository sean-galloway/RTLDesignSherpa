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

TASKS := starve cover
.PHONY: all mutant clean $(TASKS)
all: $(TASKS) mutant
$(TASKS): $(FLAT)
	timeout 1260 sby -f dir_adapt.sby $@
mutant: $(MUT_FLAT)
	timeout 1260 sby -f dir_adapt.sby da_mutant
clean: flat-clean
	rm -rf dir_adapt_starve dir_adapt_cover dir_adapt_da_mutant $(FLAT) $(MUT_FLAT)
