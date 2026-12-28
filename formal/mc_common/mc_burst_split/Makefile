# SPDX-License-Identifier: MIT
# The old path's host-burst split (memory-controllers BUG-010): the write side
# mc_wr_splitter -> mc_wr_intake (formal_wr_split.sv) and the read side
# mc_axi_burst_chopper -> mc_rd_intake (formal_rd_split.sv).
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
SHELL := /bin/bash
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FUB_F           := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/archive
FLAT            := burst_split_flat.v
FLAT_FILELIST   := $(FUB_F)/mc_wr_splitter.f $(FUB_F)/mc_wr_intake.f $(FUB_F)/mc_rd_intake.f
include $(REPO_ROOT)/make/formal_flat.mk

# One mutant per part of the BUG-010 fix; each must FAIL.
#   chopskip  the first sub-command ignores the start's offset in its burst
#   chopstep  later sub-commands step from the start, not the burst base
#   lpad      no zero-strobe beats in front of the start
#   walign / ralign   the column keeps the start's offset
#   rskip     the order word loses the skip
#   rfwd      R forwards the beats in front of the start
MUTS := chopskip chopstep lpad walign ralign rskip rfwd
MUT_chopskip := s/w_first \? sv2v_cast_9\(fub_axaddr\[BUBO - 1:BEAT_BO\]\) : 9'd0/9'd0/
MUT_chopstep := s/r_addr <= w_base \+/r_addr <= w_addr +/
MUT_lpad     := s/assign w_lpad = .*;/assign w_lpad = 1'b0;/
MUT_walign   := s/\{w_head_addr\[AW - 1:BUBO\], \{BUBO/{w_head_addr[AW - 1:BEAT_BO], {BEAT_BO/
MUT_ralign   := s/\{fub_araddr\[AW - 1:BUBO\], \{BUBO/{fub_araddr[AW - 1:BEAT_BO], {BEAT_BO/
MUT_rskip    := s/assign w_skip = sv2v_cast_8\(fub_araddr.*;/assign w_skip = 8'd0;/
MUT_rfwd     := s/\(r_fwd >= w_head_skip\) && //
MUT_FLATS := $(MUTS:%=burst_split_%_flat.v)
burst_split_%_flat.v: $(FLAT)
	sed -E "$(MUT_$*)" $< > $@
	@if cmp -s $< $@; then echo "mutant $*: pattern not found in $<"; rm -f $@; exit 1; fi

PROVES := wr1 wr2 wr4 wr2_fifo rd1 rd2 rd4 rd2_perid rd2_nostage
COVERS := wr1_cover rd1_cover wr2_cover rd2_cover wr4_cover rd4_cover
# chopstep has no wr_ task: the write intake rounds each sub-command down to its
# burst, so on that side the mutant changes nothing; the read side kills it
MUTANTS := wr_chopskip_mutant wr_lpad_mutant wr_walign_mutant rd_chopskip_mutant rd_chopstep_mutant rd_ralign_mutant rd_rskip_mutant rd_rfwd_mutant
.PHONY: all prove cover mutant clean $(PROVES) $(COVERS) $(MUTANTS)
all: prove cover mutant
prove: $(PROVES)
cover: $(COVERS)
mutant: $(MUTANTS)
$(PROVES) $(COVERS): $(FLAT)
	timeout 3600 sby -f burst_split.sby $@
$(MUTANTS): $(MUT_FLATS)
	timeout 1260 sby -f burst_split.sby $@; test $$? -eq 2   # a mutant must FAIL (sby rc 2)
clean: flat-clean
	rm -rf $(addprefix burst_split_,$(PROVES) $(COVERS) $(MUTANTS)) $(FLAT) $(MUT_FLATS)
