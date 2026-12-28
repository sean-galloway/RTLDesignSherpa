# SPDX-License-Identifier: MIT
# Formal verification Makefile for mc_row_hit_track (memory-controllers MC-033
# cut 1), composed with the mc_storage_plane it shadows.
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

SV2V      ?= sv2v

# The flat's source list is the DUT's own filelist, flattened by
# bin/flatten_filelist.py (make/formal_flat.mk) -- never hand-listed.
FLAT            := row_hit_track_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/archive/mc_storage_plane.f \
                   $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_row_hit_track.f
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove store store_rdmerge cover store_cover all clean
all: prove store store_rdmerge cover store_cover
# The tracker against the store contract, unbounded (k-induction)
prove: $(FLAT)
	sby -f row_hit_track.sby prove
cover: $(FLAT)
	sby -f row_hit_track.sby cover
# The tracker composed with the real mc_storage_plane, bounded: pumice's FPGA
# SKU store (no combining), then read combining on (the research build's rd
# CAM; writes stay WR_MERGE_EN = 0, which ROW_HIT_HELD requires)
store: $(FLAT)
	sby -f row_hit_track.sby store
store_rdmerge: $(FLAT)
	sby -f row_hit_track.sby store_rdmerge
store_cover: $(FLAT)
	sby -f row_hit_track.sby store_cover

clean:
	rm -rf *_flat.v .flat_build row_hit_track_prove row_hit_track_cover row_hit_track_store row_hit_track_store_rdmerge row_hit_track_store_cover *.run.log runs.txt
