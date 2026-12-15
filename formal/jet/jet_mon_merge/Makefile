# SPDX-License-Identifier: MIT
# Formal: jet_mon_merge, jet_top's MonBus merge (jet ISSUE-005,
# ported from jet-prime delta 07; this harness is a copy of
# formal/jet-prime/jet_prime_mon_merge). sv2v flattens the real RTL from its own filelist;
# mon_merge_props.svh is spliced in before endmodule, so the RTL carries no
# assertions. CLIENTS=3, the module default and jet_top's count.
# Regenerate the flat whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

FLAT             := jet_mon_merge_flat.v
FLAT_FILELIST    := $(REPO_ROOT)/projects/components/cache-ip/jet-mesi-l1/rtl/filelists/jet_mon_merge.f
FLAT_SV2V_FLAGS  := --define=FORMAL --exclude=Assert
FLAT_SPLICE      := $(REPO_ROOT)/formal/jet/jet_mon_merge/mon_merge_props.svh
FLAT_SPLICE_INTO := jet_mon_merge.sv
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove cover all clean

all: prove cover

prove: $(FLAT)
	sby -f jet_mon_merge.sby prove

cover: $(FLAT)
	sby -f jet_mon_merge.sby cover

clean:
	rm -rf jet_mon_merge_prove jet_mon_merge_cover
