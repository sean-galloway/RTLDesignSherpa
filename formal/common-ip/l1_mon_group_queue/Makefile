# SPDX-License-Identifier: MIT
# Formal: l1_mon_group_queue, the cycle-group output engine of the cache-ip
# MonBus observers (jet-prime delta 07). sv2v flattens the real RTL from its
# own filelist; group_queue_props.svh is spliced in before endmodule, so the
# RTL carries no assertions. The .sby pins the formal configuration with
# chparam (N_CAND=3, EV_W 8/4/8, DEPTH=2).
# Regenerate the flat whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

FLAT             := l1_mon_group_queue_flat.v
FLAT_FILELIST    := $(REPO_ROOT)/projects/components/cache-ip/common-ip/rtl/filelists/l1_mon_group_queue.f
FLAT_SV2V_FLAGS  := --define=FORMAL --exclude=Assert
FLAT_SPLICE      := $(REPO_ROOT)/formal/common-ip/l1_mon_group_queue/group_queue_props.svh
FLAT_SPLICE_INTO := l1_mon_group_queue.sv
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove cover all clean

all: prove cover

prove: $(FLAT)
	sby -f l1_mon_group_queue.sby prove

cover: $(FLAT)
	sby -f l1_mon_group_queue.sby cover

clean:
	rm -rf l1_mon_group_queue_prove l1_mon_group_queue_cover
