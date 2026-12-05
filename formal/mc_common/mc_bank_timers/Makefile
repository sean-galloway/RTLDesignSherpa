# SPDX-License-Identifier: MIT
# Formal for mc_bank_timers: the narrow-timer out-of-range guard
# (memory-controllers ISSUE-010). sv2v flattens the DUT's own filelist
# (make/formal_flat.mk); the harness compares the narrow build against the
# CSR-width reference. Method: vault/handbook/dv/formal.md.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

FLAT            := bank_timers_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_bank_timers.f
include $(REPO_ROOT)/make/formal_flat.mk

# `bound` (the unbounded TW 5 attempt) is a target but not in `all`: it does
# not converge in a time box (see the .sby)
TASKS := bound_bmc bound_live_bmc inrange cover

.PHONY: all bound $(TASKS) clean
all: $(TASKS)

$(TASKS) bound: $(FLAT)
	sby -f bank_timers.sby $@

clean:
	rm -rf *_flat.v .flat_build $(addprefix bank_timers_,$(TASKS) bound)
