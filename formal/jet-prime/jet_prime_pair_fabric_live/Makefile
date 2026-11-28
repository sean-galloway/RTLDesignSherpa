# SPDX-License-Identifier: MIT
# Formal verification Makefile for jet_prime_pair_fabric -- BOUNDED LIVENESS
# (jet-prime BUG-005: the onyx BUG-005 / BUG-006 fixes ported to the pair
# fabric).  Modelled on formal/onyx/onyx_ccu_live.
# Workflow: sv2v flattens the REAL RTL -> sby reads plain Verilog (plain prep).
# Geometry and flat recipe: identical to the safety unit
# (formal/jet-prime/jet_prime_pair_fabric), so the two flats are
# byte-identical.  Regenerate the flat whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

SV2V      ?= sv2v

FLAT            := jet_prime_pair_fabric_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/cache-ip/jet-prime-mesi-l1/rtl/filelists/jet_prime_pair_fabric.f
FLAT_SV2V_FLAGS := --define=FORMAL --exclude=Assert
FLAT_PREP       := /pragma translate_off/,/pragma translate_on/d
FLAT_POST       := python3 $(REPO_ROOT)/formal/amber/specialize_params.py - /dev/stdout --param ADDR_WIDTH=8 --param SETS=16 --param WAYS=2 --param LINE_BYTES=16 --param BUS_WIDTH=32 --param AXI_ID_WIDTH=3 --param AXI_USER_WIDTH=1 --param FAB_SLOTS=4 --param SNOOP_INFLIGHT=2 --param RPL_PRIO_BURSTS=4 --module jet_prime_pair_fabric
include $(REPO_ROOT)/make/formal_flat.mk

TASKS := cover prove_own prove_rstab prove_rsrc prove_l4 prove_l4rr prove_l2_mr prove_l2_rpl

.PHONY: all clean $(TASKS)

# one task at a time: tasks of one .sby share sby's status database in this
# directory (handbook formal note, 2026-11-21)
all: $(TASKS)

$(TASKS): jet_prime_pair_fabric_flat.v
	sby -f jet_prime_pair_fabric_live.sby $@

clean:
	rm -rf $(addprefix jet_prime_pair_fabric_live_,$(TASKS)) jet_prime_pair_fabric_live
