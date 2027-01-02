# SPDX-License-Identifier: MIT
# Formal verification Makefile for onyx_ccu -- BOUNDED LIVENESS at N_PORTS=2
# (onyx TASK-001 step 4, PRD criterion 3's liveness half).  The wrapper is
# N-generic (formal_onyx_ccu_live.sv, -DNP=); the N=3 / N=4 units are
# ../onyx_ccu_n3_live and ../onyx_ccu_n4_live and read it from here.
# Workflow: sv2v flattens the REAL RTL -> sby reads plain Verilog (plain prep).
# Geometry and flat recipe: identical to the N=2 safety unit
# (formal/onyx/onyx_ccu), so the two flats are byte-identical.
# Regenerate the flat whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

SV2V      ?= sv2v

FLAT            := onyx_ccu_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/cache-ip/onyx-ace-ccu/rtl/filelists/onyx_ccu.f
FLAT_SV2V_FLAGS := --define=FORMAL --exclude=Assert
FLAT_PREP       := /pragma translate_off/,/pragma translate_on/d
# SLOT_PICK_T: the shipped default.  Override ONLY in a scratch copy, to
# build the small-T flat the ovt_* / cover_ovt_* tasks need (see the .sby).
SLOT_PICK_T     ?= 64
FLAT_POST       := python3 $(REPO_ROOT)/formal/amber/specialize_params.py - /dev/stdout --param ADDR_WIDTH=8 --param LINE_BYTES=16 --param BUS_WIDTH=32 --param AXI_ID_WIDTH=3 --param AXI_USER_WIDTH=1 --param N_PORTS=2 --param SLOTS=4 --param SNOOP_INFLIGHT=2 --param DEFER_AR=0 --param SERIAL_MODE=0 --param RPL_PRIO_BURSTS=4 --param SLOT_PICK_T=$(SLOT_PICK_T) --module onyx_ccu
include $(REPO_ROOT)/make/formal_flat.mk

# The ovt_* / cover_ovt_* tasks read a flat built at a small SLOT_PICK_T.
# Built here on demand, never committed.
OVT_FLATS := onyx_ccu_flat_t1.v onyx_ccu_flat_t2.v
$(OVT_FLATS): onyx_ccu_flat_t%.v: $(FLAT_FILELIST)
	$(call formal_flat_recipe,$@)
onyx_ccu_flat_t1.v: FLAT_POST := $(subst SLOT_PICK_T=$(SLOT_PICK_T),SLOT_PICK_T=1,$(FLAT_POST))
onyx_ccu_flat_t2.v: FLAT_POST := $(subst SLOT_PICK_T=$(SLOT_PICK_T),SLOT_PICK_T=2,$(FLAT_POST))

TASKS := cover cover_1wr prove_l3 prove_l1b prove_l4 prove_l4_1wr prove_l4rr prove_l3d prove_l2_absrr prove_l2_rplline prove_l2_mard

.PHONY: all clean $(TASKS)

# one task at a time: tasks of one .sby share sby's status database in this
# directory (handbook formal note, 2026-11-21)
all: $(TASKS)

$(TASKS): onyx_ccu_flat.v
	sby -f onyx_ccu_live.sby $@

clean:
	rm -f $(OVT_FLATS)
	rm -rf $(addprefix onyx_ccu_live_,$(TASKS) ovt_abs_t1 ovt_mar_t1 ovt_rpl_t1 ovt_abs_t2 ovt_mar_t2 ovt_rpl_t2 cover_ovt_t1 cover_ovt_t2 prove_mf prove_mf_ilv cover_mf)
