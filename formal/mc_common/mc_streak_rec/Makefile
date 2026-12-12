# SPDX-License-Identifier: MIT
# The MC-037 streak batch on the record store (memory-controllers MC-043 fix
# round, finding 1): mc_scheduler_plane as the top with every input free,
# BANK_PICK + HEAD_EXACT + HAS_STREAK_CAP + REC_LOCK; the properties are
# spliced into the plane (streak_rec_props.svh), which reads its
# g_streak_cap registers. Time-boxed; see the .sby.
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FLAT              := streak_rec_flat.v
FLAT_FILELIST     := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_scheduler_plane.f
FLAT_SV2V_FLAGS   := --define=FORMAL --exclude=Assert
FLAT_SPLICE       := $(REPO_ROOT)/formal/mc_common/mc_streak_rec/streak_rec_props.svh
FLAT_SPLICE_INTO  := mc_scheduler_plane.sv
# built out here (HAS_INIT_SEQUENCER 0, HAS_CMD_HISTORY 0, SCHED_CORE BANK_PICK):
# sv2v cannot type the sequencer's mrw_row index, the checker's assert-else is
# not Yosys', and the FR-FCFS core's sensitivity lists name whole arrays
FLAT_EXCLUDE      := mc_xddr2_init_sequencer mc_cmd_history_checker mc_cmd_arb_frfcfs
include $(REPO_ROOT)/make/formal_flat.mk

TASKS  := prove
COVERS := cover
.PHONY: all clean $(TASKS) $(COVERS)
all: prove cover
$(TASKS) $(COVERS): $(FLAT)
	timeout 1260 sby -f streak_rec.sby $@
clean: flat-clean
	rm -rf streak_rec_prove streak_rec_cover $(FLAT)
