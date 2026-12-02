# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# gyrfalcon_rob spliced properties (riscv-ip/gyrfalcon-rv32ima TASK-003):
# in-order commit -- entries leave in allocation order, none twice, none
# skipped, restores and flushes keep exactly the survivors -- against a
# shadow queue, gyrfalcon_rob_props.svh spliced before gyrfalcon_rob's
# endmodule (the RTL carries no assertions).
#
#     export PATH=/mnt/data/tools/oss-cad-suite/bin:/tmp/sv2v/sv2v-Linux:$PATH
#     make -C formal/gyrfalcon/rob_props prove     # k-induction, ROB 4 (prove8: 8)
#     make -C formal/gyrfalcon/rob_props bmc       # from reset, for mutants
#     make -C formal/gyrfalcon/rob_props cover

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

# formal_flat.mk forces the *_ROOT variables it knows from REPO_ROOT;
# gyrfalcon's is not among them, so it is forced here the same way.
export GYRFALCON_ROOT := $(REPO_ROOT)/projects/components/riscv-ip/gyrfalcon-rv32ima

FLAT             := gyrfalcon_rob_props_flat.v
FLAT_FILELIST    := $(GYRFALCON_ROOT)/rtl/filelists/fub/gyrfalcon_rob.f
FLAT_SV2V_FLAGS  := --define=FORMAL --exclude=Assert
FLAT_SPLICE      := $(REPO_ROOT)/formal/gyrfalcon/rob_props/gyrfalcon_rob_props.svh
FLAT_SPLICE_INTO := gyrfalcon_rob.sv
include $(REPO_ROOT)/make/formal_flat.mk

$(FLAT): FORCE
FORCE:

SBY := gyrfalcon_rob_props.sby

.PHONY: all prove prove8 bmc cover clean FORCE

# One task at a time: tasks of one .sby share a status database and
# clobber each other when run together (handbook, formal.md).
all: prove prove8 cover

prove: $(FLAT)
	sby -f $(SBY) prove

prove8: $(FLAT)
	sby -f $(SBY) prove8

bmc: $(FLAT)
	sby -f $(SBY) bmc

cover: $(FLAT)
	sby -f $(SBY) cover

clean: flat-clean
	rm -rf gyrfalcon_rob_props_prove gyrfalcon_rob_props_prove8 gyrfalcon_rob_props_bmc gyrfalcon_rob_props_cover
