# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# gyrfalcon_core spliced properties (riscv-ip/gyrfalcon-rv32ima TASK-003):
# completions and CDB writes for live instructions, precision (the retired
# PC chain, committed stores to memory in order), bounded liveness and the
# gyrfalcon-A reservation, gyrfalcon_core_props.svh spliced before
# gyrfalcon_core's endmodule (the RTL carries no assertions).
#
#     export PATH=/mnt/data/tools/oss-cad-suite/bin:/tmp/sv2v/sv2v-Linux:$PATH
#     make -C formal/gyrfalcon/core_props prove    # both RECOVERY_MODEs
#     make -C formal/gyrfalcon/core_props cover

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

# formal_flat.mk forces the *_ROOT variables it knows from REPO_ROOT;
# gyrfalcon's is not among them, so it is forced here the same way.
export GYRFALCON_ROOT := $(REPO_ROOT)/projects/components/riscv-ip/gyrfalcon-rv32ima

FLAT             := gyrfalcon_core_props_flat.v
FLAT_FILELIST    := $(GYRFALCON_ROOT)/rtl/filelists/top/gyrfalcon_core.f
FLAT_SV2V_FLAGS  := --define=FORMAL --exclude=Assert
FLAT_SPLICE      := $(REPO_ROOT)/formal/gyrfalcon/core_props/gyrfalcon_core_props.svh
FLAT_SPLICE_INTO := gyrfalcon_core.sv
include $(REPO_ROOT)/make/formal_flat.mk

$(FLAT): FORCE
FORCE:

SBY := gyrfalcon_core_props.sby

.PHONY: all prove prove_flush prove_ckpt cover clean FORCE

all: prove cover

prove: prove_flush prove_ckpt

prove_flush: $(FLAT)
	sby -f $(SBY) prove_flush

prove_ckpt: $(FLAT)
	sby -f $(SBY) prove_ckpt

cover: $(FLAT)
	sby -f $(SBY) cover

clean: flat-clean
	rm -rf gyrfalcon_core_props_prove_* gyrfalcon_core_props_cover
