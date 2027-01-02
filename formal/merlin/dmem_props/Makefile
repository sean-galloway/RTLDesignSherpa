# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# merlin_core data-memory consistency (merlin-rv32i TASK-006), beside the
# riscv-formal set in ../riscv-formal.
#
#     export PATH=/mnt/data/tools/oss-cad-suite/bin:/tmp/sv2v/sv2v-Linux:$PATH
#     make -C formal/merlin/dmem_props all

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

FLAT          := merlin_flat.v
FLAT_FILELIST := $(REPO_ROOT)/projects/components/riscv-ip/merlin-rv32i/rtl/filelists/top/merlin_core.f
include $(REPO_ROOT)/make/formal_flat.mk

$(FLAT): FORCE
FORCE:

SBY := merlin_dmem.sby

.PHONY: all bmc cover clean FORCE

# One task at a time: tasks of one .sby share a status database.
all: bmc cover

bmc: $(FLAT)
	sby -f $(SBY) bmc

cover: $(FLAT)
	sby -f $(SBY) cover

clean: flat-clean
	rm -rf merlin_dmem merlin_dmem_bmc merlin_dmem_cover $(FLAT)
