# SPDX-License-Identifier: MIT
# Port-level handshake proof for amber_pair_fabric: sv2v flattens the real RTL from its
# filelist, sby proves it against formal_amber_pair_fabric.sv.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v

FLAT            := amber_pair_fabric_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/cache-ip/amber-mesi-l1/rtl/filelists/amber_pair_fabric.f
FLAT_SV2V_FLAGS := --define=FORMAL
FLAT_POST       := python3 $(REPO_ROOT)/formal/amber/specialize_params.py - /dev/stdout --param ADDR_WIDTH=8 --param SETS=16 --param WAYS=2 --param LINE_BYTES=16 --param BUS_WIDTH=32 --param AXI_ID_WIDTH=3 --param AXI_USER_WIDTH=1 --module amber_pair_fabric
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove cover all clean

all: prove cover

prove: $(FLAT)
	sby -f amber_pair_fabric.sby prove

cover: $(FLAT)
	sby -f amber_pair_fabric.sby cover

clean:
	rm -rf amber_pair_fabric_prove amber_pair_fabric_cover
