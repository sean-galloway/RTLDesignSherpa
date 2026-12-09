# SPDX-License-Identifier: MIT
# Formal verification Makefile for mc_rd_return_ring_id (pumice TASK-063 round 6)
REPO_ROOT ?= $(shell git rev-parse --show-toplevel)
SV2V      ?= sv2v
FLAT            := ring_id_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rd_return_ring_id.f
include $(REPO_ROOT)/make/formal_flat.mk
.PHONY: prove prove_bmc cover all clean
all: prove cover
prove: ring_id_flat.v
	sby -f mc_rd_return_ring_id.sby prove
# prove_bmc: ACCEPTED at its reached depth, no longer run in the suite (the
# Micro Architect, 2026-12-09): BMC clean through step 20 on the final round-7
# RTL (pumice TASK-063); step 21 does not finish inside a 60-minute box. `all`
# runs prove (where it converges) and cover; the mutant check uses depth 14.
prove_bmc: ring_id_flat.v
	sby -f mc_rd_return_ring_id.sby prove_bmc
cover: ring_id_flat.v
	sby -f mc_rd_return_ring_id.sby cover
clean:
	rm -rf ring_id_flat.v mc_rd_return_ring_id_prove mc_rd_return_ring_id_prove_bmc mc_rd_return_ring_id_cover
