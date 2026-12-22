# SPDX-License-Identifier: MIT
# Formal verification Makefile for mc_cmd_release (memory-controllers BUG-009):
# the scheduler plane's command release line -- CMD_DELAY tokens, the
# FAST_RD_RELEASE bypass and its re-arm.
# Workflow: sv2v flattens SystemVerilog -> sby reads plain Verilog.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

SV2V      ?= sv2v

# The flat's source list is the DUT's own filelist, flattened by
# bin/flatten_filelist.py (make/formal_flat.mk) -- never hand-listed.
FLAT            := cmd_release_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_cmd_release.f
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: span span_ready1 span_cover span_ready1_cover idle idle_ready1 idle_free all clean
all: span span_ready1 span_cover span_ready1_cover idle idle_ready1
# The span re-arm: P1 + the seam pairs (P2), the DFI free to stall
span: $(FLAT)
	sby -f cmd_release.sby span
# The span re-arm with the DFI never stalling: every pair keeps every term (P3)
span_ready1: $(FLAT)
	sby -f cmd_release.sby span_ready1
span_cover: $(FLAT)
	sby -f cmd_release.sby span_cover
# P4's cover: needs the DFI never stalling
span_ready1_cover: $(FLAT)
	sby -f cmd_release.sby span_ready1_cover
# The idle-run rule (the default) on a legal CSR set where tRFC dominates: the same obligations
idle: $(FLAT)
	sby -f cmd_release.sby idle
idle_ready1: $(FLAT)
	sby -f cmd_release.sby idle_ready1
# The idle-run rule without tRFC dominating: EXPECTED TO FAIL (not in `all`)
idle_free: $(FLAT)
	sby -f cmd_release.sby idle_free

clean:
	rm -rf *_flat.v .flat_build cmd_release_span cmd_release_span_ready1 cmd_release_span_cover cmd_release_span_ready1_cover cmd_release_idle cmd_release_idle_ready1 cmd_release_idle_free *.run.log
