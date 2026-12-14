# SPDX-License-Identifier: MIT
# Formal verification Makefile for jet_prime_control_m3 (jet-prime BUG-013 L1 variant)
# Workflow: sv2v flattens the REAL RTL -> sby reads plain Verilog (plain prep).
#
# Closure: jet_prime_pkg (which closes l1_pkg) + jet_prime_mshr + jet_prime_wb_buffer +
# jet_prime_rsp_seq + jet_prime_control.  The three leaf blocks are real RTL in the
# wrapper (the control layer drives them; the proof is about the control
# decisions WITH the real files behind the handshake pins).  The tag/data
# arrays stay outside: the safety wrapper models the tag store abstractly
# (exact at 16x2), the liveness wrapper frees the tag reads (liveness
# quantifies over all tag behaviors).  l1_fill / l1_drain are rig-top
# integrations (jet_prime_top), so the harness drives their handshake pins as
# free inputs under the documented engine-contract assumptions.
# Geometry: the tiny formal configuration SETS=16 / WAYS=2 / LINE_BYTES=64
# / BUS_WIDTH=64 / MSHR_COUNT=3 / VICTIM_DEPTH=2 (a full set with a free
# entry is reachable here, unlike the default MSHR_COUNT=2 unit).
# Regenerate the flat file whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

SV2V      ?= sv2v

# The flat's source list is the DUT closure's own filelists, flattened by
# bin/flatten_filelist.py (make/formal_flat.mk) -- never hand-listed.
FLAT            := jet_prime_control_m3_flat.v
FLAT_FILELIST   := $(REPO_ROOT)/projects/components/cache-ip/jet-prime-mesi-l1/rtl/filelists/jet_prime_mshr.f \
                   $(REPO_ROOT)/projects/components/cache-ip/jet-prime-mesi-l1/rtl/filelists/jet_prime_wb_buffer.f \
                   $(REPO_ROOT)/projects/components/cache-ip/jet-prime-mesi-l1/rtl/filelists/jet_prime_rsp_seq.f \
                   $(REPO_ROOT)/projects/components/cache-ip/jet-prime-mesi-l1/rtl/filelists/jet_prime_control.f
# --define=FORMAL keeps the in-RTL formal blocks; --exclude=Assert keeps sv2v
# from deleting the immediate assertions (vault/handbook/dv/formal.md).
FLAT_SV2V_FLAGS := --define=FORMAL --exclude=Assert
# The jet RTL's simulation-only contract checks sit between
# `pragma translate_off/on` comments (amber's control module carries none);
# sv2v passes them through and this yosys build cannot parse the emitted
# concurrent-assertion form, so the prep strips them (they are sim-only by
# construction; the wrapper re-proves the load-bearing ones formally).
FLAT_PREP       := /pragma translate_off/,/pragma translate_on/d
# DATA_SYNC_READ=0: the proofs run the combinational-read data port (the
# wrapper frees the data arrays; the block-RAM lead/qualifier logic is
# covered by the jet_prime_core/pair-rig sims and the harness cosim).
# specialize_params pins the tiny formal geometry AND deletes the parameter
# declarations, so the DUT is parameterless and yosys's expose applies
# (bind silently never fires in this yosys build -- amber Task 13 finding).
FLAT_POST       := python3 $(REPO_ROOT)/formal/amber/specialize_params.py - /dev/stdout --param ADDR_WIDTH=32 --param SETS=16 --param WAYS=2 --param LINE_BYTES=64 --param BUS_WIDTH=64 --param MSHR_COUNT=3 --param VICTIM_DEPTH=2 --param DATA_SYNC_READ=0 --module jet_prime_control
include $(REPO_ROOT)/make/formal_flat.mk

# jet-prime BUG-013 L1 variant (2026-12-13): the jet_prime_control safety
# harness (../jet_prime_control/formal_jet_prime_control.sv, -DMSHR3) at
# MSHR_COUNT=3, WAYS=2, where a set can be full of claims while an MSHR
# entry is free -- the geometry the stall-reason fix needs (at
# MSHR_COUNT=WAYS=2 a full set means a full MSHR file, and MSHR_FULL takes
# the stall first).  cover: the window covers; bmc: every safety
# assertion, time-boxed.
.PHONY: cover bmc all clean

all: cover bmc

cover: jet_prime_control_m3_flat.v
	sby -f jet_prime_control_m3.sby cover

bmc: jet_prime_control_m3_flat.v
	sby -f jet_prime_control_m3.sby bmc

clean:
	rm -rf jet_prime_control_m3_cover jet_prime_control_m3_bmc
