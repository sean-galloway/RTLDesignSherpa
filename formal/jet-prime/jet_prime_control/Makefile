# SPDX-License-Identifier: MIT
# Formal verification Makefile for jet_prime_control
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
# / BUS_WIDTH=64 / MSHR_COUNT=2 / VICTIM_DEPTH=2 (MSHR-full and set
# oversubscription are reachable exactly there -- MAS ch05/01).
# Regenerate the flat file whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

SV2V      ?= sv2v

# The flat's source list is the DUT closure's own filelists, flattened by
# bin/flatten_filelist.py (make/formal_flat.mk) -- never hand-listed.
FLAT            := jet_prime_control_flat.v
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
FLAT_POST       := python3 $(REPO_ROOT)/formal/amber/specialize_params.py - /dev/stdout --param ADDR_WIDTH=32 --param SETS=16 --param WAYS=2 --param LINE_BYTES=64 --param BUS_WIDTH=64 --param MSHR_COUNT=2 --param VICTIM_DEPTH=2 --param DATA_SYNC_READ=0 --module jet_prime_control
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove prove-live cover cover-ku all clean

all: prove prove-live cover cover-ku

prove: jet_prime_control_flat.v
	sby -f jet_prime_control.sby prove

# bounded-liveness (the J5/J6 deadlock corner) -- free-tag wrapper, BMC
prove-live: jet_prime_control_flat.v
	sby -f jet_prime_control_live.sby prove

cover: jet_prime_control_flat.v
	sby -f jet_prime_control.sby cover
	sby -f jet_prime_control_live.sby cover

# jet-prime BUG-007 reachability: cp_ku_ack is past the from-reset solver's
# reach.  cover_ku covers to cp_replay_alloc (and ends at its depth with
# cp_ku_ack open, hence the '-'); the pinned yosys-smtbmc run then extends
# that witness (vault/handbook/dv/formal.md, "A deep cover").
KU_DIR := jet_prime_control_cover_ku
cover-ku: jet_prime_control_flat.v
	-sby -f jet_prime_control.sby cover_ku
	t=$$(grep -A1 'cover statement.*cp_replay_alloc' $(KU_DIR)/engine_0/logfile.txt | grep -o 'trace[0-9][0-9]*\.vcd' | head -n 1 | sed 's/\.vcd//'); \
	test -n "$$t" || { echo 'cover-ku: cp_replay_alloc not reached'; exit 1; }; \
	if grep 'Reached cover statement.*cp_ku_bad' $(KU_DIR)/engine_0/logfile.txt; then echo 'cover-ku: a killed-store assertion FAILS before the prefix'; exit 1; fi; \
	yosys-smtbmc -s boolector --presat -c -t 80 --yw $(KU_DIR)/engine_0/$$t.yw \
	    --dump-yw $(KU_DIR)/pinned.yw $(KU_DIR)/model/design_smt2.smt2 > $(KU_DIR)/pinned.log 2>&1; \
	grep 'Reached cover statement.*cp_ku_ack' $(KU_DIR)/pinned.log || { echo 'cover-ku: cp_ku_ack NOT reached'; exit 1; }; \
	if grep 'Reached cover statement.*cp_ku_bad' $(KU_DIR)/pinned.log; then echo 'cover-ku: a killed-store assertion FAILS on the pinned extension'; exit 1; fi; \
	grep -a -q 'reachability in step 79' $(KU_DIR)/pinned.log || { echo 'cover-ku: the extension did not search to step 79'; exit 1; }; \
	echo 'cover-ku: PASS (cp_ku_ack reached; cp_ku_bad_* unreached through step 79)'

clean:
	rm -rf jet_prime_control_prove jet_prime_control_cover jet_prime_control_cover_ku jet_prime_control_live_prove jet_prime_control_live_cover
