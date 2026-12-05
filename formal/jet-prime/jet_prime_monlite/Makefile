# SPDX-License-Identifier: MIT
# Formal: jet_prime_monlite's lost-event count (cache-ip common-ip BUG-002).
# sv2v flattens the real RTL from its own filelist; the property file
# formal/common-ip/l1_monlite/monlite_drop_props.svh (shared by the four
# cache-ip monlites) is spliced in before endmodule, so the RTL carries no
# assertions. The module is the top: every input is free, and the flops'
# initial values are free, so the proof holds from any state.
# Regenerate the flat whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

FLAT             := jet_prime_monlite_flat.v
FLAT_FILELIST    := $(REPO_ROOT)/projects/components/cache-ip/jet-prime-mesi-l1/rtl/filelists/jet_prime_monlite.f
FLAT_SV2V_FLAGS  := --define=FORMAL --exclude=Assert
FLAT_SPLICE      := $(REPO_ROOT)/formal/common-ip/l1_monlite/monlite_drop_props.svh
FLAT_SPLICE_INTO := jet_prime_monlite.sv
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove cover prove-gq cover-gq all clean

all: prove cover prove-gq cover-gq

prove: $(FLAT)
	sby -f jet_prime_monlite.sby prove

cover: $(FLAT)
	sby -f jet_prime_monlite.sby cover

# the same contract with GROUP_QUEUE=1 (jet-prime delta 07)
prove-gq: $(FLAT)
	sby -f jet_prime_monlite.sby prove_gq

cover-gq: $(FLAT)
	sby -f jet_prime_monlite.sby cover_gq

clean:
	rm -rf jet_prime_monlite_prove jet_prime_monlite_cover jet_prime_monlite_prove_gq jet_prime_monlite_cover_gq
