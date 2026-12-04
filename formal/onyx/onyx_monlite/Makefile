# SPDX-License-Identifier: MIT
# Formal: onyx_monlite's lost-event count (cache-ip common-ip BUG-002).
# sv2v flattens the real RTL from its own filelist; the property file
# formal/common-ip/l1_monlite/monlite_drop_props.svh (shared by the four
# cache-ip monlites) is spliced in before endmodule, so the RTL carries no
# assertions. The module is the top: every input is free, and the flops'
# initial values are free, so the proof holds from any state.
# Regenerate the flat whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

FLAT             := onyx_monlite_flat.v
FLAT_FILELIST    := $(REPO_ROOT)/projects/components/cache-ip/onyx-ace-ccu/rtl/filelists/onyx_monlite.f
FLAT_SV2V_FLAGS  := --define=FORMAL --exclude=Assert
FLAT_SPLICE      := $(REPO_ROOT)/formal/common-ip/l1_monlite/monlite_drop_props.svh
FLAT_SPLICE_INTO := onyx_monlite.sv
# sv2v writes each always_comb as an explicit sensitivity list, and onyx's
# lists name an unpacked array (c_in_win) whole, which this yosys cannot
# read; every list without an edge becomes @(*), which is what always_comb
# meant.
FLAT_POST        := sed -E '/always @\((posedge|negedge)/! s/^([[:space:]]*)always @\(.*\) begin$$/\1always @(*) begin/'
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: prove cover all clean

all: prove cover

prove: $(FLAT)
	sby -f onyx_monlite.sby prove

cover: $(FLAT)
	sby -f onyx_monlite.sby cover

clean:
	rm -rf onyx_monlite_prove onyx_monlite_cover
