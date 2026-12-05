# SPDX-License-Identifier: MIT
# Formal: onyx_monlite's event stamp (the class queues carry the low bits of
# the event cycle's time; the head rebuilds the 64-bit stamp; a head that
# reaches the last representable age is dropped and counted). A BMC from
# reset against a shadow of the class queues that keeps full times; see
# onyx_monlite_ts_props.svh. The free-initial-state proofs of the drop count
# and the payload mapping stay in formal/onyx/onyx_monlite: this one needs a
# reset start and a time-counter environment, which would weaken them.
# Regenerate the flat whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

FLAT             := onyx_monlite_flat.v
FLAT_FILELIST    := $(REPO_ROOT)/projects/components/cache-ip/onyx-ace-ccu/rtl/filelists/onyx_monlite.f
FLAT_SV2V_FLAGS  := --define=FORMAL --exclude=Assert
FLAT_SPLICE      := $(CURDIR)/onyx_monlite_ts_props.svh
FLAT_SPLICE_INTO := onyx_monlite.sv
# as formal/onyx/onyx_monlite: sv2v's always_comb sensitivity lists name
# unpacked arrays whole, which this yosys cannot read
FLAT_POST        := sed -E '/always @\((posedge|negedge)/! s/^([[:space:]]*)always @\(.*\) begin$$/\1always @(*) begin/'
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: bmc cover all clean

all: bmc cover

bmc: $(FLAT)
	sby -f onyx_monlite_ts.sby bmc

cover: $(FLAT)
	sby -f onyx_monlite_ts.sby cover

clean:
	rm -rf onyx_monlite_ts onyx_monlite_ts_bmc onyx_monlite_ts_cover
