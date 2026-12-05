# SPDX-License-Identifier: MIT
# Formal: onyx_monlite's event stamp with TS_LO_W forced to 3 (the low bits
# wrap every 8 cycles, a head ages out at 7), so the aliasing the age-out
# exists to prevent is reachable within a tractable BMC. The RTL is not
# changed: FLAT_PREP rewrites the TS_LO_W localparam in the formal prep copy
# only. Properties: formal/onyx/onyx_monlite_ts/onyx_monlite_ts_props.svh
# (ap_no_age_ready is skipped here, the forced width being below the drain
# bound). Regenerate the flat whenever the RTL changes.

REPO_ROOT ?= $(shell git rev-parse --show-toplevel)

FLAT             := onyx_monlite_flat.v
FLAT_FILELIST    := $(REPO_ROOT)/projects/components/cache-ip/onyx-ace-ccu/rtl/filelists/onyx_monlite.f
FLAT_SV2V_FLAGS  := --define=FORMAL --exclude=Assert
FLAT_PREP        := s/TS_LO_W      = \$$clog2(TS_AGE_BOUND + 2);/TS_LO_W      = 3;/
FLAT_SPLICE      := $(REPO_ROOT)/formal/onyx/onyx_monlite_ts/onyx_monlite_ts_props.svh
FLAT_SPLICE_INTO := onyx_monlite.sv
FLAT_POST        := sed -E '/always @\((posedge|negedge)/! s/^([[:space:]]*)always @\(.*\) begin$$/\1always @(*) begin/'
include $(REPO_ROOT)/make/formal_flat.mk

.PHONY: bmc cover all clean

all: bmc cover

bmc: $(FLAT)
	sby -f onyx_monlite_ts_l3.sby bmc

cover: $(FLAT)
	sby -f onyx_monlite_ts_l3.sby cover

clean:
	rm -rf onyx_monlite_ts_l3 onyx_monlite_ts_l3_bmc onyx_monlite_ts_l3_cover
