#==============================================================================
# stream build-mon -- the monitor-validation harness on Genesys 2 (XC7K325T).
# All flow logic is in the global make/fpga_flow.mk; keep this file to
# variables only. `make help` lists targets, `make targets` lists what was
# discovered on disk.
#==============================================================================

SELF_DIR  := $(patsubst %/,%,$(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
RDS_ROOT  := $(if $(REPO_ROOT),$(REPO_ROOT),$(shell git rev-parse --show-toplevel))

# Roots this build's filelist closure resolves against. env_python defines these
# too, but exporting them here means lint/synth work in a bare shell with only
# REPO_ROOT set.
export STREAM_ROOT     ?= $(RDS_ROOT)/projects/components/dma-ip/stream
export CONVERTERS_ROOT ?= $(RDS_ROOT)/projects/components/utility-ip/converters
export MISC_ROOT       ?= $(RDS_ROOT)/projects/components/utility-ip/misc
# The shared stream harness collateral (harness_csr, axi_response_delay, the
# generated bridges, instrumentation.f) is now COMPONENT-level, one directory up
# -- it is shared by build-mon and build-perf rather than owned by either.
# NOTE the ':=' -- these MUST be unconditional. env_python already exports
# STREAM_CHAR_ROOT / STREAM_CHAR_FRAMEWORK_ROOT pointing at the pre-migration
# tree, so '?=' silently keeps this build resolving its filelists against the
# OLD location and the relocation looks fine right up until a source is read
# from the wrong place.
export FRAMEWORK_ROOT  := $(SELF_DIR)/..
export STREAM_CHAR_FRAMEWORK_ROOT := $(FRAMEWORK_ROOT)
# Legacy name still used by this build's filelists and tcl for its OWN rtl/.
# The harness/top are COMPONENT level now -- one source, both builds.
export STREAM_CHAR_ROOT := $(FRAMEWORK_ROOT)

# ---- Shared collateral: ONE harness, ONE top, ONE tcl set, ONE xdc ---------
# build-mon and build-perf are the SAME design; they differ only in the
# parameters below. Anything identical between them lives at component level so
# there is literally one copy -- that is the point of the exercise, and it is
# why the two near-identical harnesses could be retired.
TCL_DIR   := $(FRAMEWORK_ROOT)/fpga/tcl
export FPGA_CONSTRAINTS_DIR := $(FRAMEWORK_ROOT)/fpga/constraints

FLOW      := stream_mon
# Board target: TOP/FILELIST follow BOARD. The Nexys A7-100T build uses the
# pins-only stream_char_top (100 MHz direct, no MMCM); Genesys 2 keeps the
# MMCM wrapper. BOARD is exported so fpga/tcl/create_project.tcl sees it --
# a bare (unexported) make variable never reaches the tcl env.
BOARD     ?= genesys2
export BOARD
ifeq ($(BOARD),genesys2)
TOP       := stream_genesys2_top
FILELIST  := $(FRAMEWORK_ROOT)/rtl/filelists/stream_genesys2_top.f
else
TOP       := stream_char_top
FILELIST  := $(FRAMEWORK_ROOT)/rtl/filelists/stream_char_top.f
endif
SEQ_DIR   := $(SELF_DIR)/../bin
SIM_TESTS ?= $(SELF_DIR)/dv/tests

# stream_env's DEFAULT is 'mon', so this is belt-and-braces here -- but being
# explicit is what makes build-perf's setting obviously necessary rather than
# looking like a stray override.
export STREAM_BUILD ?= mon

# ---- MON-BUILD: the in-core stream monitors are the vehicle ----------------
# Observer taps OFF here -- see build-obs/Makefile for why they cannot both be
# built. Generics, not shared-package edits.
export USE_AXI_MONITORS    ?= 1
export OBS_ENABLE_MON_TAPS ?= 0
# Harness clock = VCO_MHZ / CLKOUT0_DIVIDE = 1200/20 = 60 MHz.
# 90 MHz does NOT close: WNS -2.052 / TNS -10428. The observers carry the
# 4-deep address-range checker in EVERY flavour (N_ADDR_RANGES is not
# tap-gated), and mon adds the in-core monitor CAMs on top. Same cone and
# same cause as build-obs, which missed by -3.708 and now runs at 60.
# Both instrumented flavours therefore share one clock, which also keeps
# their throughput numbers directly comparable.
# Pinned, not inherited: the RTL default is 1350/15 (90 MHz), and a build
# that does not state its clock silently follows any change to that default.
# VCO must be a multiple of 25 -- MULT_F moves in 0.125 steps off 200 MHz.
# Genesys 2 ONLY: the A7 top has no MMCM (CLK100MHZ direct), and both the tcl
# and fpga_flow.mk's LINT_GENERICS -G list must not see these for BOARD=nexys*.
ifeq ($(BOARD),genesys2)
export STREAM_VCO_MHZ        ?= 1200
export STREAM_CLKOUT0_DIVIDE ?= 20
endif

# ---- A7 harness clock (derate knob) -----------------------------------------
# 100 (default) runs CLK100MHZ direct through the top's bypass. Set A7_CLK_MHZ
# to derate Nexys builds that miss timing on the -1 fabric; the VCO pair is
# derived (75 -> 750/10, 60 -> 600/10, 50 -> 1000/20) and HARNESS_CLK_HZ feeds
# the XDC led_slow constraints so the CDC timing follows the real aclk.
A7_CLK_MHZ ?= 100
ifneq ($(BOARD),genesys2)
ifneq ($(A7_CLK_MHZ),100)
export STREAM_VCO_MHZ        := $(if $(filter 50,$(A7_CLK_MHZ)),1000,$(shell echo $$(($(A7_CLK_MHZ)*10))))
export STREAM_CLKOUT0_DIVIDE := $(if $(filter 50,$(A7_CLK_MHZ)),20,10)
export HARNESS_CLK_HZ        := $(shell echo $$(($(A7_CLK_MHZ)*1000000)))
endif
endif

# ---- Build geometry (Vivado generics) --------------------------------------
# Genesys 2 runs 8 channels; the Nexys A7-100T build runs 4 (the -1 100T
# fabric does not close the instrumented 8-channel geometry).
export STREAM_NUM_CHANNELS ?= $(if $(filter genesys2,$(BOARD)),8,4)
# Tally CAM depth. 32, not 64: the host keys exactly 32 candidate tuples
# (rd/wr x every EMITTABLE class, + 2 core), and 64 doubled the parallel
# key-comparators in BOTH tallies for entries nothing could ever match --
# perfwin/perfhist have no RTL emit path. The 64-entry CAM was a routing
# congestion source in build-obs. Micro Architect's decision 2026-09-07: never more
# packet classes in flight than this. The host reads the tally's own sizing
# at cfg+0x08 and aborts on a mismatch, so raising this needs both sides.
export MON_N_PROFILE       ?= 32
# Datapath-monitor cone set: 0 = all-except-error, 1 = error only,
# 2 = ALL cones. 0 and 1 are mutually exclusive halves and needed TWO
# bitstreams (and a re-flash mid-campaign) to cover every packet class;
# 2 is the union, which is the point of the 90 MHz harness clock.
export MON_ERROR_FLAVOR    ?= 2

# The flavor is part of the ARTIFACT NAME, not just a build-time switch. With a
# single fixed name, `make bitstream MON_ERROR_FLAVOR=1` silently overwrote the
# flavor-0 bitstream and left no way to tell the two apart on disk -- which then
# reads as "the monitor missed the fault" when the truth is "that cone is not in
# this bitstream". Encode it instead.
#
# DERIVED, not hand-written. The old expression tested only for flavor 1 and
# called everything else "_all_except_error", so the all-cones build landed on
# disk under a name asserting the error cone was absent -- the exact failure
# this comment block was written to prevent, reintroduced by adding a third
# mode. Deriving every token from the geometry means the filename cannot
# disagree with the bitstream again.
FPGA_DIR  := $(SELF_DIR)/fpga
MON_CONES := $(if $(filter 2,$(MON_ERROR_FLAVOR)),allcones,$(if $(filter 1,$(MON_ERROR_FLAVOR)),error,allexcepterror))
CLK_TOKEN := $(if $(filter 100,$(A7_CLK_MHZ)),,clk$(A7_CLK_MHZ))
BITSTREAM := $(FPGA_DIR)/bitstream/$(FLOW)_$(STREAM_NUM_CHANNELS)ch_$(MON_CONES)$(CLK_TOKEN)_obsmaster_obsslave.bit

# Keep the generated bridge in lockstep with its .toml/.csv before any synthesis
# (cheap, and stops a stale checkout producing a stale bitstream). fpga_flow.mk
# wires PREBUILD into project/synth/bitstream -- no recipe belongs here.
PREBUILD := bash $(FRAMEWORK_ROOT)/bin/regen_bridges.sh bridge_stream_mon_axil

# Settings shared by every build in this component (see stream.mk).
include $(FRAMEWORK_ROOT)/stream.mk

include $(RDS_ROOT)/make/fpga_flow.mk
