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
TOP       := stream_genesys2_top
FILELIST  := $(FRAMEWORK_ROOT)/rtl/filelists/stream_genesys2_top.f
BOARD     ?= genesys2
SEQ_DIR   := $(SELF_DIR)/../bin
SIM_TESTS ?= $(SELF_DIR)/dv/tests

# stream_env's DEFAULT is 'mon', so this is belt-and-braces here -- but being
# explicit is what makes build-perf's setting obviously necessary rather than
# looking like a stray override.
export STREAM_BUILD ?= obs

# ---- OBS-BUILD: the observers are the measurement vehicle -------------------
# In-core stream monitors OUT, observer taps ARMED. Both together need 217,761
# LUTs against 203,800 on the xc7k325t -- the placer never runs. These are
# GENERICS, not edits to the shared stream_cfg_pkg.sv: that package is the
# default for every build, so changing it there silently retargets build-perf
# and build-mon too.
export USE_AXI_MONITORS    ?= 0
export OBS_ENABLE_MON_TAPS ?= 1
# Harness clock = VCO_MHZ / CLKOUT0_DIVIDE = 1200/20 = 60 MHz.
# Observer taps, the 4-deep address-range checker AND the threshold/debug
# reporters all land in the monitors' trans_mgr CAM cone. At 90 MHz that
# cone missed by WNS -3.708 / TNS -33766 -- not one stray path, the whole
# cone. A -3.708 violation at 11.111ns needs >= 14.82ns, so 60 MHz
# (16.67ns) clears it with +1.85ns to spare. 65 MHz would leave +0.57ns,
# which is a gamble on a number the router produced after giving up.
# Frequency is the knob here: 8 channels and AR/AW=8 are the requirement.
# Pinned, not inherited: the RTL default is 1350/15 (90 MHz), and a build
# that does not state its clock silently follows any change to that default.
# VCO must be a multiple of 25 -- MULT_F moves in 0.125 steps off 200 MHz.
export STREAM_VCO_MHZ        ?= 1200
export STREAM_CLKOUT0_DIVIDE ?= 20

# ---- Build geometry (Vivado generics) --------------------------------------
# FOUR channels, not the perf design point's eight. The channel requirement
# belongs to the perf flavour; obs exists to exercise the monitor code through
# the interface observers, and how many channels feed them is incidental
# (Micro Architect, 2026-09-09). obs is the only flavour that
# builds both observers with every monitor cone, and it has outgrown the
# xc7k325t: 8ch synthesizes at 99.3% of the LUTs and the placer fails
# (measured 2026-09-07 with the 64-entry CAM at 100.01%, and again 2026-09-09
# with the 32-entry CAM at 99.33% -- "Placer could not place all instances").
# 6ch places but does not route. 4ch + CAM 32 routes clean with +0.6 ns.
# Micro Architect's decision 2026-09-07, recorded in ../stable-obs/MANIFEST.md; it was
# applied on the command line and never written here, so the next plain
# `make bitstream` rebuilt the 8ch flavour that cannot fit. The channel count
# is part of the artifact name, so a 4ch and an 8ch obs bitstream can never
# be confused on disk.
export STREAM_NUM_CHANNELS ?= 4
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
BITSTREAM := $(FPGA_DIR)/bitstream/$(FLOW)_$(STREAM_NUM_CHANNELS)ch_obs_obsmaster_obsslave.bit

# Keep the generated bridge in lockstep with its .toml/.csv before any synthesis
# (cheap, and stops a stale checkout producing a stale bitstream). fpga_flow.mk
# wires PREBUILD into project/synth/bitstream -- no recipe belongs here.
PREBUILD := bash $(FRAMEWORK_ROOT)/bin/regen_bridges.sh bridge_stream_mon_axil

# Settings shared by every build in this component (see stream.mk).
include $(FRAMEWORK_ROOT)/stream.mk

include $(RDS_ROOT)/make/fpga_flow.mk

# build-obs shares FLOW with build-mon (same harness, different parameters), so
# both resolved to $(RDS_HOLD_DIR)/$(BOARD)/stream_mon -- and `keep` does
# `rm -f $(HOLD_DIR)/*.bit` before copying, so keeping either one silently
# deleted the other's kept bitstream. Claim a distinct directory.
#
# AFTER the include on purpose: BOARD (above) and RDS_HOLD_DIR (fpga_flow.mk)
# must both already be defined, and a later assignment wins in make. Setting
# this earlier with := bakes in two empty values and yields "//stream_obs".
#
# The bitstream NAME is deliberately unchanged: obs_board_2026-09-09.txt and
# stable-obs/MANIFEST.md reference it, and a rename would strand those records.
HOLD_DIR := $(RDS_HOLD_DIR)/$(BOARD)/stream_obs
