#==============================================================================
# stream build-perf -- the characterization harness on Genesys 2.
#
# SAME SOURCE as build-mon: one stream_harness.sv, one stream_genesys2_top.sv,
# one tcl set, one xdc, all at component level. This build differs ONLY in the
# parameters below -- there is no perf-specific RTL to keep in step.
#
# The distinction that matters: USE_AXI_MONITORS=0 drops the heavy in-core
# monitor cones (which is what lets a small part fit), while the inline
# axi4_intf_master_observer is instantiated OUTSIDE that gate and keeps producing perf
# counts. That separation regressed once -- USE_AXI_MONITORS=0 over-gated the
# cheap bus meters too and the build reported zeros -- so test_stream_mon now
# asserts the observer counters are non-zero in this flavor.
#==============================================================================

SELF_DIR  := $(patsubst %/,%,$(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
RDS_ROOT  := $(if $(REPO_ROOT),$(REPO_ROOT),$(shell git rev-parse --show-toplevel))

export STREAM_ROOT     ?= $(RDS_ROOT)/projects/components/dma-ip/stream
export CONVERTERS_ROOT ?= $(RDS_ROOT)/projects/components/utility-ip/converters
export MISC_ROOT       ?= $(RDS_ROOT)/projects/components/utility-ip/misc
# ':=' not '?=': env_python exports these pointing at the pre-migration tree.
export FRAMEWORK_ROOT  := $(SELF_DIR)/..
export STREAM_CHAR_FRAMEWORK_ROOT := $(FRAMEWORK_ROOT)
export STREAM_CHAR_ROOT := $(FRAMEWORK_ROOT)

TCL_DIR   := $(FRAMEWORK_ROOT)/fpga/tcl
export FPGA_CONSTRAINTS_DIR := $(FRAMEWORK_ROOT)/fpga/constraints

FLOW      := stream_perf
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
SEQ_DIR   := $(FRAMEWORK_ROOT)/bin
SIM_TESTS ?= $(SELF_DIR)/dv/tests

# stream_env selects which build's host/ layer goes on sys.path; its default is
# 'mon'. WITHOUT this, a perf host program that imports a sibling from its own
# host/ gets build-mon's copy -- and it would appear to work, because Python
# also puts the running script's own directory on sys.path first.
export STREAM_BUILD ?= perf

# ---- Build geometry: the perf flavor --------------------------------------
# Monitors OFF, observer taps OFF: no instrument at all, pure throughput.
export USE_AXI_MONITORS    ?= 0
# Pin this even though it is the package default. Every flavour states BOTH
# instrument knobs explicitly, so the flavour is readable here and a change to
# stream_cfg_pkg's default cannot silently re-arm an instrument in this build.
export OBS_ENABLE_MON_TAPS ?= 0
# Harness clock = VCO_MHZ / CLKOUT0_DIVIDE = 1200/12 = 100 MHz.
# no instrument to fit, so this build takes the higher clock.
# Pinned, not inherited: the RTL default is 1350/15 (90 MHz), and a build
# that does not state its clock silently follows any change to that default.
# VCO must be a multiple of 25 -- MULT_F moves in 0.125 steps off 200 MHz.
# Genesys 2 ONLY: the A7 top has no MMCM (CLK100MHZ direct), and both the tcl
# and fpga_flow.mk's LINT_GENERICS -G list must not see these for BOARD=nexys*.
ifeq ($(BOARD),genesys2)
export STREAM_VCO_MHZ        ?= 1200
export STREAM_CLKOUT0_DIVIDE ?= 12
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
# NOTE: no trailing comments on these lines. Make keeps the whitespace BEFORE a
# trailing '#', so `?= 8      # comment` sets the variable to "8      ". That
# value reaches create_project.tcl, which braces it to preserve the spaces, and
# Vivado is handed the generic {NUM_CHANNELS=8      }. Its elaborator then spins
# at 100% CPU forever -- which is why this build has NEVER produced a bitstream
# while build-mon, whose exports carry no inline comments, always has.
# no monitor CAMs to fit, so all 8 channels on Genesys 2; 4 on the Nexys A7
export STREAM_NUM_CHANNELS ?= $(if $(filter genesys2,$(BOARD)),8,4)
# Tally CAM depth. 32, not 64: the host keys exactly 32 candidate tuples
# (rd/wr x every EMITTABLE class, + 2 core), and 64 doubled the parallel
# key-comparators in BOTH tallies for entries nothing could ever match --
# perfwin/perfhist have no RTL emit path. The 64-entry CAM was a routing
# congestion source in build-obs. Micro Architect's decision 2026-09-07: never more
# packet classes in flight than this. The host reads the tally's own sizing
# at cfg+0x08 and aborts on a mismatch, so raising this needs both sides.
export MON_N_PROFILE       ?= 32
# irrelevant with monitors off; kept explicit
export MON_ERROR_FLAVOR    ?= 0

# Artifact name carries the board + channel count: the flow default
# (stream_perf.bit) would let a Nexys A7 4-channel build silently overwrite
# the Genesys 2 8-channel bitstream (build-mon already encodes both).
FPGA_DIR  := $(SELF_DIR)/fpga
BOARD_TOKEN := $(if $(filter genesys2,$(BOARD)),genesys2,nexysa7)
CLK_TOKEN := $(if $(filter 100,$(A7_CLK_MHZ)),,clk$(A7_CLK_MHZ))
# STREAM_SHARED_ENGINES=0 builds the per-channel descriptor engines (the
# structure before the shared engine) for area A/B; it gets its own name so
# the default bitstream is never overwritten by it.
export STREAM_SHARED_ENGINES ?= 1
SE_TOKEN  := $(if $(filter 0,$(STREAM_SHARED_ENGINES)),_pce,)
# STREAM_G: 1 = the DUT is stream_g_top_ch8 (stream TASK-020: the schedulers are
# sequenced by firmware on a gatling); FW_WRITABLE=1 makes its instruction
# memory loadable through the FW_* registers. The define reaches Vivado through
# fpga/tcl/create_project.tcl and lint / sim through LINT_DEFINES / TEST_STREAM_G.
export STREAM_G ?= 0
export FW_WRITABLE ?= 0
G_TOKEN   := $(if $(filter 1,$(STREAM_G)),_g$(if $(filter 1,$(FW_WRITABLE)),_fw,),)
LINT_DEFINES += $(if $(filter 1,$(STREAM_G)),+define+STREAM_G) $(if $(filter 1,$(STREAM_G)),$(if $(filter 1,$(FW_WRITABLE)),+define+STREAM_G_FW_WRITABLE))
# the sim-harness tests read these (dv/tests/test_stream_perf.py compile_args)
export TEST_STREAM_G    := $(STREAM_G)
export TEST_FW_WRITABLE := $(FW_WRITABLE)
BITSTREAM := $(FPGA_DIR)/bitstream/$(FLOW)_$(BOARD_TOKEN)$(CLK_TOKEN)_$(STREAM_NUM_CHANNELS)ch$(SE_TOKEN)$(G_TOKEN).bit

PREBUILD := bash $(FRAMEWORK_ROOT)/bin/regen_bridges.sh bridge_stream_mon_axil

# Settings shared by every build in this component (see stream.mk).
include $(FRAMEWORK_ROOT)/stream.mk

include $(RDS_ROOT)/make/fpga_flow.mk

# stream TASK-020 phase 6: the board's STREAM / stream-g point profiles
# (csv/gcompare|gscale|gscale1.csv) on the harness sim, both DUTs, chunked;
# results/sim/<profile>_<dut>_<k>of<n>.json. On the board the same CSVs go
# through `make host-characterize ARGS="--csv csv/<profile>.csv ..."` with
# STREAM_G=0 and 1 programmed in turn; bin/compare_profiles.py tabulates.
SIM_PROFILE_WORKERS ?= 8
.PHONY: sim-gcompare sim-gscale sim-gscale1
sim-gcompare sim-gscale sim-gscale1:
	cd $(SELF_DIR)/dv/tests && $(PYTHON) -m pytest test_stream_g_profiles.py -q -n $(SIM_PROFILE_WORKERS) \
	    -k "$(patsubst sim-%,%,$@)-" $(SIM_ARGS)
