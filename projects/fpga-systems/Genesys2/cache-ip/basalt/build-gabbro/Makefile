#==============================================================================
# basalt TASK-002, build-gabbro -- Digilent Genesys 2 (XC7K325T): basalt
# between gabbro's characterization engines and the gabbro DDR3 controller
# (100 MHz, k7ddrphy), with a bypass. All flow logic is in the global
# make/fpga_flow.mk; keep this file to variables only.
#==============================================================================
#
# The board top is gabbro's own (gabbro_char_top) with GABBRO_EXT_CLIENT: it
# builds gabbro_ext_client (../rtl, rig (b)'s client by reference) at the
# harness's EXT_AXI insertion point. gabbro's tcl, generated k7ddrphy and XDCs
# are used as they are (fpga/constraints/*.xdc and fpga/tcl/build_all.tcl are
# symlinks to gabbro's; fpga/tcl/create_project.tcl sources gabbro's and adds
# this build's generics and basalt_client.xdc). This build has its own Vivado
# project, reports and bitstream under fpga/, and its own lock. One bitstream
# measures both A/B sides: the client's CTRL.l2_en selects basalt or the
# bypass at run time, and both go through the same 64 -> 256 converters.
#
#   make lint             verilator over the top with this build's generics
#   make bitstream        fpga/bitstream/basalt_gabbro.bit (needs gabbro's PHY:
#                         `make phy` in gabbro's build-gabbro)
#   make sim              ../dv/tests (the board sequences over the sim UART)
#   make smoke            program; basalt_regs, init, write_read
#   make run-basalt_ab    basalt_regs, init, write_read, basalt_ab

SELF_DIR  := $(patsubst %/,%,$(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
RDS_ROOT  := $(if $(REPO_ROOT),$(REPO_ROOT),$(shell git -C $(SELF_DIR) rev-parse --show-toplevel))
export REPO_ROOT := $(RDS_ROOT)

GABBRO_AREA  := $(RDS_ROOT)/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro
GABBRO_BUILD := $(GABBRO_AREA)/build-gabbro

export BASALT_ROOT       ?= $(RDS_ROOT)/projects/components/cache-ip/basalt-wb-l2
export CACHE_COMMON_ROOT ?= $(RDS_ROOT)/projects/components/cache-ip/common-ip
export CONVERTERS_ROOT   ?= $(RDS_ROOT)/projects/components/utility-ip/converters

# gabbro_ddr3 is the project name gabbro's create_project.tcl uses.
FLOW      := gabbro_ddr3
TOP       := gabbro_char_top
FILELIST  := $(SELF_DIR)/../rtl/filelists/basalt_gabbro.f
BITSTREAM := $(SELF_DIR)/fpga/bitstream/basalt_gabbro.bit
SEQ_DIR   := $(SELF_DIR)/../bin
SIM_TESTS := $(SELF_DIR)/../dv/tests
BOARD     ?= genesys2
export BOARD

lint flat-filelist lint-decl-order lint-call-select: FILELIST := $(SELF_DIR)/../rtl/filelists/basalt_gabbro_lint.f

# The controller clock: gabbro's board point (gabbro_char_top CLK_HZ).
SYS_CLK_HZ ?= 100000000
export SYS_CLK_HZ

# The width: basalt elaborates only at BUS_WIDTH 64 (basalt MAS 6.1), so the
# engines, the client and basalt are 64-bit and gabbro_top_geared's own
# axi4_dwidth_converter_wr / _rd gear 64 -> 256 (the DFI word) on both A/B
# sides.
export BASALT_AXI_DATA_WIDTH := 64
# NARROW_EN 0. mc_axi4_narrow_pack rewrites narrow INCR bursts arriving at the
# controller. At 64 bits every engine burst the A/B issues is full-size
# (AxSIZE 3, 64 B lines in 8-beat bursts) and basalt's fills and victims are
# full-size; the upsizer packs a full-size INCR into full 256-bit beats
# (CM_PACK), so the controller never sees a narrow beat and the pack would be
# a pass-through costing area. rig (b)'s granite build is NARROW_EN 0 too.
# (A sub-8-byte AxSIZE would cross the upsizer unpacked, CM_PASS, and need it;
# nothing on this rig issues one.)
export BASALT_NARROW_EN := 0

# CHECK gabbro's generated config bridge against its .toml (never regenerate
# it from a build).
PREBUILD := bash $(GABBRO_AREA)/bin/regen_bridges.sh --check

# gabbro's PERF_* counters (memory-controllers MC-042): each basalt_ab pass
# records the controller's window (commands, row hit / empty / conflict per
# read; basalt TASK-006). 0 builds them out (PERF_INFO.built 0; the host then
# records nothing).
GABBRO_PERF_CNT ?= 1
export GABBRO_PERF_CNT

SMOKE_SEQUENCES ?= basalt_regs init write_read

include $(RDS_ROOT)/make/fpga_flow.mk

# Lint the configuration this build synthesizes (create_project.tcl sets the
# same generics in Vivado).
LINT_GENERICS += -GCLK_HZ=$(SYS_CLK_HZ) -GAXI_DATA_WIDTH=$(BASALT_AXI_DATA_WIDTH) \
                 -GGABBRO_PERF_CNT=$(GABBRO_PERF_CNT) \
                 -GNARROW_EN=$(BASALT_NARROW_EN)

# basalt's geometry (gabbro_ext_client BASALT_* defines; basalt TASK-002).
# Unset = gabbro_ext_client's default (128 KiB / 8 ways / MSHR 8 / victim 8 /
# 3 write slots). A build with
# any of them set is a different bitstream: give it its own results directory.
#   make bitstream BASALT_VICTIM_DEPTH=4
BASALT_GEOM_VARS := BASALT_CACHE_KB BASALT_WAYS BASALT_MSHR_COUNT BASALT_VICTIM_DEPTH \
                    BASALT_WR_SLOTS BASALT_SPEC_EN
export $(BASALT_GEOM_VARS)
LINT_DEFINES += $(foreach v,$(BASALT_GEOM_VARS),$(if $($(v)),+define+$(v)=$($(v))))

# gabbro's generated k7ddrphy for SYS_CLK_HZ, by reference (gabbro's
# `make phy` generates it; this build never writes it).
PHY_MHZ := $(shell echo $$(( $(SYS_CLK_HZ) / 1000000 )))
export GABBRO_PHY_DIR := $(GABBRO_BUILD)/rtl/generated/k7ddrphy_$(PHY_MHZ)mhz
