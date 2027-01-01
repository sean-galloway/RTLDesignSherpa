#==============================================================================
# aplite target -- the DDR2 budget controller on the Nexys A7 (memory-controllers
# MC-051). granite's board top, harness, tcl, PHY and constraints, with
# aplite_top_geared as the controller (rtl/filelists defines APLITE). All flow
# logic is in the global make/fpga_flow.mk; keep this file to variables only.
#==============================================================================

SELF_DIR  := $(patsubst %/,%,$(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
RDS_ROOT  := $(if $(REPO_ROOT),$(REPO_ROOT),$(shell git rev-parse --show-toplevel))
GRANITE_DIR := $(patsubst %/,%,$(dir $(SELF_DIR)))/granite

export CONVERTERS_ROOT ?= $(RDS_ROOT)/projects/components/utility-ip/converters

FLOW      := ddr2_char
TOP       := granite_char_top
FILELIST  := $(SELF_DIR)/rtl/filelists/aplite_char_harness.f
TCL_DIR   := $(GRANITE_DIR)/fpga/tcl
SEQ_DIR   := $(SELF_DIR)/../../bin
SIM_TESTS ?= $(SELF_DIR)/../../ddr2_char_framework/dv/tests/test_granite_char_uart.py::test_aplite_uart_smoke

# aplite fixes its own options in aplite_top_geared. A granite knob for one of
# them would be printed by the tcl and then do nothing, so refuse it.
APLITE_FIXED := GRANITE_NUM_ENTRIES GRANITE_STORE_QUEUES GRANITE_STORE_BACKEND GRANITE_BANK_FIFO_DEPTH \
                GRANITE_HEAD2_EN GRANITE_DUAL_ISSUE GRANITE_HAS_PAGE_POLICY GRANITE_HAS_AGE \
                GRANITE_RD_RET_DEPTH GRANITE_BANK_TW GRANITE_RESEARCH_CFG GRANITE_HAS_MON \
                GRANITE_DIR_BATCH_MAX GRANITE_BANK_CAP_MIXED GRANITE_STORE_MERGE_EN GRANITE_PP_TIMEOUT_CLOSE \
                GRANITE_HAS_SNARF GRANITE_INTAKE_FIFO_DEPTH GRANITE_AXI_SKID_DEPTH GRANITE_SHARED_ADDR_MAP \
                GRANITE_DFI_CMD_FIFO_DEPTH GRANITE_DFI_WD_FIFO_DEPTH GRANITE_DFI_RD_FIFO_DEPTH \
                GRANITE_DFI4 GRANITE_DFI4_100
$(foreach v,$(APLITE_FIXED),$(if $($(v)),$(error $(v) is set: aplite fixes it in aplite_top_geared.sv)))

# granite, pumice and aplite bitstreams share one file name and one register map,
# so a held granite image would program and pass here as aplite. Hold them apart.
RDS_HOLD_DIR ?= /mnt/data/fpga-hold/aplite
STABLE_DIR   ?= $(SELF_DIR)/stable

# granite's check that the generated bridges match their source
PREBUILD := bash $(SELF_DIR)/../../ddr2_char_framework/bin/regen_bridges.sh --check

# aplite has granite's register map, so the host drives it as granite.
RUN_ARGS        ?= --controller granite
SMOKE_SEQUENCES ?= init write_read memtest
include $(RDS_ROOT)/make/fpga_flow.mk

# The generated a7ddrphy is read from granite's target.
export FPGA_BUILD_ROOT := $(GRANITE_DIR)
