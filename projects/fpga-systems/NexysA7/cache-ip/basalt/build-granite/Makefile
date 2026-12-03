#==============================================================================
# basalt TASK-001 rig (b), build-granite -- Nexys A7-100T (XC7A100T): basalt
# between granite's characterization engines and granite (DDR2, 75 MHz), with
# a bypass. All flow logic is in the global make/fpga_flow.mk; keep this file
# to variables only.
#==============================================================================
#
# The board top is granite's own (granite_char_top) with GRANITE_EXT_CLIENT:
# it builds granite_ext_client (../rtl) at the harness's EXT_AXI insertion
# point. The granite target's tcl, generated a7ddrphy and XDC are used as they
# are (fpga/constraints/ddr2_char_top.xdc is a symlink to granite's), so the
# DDR2 side is the granite 75 MHz board build. One bitstream measures both
# sides of the comparison: the client's CTRL.l2_en selects basalt or the
# bypass at run time.
#
#   make bitstream        fpga/bitstream/ddr2_char.bit (the granite tcl's name)
#   make smoke            program, then ../bin/run_basalt_ab.py with
#                         SMOKE_SEQUENCES (the client walk and granite's set)
#   make run-basalt_ab    the client walk, init, write_read, the A/B rows

SELF_DIR  := $(patsubst %/,%,$(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
RDS_ROOT  := $(if $(REPO_ROOT),$(REPO_ROOT),$(shell git rev-parse --show-toplevel))

GRANITE_DIR := $(RDS_ROOT)/projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite

export BASALT_ROOT       ?= $(RDS_ROOT)/projects/components/cache-ip/basalt-wb-l2
export CACHE_COMMON_ROOT ?= $(RDS_ROOT)/projects/components/cache-ip/common-ip
export CONVERTERS_ROOT   ?= $(RDS_ROOT)/projects/components/utility-ip/converters

FLOW      := ddr2_char
TOP       := granite_char_top
FILELIST  := $(SELF_DIR)/../rtl/filelists/basalt_granite.f
TCL_DIR   := $(GRANITE_DIR)/fpga/tcl
SEQ_DIR   := $(SELF_DIR)/../bin
SIM_TESTS := $(SELF_DIR)/../dv/tests
BOARD     ?= nexys_a7_100t
export BOARD

SMOKE_SEQUENCES ?= basalt_regs init write_read memtest

include $(RDS_ROOT)/make/fpga_flow.mk

# The granite tcl takes the generated a7ddrphy from its build root, so point
# it at granite's target (it reads nothing else from there; the filelist and
# constraints come from FPGA_FILELIST and FPGA_PROJECT_ROOT, i.e. this tree).
export FPGA_BUILD_ROOT := $(GRANITE_DIR)
