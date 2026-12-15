# ==============================================================================
# pumice DV Makefile - run one target across fub / macro / top, in series
# ==============================================================================
#
#   source $REPO_ROOT/env_python
#   cd $REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/dv/tests
#   make <target>                    # forwarded to every area below
#   make <target> AREAS="fub top"    # ...or only the ones you name
#
# Each area (fub/, macro/, top/) is a four-line Makefile including
# make/tests.mk (TOOL-008), same as the val/ areas and stream. This file adds no
# test logic of its own -- it forwards whatever target you give to each area
# with `$(MAKE) -C <area> <target>`.
#
# WHY THIS REPLACED 1057 LINES OF HAND-WRITTEN TARGETS (2026-08-31). The three
# tier Makefiles had drifted badly and two of the differences were not cosmetic:
#
#   * They hardcoded `-n 48`. make/tests.mk DERIVES the worker count from cores
#     and memory, and says why in its own header: a fixed 48 on an 8-core box is
#     a 6x oversubscription that "has already forced a hard machine kill". On
#     THIS box the derived value happens to be 48 too (48 cores, memory allows
#     94), so converging changes nothing here today -- it changes what happens
#     on a smaller machine. Note pumice is NOT the last area still hardcoding
#     it: rapids, converters, apbx-xbar, retro_legacy_blocks, misc and the
#     components master Makefile all still do.
#   * Their clean removed local_sim_build with a plain `rm -rf`. tests.mk cleans
#     through bin/clean_sim_builds.py, which is MARKER-AWARE: it skips build
#     directories a live run is using and names the owner. Deleting another
#     session's in-flight build does not fail like a deletion -- it surfaces as
#     a corrupt model or a missing file inside Verilator, and it cost three
#     separate debugging sessions before the cause was found. In a shared
#     worktree with several agents running regressions, that is not theoretical.
#
# They had also rotted: the per-FUB targets named test_wr_cmd_cam.py,
# test_scheduler.py and test_axi_intake.py, none of which have existed since the
# rearchitecture. tests.mk DISCOVERS targets by globbing test_*.py, so the
# grammar cannot drift from the files again.
#
# Areas run IN SERIES and every one runs even if an earlier fails, so a
# regression sweep reports all three rather than stopping at the first. Exit is
# nonzero if any area failed and the summary names which.
#
# Target grammar comes from make/tests.mk:
#   make run-all-<gate|func|full>[-serial|-parallel][-waves]
#   make run-<testglob>-<level>       e.g. make 'run-pumice_rd*-full' AREAS=fub
#   make clean-all | list | status | jobs | help
#
# ALWAYS clean-all before a regression you intend to trust -- a stale sim_build
# passes against old RTL. See vault/handbook/dv/running-regressions.md.
# ==============================================================================

SHELL := /bin/bash

RDS_ROOT ?= $(shell git rev-parse --show-toplevel)
export REPO_ROOT ?= $(RDS_ROOT)

# pumice test areas, in run order. Override to narrow: make run-all-gate AREAS=fub
AREAS ?= fub macro top phy

GREEN  := \033[0;32m
RED    := \033[0;31m
YELLOW := \033[0;33m
RESET  := \033[0m

.DEFAULT_GOAL := help

# ------------------------------------------------------------------------------
# The dispatcher. Anything not defined below lands here.
# ------------------------------------------------------------------------------
.PHONY: _dispatch
_dispatch:
	@echo "================================================================================"
	@echo "pumice: '$(TARGET)' across: $(AREAS)"
	@echo "================================================================================"
	@failed=""; skipped=""; \
	for area in $(AREAS); do \
	    if [ ! -f "$$area/Makefile" ]; then \
	        echo -e "$(YELLOW)SKIP $$area: no Makefile$(RESET)"; \
	        skipped="$$skipped $$area"; continue; \
	    fi; \
	    echo ""; \
	    echo "---- $$area ----"; \
	    if $(MAKE) --no-print-directory -C "$$area" $(TARGET); then :; else \
	        failed="$$failed $$area"; \
	    fi; \
	done; \
	echo ""; \
	echo "================================================================================"; \
	if [ -n "$$skipped" ]; then echo -e "$(YELLOW)skipped:$$skipped$(RESET)"; fi; \
	if [ -n "$$failed" ]; then \
	    echo -e "$(RED)FAILED:$$failed$(RESET)"; \
	    echo "================================================================================"; \
	    exit 1; \
	fi; \
	echo -e "$(GREEN)OK: '$(TARGET)' passed in every area$(RESET)"; \
	echo "================================================================================"

# ------------------------------------------------------------------------------
# Targets that belong to this level rather than to an area
# ------------------------------------------------------------------------------
.PHONY: help
help:
	@echo "================================================================================"
	@echo "pumice DV Makefile - one target, every area (fub/macro/top), in series"
	@echo "================================================================================"
	@echo ""
	@echo "  make <target>                  forward <target> to every area"
	@echo "  make <target> AREAS=\"fub top\"  ...or only to the areas you name"
	@echo ""
	@echo "Regression sweeps (clean first -- a stale sim_build passes against old RTL):"
	@echo "  make clean-all"
	@echo "  make run-all-gate              quick smoke over fub/macro/top"
	@echo "  make run-all-func              the usual regression"
	@echo "  make run-all-full              sign-off (the 210-test suite)"
	@echo "  make run-all-func-both         BOTH geometries (default + board BL4/x16)"
	@echo "  make run-board-geom            board geometry only (pumice ISSUE-008 (was PUMICE-028))"
	@echo ""
	@echo "Per area, from make/tests.mk:"
	@echo "  run-all-<gate|func|full>[-serial|-parallel][-waves]"
	@echo "  run-<testglob>-<level>         e.g. make 'run-pumice_rd*-full' AREAS=fub"
	@echo "  list | status | jobs | clean-all"
	@echo ""
	@echo "  Worker count is DERIVED from cores and memory -- never hardcode -n."
	@echo "  Override with: make JOBS=16 run-all-full-parallel"
	@echo ""
	@echo "This level only:"
	@echo "  make help                      this text"
	@echo "  make areas                     list areas and test-root counts"
	@echo "  make perf [PROFILE=every] [CONFIGS=..] [CELLS=regex] [PERF_RTL_ROOT=..]"
	@echo "                                 char perf suite, parallel, CSV in perf/csv/"
	@echo ""
	@echo "AREAS = $(AREAS)"
	@echo "================================================================================"

# ------------------------------------------------------------------------------
# BOARD GEOMETRY (pumice ISSUE-008 (was PUMICE-028))
# ------------------------------------------------------------------------------
# The suite's defaults are DRAM_BEAT=64 / BL8 / device==beat. The shipping board
# is DRAM_BEAT=32 / BL4 / x16, where one DRAM burst is ONE AXI beat instead of
# four. That difference is not cosmetic: every per-sub-command rate limit is
# divided by four before a bandwidth assertion can see it, which is how a 2x
# read throttle once shipped green (pumice BUG-011 (was PUMICE-025)), and it is why pumice BUG-016 (was PUMICE-041)'s
# pinned burst length went unnoticed -- the suite could not express the
# geometry it ships.
#
# It has to be a SECOND INVOCATION, not a pytest parametrization: the geometry
# is read at import time into module constants that size the elaborated RTL, so
# one process holds exactly one geometry. That is the same property that made
# pumice BUG-016 (was PUMICE-041) invisible, used deliberately here.
# The geometry is a Verilator PARAMETER, and cocotb-test rebuilds a model only
# when a SOURCE is newer than it -- a board-geometry run in the default
# geometry's build directories reuses the default models and reports on the
# wrong design (2026-10-22: the board pass of run-all-func-both ran in 113 s
# and "failed" three cells against BL8 models). The board geometry therefore
# gets its own build root; clean-all walks it too (it is under CURDIR).
BOARD_GEOM := TEST_DRAM_BEAT=32 TEST_DRAM_BL=4 TEST_DRAM_DEVICE_W=16 SIM_BUILD_ROOT=$(CURDIR)/local_sim_build_board

.PHONY: run-board-geom
run-board-geom:     ## the top suite at the SHIPPING geometry (BL4 / x16 / 32b beat)
	@echo "---- board geometry: $(BOARD_GEOM) ----"
	@$(BOARD_GEOM) $(MAKE) --no-print-directory -C top run-all-func

# Both geometries, in series, both reported. This is the target a regression
# sweep should use for pumice: default alone cannot see a board-geometry
# regression, and board alone cannot see a default one.
.PHONY: run-all-func-both
run-all-func-both:  ## default geometry AND board geometry, both reported
	@rc=0; 	echo "==== 1/2 default geometry ===="; 	$(MAKE) --no-print-directory run-all-func || rc=1; 	echo "==== 2/2 board geometry ===="; 	$(MAKE) --no-print-directory run-board-geom || rc=1; 	if [ $$rc -ne 0 ]; then 	    echo -e "$(RED)FAILED: at least one geometry$(RESET)"; exit 1; fi; 	echo -e "$(GREEN)OK: both geometries passed$(RESET)"

.PHONY: areas
areas:
	@printf "%-16s %s\n" AREA "TEST ROOTS"
	@printf -- "---------------- ----------\n"
	@for area in $(AREAS); do \
	    if [ -f "$$area/Makefile" ]; then \
	        n=$$(ls $$area/test_*.py 2>/dev/null | wc -l); \
	    else n="(no Makefile)"; fi; \
	    printf "%-16s %s\n" "$$area" "$$n"; \
	done

# ------------------------------------------------------------------------------
# CHAR PERF SUITE (Micro Architect 2026-12-10): the ddr2_char proxy's profiles,
# every cell, at component-sim speed -- the harness injectors + pumice with the
# UART replaced by a direct AXIL host (dv/tests/perf/test_pumice_char_perf.py).
# Not part of run-all-*: it is a measurement, run on demand.
#   make perf                                   all 8 profiles, parallel
#   make perf PROFILE=every                     one profile (comma list ok)
#   make perf PROFILE=every CONFIGS=bank_interleave CELLS='col_major_bl16'
#   make perf CELLS='_fid'                      only the fixed-id half-burst cells
#     (CELLS is a regex on <config>/<scenario> and narrows what RUNS; write a
#      regex `$` as `$$` -- make expands `$|`, `$)` ... before the shell sees it)
#   make perf PERF_RTL_ROOT=/path/to/other/worktree PERF_TAG=base   (A/B)
#   make perf PERF_ARGS="--compare csv/pumice_char_perf.csv"
#   make perf DRAM_BL=8 [AGG_DEPTH=4]           the MC-044 BL8 gate geometry (+ aggregation CAM)
#   make perf RD_ISS_PIPE=1                     the MC-048 registered read head-record lookup
# CSV: perf/csv/pumice_char_perf[_<tag>].csv. Model: perf/local_sim_build/.
# ------------------------------------------------------------------------------
PROFILE       ?=
CONFIGS       ?=
CELLS         ?=
PERF_RTL_ROOT ?=
PERF_TAG      ?=
PERF_ARGS     ?=
DRAM_BL       ?=
AGG_DEPTH     ?=
RD_ISS_PIPE   ?=

.PHONY: perf perf-clean
perf:               ## char perf suite -> perf/csv/pumice_char_perf*.csv
	@python3 ../scripts/pumice_char_perf.py \
	    $(if $(PROFILE),--profiles $(PROFILE)) $(if $(CONFIGS),--configs $(CONFIGS)) \
	    $(if $(CELLS),--cells '$(CELLS)') $(if $(PERF_RTL_ROOT),--rtl-root $(PERF_RTL_ROOT)) \
	    $(if $(PERF_TAG),--tag $(PERF_TAG)) $(if $(DRAM_BL),--dram-bl $(DRAM_BL)) \
	    $(if $(AGG_DEPTH),--agg-depth $(AGG_DEPTH)) \
	    $(if $(RD_ISS_PIPE),--rd-iss-pipe $(RD_ISS_PIPE)) $(PERF_ARGS)

perf-clean:         ## remove the perf suite's models and run dirs (skips any a live run marks busy)
	@python3 $(RDS_ROOT)/bin/clean_sim_builds.py perf

# Forward any goal not defined above. Must stay LAST: a match-anything rule
# shadows anything defined after it.
# ------------------------------------------------------------------------------
# BOARD GEOMETRY IS PART OF THE DEFAULT REGRESSION (pumice ISSUE-008 (was PUMICE-028))
# ------------------------------------------------------------------------------
# These three names are what projects/components/Makefile invokes, so they are
# the only place "covered by default" can mean anything. Each runs the normal
# pass and then re-runs the TOP area at the shipping geometry.
#
# Why top only: the geometry constants live in dv/tests/top and size the
# elaborated RTL there. fub/ and macro/ do not read them, so a second pass over
# those areas would rebuild identical designs and double the runtime for no
# coverage.
#
# Why a second invocation: the geometry is read at IMPORT time into module
# constants, so one process holds exactly one geometry. That is the property
# that made pumice BUG-016 (was PUMICE-041) invisible -- a per-test value that reached the testbench
# but not the elaborated RTL -- used deliberately here.
#
# The cost is real (top/ is ~20 min per geometry) and it is the point: the
# default suite could not express the shape that ships, so a 2x read throttle
# shipped green (pumice BUG-011 (was PUMICE-025)) and a pinned burst length went unnoticed
# (pumice BUG-016 (was PUMICE-041)). Use run-all-gate for the quick loop.
# Every regression spelling -- level x {plain, -parallel, -serial} and the
# run-all / run-all-parallel / run-all-serial aliases -- takes both passes.
# Until 2026-12-10 only the three plain names did, so the standard
# `make clean-all && make run-all-func-parallel` ran the default geometry
# alone and two board-geometry failures went unseen (pumice BUG-036).
DUAL_GEOM_TARGETS := $(foreach l,gate func full,run-all-$(l) run-all-$(l)-parallel run-all-$(l)-serial) \
                     run-all run-all-parallel run-all-serial
.PHONY: $(DUAL_GEOM_TARGETS)
$(DUAL_GEOM_TARGETS):
	@rc=0; 	echo "==== 1/2 default geometry ($@) ===="; 	$(MAKE) --no-print-directory _dispatch TARGET=$@ || rc=1; 	echo "==== 2/2 board geometry ($@, top only): $(BOARD_GEOM) ===="; 	$(BOARD_GEOM) $(MAKE) --no-print-directory -C top $@ || rc=1; 	if [ $$rc -ne 0 ]; then 	    echo -e "$(RED)FAILED: at least one geometry$(RESET)"; exit 1; fi; 	echo -e "$(GREEN)OK: $@ passed at BOTH geometries$(RESET)"

# clean-all / clean-build reach every build root this level creates: the
# areas' own (dispatched), the board-geometry root (SIM_BUILD_ROOT above --
# its trees are NOT under any area, so the areas' cleans never saw them and a
# board pass could reuse a stale model), and the perf suite's models.
# bin/clean_sim_builds.py is marker-aware: a live run's build is skipped.
.PHONY: clean-all clean-build
clean-all clean-build:
	@$(MAKE) --no-print-directory _dispatch TARGET=$@
	@python3 $(RDS_ROOT)/bin/clean_sim_builds.py $(CURDIR)/local_sim_build_board perf

%:
	@$(MAKE) --no-print-directory _dispatch TARGET=$@
