# ==============================================================================
# RTL area Makefile - shared body
# ==============================================================================
#
# The counterpart of make/tests.mk (tooling TASK-009, was TOOL-008) for the RTL side. An area whose
# lint is "run the tools over my filelist" needs a four-line Makefile:
#
#     AREA     := cdc
#     RDS_ROOT := $(if $(REPO_ROOT),$(REPO_ROOT),$(shell git rev-parse --show-toplevel))
#     include $(RDS_ROOT)/rtl/make/area.mk
#
# EVERY area uses this body -- there are no hand-written area Makefiles left.
# The per-category targets that used to justify them (verilator-counters,
# verilator-axi4, ...) fall out of a glob for free, the same way make/tests.mk
# replaced run-apb/run-axi4 with `run-axi4*-gate`:
#
#     make verilator-counter     every path matching *counter*  (was verilator-counters)
#     make verilator-arbiter     ...                            (was verilator-arbiters)
#     make verilator-axi4        every path matching *axi4*      (was verilator-axi4)
#
# A new category needs no edit anywhere, and a category that is renamed cannot
# leave a dead target behind.
#
# The source list comes from filelists/$(AREA)_all.f -- the same compile closure
# the tests and CI use. Never a `find`: a find lints files nothing includes and
# silently misses generate-gated deps. See vault/handbook/design/filelists.md.
# ==============================================================================

SHELL := /bin/bash

ifndef AREA
$(error AREA is not set. An RTL area Makefile must set AREA before including rtl/make/area.mk)
endif

RDS_ROOT ?= $(shell git rev-parse --show-toplevel)
export REPO_ROOT ?= $(RDS_ROOT)

MASTER_FILELIST := filelists/$(AREA)_all.f

# Recursive: rtl/common is flat but rtl/amba nests by protocol (axi4/, apb/...),
# so a plain $(wildcard *.sv) would report zero modules for half the areas.
SV_FILES        := $(shell find . -name '*.sv' -not -path './lint_reports/*' | sort)
SV_COUNT        := $(words $(SV_FILES))

LINT_DIR      := lint_reports
VERILATOR_DIR := $(LINT_DIR)/verilator
VERIBLE_DIR   := $(LINT_DIR)/verible
YOSYS_DIR     := $(LINT_DIR)/yosys

# EXTRA_INCLUDES lets an area add its own -I/-y without a hand-written file.
EXTRA_INCLUDES  ?=
INCLUDES        := -I$(RDS_ROOT)/rtl/amba/includes $(EXTRA_INCLUDES)

VERILATOR       := verilator
VERILATOR_FLAGS := --lint-only -Wall -Wno-TIMESCALEMOD -Wno-fatal $(INCLUDES)
VERIBLE         := verible-verilog-lint
VERIBLE_FLAGS   := --rules_config_search --rules=-parameter-name-style,-line-length

GREEN  := \033[0;32m
RED    := \033[0;31m
YELLOW := \033[0;33m
RESET  := \033[0m

.DEFAULT_GOAL := help

.PHONY: verilator
verilator: ## Verilator lint over the area's master filelist
	@if [ ! -f $(MASTER_FILELIST) ]; then \
	    echo -e "$(YELLOW)SKIP $(AREA): no $(MASTER_FILELIST)$(RESET)"; exit 0; \
	fi
	@mkdir -p $(VERILATOR_DIR)
	@echo "=== $(AREA): Verilator lint ($(SV_COUNT) files) ==="
	@# Flatten + dedupe before linting. These filelists compose with -f and reach
	@# the same component down several paths, so a raw -f hands verilator the same
	@# source several times: 39 spurious MODDUP warnings on rtl/amba alone, and
	@# every one of them is noise that trains people to ignore the log. Worse in a
	@# --cc build, where a twice-compiled package mints two C++ types for one
	@# typedef. bin/flatten_filelist.py is the repo's one flatten-and-unique;
	@# see [[generated-rtl-discipline]].
	@python3 $(RDS_ROOT)/bin/flatten_filelist.py $(MASTER_FILELIST) \
	    --resolve-env --absolute-paths -o $(VERILATOR_DIR)/$(AREA)_flat.f >/dev/null
	@# Lint each module AS A TOP. Handing verilator a whole library with no
	@# --top-module makes it elaborate every module standalone with DEFAULT
	@# parameters, then compare those default-width formals against the actual
	@# connections in real instantiations. The result is a pile of WIDTHTRUNC /
	@# WIDTHEXPAND on correctly-parameterised code: 138 of them across rtl/amba
	@# alone, every one an artefact of the invocation rather than a defect. The
	@# same file list with an explicit top reports ZERO. This target used to do
	@# that, while its own sibling verilator-% already looped per module with a
	@# top and carried a comment explaining why -- the two disagreed, and the
	@# noisy one is the one people ran.
	@# Prefer the module's OWN filelist, exactly as verilator-% does. Linting
	@# every module against the whole area list works but re-reports each
	@# shared-module warning once per top: 389 tops turned 100 real warnings
	@# into 38,000 lines, which is its own way of making a log unreadable.
	@files=$$(grep -vE '^(#|$$|\+|-)' $(VERILATOR_DIR)/$(AREA)_flat.f | grep '\.sv$$'); \
	n=0; bad=0; viafl=0; viatop=0; : > $(VERILATOR_DIR)/$(AREA)_all.log; \
	for f in $$files; do \
	    mod=$$(basename $$f .sv); \
	    case "$$mod" in *_pkg|*_defs) continue;; esac; \
	    grep -qE "^[[:space:]]*module[[:space:]]+$$mod\b" $$f || continue; \
	    n=$$((n+1)); \
	    own=filelists/$$mod.f; \
	    [ -f "$$own" ] || own=$$(find . -name "$$mod.f" -not -path './lint_reports/*' | head -1); \
	    if [ -n "$$own" ] && [ -f "$$own" ]; then \
	        python3 $(RDS_ROOT)/bin/flatten_filelist.py "$$own" \
	            --resolve-env --absolute-paths -o $(VERILATOR_DIR)/$$mod.f >/dev/null 2>&1; \
	        fl=$(VERILATOR_DIR)/$$mod.f; viafl=$$((viafl+1)); \
	    else fl=$(VERILATOR_DIR)/$(AREA)_flat.f; viatop=$$((viatop+1)); fi; \
	    if ! $(VERILATOR) $(VERILATOR_FLAGS) -f $$fl --top-module $$mod \
	         >> $(VERILATOR_DIR)/$(AREA)_all.log 2>&1; then \
	        echo "FAIL $$mod" >> $(VERILATOR_DIR)/$(AREA)_all.log; \
	        echo -e "  $(RED)FAIL$(RESET) $$mod   (-f $$fl)"; bad=$$((bad+1)); \
	    fi; \
	done; \
	echo "  $$viafl via own filelist, $$viatop via $(AREA)_flat.f"; \
	if [ $$n -eq 0 ]; then \
	    echo -e "$(RED)FAIL $(AREA): the filelist yields no modules (unset *_ROOT?)$(RESET)"; \
	    exit 1; \
	elif [ $$bad -eq 0 ]; then \
	    echo -e "$(GREEN)PASS $(AREA): Verilator lint ($$n modules, each as its own top)$(RESET)"; \
	else \
	    echo -e "$(RED)FAIL $(AREA): $$bad of $$n modules$(RESET)"; \
	    tail -30 $(VERILATOR_DIR)/$(AREA)_all.log; \
	    exit 1; \
	fi

.PHONY: verible
verible: ## Verible style lint, file by file
	@# ONE shell for the whole recipe: an `exit 0` on its own recipe line only
	@# leaves that line's subshell, so the guard used to print "not installed"
	@# and then run the loop anyway.
	@if ! command -v $(VERIBLE) >/dev/null 2>&1; then \
	    echo -e "$(YELLOW)SKIP $(AREA): $(VERIBLE) not installed$(RESET)"; \
	else \
	    mkdir -p $(VERIBLE_DIR); \
	    echo "=== $(AREA): Verible lint ($(SV_COUNT) files) ==="; \
	    fail=0; for f in $(SV_FILES); do \
	        $(VERIBLE) $(VERIBLE_FLAGS) $$f > $(VERIBLE_DIR)/$$(basename $$f .sv).log 2>&1 || fail=$$((fail+1)); \
	    done; \
	    if [ $$fail -eq 0 ]; then echo -e "$(GREEN)PASS $(AREA): Verible$(RESET)"; \
	    else echo -e "$(YELLOW)$(AREA): $$fail file(s) with Verible findings -- see $(VERIBLE_DIR)/$(RESET)"; fi; \
	fi

.PHONY: yosys
yosys: ## Yosys elaboration check (no generic flow -- see formal/)
	@echo -e "$(YELLOW)SKIP $(AREA): no generic yosys flow; per-module proofs live in formal/$(RESET)"

# Per-category lint by glob: `make verilator-counter` lints every module whose
# PATH matches "counter". One rule covers a flat area (common/counter*.sv) and a
# nested one (amba/axi4/*.sv). Replaces the hand-written verilator-counters /
# verilator-arbiters / verilator-axi4 / ... targets, which a rename could leave
# pointing at nothing.
#
# Each module is linted THROUGH A FILELIST -- its own if it has one, otherwise
# the area master with --top-module. That is the whole point: a filelist carries
# the packages and dependencies in the right order, so this is a real check that
# gates, not a spot check. Linting bare .sv files instead cannot resolve a
# package import (amba's apb5_pkg imports apb4_pkg, and compile order is only
# encoded in the filelist) and reports failures that are artifacts of the
# method rather than defects in the RTL.
verilator-%:
	@mkdir -p $(VERILATOR_DIR)
	@files=$$(find . -name '*.sv' -path "*$**" -not -path './lint_reports/*' | sort); \
	if [ -z "$$files" ]; then echo -e "$(YELLOW)$(AREA): no .sv path matches '$*'$(RESET)"; exit 0; fi; \
	n=$$(echo "$$files" | wc -l); echo "=== $(AREA): Verilator on $$n module(s) matching '$*' ==="; \
	bad=0; viafl=0; viatop=0; \
	for f in $$files; do \
	    mod=$$(basename $$f .sv); \
	    own=filelists/$$mod.f; \
	    [ -f "$$own" ] || own=$$(find . -name "$$mod.f" -not -path './lint_reports/*' | head -1); \
	    if [ -n "$$own" ] && [ -f "$$own" ]; then fl="$$own"; viafl=$$((viafl+1)); \
	    elif [ -f "$(MASTER_FILELIST)" ]; then fl="$(MASTER_FILELIST)"; viatop=$$((viatop+1)); \
	    else echo -e "  $(YELLOW)SKIP$(RESET) $$mod (no filelist)"; continue; fi; \
	    if ! $(VERILATOR) $(VERILATOR_FLAGS) -f $$fl --top-module $$mod \
	         > $(VERILATOR_DIR)/$$mod.log 2>&1; then \
	        echo -e "  $(RED)FAIL$(RESET) $$mod   (-f $$fl)"; bad=$$((bad+1)); \
	    fi; \
	done; \
	echo "  $$viafl via own filelist, $$viatop via $(MASTER_FILELIST)"; \
	if [ $$bad -eq 0 ]; then echo -e "$(GREEN)PASS $(AREA): $$n module(s) matching '$*'$(RESET)"; \
	else echo -e "$(RED)FAIL $(AREA): $$bad of $$n -- logs in $(VERILATOR_DIR)/$(RESET)"; exit 1; fi

.PHONY: lint-decl-order
lint-decl-order: ## signals must be declared before use (implicit 1-bit nets)
	@echo "[lint] declaration order ($(AREA))"
	@RDS_ROOT_ENV="$(RDS_ROOT)" FL="$(abspath $(MASTER_FILELIST))" PYTHONPATH="$(RDS_ROOT)/bin$${PYTHONPATH:+:$$PYTHONPATH}" python3 -c \
	  "import os; from TBClasses.shared.filelist_utils import get_sources_from_filelist as G; \
	   s,_ = G(repo_root=os.environ['RDS_ROOT_ENV'], filelist_path=os.environ['FL']); \
	   print(chr(10).join(f for f in s if f.endswith('.sv') and not f.endswith('_pkg.sv')))" \
	  > .decl_order_files.txt || (echo "could not resolve the filelist closure -- refusing to skip the check" && false)
	@python3 $(RDS_ROOT)/bin/check_sv_decl_order.py $$(cat .decl_order_files.txt) && rm -f .decl_order_files.txt

.PHONY: lint-all
lint-all: verilator verible lint-decl-order ## Every lint tool available for this area

.PHONY: status
status: ## Module and filelist counts for this area
	@echo "=== $(AREA) ==="
	@echo "  modules:    $(SV_COUNT)"
	@echo "  filelists:  $(words $(wildcard filelists/*.f))"
	@echo "  master:     $(MASTER_FILELIST)$(if $(wildcard $(MASTER_FILELIST)),, [MISSING])"

.PHONY: clean-all
clean-all: ## Remove this area's lint artifacts
	@rm -rf $(LINT_DIR)
	@echo "$(AREA): lint artifacts cleaned"

.PHONY: lint
lint: lint-all

.PHONY: clean
clean: clean-all

.PHONY: all
all: lint-all

.PHONY: help
help: ## Show the targets this area understands
	@echo "$(AREA) (generic area Makefile -- rtl/make/area.mk)"
	@echo "  make verilator | verible | yosys | lint-all | status | clean-all"
	@echo "  sources come from $(MASTER_FILELIST)"
