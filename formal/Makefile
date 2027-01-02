# ==============================================================================
# Formal Verification - Top Level
# ==============================================================================
#
# Usage:
#   make formal         Run all formal proofs (common + cdc + amba + converters
#                       + integ_common + stream + rapids)
#   make formal-common  Common building blocks only
#   make formal-cdc     CDC blocks only
#   make formal-amba    AMBA blocks (rtl/amba/**)
#   make formal-converters  Protocol converters (projects/components/utility-ip/converters)
#   make formal-bridge  Bridge AXI4 protocol only (requires SVA-AXI4-FVIP)
#   make formal-quick   Just counter_bin (fastest proof, ~seconds)
#   make clean          Remove all formal artifacts
# ==============================================================================

SHELL := /bin/bash

.DEFAULT_GOAL := help

.PHONY: help
help:
	@echo "================================================================================"
	@echo "Formal Verification - RTL Design Sherpa"
	@echo "================================================================================"
	@echo ""
	@echo "  make formal           Run ALL formal proofs"
	@echo "  make formal-rtl       Everything under repo-root rtl/ (common + cdc + amba)"
	@echo "  make formal-common    Common building blocks (arbiter, counter, FIFO)"
	@echo "  make formal-cdc       CDC blocks (rtl/cdc: async FIFOs, gray, handshakes)"
	@echo "  make formal-amba      AMBA blocks (rtl/amba/**)"
	@echo "  make formal-converters  Protocol converters"
	@echo "  make formal-stream    STREAM DMA blocks (dma-ip/stream)"
	@echo "  make formal-rapids    RAPIDS DMA blocks (dma-ip/rapids *_beats)"
	@echo "  make formal-rlb       Retro legacy blocks (rtc config regs)"
	@echo "  make formal-riscv     riscv-ip ISA and unit proofs"
	@echo "  make formal-riscv-deep  riscv-ip tasks that have not converged (long)"
	@echo "  make formal-dma       STREAM + RAPIDS"
	@echo "  make formal-bridge    Bridge AXI4 protocol (requires SVA-AXI4-FVIP submodule)"
	@echo "  make formal-quick     Quick check: counter_bin only (~seconds)"
	@echo ""
	@echo "  make check-tools      Verify formal tools are installed"
	@echo "  make clean            Remove all formal artifacts"
	@echo "================================================================================"

.PHONY: check-tools
check-tools:
	@echo "Checking formal verification tools..."
	@which yosys > /dev/null 2>&1 && echo "  yosys:     $$(yosys --version 2>/dev/null | head -1)" || echo "  yosys:     NOT FOUND"
	@which sby > /dev/null 2>&1 && echo "  sby:       $$(sby --version 2>/dev/null | head -1)" || echo "  sby:       NOT FOUND (install: pip install sby)"
	@which boolector > /dev/null 2>&1 && echo "  boolector: found" || echo "  boolector: NOT FOUND (OSS CAD Suite ships it; see formal/README.md)"
	@which z3 > /dev/null 2>&1 && echo "  z3:        found" || echo "  z3:        NOT FOUND (optional fallback solver)"

# formal-amba and formal-converters were MISSING from this list until
# 2026-09-11: `make formal` ran neither, so ninety task directories had no
# entry point and nobody noticed twelve flat files drifting from their RTL.
.PHONY: formal
formal: formal-rtl formal-converters formal-stream formal-rapids formal-rlb formal-mc-common formal-scoria formal-apbx-xbar formal-bridge formal-riscv

# Everything whose RTL lives in repo-root rtl/.
.PHONY: formal-rtl
formal-rtl: formal-common formal-cdc formal-amba
	@echo "================================================================================"
	@echo "All formal proofs complete"
	@echo "================================================================================"

.PHONY: formal-common
formal-common:
	$(MAKE) -C common all

.PHONY: formal-cdc
formal-cdc:
	$(MAKE) -C cdc all

.PHONY: formal-amba
formal-amba:
	$(MAKE) -C amba all

.PHONY: formal-converters
formal-converters:
	@for d in converters/*/; do \
	    if [ -f $$d/Makefile ]; then $(MAKE) -C $$d all || exit 1; fi; \
	done

.PHONY: formal-stream
formal-stream:
	$(MAKE) -C stream prove-all

.PHONY: formal-rapids
formal-rapids:
	$(MAKE) -C rapids prove-all

# mc_common: the memory-controller family's shared FUBs (mc_* in common-ip).
# Was formal-pumice (added 2026-09-28) until those FUBs moved to common-ip; the
# pumice proofs moved with them on 2026-10-19 (formal/mc_common/Makefile header).
# Every proof flattens with sv2v first, so this MUST go through
# formal/mc_common/Makefile rather than invoking sby directly.
.PHONY: formal-mc-common
formal-mc-common:
	$(MAKE) -C mc_common all

# scoria DDR3/LPDDR3 memory controller. Added 2026-10-01. Like pumice, every
# scoria proof flattens with sv2v first, so this MUST go through
# formal/scoria/Makefile rather than invoking sby directly.
.PHONY: formal-scoria
formal-scoria:
	$(MAKE) -C scoria all

# Retro legacy blocks. Added 2026-09-14 for RLB-010; the comment above about
# formal-amba and formal-converters going missing from the `formal:` list is
# exactly why this target is wired into that list in the SAME edit.
.PHONY: formal-rlb
formal-rlb:
	$(MAKE) -C retro_legacy_blocks prove-all

# riscv-ip (kestrel, merlin, peregrine, gyrfalcon, gatling). Added 2027-01-01:
# the family had proofs and no entry point (2026-12-30 riscv-ip audit).
# formal-riscv holds the tasks that finish; formal-riscv-deep holds the ten
# that did not finish within 30 minutes each (some have recorded runtimes of
# 50 min to 2 h; mulh and mulhsu have no recorded pass), so it is NOT part of
# `make formal`.  One sby task per invocation (they share a status database).
.PHONY: formal-riscv
formal-riscv:
	$(MAKE) -C kestrel/riscv-formal checks
	$(MAKE) -C merlin/riscv-formal checks
	$(MAKE) -C merlin/dmem_props all
	$(MAKE) -C peregrine/riscv-formal all
	$(MAKE) -C gatling/riscv-formal checks
	$(MAKE) -C peregrine/core_props all
	$(MAKE) -C peregrine/top_props all
	$(MAKE) -C peregrine/mdu_ref mul div divu rem remu cover
	$(MAKE) -C gyrfalcon/core_props prove_ckpt cover
	$(MAKE) -C gyrfalcon/core_deep cover
	$(MAKE) -C gyrfalcon/rename_props cover
	$(MAKE) -C gyrfalcon/rob_props all
	$(MAKE) -C gyrfalcon/rob_props bmc
	$(MAKE) -C gatling/xcell_live cover

.PHONY: formal-riscv-deep
formal-riscv-deep:
	$(MAKE) -C peregrine/mdu_ref mulh
	$(MAKE) -C peregrine/mdu_ref mulhsu
	$(MAKE) -C peregrine/mdu_ref mulhu
	$(MAKE) -C gyrfalcon/core_props prove_flush
	$(MAKE) -C gyrfalcon/core_deep prove_flush
	$(MAKE) -C gyrfalcon/core_deep prove_ckpt
	$(MAKE) -C gyrfalcon/rename_props prove_flush
	$(MAKE) -C gyrfalcon/rename_props prove_ckpt
	$(MAKE) -C gatling/xcell_live live
	$(MAKE) -C gatling/xcell_live isolate

.PHONY: formal-dma
formal-dma: formal-stream formal-rapids

# APB crossbar family and bridge. Both had passing proofs and NO entry point
# until 2026-09-29 (tooling TASK-018): formal-bridge existed but was not in
# the `formal:` list, and apbx_xbar had neither a target nor an area Makefile.
# Third time the same omission was found in this file -- see the 2026-09-11
# comment above -- so both were added to the `formal:` list in the SAME edit.
.PHONY: formal-apbx-xbar
formal-apbx-xbar:
	$(MAKE) -C apbx_xbar prove-all

.PHONY: formal-bridge
formal-bridge:
	$(MAKE) -C bridge prove-all

.PHONY: formal-quick
formal-quick:
	$(MAKE) -C common prove-counter

.PHONY: clean
clean:
	$(MAKE) -C common clean
	$(MAKE) -C cdc clean
	$(MAKE) -C amba clean
	$(MAKE) -C bridge clean
	$(MAKE) -C apbx_xbar clean
	@for d in {kestrel,merlin,peregrine,gatling}/riscv-formal peregrine/{core_props,top_props,mdu_ref} merlin/dmem_props \
	          gyrfalcon/{core_props,core_deep,rename_props,rob_props} gatling/xcell_live; do \
	    $(MAKE) -C $$d clean || exit 1; \
	done
