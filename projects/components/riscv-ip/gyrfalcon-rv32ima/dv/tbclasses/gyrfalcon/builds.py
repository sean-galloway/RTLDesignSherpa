# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: builds
# Purpose: The two gyrfalcon DV tops a test can build (TASK-001 stage 5):
#          the cacheless core on its word memory, and the cached build
#          (gyrfalcon_top) on the behavioral AXI4 memory.  Both have the same
#          ports, so a test picks one by name.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-30

"""The gyrfalcon DV tops: build name -> (toplevel, filelist)."""

_FL = "projects/components/riscv-ip/gyrfalcon-rv32ima/dv/filelists"

BUILDS = {
    "core": ("gyrfalcon_tb_top", f"{_FL}/gyrfalcon_tb.f"),       # CACHE_EN = 0
    "sys": ("gyrfalcon_sys_tb_top", f"{_FL}/gyrfalcon_sys_tb.f"),  # CACHE_EN = 1
}
