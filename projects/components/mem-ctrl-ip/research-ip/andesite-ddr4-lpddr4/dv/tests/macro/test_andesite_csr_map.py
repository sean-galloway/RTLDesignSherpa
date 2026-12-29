# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""andesite: the scheduler register block against Table CV.2
(docs/shared_mas/ch_scheduler_plane/02_convergence_proposed.md). Andesite has
no register map yet, so there is nothing to read: the test is skipped, with
the reason, and keeps the suite the same shape as the other controllers'.
"""
import pytest


def test_andesite_csr_map():
    pytest.skip("andesite has no register map (no regs/ directory, no generated "
                "andesite_csr_regmap.py): its scheduler settings are build constants and the "
                "knob latch inputs are tied to them; the test starts checking when the map exists")
