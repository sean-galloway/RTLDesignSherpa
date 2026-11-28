# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_peregrine_bpred_fixture
# Purpose: Holds the committed core_drills predictor fixture
#          (bin/apps/core_drills/test/fixtures/bpred_streams.js) to the
#          current bpred_model.py and predictor_streams.py.  No simulator.
#
# Documentation: docs/superpowers/specs/2026-11-27-core-drills-app-design.md sec. 10
# Subsystem: riscv-ip/peregrine-rv32im
#
# Author: sean galloway
# Created: 2026-11-28

"""core_drills fixture sync (plain pytest, spike + toolchain, no simulator).

Two checks, either of which fails with the regen command:

* the sha256 of bpred_model.py and predictor_streams.py recorded in the
  fixture equals the current files (fast);
* regenerating the fixture to a temp file gives the committed bytes.

The fixture is the gate stream set, so this has one cell, ``gate``, and
runs under every REG_LEVEL.
"""

import re
import sys
from pathlib import Path

import pytest

_DV_DIR = str(Path(__file__).resolve().parents[1])
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.peregrine.bpred_fixture import (
    FIXTURE,
    REGEN_CMD,
    generate,
    source_hashes,
)

_FIX = "regenerate and commit it with the change: " + REGEN_CMD


@pytest.mark.parametrize("test_level, description",
                         [("gate", "peregrine_bpred_fixture gate")])
def test_peregrine_bpred_fixture(tmp_path, test_level, description):
    """The committed fixture matches the model and streams that define it."""
    assert FIXTURE.is_file(), f"{FIXTURE} is missing; {_FIX}"
    committed = FIXTURE.read_bytes()
    recorded = dict(re.findall(r"'([\w.]+\.py)': '([0-9a-f]{64})'",
                               committed.decode("ascii")))
    current = source_hashes()
    stale = sorted(n for n in current if recorded.get(n) != current[n])
    assert not stale, f"{FIXTURE.name} is stale against {', '.join(stale)}; {_FIX}"

    fresh = tmp_path / "bpred_streams.js"
    generate(fresh)
    regenerated = fresh.read_bytes()
    if regenerated != committed:
        a, b = committed.decode("ascii").splitlines(), regenerated.decode("ascii").splitlines()
        line = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        pytest.fail(f"{FIXTURE.name} differs from a fresh regeneration at line {line + 1} "
                    f"({len(a)} vs {len(b)} lines); {_FIX}")
