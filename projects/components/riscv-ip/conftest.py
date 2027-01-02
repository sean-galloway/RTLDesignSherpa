# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# One pytest session over the whole riscv-ip family.  Every rung keeps its TB
# classes in <rung>/dv/tbclasses/<name>/, and several components on PYTHONPATH
# also have a package called ``tbclasses``; whichever loads first would hide
# the others.  The subpackage names are unique, so add each rung's directory
# to the loaded package's search path.  This also reaches the simulator: cocotb
# loads the pytest configuration there, which imports every conftest.py above
# the build directory.
"""Make every riscv-ip ``tbclasses.<rung>`` importable in one session."""

import importlib
import sys
import types
from pathlib import Path

try:
    _tbclasses = importlib.import_module("tbclasses")
except ModuleNotFoundError:
    _tbclasses = types.ModuleType("tbclasses")
    _tbclasses.__path__ = []
    sys.modules["tbclasses"] = _tbclasses

for _dir in sorted(Path(__file__).resolve().parent.glob("*/dv/tbclasses")):
    if str(_dir) not in list(_tbclasses.__path__):
        _tbclasses.__path__.append(str(_dir))
