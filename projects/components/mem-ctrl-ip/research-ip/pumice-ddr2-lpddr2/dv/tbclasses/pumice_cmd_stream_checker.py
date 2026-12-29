"""The JEDEC command-stream checker, re-exported.

The checker moved to common-ip/dv/tbclasses/mc_cmd_stream_checker.py on
2026-12-28 (MC-063): every controller's macro suite runs it on the shared
store + scheduler-plane bench. This module keeps
``from tbclasses.pumice_cmd_stream_checker import ...`` working; the code and
its rationale are in the common file.
"""
import importlib.util
import os

_COMMON = os.path.abspath(os.path.join(
    os.path.dirname(__file__), "..", "..", "..", "..",
    "common-ip", "dv", "tbclasses", "mc_cmd_stream_checker.py"))
_spec = importlib.util.spec_from_file_location("mc_cmd_stream_checker", _COMMON)
_mod = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_mod)

globals().update({k: v for k, v in vars(_mod).items() if not k.startswith("__")})
