"""Elaboration guards on pumice_core's parameter set (Verilator lint, no sim).

mc_axi4_plane: NARROW_EN = 1 with RD_PER_ID = 1 is an elaboration $error
(Micro Architect 2026-12-08): mc_axi4_narrow_pack replays R in AR order and
the per-id return ring interleaves ids on R. pumice derives RD_PER_ID from
!HAS_SNARF, so the research configuration (NARROW_EN = 1 with HAS_SNARF = 1)
still elaborates; so must the default. The bad pair must stop elaboration
with the message, not merely warn.
"""
import os
import subprocess

import pytest
from TBClasses.shared.utilities import get_paths
from TBClasses.shared.filelist_utils import get_sources_from_filelist

import test_pumice_core_dfi as core   # noqa: E402  the core's filelist

_MSG = "NARROW_EN = 1 needs RD_PER_ID = 0"
_CELLS = {
    "narrow_per_id": ({"NARROW_EN": "1", "RD_PER_ID": "1"}, True),
    "research_cfg":  ({"NARROW_EN": "1", "WR_MERGE_EN": "1", "RD_MERGE_EN": "1",
                       "HAS_SNARF": "1", "RUNTIME_PICK_MODES": "1"}, False),
    "default":       ({}, False),
}


@pytest.mark.parametrize("cell", list(_CELLS))
def test_pumice_core_elab_guard(request, cell, tmp_path):
    params, must_fail = _CELLS[cell]
    _module, repo_root, _tests_dir, _log_dir, _ = get_paths({})
    srcs, incs = get_sources_from_filelist(repo_root=repo_root, filelist_path=core._FILELIST)
    args = tmp_path / "lint.f"
    args.write_text("\n".join([f"+incdir+{i}" for i in incs] + srcs))
    cmd = (["verilator", "--lint-only", "-Wno-DECLFILENAME", "-Wno-UNUSEDSIGNAL", "-Wno-UNUSEDPARAM",
            "-Wno-PINCONNECTEMPTY", "--top-module", "pumice_core", "-f", str(args)]
           + [f"-G{k}={v}" for k, v in params.items()])
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=900)
    out = r.stdout + r.stderr
    user_err = [ln for ln in out.splitlines() if "USERERROR" in ln or "%Error" in ln and "Exiting" not in ln]
    if must_fail:
        assert r.returncode != 0, f"{cell}: elaboration passed; expected the guard to stop it\n{out[-1500:]}"
        assert _MSG in out, f"{cell}: stopped, but not by the NARROW_EN / RD_PER_ID guard\n{out[-1500:]}"
    else:
        assert _MSG not in out, f"{cell}: the guard fired on a legal configuration\n{out[-1500:]}"
        assert not [ln for ln in user_err if "USERERROR" in ln], f"{cell}: an elaboration $error fired\n{user_err[:5]}"
