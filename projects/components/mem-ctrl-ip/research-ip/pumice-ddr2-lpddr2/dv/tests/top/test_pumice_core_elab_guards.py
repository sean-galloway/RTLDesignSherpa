"""Elaboration guards on pumice_core's parameter set (Verilator lint, no sim).

memory-controllers MC-043 (package 5): pumice is on the record store
outright, so every parameter value that asks for the retired per-burst path
is an elaboration $error in pumice_core, with its own message. Until package
5 this file checked mc_axi4_plane's NARROW_EN / RD_PER_ID guard (Micro
Architect 2026-12-08); mc_axi4_plane is no longer in pumice, and narrow
transfers on records are an open point, so NARROW_EN = 1 is refused outright.
The research configuration (combining, snarf, narrow) no longer elaborates:
none of it is carried into the record store (spec section 8).

Each bad cell must stop elaboration WITH its message, not merely warn; the
default must elaborate with no $error.
"""
import subprocess

import pytest
from TBClasses.shared.utilities import get_paths
from TBClasses.shared.filelist_utils import get_sources_from_filelist

import test_pumice_core_dfi as core   # noqa: E402  the core's filelist

_M_CORE   = "SCHED_CORE must be BANK_PICK"
_M_STORE  = "the record store is the pooled exact head-record CAM store"
_M_MERGE  = "WR_MERGE_EN / RD_MERGE_EN are not carried into the record store"
_M_SNARF  = "HAS_SNARF is not built on the record store"
_M_NARROW = "NARROW_EN = 1 is not supported on the record store"
_M_RET    = "the record store's read return is a FIFO in issue order"
_ALL = (_M_CORE, _M_STORE, _M_MERGE, _M_SNARF, _M_NARROW, _M_RET)

# cell: (params, the message that must stop it; None = must elaborate clean)
_CELLS = {
    "frfcfs":        ({"SCHED_CORE": "0"}, _M_CORE),
    "no_head_rec":   ({"HEAD_REC_STORE": "0"}, _M_STORE),
    "bank_cam":      ({"BANK_CAM_DEPTH": "4"}, _M_STORE),
    "wr_merge":      ({"WR_MERGE_EN": "1"}, _M_MERGE),
    "rd_merge":      ({"RD_MERGE_EN": "1"}, _M_MERGE),
    "snarf":         ({"HAS_SNARF": "1", "RD_PER_ID": "0"}, _M_SNARF),
    "narrow":        ({"NARROW_EN": "1"}, _M_NARROW),
    "ar_order_ring": ({"RD_PER_ID": "0"}, _M_RET),
    "research_cfg":  ({"NARROW_EN": "1", "WR_MERGE_EN": "1", "RD_MERGE_EN": "1",
                       "HAS_SNARF": "1", "RUNTIME_PICK_MODES": "1"}, _M_NARROW),
    "default":       ({}, None),
}


@pytest.mark.parametrize("cell", list(_CELLS))
def test_pumice_core_elab_guard(request, cell, tmp_path):
    params, msg = _CELLS[cell]
    _module, repo_root, _tests_dir, _log_dir, _ = get_paths({})
    srcs, incs = get_sources_from_filelist(repo_root=repo_root, filelist_path=core._FILELIST)
    args = tmp_path / "lint.f"
    args.write_text("\n".join([f"+incdir+{i}" for i in incs] + srcs))
    cmd = (["verilator", "--lint-only", "-Wno-DECLFILENAME", "-Wno-UNUSEDSIGNAL", "-Wno-UNUSEDPARAM",
            "-Wno-PINCONNECTEMPTY", "--top-module", "pumice_core", "-f", str(args)]
           + [f"-G{k}={v}" for k, v in params.items()])
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=900)
    out = r.stdout + r.stderr
    user_err = [ln for ln in out.splitlines() if "USERERROR" in ln]
    if msg is not None:
        assert r.returncode != 0, f"{cell}: elaboration passed; expected the guard to stop it\n{out[-1500:]}"
        assert msg in out, f"{cell}: stopped, but not by the expected guard ({msg!r})\n{out[-1500:]}"
    else:
        assert not [m for m in _ALL if m in out], f"{cell}: a guard fired on the default\n{out[-1500:]}"
        assert not user_err, f"{cell}: an elaboration $error fired\n{user_err[:5]}"
