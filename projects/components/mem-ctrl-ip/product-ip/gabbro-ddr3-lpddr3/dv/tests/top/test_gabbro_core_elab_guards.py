"""Elaboration guards on gabbro_core's parameter set (Verilator lint, no sim).

memory-controllers MC-046: gabbro is on the record store outright (the same
common-ip plane pumice_core and granite_core build, MC-043 / MC-045). The
parameters that selected the per-bank FIFO store, the entry store, the
FIFO-store combiner, snarf and the mc_axi4_plane knobs stay on the list so
every harness, tb top and the basalt rig elaborate unchanged; a value that
asks for a retired path is an elaboration $error with its own message. Each
bad cell must stop elaboration WITH its message; the default, and NARROW_EN 1
(the board build: the narrow pack stays in front of the record plane), must
elaborate with no $error.
"""
import subprocess

import pytest
from TBClasses.shared.utilities import get_paths
from TBClasses.shared.filelist_utils import get_sources_from_filelist

_FILELIST = ("projects/components/mem-ctrl-ip/product-ip/gabbro-ddr3-lpddr3/"
             "rtl/filelists/top/gabbro.f")

_M_CORE  = "SCHED_CORE must be BANK_PICK"
_M_STORE = "the per-bank FIFO store and the entry store are retired"
_M_MERGE = "STORE_MERGE_EN is not carried into the record store"
_M_SNARF = "HAS_SNARF is not built on the record store"
_M_AXI   = "the mc_axi4_plane knobs are retired with it"
_ALL = (_M_CORE, _M_STORE, _M_MERGE, _M_SNARF, _M_AXI)

# cell: (params, the message that must stop it; None = must elaborate clean)
_CELLS = {
    "frfcfs":       ({"SCHED_CORE": "0"}, _M_CORE),
    "entry_store":  ({"STORE_BACKEND": "0"}, _M_STORE),
    "bank_fifo_d":  ({"BANK_FIFO_DEPTH": "4"}, _M_STORE),
    "no_head2":     ({"HEAD2_EN": "0"}, _M_STORE),
    "age":          ({"HAS_AGE": "1"}, _M_STORE),
    "merge":        ({"STORE_MERGE_EN": "1"}, _M_MERGE),
    "snarf":        ({"HAS_SNARF": "1"}, _M_SNARF),
    "intake_fifo":  ({"INTAKE_FIFO_DEPTH": "4"}, _M_AXI),
    "skid":         ({"AXI_SKID_DEPTH": "4"}, _M_AXI),
    "shared_map":   ({"SHARED_ADDR_MAP": "1"}, _M_AXI),
    "default":      ({}, None),
    "narrow_on":    ({"NARROW_EN": "1"}, None),
}


@pytest.mark.parametrize("cell", list(_CELLS))
def test_gabbro_core_elab_guard(request, cell, tmp_path):
    params, msg = _CELLS[cell]
    _module, repo_root, _tests_dir, _log_dir, _ = get_paths({})
    srcs, incs = get_sources_from_filelist(repo_root=repo_root, filelist_path=_FILELIST)
    args = tmp_path / "lint.f"
    args.write_text("\n".join([f"+incdir+{i}" for i in incs] + srcs))
    cmd = (["verilator", "--lint-only", "-Wno-DECLFILENAME", "-Wno-UNUSEDSIGNAL", "-Wno-UNUSEDPARAM",
            "-Wno-PINCONNECTEMPTY", "+define+USE_ASYNC_RESET", "--top-module", "gabbro_core",
            "-f", str(args)]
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
