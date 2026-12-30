"""diorite macro-level test conftest.

Puts this component's dv/ (for `tbclasses.*`) and the repo's bin/ (for
`TBClasses.*`) on sys.path, as the sibling macro suites do, and keeps
collection out of logs/ and local_sim_build/. It does not set TEST_LEVEL: the
level comes from REG_LEVEL through the area Makefile.
"""

import os
import subprocess
import sys


def _ensure_path(p):
    p = os.path.abspath(p)
    if p in sys.path:
        sys.path.remove(p)
    sys.path.insert(0, p)


def pytest_configure(config):
    _ensure_path(os.path.join(os.path.dirname(__file__), "..", ".."))
    try:
        repo_root = subprocess.check_output(
            ["git", "rev-parse", "--show-toplevel"],
            cwd=os.path.dirname(__file__),
        ).decode().strip()
        _ensure_path(os.path.join(repo_root, "bin"))
    except (OSError, subprocess.CalledProcessError):
        pass
    os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), "logs"), exist_ok=True)


def pytest_ignore_collect(collection_path, config):
    path_str = str(collection_path)
    return "logs" in path_str or "local_sim_build" in path_str
