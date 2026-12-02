"""Validation test configuration for pytest -- basalt-wb-l2/dv/tests.

Delegates coverage/log boilerplate to cov_utils.conftest_base, the same
shared base used by val/ and the other project areas.
"""

import os
import sys

_TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
_REPO_ROOT = os.path.abspath(os.path.join(_TESTS_DIR, '../../../../../..'))
AREA = 'basalt'
sys.path.insert(0, os.path.join(_REPO_ROOT, 'bin'))
sys.path.insert(0, _REPO_ROOT)
sys.path.insert(0, os.path.join(_TESTS_DIR, os.pardir, 'tbclasses'))
sys.path.insert(0, _TESTS_DIR)

import pytest  # noqa: E402
from cov_utils.conftest_base import configure, sessionfinish, ignore_collect  # noqa: E402
from cov_utils.conftest_coverage import get_coverage_compile_args  # noqa: E402,F401

LOG_BASENAME = 'pytest_run.log'
MARKERS = ('coverage: Tests that collect coverage data',)


def pytest_configure(config):
    configure(config, __file__, LOG_BASENAME, markers=MARKERS)


@pytest.hookimpl(trylast=True)
def pytest_sessionfinish(session, exitstatus):
    sessionfinish(__file__, AREA)


def pytest_ignore_collect(collection_path, config):
    return ignore_collect(collection_path)
