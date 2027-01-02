"""bin/cov_utils/merge_testlevel_coverage.py: report and JSON for an area with
no protocol coverage (riscv-ip audit, 2026-12-30: 'Tests: 0' beside 69 merged
runs, and 'Protocol 0.0% FAIL' beside 'All protocol points hit')."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cov_utils"))

from merge_testlevel_coverage import finalize, render_report  # noqa: E402

LINES = {"a.sv": (9, 10), "b.sv": (5, 5)}


def _protocol(tests=(), groups=None):
    return {"test_count": len(tests), "tests": list(tests), "groups": groups or {},
            "overall_protocol_pct": 0.0}


def test_no_protocol_points_is_not_a_failure():
    text = render_report("x", finalize(_protocol(), LINES, 93.3, 15), 15)
    assert "| Protocol (functional) | -- | 80% | N/A |" in text
    assert "No protocol coverage points are defined" in text
    assert "All protocol points hit" not in text


def test_test_count_covers_runs_without_protocol_summaries():
    data = finalize(_protocol(), LINES, 93.3, 15)
    assert data["test_count"] == 15
    assert "**Tests:** 15" in render_report("x", data, 15)


def test_json_carries_what_the_unified_report_reads():
    data = finalize(_protocol(), LINES, 93.3, 15)
    assert data["code_coverage"]["line"] == {"covered": 14, "total": 15}
    assert data["protocol_groups"] == {}


def test_protocol_points_are_still_scored():
    groups = {"g": {"points": {"p": {"hits": 0, "goal": 1}}, "covered": 0,
                    "total": 1, "coverage_pct": 0.0}}
    tests = [{"name": "t", "level": ".", "protocol_pct": 0.0}]
    text = render_report("x", finalize(_protocol(tests, groups), LINES, 93.3, 1), 1)
    assert "| Protocol (functional) | 0.0% | 80% | FAIL |" in text
    assert "- **g**: p" in text
