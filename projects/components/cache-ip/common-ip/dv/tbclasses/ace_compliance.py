# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""ACE compliance verdicts that cannot pass on a checker nobody fed.

The framework's ``statistics.checks_performed`` counts violations plus
``check_snoop_not_to_requester`` calls only, so it reads 0 on a clean run of a
snoop-slave TB and cannot be the arming count. The count is kept here.
"""
from CocoTBFramework.components.ace.ace_compliance_checker import ACEComplianceChecker


class CountedACEChecker(ACEComplianceChecker):
    """ACEComplianceChecker that counts the CRRESPs it actually judged."""

    def __init__(self, log=None):
        super().__init__(log=log)
        self.crresp_checks = 0

    def check_crresp_validity(self, *args, **kwargs):
        self.crresp_checks += 1
        return super().check_crresp_validity(*args, **kwargs)

    def get_compliance_report(self):
        rep = super().get_compliance_report()
        rep['statistics']['crresp_checks'] = self.crresp_checks
        return rep


def score_ace_compliance(score, checker, label=''):
    """Score a checker through ``score(what, got, exp)``; returns its report."""
    rep = checker.get_compliance_report()
    tag = f"ACE compliance{f' ({label})' if label else ''}"
    score(f"{tag}: checker armed (CRRESP checks > 0)", checker.crresp_checks > 0, True)
    if checker.log:
        checker.log.info(f"{tag}: {checker.crresp_checks} CRRESP checks, "
                         f"{rep['total_violations']} violations")
    score(f"{tag}: violations", rep['total_violations'], 0)
    return rep


def unfed_checker_is_rejected():
    """Negative control: a checker nobody fed must not score clean."""
    failed = []
    score_ace_compliance(lambda what, got, exp: failed.append(what) if got != exp else None,
                         CountedACEChecker())
    return len(failed) == 1
