"""Standalone pure-stdlib Zero-Float exact verifier for Audited Persuasive Calibration.

Verifies every mathematical construction, inequality, dual identity, phase-diagram
regime, LP-SCDL primal-dual witness, deterministic SUBSET-SUM / PARTITION reduction,
and constructive non-vacuity witness (NV1-NV5) matching PersuasiveCal/Statement.lean
using 100% Python 3.10+ standard library only under exact rational arithmetic
(fractions.Fraction and arbitrary-precision integers; zero float literals, zero
true-division '/' operators, max_abs_error = "0").
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import time
from typing import Any

if __package__:
    from .checks import (
        verify_foundation_and_thm1,
        verify_main_thm2,
        verify_main_thm3,
        verify_main_thm4,
        verify_nonvacuity,
    )
else:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from checks import (  # type: ignore[import-not-found,no-redef]
        verify_foundation_and_thm1,
        verify_main_thm2,
        verify_main_thm3,
        verify_main_thm4,
        verify_nonvacuity,
    )

OPEN_BOUNDARIES: tuple[str, ...] = (
    "Continuous or uncountable state and prediction spaces with infinite-dimensional measure-theoretic optimal transport under CDL and SCDL.",
    "Multi-class or high-dimensional (d >= 2) generalizations of SCDL and CDL beyond binary outcomes.",
    "Exact polynomial-time computability of optimal unrounded (m = infinity, exact CDL) persuasive calibration for general n-event, K-action instances.",
    "Finite-sample empirical estimation and online adversarial sequential persuasion under SCDL audits.",
    "General K >= 3-action multi-message games with gamma-Hurwicz skeptical receivers and global prior-aware ambiguity sets.",
)


def run_all_checks() -> dict[str, Any]:
    """Execute all five exact Zero-Float verification suites and return a float-free report."""
    t0 = time.perf_counter_ns()
    thm1 = verify_foundation_and_thm1()
    thm2 = verify_main_thm2()
    thm3 = verify_main_thm3()
    thm4 = verify_main_thm4()
    nv = verify_nonvacuity(thm1, thm2, thm3, thm4)
    elapsed_ms = (time.perf_counter_ns() - t0) // 1_000_000
    all_ok = all(
        bool(section.get("passed"))
        for section in (thm1, thm2, thm3, thm4, nv)
    )
    return {
        "status": "PASS" if all_ok else "FAIL",
        "passed": all_ok,
        "max_abs_error": "0",
        "dependencies": "pure-stdlib",
        "suites_passed": 5 if all_ok else 0,
        "suites_total": 5,
        "wall_time_ms": elapsed_ms,
        "open_boundaries": list(OPEN_BOUNDARIES),
        "results": {
            "foundation_and_thm1": thm1,
            "main_thm2": thm2,
            "main_thm3": thm3,
            "main_thm4": thm4,
            "non_vacuity_nv1_nv5": nv,
        },
    }


def main() -> int:
    report = run_all_checks()
    print(json.dumps(report, indent=2))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
