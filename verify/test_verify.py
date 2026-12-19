"""Pytest suite for standalone pure-stdlib Zero-Float verifier (verify/)."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tokenize
from typing import Any

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

from checks import (  # noqa: E402
    verify_foundation_and_thm1,
    verify_main_thm2,
    verify_main_thm3,
    verify_main_thm4,
    verify_nonvacuity,
)
from primitives import (  # noqa: E402
    CalDist,
    bin_thresh_br,
    clustered_dist,
    clustered_util,
    corr_pred_2d_closed_primal,
    d_star,
    dec_ladder_dist,
    det_act_mass,
    det_dist,
    ece1,
    ece2_sq,
    frac_div,
    has_dec_ce_bound,
    is_valid_cal_dist,
    manip_gain,
    outcome_mean,
    rev_after,
    rev_before,
    scdl_dyadic,
    scdl_m,
    schervish_vcdl_integral,
    shift_dist,
    skeptical_act_mass,
    skeptical_rel_welfare,
    skeptical_thresholds,
    subset_sum_lam,
    two_step_cal_coupling,
    vcdl_exact,
)
from verify_persuasive_cal import OPEN_BOUNDARIES, run_all_checks  # noqa: E402

ALLOWED_STDLIB_IMPORTS = frozenset(
    {
        "__future__",
        "ast",
        "dataclasses",
        "fractions",
        "io",
        "json",
        "pathlib",
        "subprocess",
        "sys",
        "time",
        "tokenize",
        "typing",
    }
)
LOCAL_MODULES = frozenset({"primitives", "checks", "verify_persuasive_cal"})


def _assert_no_floats(obj: Any, path: str = "$") -> None:
    assert type(obj).__name__ not in {"float", "complex"}, f"Float detected at {path}: {obj!r}"
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_no_floats(v, f"{path}[{idx}]")


def _is_path_join_div(node: ast.BinOp) -> bool:
    if isinstance(node.right, ast.Constant) and isinstance(node.right.value, str):
        return True
    if isinstance(node.left, ast.Name) and node.left.id in {"VERIFY_DIR", "Path"}:
        return True
    return False


@pytest.fixture(scope="module")
def full_report() -> dict[str, Any]:
    return run_all_checks()


def test_01_pure_stdlib_zero_float_ast_hygiene() -> None:
    """Confirm every verify/*.py file uses pure stdlib, zero floats, and zero numeric true-division."""
    py_files = sorted(VERIFY_DIR.glob("*.py"))
    assert len(py_files) == 4
    for fp in py_files:
        src = fp.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(fp))
        imports: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    imports.add(alias.name.split(".")[0])
            elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                imports.add(node.module.split(".")[0])
            elif isinstance(node, ast.Constant):
                assert type(node.value).__name__ not in {"float", "complex"}, f"{fp.name}:L{node.lineno} float literal"
            elif isinstance(node, ast.Name):
                assert node.id not in {"float", "complex", "round"}, f"{fp.name}:L{node.lineno} {node.id}"
            elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                assert _is_path_join_div(node), f"{fp.name}:L{node.lineno} numeric true-division"
            elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
                raise AssertionError(f"{fp.name}:L{node.lineno} /= true-division")
        allowed = ALLOWED_STDLIB_IMPORTS | LOCAL_MODULES | ({"pytest"} if fp.name == "test_verify.py" else set())
        assert imports.issubset(allowed), f"{fp.name} unexpected imports: {sorted(imports - allowed)}"
        with fp.open("rb") as fh:
            for tok in tokenize.tokenize(fh.readline):
                if tok.type == tokenize.NUMBER:
                    assert "." not in tok.string and "e" not in tok.string.lower(), f"{fp.name}:L{tok.start[0]}"


def test_02_foundation_and_main_theorem_1(full_report: dict[str, Any]) -> None:
    """Verify FoundationSpec, hinge-sum identity, DistCal 2-step coupling, 3-way ladder, and sqrt(1-rho)."""
    res = full_report["results"]["foundation_and_thm1"]
    assert res["passed"] is True
    assert res["nv1_d_star_8"] == 3
    assert res["nv1_scdl_8"] == "1/16"
    assert res["nv1_scdl_16"] == "3/32"
    assert res["nv1_scdl"] == "3/32"
    d = shift_dist(8, 6, 3)
    assert is_valid_cal_dist(d)
    assert schervish_vcdl_integral(d) * 2 == ece2_sq(d)
    assert scdl_dyadic(d) == Fraction(3, 32) < Fraction(1, 8)
    cost, valid_c = two_step_cal_coupling(d, 8)
    assert valid_c and cost <= Fraction(1, 16) + ece1(d)


def test_03_main_theorem_2_hierarchy_and_2d_breakdown(full_report: dict[str, Any]) -> None:
    """Verify 4-way ladder separation, Omega(K*eps) welfare loss, 1D pooling, and N=2,d=2 7-term dual."""
    res = full_report["results"]["main_thm2"]
    assert res["passed"] is True
    assert res["nv2_d_star_64"] == 10
    assert res["nv2_dec_gain"] == "16/55"
    assert res["nv2_pi_star_closed"] == "1/4"
    assert res["nv2_pi_strict"] == "1/16"
    d64 = dec_ladder_dist(32, 55)
    assert is_valid_cal_dist(d64) and manip_gain(d64) == Fraction(16, 55) > Fraction(1, 4)
    pi_star, closed_pred = corr_pred_2d_closed_primal(Fraction(1, 3), Fraction(2, 3), Fraction(1, 2))
    assert pi_star == Fraction(1, 4) and closed_pred.pi[1] == Fraction(1, 4)
    for k in (2, 4, 8):
        eps = frac_div(1, 4 * k)
        ck = clustered_dist(k, eps)
        assert is_valid_cal_dist(ck) and outcome_mean(ck) < Fraction(1, 2)
        for a in range(k):
            for b in (False, True):
                val = clustered_util(k, eps, a, b)
                assert Fraction(7, 32) <= val <= Fraction(3, 4)


def test_04_main_theorem_3_skeptical_phase_diagram(full_report: dict[str, Any]) -> None:
    """Verify 3-regime (eps, gamma) phase diagram, 1/tau survival window, cliff, and gamma=1 welfare boundary."""
    res = full_report["results"]["main_thm3"]
    assert res["passed"] is True
    assert res["nv3_eps_hon"] == "1/9"
    assert res["nv3_eps_strat"] == "1/6"
    assert res["nv3_ratio"] == "3/2"
    eh, es = skeptical_thresholds(Fraction(1, 3), Fraction(2, 3), Fraction(1))
    assert eh == Fraction(1, 9) and es == Fraction(1, 6)
    # Boundary gamma = 1: optimal strategic predictor attains R_strat = R_0 (relative welfare = 0)
    d_strat_g1 = CalDist((Fraction(1, 2), Fraction(1, 2)), (Fraction(0), Fraction(1)), (Fraction(0), Fraction(2, 3)))
    assert skeptical_act_mass(d_strat_g1, Fraction(2, 3), Fraction(1, 6), Fraction(1)) == Fraction(1, 2)
    assert skeptical_rel_welfare(d_strat_g1, Fraction(2, 3), Fraction(1, 6), Fraction(1)) == Fraction(0)
    # Interior gamma = 1/2 in (1 - tau, 1): optimal strategic predictor strictly degrades welfare below R_0
    d_strat_int = CalDist(
        (Fraction(3, 8), Fraction(5, 8)),
        (Fraction(0), Fraction(4, 5)),
        (Fraction(0), Fraction(8, 15)),
    )
    assert is_valid_cal_dist(d_strat_int)
    assert outcome_mean(d_strat_int) == Fraction(1, 3)
    assert ece1(d_strat_int) == Fraction(1, 6)
    assert skeptical_act_mass(d_strat_int, Fraction(2, 3), Fraction(1, 6), Fraction(1, 2)) == Fraction(5, 8)
    assert skeptical_rel_welfare(d_strat_int, Fraction(2, 3), Fraction(1, 6), Fraction(1, 2)) == Fraction(-1, 12)


def test_05_main_theorem_4_revelation_lp_and_complexity(full_report: dict[str, Any]) -> None:
    """Verify dyadic SCDL collapse, 4b VCDL/SCDL_{8K} exact Kx and CDL >= Kx, LP-SCDL, and SUBSET-SUM/PARTITION."""
    res = full_report["results"]["main_thm4"]
    assert res["passed"] is True
    assert res["nv4_lp_scdl"] == "1" and res["nv4_lp_ece1_cap"] == "3/4" and res["nv4_rho_opt"] == "0"
    assert res["nv5_trap_scdl4"] == "0" and res["nv5_trap_mass"] == "7/9"
    for k in (2, 3, 5):
        rb, ra = rev_before(k), rev_after(k)
        assert vcdl_exact(ra) == k * vcdl_exact(rb)
        assert scdl_m(ra, 8 * k) == k * scdl_m(rb, 8 * k)
    lam_no = subset_sum_lam((2, 2, 2), 3)
    th_no = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    trap = (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(0))
    assert scdl_m(det_dist(lam_no, th_no, trap), 4) == Fraction(0)
    assert det_act_mass(lam_no, Fraction(1, 2), trap) == Fraction(7, 9)


def test_06_non_vacuity_and_open_boundaries(full_report: dict[str, Any]) -> None:
    """Verify NV1-NV5 cross-check and preservation of all five open boundaries."""
    nv = full_report["results"]["non_vacuity_nv1_nv5"]
    assert nv["passed"] is True and nv["witness_count"] == 5
    assert len(OPEN_BOUNDARIES) == 5
    assert full_report["max_abs_error"] == "0"
    _assert_no_floats(full_report)


def test_07_cli_subprocess_json_float_free() -> None:
    """Run verify_persuasive_cal.py as a standalone script and confirm exit 0 and float-free JSON."""
    proc = subprocess.run(
        [sys.executable, str(VERIFY_DIR / "verify_persuasive_cal.py")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    payload = json.loads(proc.stdout)
    assert payload["status"] == "PASS"
    assert payload["passed"] is True
    assert payload["max_abs_error"] == "0"
    assert payload["suites_passed"] == 5
    _assert_no_floats(payload)
