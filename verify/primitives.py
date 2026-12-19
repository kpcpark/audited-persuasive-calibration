"""Pure-stdlib Zero-Float mathematical primitives & constructions for Audited Persuasive Calibration.

Implements exact rational (int / fractions.Fraction, zero ast.Div, zero float)
calibration distributions, audit metrics (ECE_1, ECE_2^2, VCDL, SCDL_m, SCDL,
DecCE, DistCal 2-step coupling), and canonical constructions matching
PersuasiveCal/Statement.lean 1:1.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Sequence

_Z = Fraction(0)
_ONE = Fraction(1)
_HALF = Fraction(1, 2)


def frac_div(a: Fraction | int, b: Fraction | int) -> Fraction:
    """Exact rational division without using Python's true-division '/' operator."""
    fa, fb = Fraction(a), Fraction(b)
    if fb == _Z:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


@dataclass(frozen=True)
class CalDist:
    """Finite-support calibration distribution {(pi_k, p_k, q_k)} on [0, 1]^2."""

    pi: tuple[Fraction, ...]
    p: tuple[Fraction, ...]
    q: tuple[Fraction, ...]


def is_valid_cal_dist(d: CalDist) -> bool:
    """Check CalDist.Valid: valid PMF, values in [0, 1], injective predictions."""
    r = len(d.pi)
    if r == 0 or len(d.p) != r or len(d.q) != r:
        return False
    if any(w < _Z for w in d.pi) or sum(d.pi, _Z) != _ONE:
        return False
    if any(pk < _Z or pk > _ONE for pk in d.p) or any(qk < _Z or qk > _ONE for qk in d.q):
        return False
    return len(set(d.p)) == r


def outcome_mean(d: CalDist) -> Fraction:
    return sum((pi * q for pi, q in zip(d.pi, d.q)), _Z)


def pred_mean(d: CalDist) -> Fraction:
    return sum((pi * p for pi, p in zip(d.pi, d.p)), _Z)


def manip_gain(d: CalDist) -> Fraction:
    return sum((pi * (p - q) for pi, p, q in zip(d.pi, d.p, d.q)), _Z)


def cal_mass(d: CalDist) -> Fraction:
    return sum((pi for pi, p, q in zip(d.pi, d.p, d.q) if p == q), _Z)


def ece1(d: CalDist) -> Fraction:
    return sum((pi * abs(p - q) for pi, p, q in zip(d.pi, d.p, d.q)), _Z)


def ece2_sq(d: CalDist) -> Fraction:
    return sum((pi * (p - q) * (p - q) for pi, p, q in zip(d.pi, d.p, d.q)), _Z)


def vcdl_at_left(d: CalDist, mu: Fraction) -> Fraction:
    return sum(
        (pi * (max(_Z, q - mu) if p < mu else max(_Z, mu - q)) for pi, p, q in zip(d.pi, d.p, d.q)),
        _Z,
    )


def vcdl_at_right(d: CalDist, mu: Fraction) -> Fraction:
    return sum(
        (pi * (max(_Z, q - mu) if p <= mu else max(_Z, mu - q)) for pi, p, q in zip(d.pi, d.p, d.q)),
        _Z,
    )


def vcdl_exact(d: CalDist) -> Fraction:
    pts = sorted({_Z, _ONE, *d.p, *d.q})
    return max(max(vcdl_at_left(d, mu), vcdl_at_right(d, mu)) for mu in pts)


def schervish_vcdl_integral(d: CalDist) -> Fraction:
    pts = sorted({_Z, _ONE, *d.p, *d.q})
    total = _Z
    for idx in range(len(pts) - 1):
        mid = (pts[idx] + pts[idx + 1]) * _HALF
        total += (pts[idx + 1] - pts[idx]) * vcdl_at_left(d, mid)
    return total


def exp_util(v: Callable[[int, bool], Fraction], action: int, p: Fraction) -> Fraction:
    return (_ONE - p) * v(action, False) + p * v(action, True)


def task_swap_regret(
    d: CalDist,
    v: Callable[[int, bool], Fraction],
    br: Callable[[Fraction], int],
    sigma: Callable[[int], int],
) -> Fraction:
    return sum(
        (pi * (exp_util(v, sigma(br(p)), q) - exp_util(v, br(p), q)) for pi, p, q in zip(d.pi, d.p, d.q)),
        _Z,
    )


def has_dec_ce_bound(d: CalDist, k_actions: int, br: Callable[[Fraction], int], eps: Fraction) -> bool:
    for a in range(k_actions):
        bias = sum((pi * (q - p) for pi, p, q in zip(d.pi, d.p, d.q) if br(p) == a), _Z)
        if abs(bias) > eps:
            return False
    return True


def bin_thresh_br(tau: Fraction) -> Callable[[Fraction], int]:
    return lambda p: 1 if p >= tau else 0


def soft_weight(m: int, p: Fraction, j: int) -> Fraction:
    return max(_Z, _ONE - abs(m * p - Fraction(j)))


def bin_mass(d: CalDist, m: int, j: int) -> Fraction:
    return sum((pi * soft_weight(m, p, j) for pi, p in zip(d.pi, d.p)), _Z)


def bin_outcome_mass(d: CalDist, m: int, j: int) -> Fraction:
    return sum((pi * soft_weight(m, p, j) * q for pi, p, q in zip(d.pi, d.p, d.q)), _Z)


def soft_binned_dist(d: CalDist, m: int) -> CalDist:
    pis = tuple(bin_mass(d, m, j) for j in range(m + 1))
    ps = tuple(Fraction(j, m) for j in range(m + 1))
    qs = tuple(_Z if pis[j] == _Z else frac_div(bin_outcome_mass(d, m, j), pis[j]) for j in range(m + 1))
    return CalDist(pis, ps, qs)


def bin_ece1(d: CalDist, m: int) -> Fraction:
    total = sum(
        (abs(m * bin_outcome_mass(d, m, j) - j * bin_mass(d, m, j)) for j in range(m + 1)),
        _Z,
    )
    return Fraction(1, m) * total


def bin_cal_mass(d: CalDist, m: int) -> Fraction:
    return sum(
        (bin_mass(d, m, j) for j in range(m + 1) if m * bin_outcome_mass(d, m, j) == j * bin_mass(d, m, j)),
        _Z,
    )


def scfdl(d: CalDist, m: int, i: int) -> Fraction:
    total = _Z
    for j in range(m + 1):
        bm, bq = bin_mass(d, m, j), bin_outcome_mass(d, m, j)
        total += max(_Z, m * bq - (i + 1) * bm) if j <= i else max(_Z, i * bm - m * bq)
    return Fraction(1, m) * total


def scdl_m(d: CalDist, m: int) -> Fraction:
    return max(scfdl(d, m, i) for i in range(m + 1))


def scdl_dyadic(d: CalDist, max_k: int = 10) -> Fraction:
    best: Fraction | None = None
    for k in range(1, max_k + 1):
        m = 1 << k
        val = scdl_m(d, m)
        inv_m = Fraction(1, m)
        cand = max(val, inv_m)
        best = cand if best is None else min(best, cand)
        if val >= inv_m:
            return best
    assert best is not None
    return best


def phi_m(m: int, j: int, q: Fraction) -> Fraction:
    total = _Z
    for i in range(m):
        total += max(_Z, q - Fraction(i + 1, m)) if j <= i else max(_Z, Fraction(i, m) - q)
    return Fraction(1, m) * total


def phi_weighted(m: int, j: int, pi_val: Fraction, q_mass: Fraction) -> Fraction:
    total = _Z
    for i in range(m):
        total += max(_Z, m * q_mass - (i + 1) * pi_val) if j <= i else max(_Z, i * pi_val - m * q_mass)
    return Fraction(1, m * m) * total


def two_step_cal_coupling(d: CalDist, m: int) -> tuple[Fraction, bool]:
    """Explicit 2-step finite calibrated coupling p -> tau_m(p) -> q_j for DistCal."""
    r, s = len(d.pi), m + 1
    dm = soft_binned_dist(d, m)
    j1 = [[d.pi[k] * soft_weight(m, d.p[k], l) * d.q[k] for l in range(s)] for k in range(r)]
    j0 = [[d.pi[k] * soft_weight(m, d.p[k], l) * (_ONE - d.q[k]) for l in range(s)] for k in range(r)]
    p_prime = dm.q
    valid = (
        all(j1[k][l] >= _Z and j0[k][l] >= _Z for k in range(r) for l in range(s))
        and all(_Z <= pp <= _ONE for pp in p_prime)
        and all(sum(j1[k], _Z) == d.pi[k] * d.q[k] for k in range(r))
        and all(sum(j0[k], _Z) == d.pi[k] * (_ONE - d.q[k]) for k in range(r))
        and all(
            sum((j1[k][l] for k in range(r)), _Z)
            == sum((j1[k][l] + j0[k][l] for k in range(r)), _Z) * p_prime[l]
            for l in range(s)
        )
    )
    cost = sum(
        ((j1[k][l] + j0[k][l]) * abs(d.p[k] - p_prime[l]) for k in range(r) for l in range(s)),
        _Z,
    )
    return cost, valid


def grid_quad_util(m: int, a: int, b: bool) -> Fraction:
    diff = Fraction(a, m) - (_ONE if b else _Z)
    return _ONE - diff * diff


def shift_dist(m: int, length: int, d_step: int) -> CalDist:
    return CalDist(
        tuple(Fraction(1, length) for _ in range(length)),
        tuple(Fraction(r + d_step, m) for r in range(length)),
        tuple(Fraction(r, m) for r in range(length)),
    )


def d_star(m: int) -> int:
    return max(d for d in range((m + 2) // 2 + 1) if d * (d - 1) <= 2 * (m - d + 1))


def dec_ladder_dist(h: int, length: int) -> CalDist:
    return CalDist(
        tuple(Fraction(2, length) if h + k < length else Fraction(1, length) for k in range(h)),
        tuple(Fraction(h + k, 2 * h) for k in range(h)),
        tuple(Fraction(2 * k + h, 4 * h) if h + k < length else Fraction(k, 2 * h) for k in range(h)),
    )


def clustered_slope(k: int, a: int) -> Fraction:
    return _Z if a == 0 else Fraction(1, 4) + Fraction(a, 4 * k)


def clustered_intercept(k: int, eps: Fraction, a: int) -> Fraction:
    if a == 0:
        return _HALF
    return Fraction(3, 8) - Fraction(a, 8 * k) - Fraction(a * (a - 1), 32 * k) * eps


def clustered_util(k: int, eps: Fraction, a: int, b: bool) -> Fraction:
    return clustered_intercept(k, eps, a) + (clustered_slope(k, a) if b else _Z)


def clustered_dist(k: int, eps: Fraction) -> CalDist:
    pis = tuple(Fraction(1, k) for _ in range(k))
    ps = tuple(_Z if a == 0 else _HALF + Fraction(2 * (a - 1) + 1, 8) * eps for a in range(k))
    qs = tuple(_Z if a == 0 else ps[a] - k * eps for a in range(k))
    return CalDist(pis, ps, qs)


@dataclass(frozen=True)
class CorrPred2D:
    """Finite-support 2D correlated predictor on (1 - theta_bar) d_(0,0) + theta_bar d_(1,1)."""

    pi: tuple[Fraction, ...]
    p1: tuple[Fraction, ...]
    p2: tuple[Fraction, ...]
    q: tuple[Fraction, ...]
    a1: tuple[bool, ...]
    a2: tuple[bool, ...]


def mk_cell_pred_2d(
    pi00: Fraction, pi01: Fraction, pi10: Fraction, pi11: Fraction,
    q00: Fraction, q01: Fraction, q10: Fraction, q11: Fraction,
    c1: Fraction, c2: Fraction,
) -> CorrPred2D:
    return CorrPred2D(
        pi=(pi00, pi01, pi10, pi11),
        p1=(frac_div(q00 - c1, pi00), frac_div(q01 + c1, pi01), frac_div(q10 + c1, pi10), frac_div(q11 - c1, pi11)),
        p2=(frac_div(q00 - c2, pi00), frac_div(q01 + c2, pi01), frac_div(q10 + c2, pi10), frac_div(q11 - c2, pi11)),
        q=(frac_div(q00, pi00), frac_div(q01, pi01), frac_div(q10, pi10), frac_div(q11, pi11)),
        a1=(False, False, True, True),
        a2=(False, True, False, True),
    )


def corr_pred_2d_closed_primal(tau1: Fraction, tau2: Fraction, theta_bar: Fraction) -> tuple[Fraction, CorrPred2D]:
    b1 = frac_div(tau1 * (_ONE - theta_bar), (_ONE - tau1) * (tau1 + tau2))
    b2 = frac_div((_ONE - tau2) * theta_bar, tau2 * (Fraction(2) - tau1 - tau2))
    if b1 <= b2:
        pi00 = frac_div(tau2 - tau1, tau1) * b1
        pi11 = frac_div(theta_bar - tau1, _ONE - tau1)
        c1 = -(tau2 - tau1) * b1
        return b1, mk_cell_pred_2d(pi00, b1, b1, pi11, _Z, tau2 * b1, tau2 * b1, pi11 + c1, c1, _Z)
    pi00 = frac_div(tau2 - theta_bar, tau2)
    pi11 = frac_div(tau2 - tau1, _ONE - tau2) * b2
    c1 = -(tau2 - tau1) * b2
    return b2, mk_cell_pred_2d(pi00, b2, b2, pi11, _Z, tau2 * b2, tau2 * b2, tau2 * pi11, c1, _Z)


def mix_corr_pred_2d(t: Fraction, p: CorrPred2D, q: CorrPred2D) -> CorrPred2D:
    pis = tuple((_ONE - t) * p.pi[k] + t * q.pi[k] for k in range(4))
    p1s = tuple(frac_div((_ONE - t) * p.pi[k] * p.p1[k] + t * q.pi[k] * q.p1[k], pis[k]) for k in range(4))
    p2s = tuple(frac_div((_ONE - t) * p.pi[k] * p.p2[k] + t * q.pi[k] * q.p2[k], pis[k]) for k in range(4))
    qs = tuple(frac_div((_ONE - t) * p.pi[k] * p.q[k] + t * q.pi[k] * q.q[k], pis[k]) for k in range(4))
    return CorrPred2D(pis, p1s, p2s, qs, p.a1, p.a2)


def verify_corr_pred_2d(pred: CorrPred2D, tau1: Fraction, tau2: Fraction, theta_bar: Fraction) -> dict[str, Any]:
    r = len(pred.pi)
    closed = (
        all(w >= _Z for w in pred.pi)
        and sum(pred.pi, _Z) == _ONE
        and all(_Z <= x <= _ONE for x in (*pred.p1, *pred.p2, *pred.q))
        and sum((pred.pi[k] * pred.q[k] for k in range(r)), _Z) == theta_bar
        and all((pred.p1[k] <= tau1 if not pred.a1[k] else tau1 <= pred.p1[k]) for k in range(r))
        and all((pred.p2[k] <= tau2 if not pred.a2[k] else tau2 <= pred.p2[k]) for k in range(r))
    )
    strict = closed and all(
        (pred.p1[k] < tau1 if not pred.a1[k] else tau1 < pred.p1[k])
        and (pred.p2[k] < tau2 if not pred.a2[k] else tau2 < pred.p2[k])
        for k in range(r)
    )
    dec_zero = all(
        sum((pred.pi[k] * (pred.q[k] - p_col[k]) for k in range(r) if a_col[k] is b), _Z) == _Z
        for a_col in (pred.a1, pred.a2)
        for p_col in (pred.p1, pred.p2)
        for b in (False, True)
    )

    def _cell(b1: bool, b2: bool, vals: Sequence[Fraction]) -> Fraction:
        return sum((vals[k] for k in range(r) if pred.a1[k] is b1 and pred.a2[k] is b2), _Z)

    pi00, pi01 = _cell(False, False, pred.pi), _cell(False, True, pred.pi)
    pi10, pi11 = _cell(True, False, pred.pi), _cell(True, True, pred.pi)
    pp1 = tuple(pred.pi[k] * pred.p1[k] for k in range(r))
    pp2 = tuple(pred.pi[k] * pred.p2[k] for k in range(r))
    s1, s2 = tau1 * pi00 - _cell(False, False, pp1), _cell(False, False, pp2)
    s3, s4 = tau1 * pi01 - _cell(False, True, pp1), _cell(False, True, pp2) - tau2 * pi01
    s5, s6 = _cell(True, False, pp1) - tau1 * pi10, tau2 * pi10 - _cell(True, False, pp2)
    s7, s8 = pi11 - _cell(True, True, pp1), _cell(True, True, pp2) - tau2 * pi11
    lhs1 = (tau2 - tau1) * (tau1 * (_ONE - theta_bar) - pi01 * (_ONE - tau1) * (tau1 + tau2))
    rhs1 = (
        (tau2 - tau1) * s1 + (_ONE - tau1) * (tau2 - tau1) * s2 + (tau2 - tau1 * tau1) * s3
        + tau2 * (_ONE - tau1) * s4 + tau1 * (_ONE - tau2) * s5
        + tau1 * (_ONE - tau1) * s6 + tau1 * (tau2 - tau1) * s7
    )
    lhs2 = (tau2 - tau1) * ((_ONE - tau2) * theta_bar - pi01 * tau2 * (Fraction(2) - tau1 - tau2))
    rhs2 = (
        (_ONE - tau2) * (tau2 - tau1) * s2 + tau2 * (_ONE - tau1) * s3
        + (2 * tau2 - tau1 - tau2 * tau2) * s4 + tau2 * (_ONE - tau2) * s5
        + tau1 * (_ONE - tau2) * s6 + tau2 * (tau2 - tau1) * s7 + (tau2 - tau1) * s8
    )
    slacks = (s1, s2, s3, s4, s5, s6, s7, s8)
    return {
        "valid_closed": closed, "valid_strict": strict, "dec_zero": dec_zero, "mass01": pi01,
        "dual1_exact": lhs1 == rhs1, "dual2_exact": lhs2 == rhs2,
        "slacks_nonneg": all(sv >= _Z for sv in slacks),
        "cs_collision": (s3 == _Z and s4 == _Z and s5 == _Z and s6 == _Z and pi01 > _Z and pi10 == pi01),
    }


def is_skeptical_active(tau: Fraction, eps: Fraction, gamma: Fraction, p: Fraction, pi_val: Fraction) -> bool:
    return pi_val > _Z and tau * pi_val <= (_ONE - gamma) * p * pi_val + gamma * max(_Z, p * pi_val - eps)


def skeptical_act_mass(d: CalDist, tau: Fraction, eps: Fraction, gamma: Fraction) -> Fraction:
    return sum((pi for pi, p in zip(d.pi, d.p) if is_skeptical_active(tau, eps, gamma, p, pi)), _Z)


def skeptical_rel_welfare(d: CalDist, tau: Fraction, eps: Fraction, gamma: Fraction) -> Fraction:
    return sum((pi * (q - tau) for pi, p, q in zip(d.pi, d.p, d.q) if is_skeptical_active(tau, eps, gamma, p, pi)), _Z)


def skeptical_thresholds(theta_bar: Fraction, tau: Fraction, gamma: Fraction) -> tuple[Fraction, Fraction]:
    eps_hon = frac_div((_ONE - tau) * theta_bar, gamma)
    eps_strat = min(frac_div(_ONE - tau, gamma), frac_div((_ONE - tau) * theta_bar, gamma + tau - _ONE))
    return eps_hon, eps_strat


def rev_before(k: int) -> CalDist:
    return CalDist(
        tuple(Fraction(1, k) for _ in range(k)),
        tuple(Fraction(1, 4) + Fraction(2 * r + 1, 4 * k) for r in range(k)),
        tuple(Fraction(1, 4) + Fraction(r, 2 * k) for r in range(k)),
    )


def rev_after(k: int) -> CalDist:
    return CalDist((_ONE,), (_HALF,), (_HALF - Fraction(1, 4 * k),))


def grid_channel_dist(theta: Sequence[Fraction], x: Sequence[Sequence[Fraction]]) -> CalDist:
    n, m = len(theta), len(x[0]) - 1
    pis = tuple(sum((x[e][j] for e in range(n)), _Z) for j in range(m + 1))
    ps = tuple(Fraction(j, m) for j in range(m + 1))
    qs = tuple(
        _Z if pis[j] == _Z else frac_div(sum((x[e][j] * theta[e] for e in range(n)), _Z), pis[j])
        for j in range(m + 1)
    )
    return CalDist(pis, ps, qs)


def is_lp_scdl_primal_feasible(
    lam: Sequence[Fraction], theta: Sequence[Fraction], eps: Fraction,
    x: Sequence[Sequence[Fraction]], s: Sequence[Sequence[Fraction]],
) -> bool:
    n, m = len(lam), len(s)
    x_neg = any(x[e][j] < _Z for e in range(n) for j in range(m + 1))
    s_neg = any(s[i][j] < _Z for i in range(m) for j in range(m + 1))
    if x_neg or s_neg:
        return False
    if any(sum(x[e], _Z) != lam[e] for e in range(n)) or any(sum(s[i], _Z) > eps for i in range(m)):
        return False
    for i in range(m):
        for j in range(m + 1):
            lhs = sum(
                (x[e][j] * ((m * theta[e] - (i + 1)) if j <= i else (i - m * theta[e])) for e in range(n)),
                _Z,
            )
            if lhs > m * s[i][j]:
                return False
    return True


def lp_scdl_obj(u: Sequence[Fraction], x: Sequence[Sequence[Fraction]]) -> Fraction:
    return sum((u[j] * x[e][j] for e in range(len(x)) for j in range(len(u))), _Z)


def is_lp_scdl_dual_feasible(
    theta: Sequence[Fraction], u: Sequence[Fraction], psi: Sequence[Fraction],
    alpha: Sequence[Fraction], beta: Sequence[Sequence[Fraction]],
) -> bool:
    n, m = len(theta), len(alpha)
    bad_b = any(beta[i][j] < _Z or beta[i][j] > alpha[i] for i in range(m) for j in range(m + 1))
    if any(a < _Z for a in alpha) or bad_b:
        return False
    for e in range(n):
        for j in range(m + 1):
            pen = sum(
                (beta[i][j] * ((m * theta[e] - (i + 1)) if j <= i else (i - m * theta[e])) for i in range(m)),
                _Z,
            )
            if m * u[j] > m * psi[e] + pen:
                return False
    return True


def lp_scdl_dual_obj(
    lam: Sequence[Fraction], eps: Fraction, psi: Sequence[Fraction], alpha: Sequence[Fraction]
) -> Fraction:
    return sum((lam[e] * psi[e] for e in range(len(lam))), _Z) + eps * sum(alpha, _Z)


def det_dist(lam: Sequence[Fraction], theta: Sequence[Fraction], pred: Sequence[Fraction]) -> CalDist:
    pts = sorted(set(pred))
    pis = tuple(sum((lam[i] for i, p in enumerate(pred) if p == pv), _Z) for pv in pts)
    qs = tuple(
        frac_div(sum((lam[i] * theta[i] for i, p in enumerate(pred) if p == pv), _Z), pis[idx])
        for idx, pv in enumerate(pts)
    )
    return CalDist(pis, tuple(pts), qs)


def det_act_mass(lam: Sequence[Fraction], tau: Fraction, pred: Sequence[Fraction]) -> Fraction:
    return sum((lam[i] for i, p in enumerate(pred) if p >= tau), _Z)


def subset_sum_lam(w: Sequence[int], target: int) -> tuple[Fraction, ...]:
    total = sum(w) + target
    return (Fraction(target, total),) + tuple(Fraction(wi, total) for wi in w)


def part_lam(w: Sequence[int], target: int, c: int, eps: Fraction) -> tuple[Fraction, ...]:
    return (_ONE - 2 * c * eps,) + tuple(c * eps * Fraction(wi, target) for wi in w)
