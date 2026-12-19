"""Pure-stdlib Zero-Float theorem & witness verification suites for Audited Persuasive Calibration.

Implements independent exact rational verification suites covering FoundationSpec,
Main Theorems 1-4, and Non-Vacuity Witnesses NV1-NV5 using primitives from
``primitives.py`` (zero float literals, zero ast.Div, zero external deps).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

if __package__:
    from .primitives import (
        CalDist,
        bin_cal_mass,
        bin_ece1,
        bin_mass,
        bin_outcome_mass,
        bin_thresh_br,
        cal_mass,
        clustered_dist,
        clustered_util,
        corr_pred_2d_closed_primal,
        d_star,
        dec_ladder_dist,
        det_act_mass,
        det_dist,
        ece1,
        ece2_sq,
        exp_util,
        frac_div,
        grid_channel_dist,
        grid_quad_util,
        has_dec_ce_bound,
        is_lp_scdl_dual_feasible,
        is_lp_scdl_primal_feasible,
        is_valid_cal_dist,
        lp_scdl_dual_obj,
        lp_scdl_obj,
        manip_gain,
        mix_corr_pred_2d,
        mk_cell_pred_2d,
        outcome_mean,
        part_lam,
        phi_m,
        phi_weighted,
        pred_mean,
        rev_after,
        rev_before,
        scdl_dyadic,
        scdl_m,
        scfdl,
        schervish_vcdl_integral,
        shift_dist,
        skeptical_act_mass,
        skeptical_rel_welfare,
        skeptical_thresholds,
        soft_binned_dist,
        subset_sum_lam,
        task_swap_regret,
        two_step_cal_coupling,
        vcdl_at_left,
        vcdl_exact,
        verify_corr_pred_2d,
    )
else:
    from primitives import (  # type: ignore[import-not-found,no-redef]
        CalDist,
        bin_cal_mass,
        bin_ece1,
        bin_mass,
        bin_outcome_mass,
        bin_thresh_br,
        cal_mass,
        clustered_dist,
        clustered_util,
        corr_pred_2d_closed_primal,
        d_star,
        dec_ladder_dist,
        det_act_mass,
        det_dist,
        ece1,
        ece2_sq,
        exp_util,
        frac_div,
        grid_channel_dist,
        grid_quad_util,
        has_dec_ce_bound,
        is_lp_scdl_dual_feasible,
        is_lp_scdl_primal_feasible,
        is_valid_cal_dist,
        lp_scdl_dual_obj,
        lp_scdl_obj,
        manip_gain,
        mix_corr_pred_2d,
        mk_cell_pred_2d,
        outcome_mean,
        part_lam,
        phi_m,
        phi_weighted,
        pred_mean,
        rev_after,
        rev_before,
        scdl_dyadic,
        scdl_m,
        scfdl,
        schervish_vcdl_integral,
        shift_dist,
        skeptical_act_mass,
        skeptical_rel_welfare,
        skeptical_thresholds,
        soft_binned_dist,
        subset_sum_lam,
        task_swap_regret,
        two_step_cal_coupling,
        vcdl_at_left,
        vcdl_exact,
        verify_corr_pred_2d,
    )

_Z = Fraction(0)
_ONE = Fraction(1)
_HALF = Fraction(1, 2)


def verify_foundation_and_thm1() -> dict[str, Any]:
    """Verify FoundationSpec (F1-F5) & Main Thm 1 (hinge-sum, DistCal, uniform shift, NV1, sqrt(1-rho))."""
    d_mix = CalDist(
        (Fraction(1, 3), _HALF, Fraction(1, 6)),
        (Fraction(1, 5), _HALF, Fraction(4, 5)),
        (Fraction(2, 5), _HALF, Fraction(3, 10)),
    )
    d_two = CalDist((Fraction(1, 3), Fraction(2, 3)), (Fraction(1, 4), Fraction(3, 4)), (_HALF, Fraction(1, 4)))
    dists = (d_mix, d_two, shift_dist(8, 6, 3), shift_dist(8, 8, 1))
    hinge_checks = 0
    for d in dists:
        assert is_valid_cal_dist(d)
        assert schervish_vcdl_integral(d) == ece2_sq(d) * _HALF
        assert ece1(d) * ece1(d) <= ece2_sq(d) <= 2 * vcdl_exact(d)
        assert ece1(d) * ece1(d) <= 2 * (_ONE - cal_mass(d)) * vcdl_exact(d)
        for m in (2, 4, 8):
            assert scfdl(d, m, m) == _Z and scdl_m(d, m) <= scdl_m(d, 2 * m) and scdl_m(d, m) <= vcdl_exact(d)
            dm = soft_binned_dist(d, m)
            assert is_valid_cal_dist(dm) and vcdl_exact(dm) <= scdl_m(d, m) + Fraction(1, m)
            lhs_h = Fraction(1, m) * sum((scfdl(d, m, i) for i in range(m)), _Z)
            rhs_h = sum((phi_weighted(m, j, bin_mass(d, m, j), bin_outcome_mass(d, m, j)) for j in range(m + 1)), _Z)
            assert lhs_h == rhs_h
            for j in range(m + 1):
                for q in (_Z, Fraction(1, 4), _HALF, Fraction(3, 4), _ONE):
                    pm_val = phi_m(m, j, q)
                    lo_in = max(_Z, abs(q - Fraction(j, m)) - Fraction(1, m))
                    assert lo_in * lo_in * _HALF <= pm_val <= (q - Fraction(j, m)) * (q - Fraction(j, m)) * _HALF
            be, bcm, sc = bin_ece1(d, m), bin_cal_mass(d, m), scdl_m(d, m)
            assert max(_Z, m * be - _ONE) ** 2 <= 2 * m * m * sc
            assert max(_Z, m * be - (_ONE - bcm)) ** 2 <= 2 * m * m * (_ONE - bcm) * sc
            cost, ok_c = two_step_cal_coupling(d, m)
            assert ok_c and cost <= Fraction(1, 2 * m) + be
            assert max(_Z, 2 * m * cost - 3) ** 2 <= 8 * m * m * sc
            hinge_checks += 1
    assert hinge_checks == 12
    sc_mix = scdl_dyadic(d_mix)
    c_mix, ok_mix = two_step_cal_coupling(d_mix, 8)
    assert ok_mix and max(_Z, c_mix - Fraction(3, 2) * sc_mix) ** 2 <= 2 * sc_mix
    # F2 factor-2 witness at 1/2 & F4 KG11 binary persuasion witness
    v_half = lambda a, b: (_ONE if b else _Z) if a == 1 else (_Z if b else _ONE)
    assert task_swap_regret(d_two, v_half, bin_thresh_br(_HALF), lambda _: 0) == 2 * vcdl_at_left(d_two, _HALF)
    d_kg = CalDist((Fraction(1, 4), Fraction(3, 4)), (_Z, Fraction(2, 3)), (_Z, Fraction(4, 9)))
    assert is_valid_cal_dist(d_kg) and outcome_mean(d_kg) == Fraction(1, 3) and ece1(d_kg) == Fraction(1, 6)
    # 1(b) domain-guarded uniform shifts & dead zone
    shift_checks = 0
    for m, d_step in ((8, 1), (8, 3), (8, 5), (8, 6), (16, 4)):
        length = m - d_step + 1
        ds = shift_dist(m, length, d_step)
        dm = soft_binned_dist(ds, m)
        assert is_valid_cal_dist(ds) and scdl_m(dm, m) == scdl_m(ds, m) and manip_gain(dm) == manip_gain(ds)
        assert manip_gain(ds) == Fraction(d_step, m) and ece1(ds) == Fraction(d_step, m)
        if 2 * d_step <= m + 1:
            assert 2 * m * length * vcdl_exact(ds) == d_step * (d_step + 1)
        else:
            assert 2 * m * vcdl_exact(ds) == 3 * d_step - m
        if 2 * d_step <= m + 2:
            assert 2 * m * length * scdl_m(ds, m) == d_step * (d_step - 1)
        shift_checks += 1
    assert scdl_m(shift_dist(8, 8, 1), 8) == _Z and manip_gain(shift_dist(8, 8, 1)) == Fraction(1, 8)
    # NV1 & strict 3-way separation for m in (8, 16, 32, 64)
    for m in (8, 16, 32, 64):
        ds_val = d_star(m)
        length = m - ds_val + 1
        d1, d2, d_opt = shift_dist(m, length, 1), shift_dist(m, length, 2), shift_dist(m, length, ds_val)
        assert outcome_mean(d1) == outcome_mean(d2) == outcome_mean(d_opt)
        assert ece1(d1) == Fraction(1, m) and 2 * vcdl_exact(d2) <= Fraction(1, m)
        assert scdl_m(d_opt, m) <= Fraction(1, m)
        assert Fraction(1, m) < Fraction(2, m) and Fraction(2, m) ** 2 < Fraction(1, m) < Fraction(ds_val, m) ** 2
    assert all(_Z <= grid_quad_util(8, a, b) <= _ONE for a in range(9) for b in (False, True))
    v_q8 = lambda aa, bb: grid_quad_util(8, aa, bb)
    assert all(max(range(9), key=lambda a, _j=j: exp_util(v_q8, a, Fraction(_j, 8))) == j for j in range(9))
    nv1_d = shift_dist(8, 6, 3)
    nv1_s8, nv1_s16, nv1_scdl = scdl_m(nv1_d, 8), scdl_m(nv1_d, 16), scdl_dyadic(nv1_d)
    assert d_star(8) == 3 and nv1_s8 == Fraction(1, 16) and nv1_s16 == Fraction(3, 32)
    assert nv1_scdl == Fraction(3, 32) < Fraction(1, 8)
    return {
        "passed": True, "hinge_checks": hinge_checks, "shift_checks": shift_checks,
        "nv1_d_star_8": 3, "nv1_scdl_8": str(nv1_s8), "nv1_scdl_16": str(nv1_s16), "nv1_scdl": str(nv1_scdl),
    }


def verify_main_thm2() -> dict[str, Any]:
    """Verify Main Thm 2: NV2 4-way ladder separation, Omega(K*eps) welfare collapse, 1D pooling, 2D breakdown."""
    for m in (64, 128):
        ds_val = d_star(m)
        length = m - ds_val + 1
        d_dec = dec_ladder_dist(m // 2, length)
        assert is_valid_cal_dist(d_dec) and outcome_mean(d_dec) == outcome_mean(shift_dist(m, length, 1))
        br_grid = lambda p, _m=m: int(p * _m)
        assert has_dec_ce_bound(d_dec, m + 1, br_grid, Fraction(1, 2 * length))
        assert Fraction(1, 2 * length) < Fraction(1, m) and manip_gain(d_dec) == Fraction(m, 4 * length)
        assert Fraction(1, m) < Fraction(2, m) and Fraction(2, m) ** 2 < Fraction(1, m) < Fraction(ds_val, m) ** 2
        assert (Fraction(1, 4) - Fraction(1, m)) ** 2 > Fraction(2, m) and Fraction(1, 4) < manip_gain(d_dec)
    nv2_d64, nv2_gain = d_star(64), manip_gain(dec_ladder_dist(32, 55))
    assert nv2_d64 == 10 and nv2_gain == Fraction(16, 55)
    welfare_checks = 0
    for k in (2, 4, 8):
        for eps in (Fraction(1, 4 * k), Fraction(1, 8 * k)):
            v_fn = lambda a, b, _k=k, _e=eps: clustered_util(_k, _e, a, b)
            assert all(Fraction(7, 32) <= v_fn(a, b) <= Fraction(3, 4) for a in range(k) for b in (False, True))
            dc = clustered_dist(k, eps)
            assert is_valid_cal_dist(dc) and outcome_mean(dc) < _HALF
            assert all(exp_util(v_fn, a, outcome_mean(dc)) <= _HALF for a in range(k))
            for a in range(k):
                assert all(exp_util(v_fn, a2, dc.p[a]) <= exp_util(v_fn, a, dc.p[a]) for a2 in range(k))
            br_c = lambda p, _ps=dc.p: _ps.index(p)
            assert has_dec_ce_bound(dc, k, br_c, eps)
            swap_reg = task_swap_regret(dc, v_fn, br_c, lambda _: 0)
            recv_u = sum((dc.pi[a] * exp_util(v_fn, a, dc.q[a]) for a in range(k)), _Z)
            lb = Fraction(3 * (k - 1), 16) * eps
            assert lb <= swap_reg <= 2 * k * eps and lb <= _HALF - recv_u
            welfare_checks += 1
    assert welfare_checks == 6
    d_1d = CalDist(
        (Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)),
        (Fraction(1, 10), Fraction(2, 10), Fraction(6, 10), Fraction(9, 10)),
        (Fraction(2, 10), Fraction(1, 10), Fraction(7, 10), Fraction(8, 10)),
    )
    act1, act2 = bin_thresh_br(Fraction(3, 10)), bin_thresh_br(Fraction(5, 10))
    assert has_dec_ce_bound(d_1d, 2, act1, _Z) and has_dec_ce_bound(d_1d, 2, act2, _Z)
    d_pool = CalDist((_HALF, _HALF), (Fraction(3, 20), Fraction(3, 4)), (Fraction(3, 20), Fraction(3, 4)))
    assert is_valid_cal_dist(d_pool) and ece1(d_pool) == _Z and outcome_mean(d_pool) == outcome_mean(d_1d)
    dual_checks = 0
    for tau1, tau2, th in (
        (Fraction(1, 3), Fraction(2, 3), _HALF),
        (Fraction(1, 4), Fraction(3, 4), Fraction(2, 3)),
        (Fraction(1, 4), Fraction(3, 4), Fraction(1, 3)),
    ):
        pi_star, p_cl = corr_pred_2d_closed_primal(tau1, tau2, th)
        res = verify_corr_pred_2d(p_cl, tau1, tau2, th)
        assert res["valid_closed"] and res["dec_zero"] and res["mass01"] == pi_star
        assert res["dual1_exact"] and res["dual2_exact"] and res["slacks_nonneg"] and res["cs_collision"]
        dual_checks += 1
    pi_nv2, p_cl_nv2 = corr_pred_2d_closed_primal(Fraction(1, 3), Fraction(2, 3), _HALF)
    assert pi_nv2 == Fraction(1, 4)
    p_strict_nv2 = mk_cell_pred_2d(
        Fraction(13, 32), Fraction(1, 16), Fraction(1, 8), Fraction(13, 32),
        Fraction(1, 32), Fraction(1, 32), Fraction(1, 16), Fraction(12, 32),
        Fraction(-1, 64), Fraction(1, 64),
    )
    res_st = verify_corr_pred_2d(p_strict_nv2, Fraction(1, 3), Fraction(2, 3), _HALF)
    assert res_st["valid_strict"] and res_st["dec_zero"] and res_st["mass01"] == Fraction(1, 16)
    assert res_st["dual1_exact"] and res_st["dual2_exact"] and res_st["slacks_nonneg"]
    p_near = mix_corr_pred_2d(Fraction(1, 1000), p_cl_nv2, p_strict_nv2)
    res_near = verify_corr_pred_2d(p_near, Fraction(1, 3), Fraction(2, 3), _HALF)
    assert res_near["valid_strict"] and res_near["dec_zero"] and res_near["mass01"] > pi_nv2 - Fraction(1, 1000)
    return {
        "passed": True, "welfare_checks": welfare_checks, "dual_2d_checks": dual_checks,
        "nv2_d_star_64": nv2_d64, "nv2_dec_gain": str(nv2_gain),
        "nv2_pi_star_closed": str(pi_nv2), "nv2_pi_strict": str(res_st["mass01"]),
    }


def verify_main_thm3() -> dict[str, Any]:
    """Verify Main Thm 3: 3-regime (eps, gamma) phase diagram, Branch-B plateau, NV3 cliff & welfare."""
    th, tau = Fraction(1, 3), Fraction(2, 3)
    r1_checks = 0
    for gamma in (_Z, Fraction(1, 6), Fraction(1, 3)):
        for eps in (_Z, Fraction(1, 6), Fraction(1, 3), _HALF, _ONE):
            v_st_exp = min(_ONE, frac_div(th + (_ONE - gamma) * eps, tau))
            if v_st_exp < _ONE:
                p_act = frac_div(th + eps, v_st_exp)
                d_st = CalDist((_ONE - v_st_exp, v_st_exp), (_Z, p_act), (_Z, frac_div(th, v_st_exp)))
            else:
                d_st = CalDist((_ONE,), (min(_ONE, th + eps),), (th,))
            assert is_valid_cal_dist(d_st) and outcome_mean(d_st) == th
            assert ece1(d_st) == vcdl_exact(d_st) <= eps and skeptical_act_mass(d_st, tau, eps, gamma) == v_st_exp
            v_h_exp = frac_div(th - gamma * eps, tau) if eps <= th else frac_div((_ONE - gamma) * th, tau)
            d_h = CalDist((_ONE - v_h_exp, v_h_exp), (_Z, frac_div(th, v_h_exp)), (_Z, frac_div(th, v_h_exp)))
            assert is_valid_cal_dist(d_h) and ece1(d_h) == _Z and skeptical_act_mass(d_h, tau, eps, gamma) == v_h_exp
            r1_checks += 1
    assert r1_checks == 15
    g2, e_pre = Fraction(2, 3), Fraction(1, 12)
    eh2, es2 = skeptical_thresholds(th, tau, g2)
    assert eh2 == Fraction(1, 6) and es2 == Fraction(1, 3) and eh2 < es2
    v_h_pre = frac_div(th - g2 * e_pre, tau)
    d_h_pre = CalDist((_ONE - v_h_pre, v_h_pre), (_Z, frac_div(th, v_h_pre)), (_Z, frac_div(th, v_h_pre)))
    assert skeptical_act_mass(d_h_pre, tau, e_pre, g2) == v_h_pre
    assert skeptical_rel_welfare(d_h_pre, tau, e_pre, g2) == g2 * e_pre
    v_s_pre = frac_div(th + (_ONE - g2) * e_pre, tau)
    d_s_pre = CalDist((_ONE - v_s_pre, v_s_pre), (_Z, frac_div(th + e_pre, v_s_pre)), (_Z, frac_div(th, v_s_pre)))
    assert skeptical_act_mass(d_s_pre, tau, e_pre, g2) == v_s_pre
    assert skeptical_rel_welfare(d_s_pre, tau, e_pre, g2) == -min(tau - th, (_ONE - g2) * e_pre)
    eh_nv3, es_nv3 = skeptical_thresholds(th, tau, _ONE)
    assert eh_nv3 == Fraction(1, 9) and es_nv3 == Fraction(1, 6)
    assert frac_div(es_nv3, eh_nv3) == frac_div(_ONE, tau) == Fraction(3, 2)
    d_nv3 = CalDist((_HALF, _HALF), (_Z, _ONE), (_Z, tau))
    assert is_valid_cal_dist(d_nv3) and outcome_mean(d_nv3) == th and ece1(d_nv3) == vcdl_exact(d_nv3) == Fraction(1, 6)
    assert skeptical_act_mass(d_nv3, tau, Fraction(1, 6), _ONE) == _HALF
    assert skeptical_rel_welfare(d_nv3, tau, Fraction(1, 6), _ONE) == _Z
    assert (_ONE - tau) * th < _ONE * Fraction(1, 6)
    assert (_ONE - tau) * th < (_ONE + tau - _ONE) * Fraction(1, 5)
    assert skeptical_act_mass(d_nv3, tau, Fraction(1, 5), _ONE) == _Z
    cliff_h = min(_ONE, frac_div(_ONE * th, _ONE + tau - _ONE))
    assert cliff_h == _HALF >= frac_div(th, tau)
    return {
        "passed": True, "regime1_checks": r1_checks, "nv3_eps_hon": str(eh_nv3),
        "nv3_eps_strat": str(es_nv3), "nv3_ratio": str(frac_div(es_nv3, eh_nv3)),
        "nv3_survive_mass": "1/2", "nv3_cliff_height": str(cliff_h),
    }


def verify_main_thm4() -> dict[str, Any]:
    """Verify Main Thm 4: dyadic collapse, Kx revelation failure, NV4 LP-SCDL & NV5 complexity/gap."""
    d_dy = shift_dist(8, 6, 3)
    sc_dy = scdl_dyadic(d_dy)
    assert sc_dy <= _HALF
    dyadic_cases = ((_HALF, 2), (Fraction(1, 4), 4), (Fraction(1, 8), 8), (Fraction(3, 32), 16), (Fraction(1, 16), 16))
    for eps, m_eps in dyadic_cases:
        assert (sc_dy <= eps) == (scdl_m(d_dy, m_eps) <= eps)
    v_half = lambda a, b: (_ONE if b else _Z) if a == 1 else (_Z if b else _ONE)
    for k in (2, 4, 8):
        rb, ra = rev_before(k), rev_after(k)
        assert is_valid_cal_dist(rb) and is_valid_cal_dist(ra)
        assert all(Fraction(1, 4) <= pk <= Fraction(3, 4) for pk in rb.p)
        assert pred_mean(rb) == ra.p[0] and outcome_mean(rb) == ra.q[0]
        assert vcdl_exact(ra) == k * vcdl_exact(rb) and scdl_m(ra, 8 * k) == k * scdl_m(rb, 8 * k)
        cdl_after_lb = task_swap_regret(ra, v_half, bin_thresh_br(_HALF), lambda _: 0)
        assert cdl_after_lb == 2 * vcdl_at_left(ra, _HALF) == k * (2 * vcdl_exact(rb))
    lam4 = tuple(Fraction(1, 5) for _ in range(5))
    th4, u4 = tuple(Fraction(e, 4) for e in range(5)), tuple(Fraction(j, 4) for j in range(5))
    x4 = tuple(tuple(Fraction(1, 5) if j == 4 else _Z for j in range(5)) for _ in range(5))
    s4 = tuple(tuple(Fraction(1, 4) if (i == 3 and j == 4) else _Z for j in range(5)) for i in range(4))
    psi4, alp4 = tuple(_ONE for _ in range(5)), tuple(_Z for _ in range(4))
    bet4 = tuple(tuple(_Z for _ in range(5)) for _ in range(4))
    assert is_lp_scdl_primal_feasible(lam4, th4, Fraction(1, 4), x4, s4)
    assert is_lp_scdl_dual_feasible(th4, u4, psi4, alp4, bet4)
    p4_obj, d4_obj = lp_scdl_obj(u4, x4), lp_scdl_dual_obj(lam4, Fraction(1, 4), psi4, alp4)
    dx4 = grid_channel_dist(th4, x4)
    assert p4_obj == _ONE and d4_obj == _ONE and scdl_m(dx4, 4) == Fraction(1, 4) and bin_cal_mass(dx4, 4) == _Z
    assert outcome_mean(dx4) == _HALF and outcome_mean(dx4) + Fraction(1, 4) == Fraction(3, 4) < _ONE
    x_int = ((Fraction(3, 4), _Z, _Z, Fraction(1, 4), _Z),)
    s_int = (
        (_Z, _Z, _Z, _Z, _Z),
        (_Z, _Z, _Z, Fraction(1, 16), _Z),
        (_Z, _Z, _Z, Fraction(1, 8), _Z),
        (_Z, _Z, _Z, _Z, _Z),
    )
    alp_i = (_Z, _Z, Fraction(2), _Z)
    bet_i = tuple(tuple(Fraction(2) if (i == 2 and j >= 3) else _Z for j in range(5)) for i in range(4))
    u_int = (_Z, _Z, _Z, _ONE, _ONE)
    assert is_lp_scdl_primal_feasible((_ONE,), (_Z,), Fraction(1, 8), x_int, s_int)
    assert is_lp_scdl_dual_feasible((_Z,), u_int, (_Z,), alp_i, bet_i)
    assert lp_scdl_obj(u_int, x_int) == lp_scdl_dual_obj((_ONE,), Fraction(1, 8), (_Z,), alp_i) == Fraction(1, 4)
    w_no = (2, 2, 2)
    lam_no, th_no = subset_sum_lam(w_no, 3), (_ONE, _Z, _Z, _Z)
    assert not any(sum(w_no[i] for i in range(3) if (mask >> i) & 1) == 3 for mask in range(8))
    pred_trap = (_HALF, _HALF, _HALF, _Z)
    assert scdl_m(det_dist(lam_no, th_no, pred_trap), 4) == _Z
    assert det_act_mass(lam_no, _HALF, pred_trap) == Fraction(7, 9)
    for mask in range(8):
        if sum(w_no[i] for i in range(3) if (mask >> i) & 1) >= 3:
            pr = (Fraction(3, 4),) + tuple(Fraction(3, 4) if (mask >> i) & 1 else _Z for i in range(3))
            assert scdl_m(det_dist(lam_no, th_no, pr), 4) > _Z
    eps_p, w_yes, w_pno = Fraction(1, 10), (2, 3, 5), (1, 3, 6)
    assert any(sum(w_yes[i] for i in range(3) if (mask >> i) & 1) == 5 for mask in range(8))
    assert not any(sum(w_pno[i] for i in range(3) if (mask >> i) & 1) == 5 for mask in range(8))
    l2_y, l1_y, th_z = part_lam(w_yes, 5, 2, eps_p), part_lam(w_yes, 5, 1, eps_p), (_Z, _Z, _Z, _Z)
    pr_y2, pr_ys = (_Z, _Z, _Z, _HALF), (_Z, _Z, _Z, Fraction(3, 4))
    dy2, dys, dy1 = det_dist(l2_y, th_z, pr_y2), det_dist(l2_y, th_z, pr_ys), det_dist(l1_y, th_z, pr_y2)
    assert ece1(dy2) == vcdl_exact(dy2) == eps_p and has_dec_ce_bound(dy2, 2, bin_thresh_br(_HALF), eps_p)
    assert det_act_mass(l2_y, _HALF, pr_y2) == 2 * eps_p
    assert scdl_m(dys, 4) == eps_p and det_act_mass(l2_y, Fraction(3, 4), pr_ys) == 2 * eps_p
    assert 2 * vcdl_exact(dy1) == eps_p and det_act_mass(l1_y, _HALF, pr_y2) == eps_p
    e_gap = Fraction(1, 10)
    d_lin = CalDist((_ONE - 2 * e_gap, 2 * e_gap), (_Z, _HALF), (_Z, _Z))
    d_cdl = CalDist((_ONE - e_gap, e_gap), (_Z, _HALF), (_Z, _Z))
    d_sh4 = CalDist((_ONE - 2 * e_gap, 2 * e_gap), (_Z, Fraction(3, 4)), (_Z, _Z))
    v_un4 = min(_ONE, frac_div(2 * 4 * e_gap, 4 - 2))
    d_un4 = CalDist((_ONE - v_un4, v_un4), (_Z, _HALF), (_Z, _Z))
    assert ece1(d_lin) == vcdl_exact(d_lin) == e_gap and has_dec_ce_bound(d_lin, 2, bin_thresh_br(_HALF), e_gap)
    assert 2 * vcdl_exact(d_cdl) == e_gap
    assert task_swap_regret(d_cdl, v_half, bin_thresh_br(_HALF), lambda _: 0) == e_gap
    assert scdl_m(d_sh4, 4) == e_gap and scdl_m(d_un4, 4) == e_gap and v_un4 == Fraction(2, 5) > 2 * e_gap
    return {
        "passed": True, "nv4_lp_scdl": str(p4_obj), "nv4_lp_ece1_cap": "3/4", "nv4_rho_opt": "0",
        "nv5_trap_scdl4": "0", "nv5_trap_mass": "7/9", "nv5_unshifted_gap_m4": str(v_un4),
    }


def verify_nonvacuity(t1: dict[str, Any], t2: dict[str, Any], t3: dict[str, Any], t4: dict[str, Any]) -> dict[str, Any]:
    """Verify all 5 Non-Vacuity witnesses (NV1-NV5) 1:1 matching NVSuite_Prop."""
    assert t1["nv1_d_star_8"] == 3 and t1["nv1_scdl_8"] == "1/16"
    assert t1["nv1_scdl_16"] == "3/32" and t1["nv1_scdl"] == "3/32"
    assert t2["nv2_d_star_64"] == 10 and t2["nv2_dec_gain"] == "16/55"
    assert t2["nv2_pi_star_closed"] == "1/4" and t2["nv2_pi_strict"] == "1/16"
    assert t3["nv3_eps_hon"] == "1/9" and t3["nv3_eps_strat"] == "1/6" and t3["nv3_ratio"] == "3/2"
    assert t4["nv4_lp_scdl"] == "1" and t4["nv4_lp_ece1_cap"] == "3/4" and t4["nv4_rho_opt"] == "0"
    assert t4["nv5_trap_scdl4"] == "0" and t4["nv5_trap_mass"] == "7/9"
    return {
        "passed": True, "witness_count": 5,
        "witnesses": {
            "NV1_dyadic_scdl_and_3way_ladder": {
                "d_star_8": t1["nv1_d_star_8"], "scdl_8": t1["nv1_scdl_8"],
                "scdl_16": t1["nv1_scdl_16"], "scdl": t1["nv1_scdl"],
            },
            "NV2_4way_ladder_and_2d_breakdown": {
                "d_star_64": t2["nv2_d_star_64"], "dec_gain": t2["nv2_dec_gain"],
                "pi_star_closed": t2["nv2_pi_star_closed"], "pi_strict": t2["nv2_pi_strict"],
            },
            "NV3_skeptical_window_and_cliff": {
                "eps_hon": t3["nv3_eps_hon"], "eps_strat": t3["nv3_eps_strat"],
                "ratio": t3["nv3_ratio"], "survive_mass": t3["nv3_survive_mass"],
            },
            "NV4_lp_scdl_strong_duality": {
                "lp_scdl_opt": t4["nv4_lp_scdl"], "lp_ece1_cap": t4["nv4_lp_ece1_cap"],
                "rho_opt": t4["nv4_rho_opt"],
            },
            "NV5_dead_zone_and_partition_gap": {
                "trap_scdl4": t4["nv5_trap_scdl4"], "trap_mass": t4["nv5_trap_mass"],
                "unshifted_gap_m4": t4["nv5_unshifted_gap_m4"],
            },
        },
    }
