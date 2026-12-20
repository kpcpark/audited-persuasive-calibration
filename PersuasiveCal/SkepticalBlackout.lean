module

public import PersuasiveCal.Foundation
/-!
# Audited Persuasive Calibration
## Module 5: Audit-Aware `γ`-Skeptical Receivers & Epistemic Blackout Phase Diagram (`PersuasiveCal/SkepticalBlackout.lean`)

Discharges **Main Theorem 3** (`MainTheorem3_Prop`) and the `NV3` concrete witness
from `PersuasiveCal/Statement.lean`:
1. **Universal `p_min` `VCDL` & `ECE_1 = VCDL` reduction:** `vcdl D ≤ ece1 D`,
   global `K = 1` upper bounds across general finite mean-`θ̄` priors for both
   strategic (`vcdl D ≤ ε`) and honest (`∀ k, D.p k = D.q k`) predictors, and
   unconditional receiver welfare bound `skepticalRelWelfare ≤ θ̄ - τ * skepticalActMass`.
2. **Complete 3-regime `(ε, γ)` phase diagram:** Sub-critical Regime I (`γ ≤ 1 - τ`,
   zero blackout + Branch-B honest plateau), super-critical surviving Regime II
   (`1 - τ < γ`, `ε ≤ ε_strat⋆(γ)`), and Regime III total epistemic blackout cliff.
3. **Skepticism-Forced Inflation Paradox (`3c`) & `NV3`:** Non-empty survival window
   `(ε_hon⋆, ε_strat⋆]`, exact `1 / τ` survival factor at `γ = 1`, cliff height
   `Δ_cliff(γ) ≥ θ̄ / τ`, and receiver welfare impact (strict degradation `R_strat < R_0`
   for `γ ∈ (1 - τ, 1)` with `ε > 0` and exact baseline equality `R_strat = R_0` at `ε = 0` or `γ = 1`).
-/

namespace PersuasiveCal

@[expose] public section

open Finset
open scoped Classical

/-! ### 1. `VCDL ≤ ECE_1`, Two-Point `ECE_1 = VCDL` Constructor & Global `p_min` Bounds -/

/-- For every valid finite calibration distribution `D`, `VCDL(D) ≤ ECE_1(D)`. -/
theorem vcdl_le_ece1 {r : ℕ} {D : CalDist r} (hD : D.Valid) : vcdl D ≤ ece1 D := by
  refine (vcdl_le_iff hD).mpr fun μ _ _ => ⟨?_, ?_⟩
  · unfold vcdlAtLeft ece1
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hD.1 k)
    split_ifs with h
    · exact max_le (abs_nonneg _) (by
        have h1 : D.q k - μ ≤ D.q k - D.p k := by linarith
        have h2 : D.q k - D.p k ≤ |D.p k - D.q k| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith)
    · exact max_le (abs_nonneg _) (by
        have h1 : μ - D.q k ≤ D.p k - D.q k := by linarith
        exact le_trans h1 (le_abs_self _))
  · unfold vcdlAtRight ece1
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hD.1 k)
    split_ifs with h
    · exact max_le (abs_nonneg _) (by
        have h1 : D.q k - μ ≤ D.q k - D.p k := by linarith
        have h2 : D.q k - D.p k ≤ |D.p k - D.q k| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith)
    · exact max_le (abs_nonneg _) (by
        have h1 : μ - D.q k ≤ D.p k - D.q k := by linarith
        exact le_trans h1 (le_abs_self _))

/-- Canonical 2-point (`K = 1` active message + calibrated zero message) distribution. -/
def mkTwoPointDist (V p0 q0 : ℝ) : CalDist 2 where
  pi := ![V, 1 - V]
  p := ![p0, 0]
  q := ![q0, 0]

/-- Validity, mean, `ECE_1 = VCDL` collapse, active mass, and relative welfare for `mkTwoPointDist`. -/
theorem mkTwoPointDist_spec {τ ε γ V p0 q0 : ℝ} (hτ0 : 0 < τ) (hε : 0 ≤ ε)
    (hV0 : 0 < V) (hV1 : V ≤ 1) (hp0 : 0 < p0) (hp1 : p0 ≤ 1)
    (hq0 : 0 ≤ q0) (hq_le : q0 ≤ p0) (hact : IsSkepticalActive τ ε γ p0 V) :
    let D := mkTwoPointDist V p0 q0
    D.Valid ∧ outcomeMean D = V * q0 ∧
    ece1 D = V * (p0 - q0) ∧ ece1 D = vcdl D ∧
    skepticalActMass D τ ε γ = V ∧
    skepticalRelWelfare D τ ε γ = V * (q0 - τ) := by
  dsimp only
  set D := mkTwoPointDist V p0 q0
  have hvalid : D.Valid := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> simp [D, mkTwoPointDist] <;> linarith
    · simp [D, mkTwoPointDist, Fin.sum_univ_two]
    · intro k; fin_cases k <;> simp [D, mkTwoPointDist]; constructor <;> linarith
    · intro k; fin_cases k <;> simp [D, mkTwoPointDist]; constructor <;> linarith
    · intro k1 k2 heq; fin_cases k1 <;> fin_cases k2 <;> simp [D, mkTwoPointDist] at heq ⊢ <;> linarith
  have hmean : outcomeMean D = V * q0 := by
    simp [outcomeMean, D, mkTwoPointDist, Fin.sum_univ_two]
  have hece : ece1 D = V * (p0 - q0) := by
    simp only [ece1, D, mkTwoPointDist, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, abs_zero, mul_zero, add_zero]
    rw [abs_of_nonneg (by linarith)]
  have hvcdl : ece1 D = vcdl D := by
    have hle := vcdl_le_ece1 hvalid
    have hge : ece1 D ≤ vcdl D := by
      have hat := vcdlAtLeft_le_vcdl hvalid (le_of_lt hp0) hp1
      have heval : vcdlAtLeft D p0 = V * (p0 - q0) := by
        simp only [vcdlAtLeft, D, mkTwoPointDist, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, lt_irrefl, ↓reduceIte, hp0, zero_sub]
        rw [max_eq_right (by linarith), max_eq_left (by linarith), mul_zero, add_zero]
      linarith
    linarith
  have hnot1 : ¬ IsSkepticalActive τ ε γ 0 (1 - V) := by
    rintro ⟨hpos, hineq⟩
    have hmax : max 0 (0 * (1 - V) - ε) = 0 := by
      rw [zero_mul, zero_sub]; exact max_eq_left (by linarith)
    rw [hmax, mul_zero, zero_mul, mul_zero, add_zero] at hineq
    nlinarith
  have hmass : skepticalActMass D τ ε γ = V := by
    simp only [skepticalActMass, D, mkTwoPointDist, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hact, hnot1, ↓reduceIte,
      add_zero]
  have hrel : skepticalRelWelfare D τ ε γ = V * (q0 - τ) := by
    simp only [skepticalRelWelfare, D, mkTwoPointDist, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hact, hnot1, ↓reduceIte,
      add_zero]
  exact ⟨hvalid, hmean, hece, hvcdl, hmass, hrel⟩

/-- Master structural bounds for any finite predictor facing a `γ`-skeptical receiver
blending face-value `p` and worst-case compatible mean `max(0, p - ε/π)`:
extracts `Π ≤ 1`, unconditional welfare bound `R - R_0 ≤ θ̄ - τ Π`, the `p_min` `VCDL` & honest
bounds, and the super-critical (`1 - τ < γ`) active-mass floor `γ ε ≤ (1 - τ) Π`. -/
theorem skeptical_master_bounds {r : ℕ} {D : CalDist r} (hD : D.Valid)
    {θbar τ ε γ : ℝ} (_hθ0 : 0 < θbar) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hε : 0 ≤ ε) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hmean : outcomeMean D = θbar) :
    let Pmass := skepticalActMass D τ ε γ
    0 ≤ Pmass ∧ Pmass ≤ 1 ∧
    skepticalRelWelfare D τ ε γ ≤ θbar - τ * Pmass ∧
    (0 < Pmass → ∃ pmin : ℝ, 0 ≤ pmin ∧ pmin ≤ 1 ∧
      τ * Pmass ≤ (1 - γ) * (pmin * Pmass) + γ * max 0 (pmin * Pmass - ε) ∧
      pmin * Pmass ≤ θbar + vcdl D ∧
      ((∀ k, D.p k = D.q k) → pmin * Pmass ≤ θbar) ∧
      (1 - τ < γ → γ * ε ≤ (1 - τ) * Pmass ∧ ε < pmin * Pmass)) := by
  dsimp only
  let Act : Finset (Fin r) := Finset.univ.filter (fun k => IsSkepticalActive τ ε γ (D.p k) (D.pi k))
  have hP_eq : skepticalActMass D τ ε γ = ∑ k ∈ Act, D.pi k := by
    unfold skepticalActMass; rw [← Finset.sum_filter]
  have hP_nn : 0 ≤ skepticalActMass D τ ε γ := by
    rw [hP_eq]; exact Finset.sum_nonneg fun k _ => hD.1 k
  have hP_le1 : skepticalActMass D τ ε γ ≤ 1 := by
    rw [hP_eq, ← hD.2.1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hD.1 k
  have hwelfare_le : skepticalRelWelfare D τ ε γ ≤ θbar - τ * skepticalActMass D τ ε γ := by
    have hrel_eq : skepticalRelWelfare D τ ε γ =
        (∑ k ∈ Act, D.pi k * D.q k) - τ * (∑ k ∈ Act, D.pi k) := by
      unfold skepticalRelWelfare
      rw [← Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hQ_le : ∑ k ∈ Act, D.pi k * D.q k ≤ θbar := by
      rw [← hmean]; unfold outcomeMean
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
        mul_nonneg (hD.1 k) (hD.2.2.2.1 k).1
    rw [hrel_eq, ← hP_eq]; linarith
  refine ⟨hP_nn, hP_le1, hwelfare_le, fun hP_pos => ?_⟩
  have hAct_ne : Act.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hP_eq, hempty, Finset.sum_empty] at hP_pos
    exact lt_irrefl _ hP_pos
  let Pset : Finset ℝ := Act.image D.p
  have hPset_ne : Pset.Nonempty := hAct_ne.image D.p
  set pmin : ℝ := Pset.min' hPset_ne
  obtain ⟨k0, hk0_mem, hk0_p⟩ := Finset.mem_image.mp (Finset.min'_mem Pset hPset_ne)
  change D.p k0 = pmin at hk0_p
  have hk0_act : IsSkepticalActive τ ε γ pmin (D.pi k0) := by
    rw [← hk0_p]; exact (Finset.mem_filter.mp hk0_mem).2
  have hpmin_bnd : 0 ≤ pmin ∧ pmin ≤ 1 := by rw [← hk0_p]; exact hD.2.2.1 k0
  have hpi0_pos : 0 < D.pi k0 := hk0_act.1
  have hpi0_le_P : D.pi k0 ≤ skepticalActMass D τ ε γ := by
    rw [hP_eq]; exact Finset.single_le_sum (fun k _ => hD.1 k) hk0_mem
  -- Lift IsSkepticalActive from atom k0 (mass pi0 ≤ Pmass) to total mass Pmass
  have hlift : τ * skepticalActMass D τ ε γ ≤
      (1 - γ) * (pmin * skepticalActMass D τ ε γ) +
      γ * max 0 (pmin * skepticalActMass D τ ε γ - ε) := by
    have hmax_lift : skepticalActMass D τ ε γ * max 0 (pmin * D.pi k0 - ε) ≤
        D.pi k0 * max 0 (pmin * skepticalActMass D τ ε γ - ε) := by
      rcases le_or_gt 0 (pmin * D.pi k0 - ε) with hpos | hneg
      · rw [max_eq_right hpos]
        have hdiff : D.pi k0 * (pmin * skepticalActMass D τ ε γ - ε) -
            skepticalActMass D τ ε γ * (pmin * D.pi k0 - ε) =
            ε * (skepticalActMass D τ ε γ - D.pi k0) := by ring
        have hnn : 0 ≤ ε * (skepticalActMass D τ ε γ - D.pi k0) := mul_nonneg hε (by linarith)
        have hle_max : pmin * skepticalActMass D τ ε γ - ε ≤ max 0 (pmin * skepticalActMass D τ ε γ - ε) :=
          le_max_right _ _
        nlinarith [mul_le_mul_of_nonneg_left hle_max (le_of_lt hpi0_pos)]
      · rw [max_eq_left (le_of_lt hneg), mul_zero]
        exact mul_nonneg (le_of_lt hpi0_pos) (le_max_left _ _)
    have hmul_k0 := mul_le_mul_of_nonneg_left hk0_act.2 (le_of_lt hP_pos)
    have hcomb : D.pi k0 * (τ * skepticalActMass D τ ε γ) ≤
        D.pi k0 * ((1 - γ) * (pmin * skepticalActMass D τ ε γ) +
          γ * max 0 (pmin * skepticalActMass D τ ε γ - ε)) := by
      have hγ_lift := mul_le_mul_of_nonneg_left hmax_lift hγ0
      linarith
    exact le_of_mul_le_mul_left hcomb hpi0_pos
  -- VCDL bound at μ = pmin: pmin * Pmass ≤ θbar + vcdl D
  have hvcdl_bd : pmin * skepticalActMass D τ ε γ ≤ θbar + vcdl D := by
    have hvle := vcdlAtLeft_le_vcdl hD hpmin_bnd.1 hpmin_bnd.2
    have hsum_le : ∑ k ∈ Act, D.pi k * (pmin - D.q k) ≤ vcdlAtLeft D pmin := by
      unfold vcdlAtLeft
      calc
        ∑ k ∈ Act, D.pi k * (pmin - D.q k)
            ≤ ∑ k ∈ Act, D.pi k * (if D.p k < pmin then max 0 (D.q k - pmin) else max 0 (pmin - D.q k)) := by
              refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hD.1 k)
              have hp_ge : pmin ≤ D.p k :=
                Finset.min'_le Pset (D.p k) (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
              have hnot : ¬ (D.p k < pmin) := not_lt.mpr hp_ge
              simp only [hnot, ↓reduceIte, le_max_right]
        _ ≤ ∑ k : Fin r, D.pi k * (if D.p k < pmin then max 0 (D.q k - pmin) else max 0 (pmin - D.q k)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
                mul_nonneg (hD.1 k) (by split_ifs <;> exact le_max_left _ _)
    have hsplit : ∑ k ∈ Act, D.pi k * (pmin - D.q k) =
        pmin * skepticalActMass D τ ε γ - ∑ k ∈ Act, D.pi k * D.q k := by
      rw [hP_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hQ_le : ∑ k ∈ Act, D.pi k * D.q k ≤ θbar := by
      rw [← hmean]; unfold outcomeMean
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
        mul_nonneg (hD.1 k) (hD.2.2.2.1 k).1
    linarith
  -- Honest bound: if ∀ k, D.p k = D.q k, then pmin * Pmass ≤ θbar
  have hhon_bd : (∀ k, D.p k = D.q k) → pmin * skepticalActMass D τ ε γ ≤ θbar := by
    intro hcal
    calc
      pmin * skepticalActMass D τ ε γ
          = ∑ k ∈ Act, D.pi k * pmin := by rw [hP_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ k ∈ Act, D.pi k * D.q k := by
            refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hD.1 k)
            rw [← hcal k]
            exact Finset.min'_le Pset (D.p k) (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
      _ ≤ θbar := by
            rw [← hmean]; unfold outcomeMean
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
              mul_nonneg (hD.1 k) (hD.2.2.2.1 k).1
  -- Super-critical (1 - τ < γ) bounds: ε < pmin * Π and γ * ε ≤ (1 - τ) * Π
  have hsuper : 1 - τ < γ →
      γ * ε ≤ (1 - τ) * skepticalActMass D τ ε γ ∧ ε < pmin * skepticalActMass D τ ε γ := by
    intro hγ_sup
    have hlt_eps : ε < pmin * skepticalActMass D τ ε γ := by
      by_contra hle
      have hmax0 : max 0 (pmin * skepticalActMass D τ ε γ - ε) = 0 :=
        max_eq_left (by linarith)
      rw [hmax0, mul_zero, add_zero] at hlift
      have hp_le : pmin * skepticalActMass D τ ε γ ≤ skepticalActMass D τ ε γ := by nlinarith
      have h1 : (1 - γ) * (pmin * skepticalActMass D τ ε γ) ≤ (1 - γ) * skepticalActMass D τ ε γ :=
        mul_le_mul_of_nonneg_left hp_le (by linarith)
      nlinarith
    have hmax_pos : max 0 (pmin * skepticalActMass D τ ε γ - ε) =
        pmin * skepticalActMass D τ ε γ - ε := max_eq_right (by linarith)
    rw [hmax_pos] at hlift
    have hp_le : pmin * skepticalActMass D τ ε γ ≤ skepticalActMass D τ ε γ := by nlinarith
    exact ⟨by linarith, hlt_eps⟩
  exact ⟨pmin, hpmin_bnd.1, hpmin_bnd.2, hlift, hvcdl_bd, hhon_bd, hsuper⟩

/-- Exact survival-window, `1 / τ` factor, and discontinuous blackout cliff algebra (`Main Theorem 3c`). -/
theorem mainTheorem3c_holds {θbar τ γ : ℝ} (hθ0 : 0 < θbar) (hθτ : θbar < τ) (hτ1 : τ < 1)
    (hγ1 : γ ≤ 1) (hsup : 1 - τ < γ) :
    let epsHon := (1 - τ) * θbar / γ
    let epsStrat := min ((1 - τ) / γ) ((1 - τ) * θbar / (γ + τ - 1))
    epsHon < epsStrat ∧
    (γ = 1 → τ * epsStrat = epsHon) ∧
    θbar / τ ≤ min 1 (γ * θbar / (γ + τ - 1)) ∧
    min τ (θbar + (1 - γ) * epsStrat) = τ * min 1 (γ * θbar / (γ + τ - 1)) := by
  dsimp only
  have hτ0 : 0 < τ := by linarith
  have h1mτ : 0 < 1 - τ := by linarith
  have hγ0 : 0 < γ := by linarith
  have hden : 0 < γ + τ - 1 := by linarith
  have hwin : (1 - τ) * θbar / γ < min ((1 - τ) / γ) ((1 - τ) * θbar / (γ + τ - 1)) := by
    refine lt_min ?_ ?_
    · exact div_lt_div_of_pos_right (by nlinarith) hγ0
    · rw [div_lt_div_iff₀ hγ0 hden]
      have hnum : 0 < (1 - τ) * θbar := mul_pos h1mτ hθ0
      nlinarith
  have hfac1 : γ = 1 →
      τ * min ((1 - τ) / γ) ((1 - τ) * θbar / (γ + τ - 1)) = (1 - τ) * θbar / γ := by
    intro h1; subst h1
    have hsimp : (1 : ℝ) + τ - 1 = τ := by ring
    rw [hsimp, div_one, div_one]
    have hle : (1 - τ) * θbar / τ ≤ 1 - τ := by
      rw [div_le_iff₀ hτ0]; nlinarith
    rw [min_eq_right hle, mul_div_cancel₀ _ (ne_of_gt hτ0)]
  have hcliff_lb : θbar / τ ≤ min 1 (γ * θbar / (γ + τ - 1)) := by
    refine le_min ((div_le_one hτ0).mpr (le_of_lt hθτ)) ?_
    rw [div_le_div_iff₀ hτ0 hden]
    have hprod : 0 ≤ (1 - τ) * (1 - γ) * θbar := mul_nonneg (mul_nonneg (le_of_lt h1mτ) (by linarith)) (le_of_lt hθ0)
    nlinarith
  have hcliff_eq : min τ (θbar + (1 - γ) * min ((1 - τ) / γ) ((1 - τ) * θbar / (γ + τ - 1))) =
      τ * min 1 (γ * θbar / (γ + τ - 1)) := by
    rcases le_total (γ + τ - 1) (γ * θbar) with hseam | hseam
    · have hmin1 : min ((1 - τ) / γ) ((1 - τ) * θbar / (γ + τ - 1)) = (1 - τ) / γ := by
        refine min_eq_left ?_
        rw [div_le_div_iff₀ hγ0 hden]; nlinarith
      have hmin2 : min (1 : ℝ) (γ * θbar / (γ + τ - 1)) = 1 :=
        min_eq_left ((one_le_div hden).mpr hseam)
      rw [hmin1, hmin2, mul_one]
      refine min_eq_left ?_
      have hge : τ * γ ≤ γ * (θbar + (1 - γ) * ((1 - τ) / γ)) := by
        have hrew : γ * (θbar + (1 - γ) * ((1 - τ) / γ)) = γ * θbar + (1 - γ) * (1 - τ) := by
          field_simp [ne_of_gt hγ0]
        rw [hrew]; nlinarith
      exact le_of_mul_le_mul_left (by linarith) hγ0
    · have hmin1 : min ((1 - τ) / γ) ((1 - τ) * θbar / (γ + τ - 1)) = (1 - τ) * θbar / (γ + τ - 1) := by
        refine min_eq_right ?_
        rw [div_le_div_iff₀ hden hγ0]; nlinarith
      have hmin2 : min (1 : ℝ) (γ * θbar / (γ + τ - 1)) = γ * θbar / (γ + τ - 1) :=
        min_eq_right ((div_le_one hden).mpr hseam)
      rw [hmin1, hmin2]
      have halg : θbar + (1 - γ) * ((1 - τ) * θbar / (γ + τ - 1)) = τ * (γ * θbar / (γ + τ - 1)) := by
        field_simp [ne_of_gt hden]; ring
      rw [halg]
      refine min_eq_right ?_
      have hle1 : γ * θbar / (γ + τ - 1) ≤ 1 := (div_le_one hden).mpr hseam
      nlinarith
  exact ⟨hwin, hfac1, hcliff_lb, hcliff_eq⟩

/-! ### 2. Unified Strategic & Honest Witnesses, 3-Regime Phase Diagram & `NV3` -/

/-- Universal strategic upper bound `τ · skepticalActMass ≤ min τ (θ̄ + (1 - γ) ε)` under `VCDL ≤ ε`. -/
theorem skeptical_strategic_upper {r : ℕ} {D : CalDist r} (hD : D.Valid)
    {θbar τ ε γ : ℝ} (hθ0 : 0 < θbar) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hε : 0 ≤ ε) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hmean : outcomeMean D = θbar) (hvcdl : vcdl D ≤ ε) :
    τ * skepticalActMass D τ ε γ ≤ min τ (θbar + (1 - γ) * ε) := by
  have hm := skeptical_master_bounds hD hθ0 hτ0 hτ1 hε hγ0 hγ1 hmean
  refine le_min (by nlinarith [hm.2.1]) ?_
  by_cases hpos : 0 < skepticalActMass D τ ε γ
  · obtain ⟨pmin, _, _, hlift, hvbd, _, _⟩ := hm.2.2.2 hpos
    rcases le_or_gt 0 (pmin * skepticalActMass D τ ε γ - ε) with hge | hlt
    · rw [max_eq_right hge] at hlift; linarith
    · rw [max_eq_left (le_of_lt hlt), mul_zero, add_zero] at hlift
      have h1 : (1 - γ) * (pmin * skepticalActMass D τ ε γ) ≤ (1 - γ) * ε :=
        mul_le_mul_of_nonneg_left (le_of_lt (by linarith)) (by linarith)
      linarith
  · have hzero : skepticalActMass D τ ε γ = 0 := le_antisymm (le_of_not_gt hpos) hm.1
    rw [hzero, mul_zero]
    have hnn : 0 ≤ (1 - γ) * ε := mul_nonneg (by linarith) hε
    linarith

/-- Unified 2-point (`K = 1` active message) strategic witness achieving `min τ (θ̄ + (1 - γ) ε)`
with `ECE_1 = VCDL ≤ ε` across both Regime I and Regime II. -/
theorem skeptical_strategic_witness {θbar τ ε γ : ℝ}
    (hθ0 : 0 < θbar) (hθτ : θbar < τ) (hτ1 : τ < 1) (hε : 0 ≤ ε) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsurv : γ ≤ 1 - τ ∨ (γ * ε ≤ 1 - τ ∧ (γ + τ - 1) * ε ≤ (1 - τ) * θbar)) :
    ∃ D : CalDist 2, D.Valid ∧ outcomeMean D = θbar ∧ ece1 D ≤ ε ∧ ece1 D = vcdl D ∧
      τ * skepticalActMass D τ ε γ = min τ (θbar + (1 - γ) * ε) ∧
      θbar ≤ τ * skepticalActMass D τ ε γ ∧
      skepticalRelWelfare D τ ε γ = -min (τ - θbar) ((1 - γ) * ε) := by
  have hτ0 : 0 < τ := by linarith
  have h1gε : 0 ≤ (1 - γ) * ε := mul_nonneg (by linarith) hε
  let V : ℝ := min 1 ((θbar + (1 - γ) * ε) / τ)
  have hV0 : 0 < V := lt_min zero_lt_one (div_pos (by linarith) hτ0)
  have hV1 : V ≤ 1 := min_le_left _ _
  have hτV : τ * V = min τ (θbar + (1 - γ) * ε) := by
    dsimp [V]
    rcases le_total 1 ((θbar + (1 - γ) * ε) / τ) with h | h
    · rw [min_eq_left h, mul_one, min_eq_left ((one_le_div hτ0).mp h)]
    · rw [min_eq_right h, mul_div_cancel₀ _ (ne_of_gt hτ0), min_eq_right ((div_le_one hτ0).mp h)]
  have hθ_le_V : θbar ≤ V :=
    le_min (by linarith) ((le_div_iff₀ hτ0).mpr (by nlinarith))
  let q0 : ℝ := θbar / V
  let p0 : ℝ := min 1 ((θbar + ε) / V)
  have hq0_pos : 0 < q0 := div_pos hθ0 hV0
  have hq0_le1 : q0 ≤ 1 := (div_le_one hV0).mpr hθ_le_V
  have hq_le_p : q0 ≤ p0 := le_min hq0_le1 (div_le_div_of_nonneg_right (by linarith) (le_of_lt hV0))
  have hp0_pos : 0 < p0 := lt_of_lt_of_le hq0_pos hq_le_p
  have hp0_le1 : p0 ≤ 1 := min_le_left _ _
  have hVq0 : V * q0 = θbar := mul_div_cancel₀ _ (ne_of_gt hV0)
  have hVp0_le : V * p0 ≤ θbar + ε := by
    have h1 : p0 ≤ (θbar + ε) / V := min_le_right _ _
    exact (le_div_iff₀' hV0).mp h1
  have hact : IsSkepticalActive τ ε γ p0 V := by
    refine ⟨hV0, ?_⟩
    rcases le_total (θbar + ε) V with hle | hge
    · have hp_eq : p0 = (θbar + ε) / V := min_eq_right ((div_le_one hV0).mpr hle)
      have hmul : p0 * V = θbar + ε := by rw [hp_eq, div_mul_cancel₀ _ (ne_of_gt hV0)]
      rw [show (1 - γ) * p0 * V = (1 - γ) * (p0 * V) by ring, hmul,
        show θbar + ε - ε = θbar by ring, max_eq_right (le_of_lt hθ0)]
      linarith [min_le_right τ (θbar + (1 - γ) * ε)]
    · have hp_eq : p0 = 1 := min_eq_left ((one_le_div hV0).mpr hge)
      rw [hp_eq, mul_one, one_mul]
      rcases hsurv with hsub | ⟨hge1, hge2⟩
      · have hnn : 0 ≤ γ * max 0 (V - ε) := mul_nonneg hγ0 (le_max_left _ _)
        nlinarith
      · by_cases hsub : γ ≤ 1 - τ
        · have hnn : 0 ≤ γ * max 0 (V - ε) := mul_nonneg hγ0 (le_max_left _ _)
          nlinarith
        · have hsup : 1 - τ < γ := lt_of_not_ge hsub
          have hε_le_V : ε ≤ V := by
            refine le_min (by nlinarith) ?_
            refine (le_div_iff₀ hτ0).mpr ?_
            nlinarith
          rw [max_eq_right (by linarith)]
          have hγV : γ * ε ≤ (1 - τ) * V := by
            have h1 : τ * (γ * ε) ≤ (1 - τ) * (θbar + (1 - γ) * ε) := by nlinarith
            have h2 : γ * ε ≤ (1 - τ) * ((θbar + (1 - γ) * ε) / τ) := by
              have hdiv : γ * ε ≤ ((1 - τ) * (θbar + (1 - γ) * ε)) / τ := (le_div_iff₀' hτ0).mpr h1
              linarith [show ((1 - τ) * (θbar + (1 - γ) * ε)) / τ =
                (1 - τ) * ((θbar + (1 - γ) * ε) / τ) by ring]
            dsimp [V]
            rcases le_total 1 ((θbar + (1 - γ) * ε) / τ) with hm | hm
            · rw [min_eq_left hm]; linarith
            · rw [min_eq_right hm]; exact h2
          linarith
  have hsp := mkTwoPointDist_spec hτ0 hε hV0 hV1 hp0_pos hp0_le1 (le_of_lt hq0_pos) hq_le_p hact
  refine ⟨mkTwoPointDist V p0 q0, hsp.1, hsp.2.1.trans hVq0, ?_, hsp.2.2.2.1, ?_, ?_, ?_⟩
  · rw [hsp.2.2.1]; linarith [mul_sub V p0 q0]
  · rw [hsp.2.2.2.2.1, hτV]
  · rw [hsp.2.2.2.2.1, hτV]; exact le_min (le_of_lt hθτ) (by linarith)
  · rw [hsp.2.2.2.2.2]
    have hrel : V * (q0 - τ) = θbar - τ * V := by rw [mul_sub, hVq0]; ring
    rw [hrel, hτV]
    rcases le_total τ (θbar + (1 - γ) * ε) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith : τ - θbar ≤ (1 - γ) * ε)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith : (1 - γ) * ε ≤ τ - θbar)]; ring

/-- Complete discharge of **Main Theorem 3** (`MainTheorem3_Prop`). -/
theorem mainTheorem3_holds : MainTheorem3_Prop := by
  intro θbar τ ε γ hθ0 hθτ hτ1 hε hγ0 hγ1
  have hτ0 : 0 < τ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (3a/3b-I) Regime I: γ ≤ 1 - τ
    intro hsub
    refine ⟨fun _ D hD hm hv => skeptical_strategic_upper hD hθ0 hτ0 hτ1 hε hγ0 hγ1 hm hv, ?_, ?_, ?_⟩
    · obtain ⟨D, hV, hm, he, hev, hact, _, _⟩ :=
        skeptical_strategic_witness hθ0 hθτ hτ1 hε hγ0 hγ1 (Or.inl hsub)
      exact ⟨D, hV, hm, he, hev, hact⟩
    · -- Honest upper bound in Regime I (with Branch-B plateau past ε > θbar)
      intro r D hD hmean hcal
      have hm := skeptical_master_bounds hD hθ0 hτ0 hτ1 hε hγ0 hγ1 hmean
      by_cases hpos : 0 < skepticalActMass D τ ε γ
      · obtain ⟨pmin, _, _, hlift, _, hhon, _⟩ := hm.2.2.2 hpos
        have hpθ : pmin * skepticalActMass D τ ε γ ≤ θbar := hhon hcal
        split_ifs with hεθ
        · rcases le_or_gt 0 (pmin * skepticalActMass D τ ε γ - ε) with hge | hlt
          · rw [max_eq_right hge] at hlift; linarith
          · rw [max_eq_left (le_of_lt hlt), mul_zero, add_zero] at hlift
            have h1 : (1 - γ) * (pmin * skepticalActMass D τ ε γ) ≤ (1 - γ) * ε :=
              mul_le_mul_of_nonneg_left (le_of_lt (by linarith)) (by linarith)
            nlinarith
        · have hmax0 : max 0 (pmin * skepticalActMass D τ ε γ - ε) = 0 :=
            max_eq_left (by linarith)
          rw [hmax0, mul_zero, add_zero] at hlift
          have h1 : (1 - γ) * (pmin * skepticalActMass D τ ε γ) ≤ (1 - γ) * θbar :=
            mul_le_mul_of_nonneg_left hpθ (by linarith)
          linarith
      · have hzero : skepticalActMass D τ ε γ = 0 := le_antisymm (le_of_not_gt hpos) hm.1
        rw [hzero, mul_zero]
        split_ifs with hεθ
        · nlinarith
        · exact mul_nonneg (by linarith) (le_of_lt hθ0)
    · -- Honest 2-point witness in Regime I
      let T : ℝ := if ε ≤ θbar then θbar - γ * ε else (1 - γ) * θbar
      have hT_ge : τ * θbar ≤ T := by
        dsimp [T]; split_ifs with hεθ
        · have h1 : γ * ε ≤ γ * θbar := mul_le_mul_of_nonneg_left hεθ hγ0
          nlinarith
        · nlinarith
      have hT_le : T ≤ θbar := by
        dsimp [T]; split_ifs with hεθ
        · nlinarith [mul_nonneg hγ0 hε]
        · nlinarith [mul_nonneg hγ0 (le_of_lt hθ0)]
      have hT_pos : 0 < T := lt_of_lt_of_le (mul_pos hτ0 hθ0) hT_ge
      let V : ℝ := T / τ
      have hV0 : 0 < V := div_pos hT_pos hτ0
      have hV1 : V ≤ 1 := (div_le_one hτ0).mpr (by linarith)
      let p0 : ℝ := θbar / V
      have hp0_pos : 0 < p0 := div_pos hθ0 hV0
      have hVp0 : V * p0 = θbar := mul_div_cancel₀ _ (ne_of_gt hV0)
      have hp0_le1 : p0 ≤ 1 := (div_le_one hV0).mpr (by
        dsimp [V]; exact (le_div_iff₀ hτ0).mpr (by linarith))
      have hact : IsSkepticalActive τ ε γ p0 V := by
        refine ⟨hV0, ?_⟩
        rw [show (1 - γ) * p0 * V = (1 - γ) * (V * p0) by ring,
          show p0 * V = V * p0 by ring, hVp0,
          show τ * V = T by dsimp [V]; exact mul_div_cancel₀ _ (ne_of_gt hτ0)]
        dsimp [T]; split_ifs with hεθ
        · rw [max_eq_right (by linarith)]; linarith
        · rw [max_eq_left (by linarith)]; linarith
      have hsp := mkTwoPointDist_spec hτ0 hε hV0 hV1 hp0_pos hp0_le1 (le_of_lt hp0_pos) le_rfl hact
      refine ⟨mkTwoPointDist V p0 p0, hsp.1, hsp.2.1.trans hVp0, ?_, ?_⟩
      · intro k; fin_cases k <;> rfl
      · rw [hsp.2.2.2.2.1]; dsimp [V]; exact mul_div_cancel₀ _ (ne_of_gt hτ0)
  · -- (3a/3b-II) Regime II: super-critical surviving
    intro hsup hge1 hge2
    refine ⟨fun _ D hD hm hv => skeptical_strategic_upper hD hθ0 hτ0 hτ1 hε hγ0 hγ1 hm hv,
      skeptical_strategic_witness hθ0 hθτ hτ1 hε hγ0 hγ1 (Or.inr ⟨hge1, hge2⟩), ?_, ?_, ?_⟩
    · -- Unconditional receiver welfare upper bound for any optimal strategic predictor
      intro r D hD hmean _ hopt
      have hm := skeptical_master_bounds hD hθ0 hτ0 hτ1 hε hγ0 hγ1 hmean
      have hrel := hm.2.2.1
      rw [hopt] at hrel
      rcases le_total τ (θbar + (1 - γ) * ε) with h | h
      · rw [min_eq_left h] at hrel
        rw [min_eq_left (by linarith : τ - θbar ≤ (1 - γ) * ε)]; linarith
      · rw [min_eq_right h] at hrel
        rw [min_eq_right (by linarith : (1 - γ) * ε ≤ τ - θbar)]; linarith
    · -- Honest surviving sub-window γ * ε ≤ (1 - τ) * θbar
      intro hhon_le
      constructor
      · intro r D hD hmean hcal
        have hm := skeptical_master_bounds hD hθ0 hτ0 hτ1 hε hγ0 hγ1 hmean
        by_cases hpos : 0 < skepticalActMass D τ ε γ
        · obtain ⟨pmin, _, _, hlift, _, hhon, hsp⟩ := hm.2.2.2 hpos
          have hpθ : pmin * skepticalActMass D τ ε γ ≤ θbar := hhon hcal
          have hlt := (hsp hsup).2
          rw [max_eq_right (by linarith)] at hlift
          linarith
        · have hzero : skepticalActMass D τ ε γ = 0 := le_antisymm (le_of_not_gt hpos) hm.1
          rw [hzero, mul_zero]; nlinarith
      · let T : ℝ := θbar - γ * ε
        have hT_ge : τ * θbar ≤ T := by dsimp [T]; linarith
        have hT_pos : 0 < T := lt_of_lt_of_le (mul_pos hτ0 hθ0) hT_ge
        let V : ℝ := T / τ
        have hV0 : 0 < V := div_pos hT_pos hτ0
        have hV1 : V ≤ 1 := (div_le_one hτ0).mpr (by dsimp [T]; nlinarith [mul_nonneg hγ0 hε])
        let p0 : ℝ := θbar / V
        have hp0_pos : 0 < p0 := div_pos hθ0 hV0
        have hVp0 : V * p0 = θbar := mul_div_cancel₀ _ (ne_of_gt hV0)
        have hp0_le1 : p0 ≤ 1 := (div_le_one hV0).mpr (by
          dsimp [V]; exact (le_div_iff₀ hτ0).mpr (by linarith))
        have hε_le_θ : ε ≤ θbar := by nlinarith
        have hact : IsSkepticalActive τ ε γ p0 V := by
          refine ⟨hV0, ?_⟩
          rw [show (1 - γ) * p0 * V = (1 - γ) * (V * p0) by ring,
            show p0 * V = V * p0 by ring, hVp0, max_eq_right (by linarith),
            show τ * V = T by dsimp [V]; exact mul_div_cancel₀ _ (ne_of_gt hτ0)]
          dsimp [T]; linarith
        have hsp := mkTwoPointDist_spec hτ0 hε hV0 hV1 hp0_pos hp0_le1 (le_of_lt hp0_pos) le_rfl hact
        refine ⟨mkTwoPointDist V p0 p0, hsp.1, hsp.2.1.trans hVp0, ?_, ?_, ?_⟩
        · intro k; fin_cases k <;> rfl
        · rw [hsp.2.2.2.2.1]; dsimp [V]; exact mul_div_cancel₀ _ (ne_of_gt hτ0)
        · rw [hsp.2.2.2.2.2]
          have hrel : V * (p0 - τ) = θbar - τ * V := by rw [mul_sub, hVp0]; ring
          rw [hrel, show τ * V = T by dsimp [V]; exact mul_div_cancel₀ _ (ne_of_gt hτ0)]
          dsimp [T]; ring
    · -- Honest blackout inside survival window (1 - τ) * θbar < γ * ε
      intro hhon_gt r D hD hmean hcal
      have hm := skeptical_master_bounds hD hθ0 hτ0 hτ1 hε hγ0 hγ1 hmean
      by_contra hne
      have hpos : 0 < skepticalActMass D τ ε γ := lt_of_le_of_ne hm.1 (Ne.symm hne)
      obtain ⟨pmin, _, _, hlift, _, hhon, hsp⟩ := hm.2.2.2 hpos
      have hpθ : pmin * skepticalActMass D τ ε γ ≤ θbar := hhon hcal
      obtain ⟨hγP, hlt⟩ := hsp hsup
      rw [max_eq_right (by linarith)] at hlift
      have hτP : τ * skepticalActMass D τ ε γ ≤ θbar - γ * ε := by linarith
      nlinarith
  · -- (3b-III) Regime III: Total Epistemic Blackout Cliff
    intro hsup hblack r D hD hmean hvcdl
    have hm := skeptical_master_bounds hD hθ0 hτ0 hτ1 hε hγ0 hγ1 hmean
    by_contra hne
    have hpos : 0 < skepticalActMass D τ ε γ := lt_of_le_of_ne hm.1 (Ne.symm hne)
    obtain ⟨_, _, _, _, _, _, hsp⟩ := hm.2.2.2 hpos
    have hγP : γ * ε ≤ (1 - τ) * skepticalActMass D τ ε γ := (hsp hsup).1
    have hup := skeptical_strategic_upper hD hθ0 hτ0 hτ1 hε hγ0 hγ1 hmean hvcdl
    have hup2 : τ * skepticalActMass D τ ε γ ≤ θbar + (1 - γ) * ε := le_trans hup (min_le_right _ _)
    rcases hblack with h1 | h2
    · nlinarith [hm.2.1]
    · nlinarith
  · -- (3c) Survival window, 1/τ factor & blackout cliff
    intro hsup
    exact mainTheorem3c_holds hθ0 hθτ hτ1 hγ1 hsup

/-- Constructive rational witness `NV3` (`(θ̄ = 1/3, τ = 2/3, γ = 1)`, survival `ε = 1/6` vs.
total blackout `ε = 1/5`). -/
theorem nv3_holds :
    (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 1 / 3 → (∀ k, D.p k = D.q k) →
      skepticalActMass D (2 / 3) (1 / 6) 1 = 0) ∧
    (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = 1 / 3 ∧ ece1 D ≤ 1 / 6 ∧
      skepticalActMass D (2 / 3) (1 / 6) 1 = 1 / 2) ∧
    (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 1 / 3 → vcdl D ≤ 1 / 5 →
      skepticalActMass D (2 / 3) (1 / 5) 1 = 0) := by
  have hreg2 := (mainTheorem3_holds (1 / 3) (2 / 3) (1 / 6) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).2.1
    (by norm_num) (by norm_num) (by norm_num)
  have hreg3 := (mainTheorem3_holds (1 / 3) (2 / 3) (1 / 5) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).2.2.1
    (by norm_num) (Or.inr (by norm_num))
  refine ⟨hreg2.2.2.2.2 (by norm_num), ?_, hreg3⟩
  obtain ⟨D, hV, hm, he, _, hact, _, _⟩ := hreg2.2.1
  have hmin : min (2 / 3 : ℝ) (1 / 3 + (1 - 1) * (1 / 6)) = 1 / 3 := by norm_num
  rw [hmin] at hact
  exact ⟨D, hV, hm, he, by linarith⟩

end

end PersuasiveCal
