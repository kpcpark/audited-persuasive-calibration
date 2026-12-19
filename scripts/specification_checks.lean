module

public import PersuasiveCal

/-!
# Standalone Specification Sanity & Edge-Case Checks (`scripts/specification_checks.lean`)

Machine-checked companion to `REVIEW_GUIDE.md` ("Specification Sanity Checks & Implicit Conventions"),
verifying with zero `IO.` calls:
1. Negative trap counterexamples & structural obstructions:
   - `d = 1` dead zone (`SCDL_m = 0` while `manipGain = 1 / m > 0`);
   - Unmediated deterministic best-response strict unattainability (`mass01 < piStar`)
     in the `(N = 2, d = 2)` correlated `DecCE = 0` game;
   - Honest AI total blackout (`skepticalActMass = 0`) at `(θ̄ = 1/3, τ = 2/3, ε = 1/6, γ = 1)`
     and total epistemic blackout cliff past `ε_strat⋆ = 1/6` (at `ε = 1/5`);
   - `SUBSET-SUM` NO dead-zone trap on `w = [2, 2, 2], T = 3` at `m = 4, τ = 1/2`
     (`scdl_4 = 0`, `detActMass ≥ 7/9`) versus exact rejection at shifted `τ = 3/4`.
2. Positive & worked-example structural checks matching `NV1`–`NV5` and the manuscript's
   worked examples, including `4b` (`VCDL`/`SCDL_{8K}` exact `K×`, `CDL ≥ K×`) and
   `3b-II` boundary equality `skepticalRelWelfare = 0` at `γ = 1`.
3. Direct compile-time specification-lock reproductions for all six top-level `: Prop`
   specifications and `persuasiveCalMaster` in `PersuasiveCal/Master.lean`.
-/

namespace PersuasiveCal.SpecChecks

@[expose] public section

/-! ### 1. Negative Trap Counterexamples & Structural Obstructions -/

theorem trap_dead_zone_d1_scdl_zero_positive_gain (m : ℕ) (hm : 1 ≤ m) :
    scdl_m (shiftDist m m 1) m = 0 ∧ manipGain (shiftDist m m 1) = 1 / (m : ℝ) :=
  ⟨(mainTheorem1.2.1 m 1 hm le_rfl hm).2.2.2.2.2.2.2.2.1,
   (mainTheorem1.2.1 m 1 hm le_rfl hm).2.2.2.2.2.2.2.2.2⟩

theorem trap_unmediated_2d_strictly_below_quarter :
    ∀ (r : ℕ) (P : CorrPred2D r),
      P.ValidClosed (1 / 3) (2 / 3) (1 / 2) →
      P.IsDecCalZero →
      (∀ k1 k2 : Fin r, 0 < P.pi k1 → 0 < P.pi k2 →
        P.p1 k1 = P.p1 k2 → P.p2 k1 = P.p2 k2 → P.a1 k1 = P.a1 k2 ∧ P.a2 k1 = P.a2 k2) →
      P.mass01 < 1 / 4 := by
  have h2b := mainTheorem2.2.2.2 (1 / 3) (2 / 3) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpi :
      min ((1 / 3 : ℝ) * (1 - 1 / 2) / ((1 - 1 / 3) * (1 / 3 + 2 / 3)))
        ((1 - 2 / 3) * (1 / 2) / ((2 / 3) * (2 - 1 / 3 - 2 / 3))) = 1 / 4 := by
    norm_num
  intro r P hV hZ hDet
  have hlt := h2b.2.2.2.2.1 r P hV hZ hDet
  rw [hpi] at hlt
  exact hlt

theorem trap_honest_blackout_and_cliff_nv3 :
    (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 1 / 3 → (∀ k, D.p k = D.q k) →
      skepticalActMass D (2 / 3) (1 / 6) 1 = 0) ∧
    (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 1 / 3 → vcdl D ≤ 1 / 5 →
      skepticalActMass D (2 / 3) (1 / 5) 1 = 0) :=
  ⟨nvSuite.2.2.1.1, nvSuite.2.2.1.2.2⟩

theorem trap_subset_sum_no_dead_zone_vs_shifted :
    let wNo : Fin 3 → ℕ := fun _ => 2
    let lamNo := subsetSumLam wNo 3
    let thetaNo := subsetSumTheta (n := 3)
    (¬ ∃ S : Finset (Fin 3), ∑ i ∈ S, wNo i = 3) ∧
    (∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
      scdl_m (detDist lamNo thetaNo pred) 4 = 0 ∧ 7 / 9 ≤ detActMass lamNo (1 / 2) pred) ∧
    (¬ ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
      scdl_m (detDist lamNo thetaNo pred) 4 ≤ 0 ∧ 2 / 3 ≤ detActMass lamNo (3 / 4) pred) :=
  ⟨nvSuite.2.2.2.2.1, nvSuite.2.2.2.2.2.1, nvSuite.2.2.2.2.2.2.1⟩

/-! ### 2. Positive & Worked-Example Structural Checks -/

theorem positive_nv1_three_way_dyadic_separation :
    dStar 8 = 3 ∧
    scdl_m (shiftDist 8 6 3) 8 = 1 / 16 ∧
    scdl_m (shiftDist 8 6 3) 16 = 3 / 32 ∧
    scdl (shiftDist 8 6 3) = 3 / 32 ∧
    scdl (shiftDist 8 6 3) < 1 / 8 :=
  nvSuite.1

theorem positive_nv2_four_way_and_2d_witnesses :
    dStar 64 = 10 ∧
    manipGain (decLadderDist 32 55) = 16 / 55 ∧
    (∃ P : CorrPred2D 4, P.ValidClosed (1 / 3) (2 / 3) (1 / 2) ∧ P.IsDecCalZero ∧ P.mass01 = 1 / 4) ∧
    (∃ P : CorrPred2D 4, P.ValidStrict (1 / 3) (2 / 3) (1 / 2) ∧ P.IsDecCalZero ∧ P.mass01 = 1 / 16) :=
  nvSuite.2.1

theorem positive_3b_gamma_one_boundary_welfare_equality :
    ∃ D : CalDist 2, D.Valid ∧ outcomeMean D = 1 / 3 ∧ ece1 D ≤ 1 / 6 ∧ ece1 D = vcdl D ∧
      (2 / 3 : ℝ) * skepticalActMass D (2 / 3) (1 / 6) 1 = 1 / 3 ∧
      skepticalRelWelfare D (2 / 3) (1 / 6) 1 = 0 := by
  have h3 := mainTheorem3 (1 / 3) (2 / 3) (1 / 6) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  rcases (h3.2.1 (by norm_num) (by norm_num) (by norm_num)).2.1 with
    ⟨D, hV, hm, he, hev, hact, _, hwelf⟩
  refine ⟨D, hV, hm, he, hev, ?_, ?_⟩
  · have hmin1 : min (2 / 3 : ℝ) ((1 / 3 : ℝ) + (1 - 1) * (1 / 6)) = 1 / 3 := by norm_num
    rw [hact, hmin1]
  · have hmin2 : -min ((2 / 3 : ℝ) - 1 / 3) ((1 - 1) * (1 / 6)) = 0 := by norm_num
    rw [hwelf, hmin2]

theorem positive_4b_revelation_amplification_k2 :
    vcdl (revAfter 2) = 2 * vcdl (revBefore 2) ∧
    scdl_m (revAfter 2) 16 = 2 * scdl_m (revBefore 2) 16 ∧
    2 * cdl (revBefore 2) ≤ cdl (revAfter 2) := by
  have h4b := mainTheorem4.2.1 2 le_rfl
  exact ⟨by simpa using h4b.2.2.2.2.2.1,
         by simpa using h4b.2.2.2.2.2.2.1,
         by simpa using h4b.2.2.2.2.2.2.2⟩

theorem positive_nv4_lp_scdl_beats_ece1 :
    let lam : Fin 5 → ℝ := fun _ => 1 / 5
    let theta : Fin 5 → ℝ := fun e => (e.val : ℝ) / 4
    let u : Fin 5 → ℝ := fun j => (j.val : ℝ) / 4
    (∃ x s ψ α β, LPSCDLFeasible lam theta (1 / 4) x s ∧ LPSCDLDualFeasible theta u ψ α β ∧
      lpSCDLObj u x = 1 ∧ lpSCDLDualObj lam (1 / 4) ψ α = 1 ∧
      binCalMass (gridChannelDist theta x) 4 = 0) ∧
    (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 1 / 2 → ece1 D ≤ 1 / 4 →
      predMean D ≤ 3 / 4) :=
  nvSuite.2.2.2.1

/-! ### 3. Direct Specification-Lock Reproductions -/

example : FoundationSpec_Prop := foundationSpec
example : MainTheorem1_Prop := mainTheorem1
example : MainTheorem2_Prop := mainTheorem2
example : MainTheorem3_Prop := mainTheorem3
example : MainTheorem4_Prop := mainTheorem4
example : NVSuite_Prop := nvSuite
example :
    FoundationSpec_Prop ∧ MainTheorem1_Prop ∧ MainTheorem2_Prop ∧
    MainTheorem3_Prop ∧ MainTheorem4_Prop ∧ NVSuite_Prop :=
  persuasiveCalMaster

end

end PersuasiveCal.SpecChecks

#eval "SPECIFICATION_CHECKS_PASS"
