module

public import PersuasiveCal.Statement
public import PersuasiveCal.Foundation
public import PersuasiveCal.HingeIntegral
public import PersuasiveCal.ShiftExplosion
public import PersuasiveCal.SkepticalBlackout
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-!
# Audited Persuasive Calibration
## Module 6: Dyadic `SCDL` Collapse, `K×` Revelation Failure, `LP-SCDL` Duality & Complexity Dichotomy
(`PersuasiveCal/SCDLLPDuality.lean`)

Proves **Main Theorem 4** (`MainTheorem4_Prop`) and constructive rational witnesses **`NV4`–`NV5`**:
1. **(4a)** Unconditional `SCDL(D) ≤ 1/2` and exact dyadic collapse
   `SCDL(D) ≤ ε ↔ SCDL_{2^k}(D) ≤ ε` at minimal `k ≥ 1` with `2^{-k} ≤ ε`.
2. **(4b)** Fixed-threshold (`τ = 1/4`) failure of `A1 Lem. 5.2`'s revelation principle:
   exact `K×` amplification under `VCDL` and `SCDL_{8K}` and at least `K×`
   (`CDL(after) ≥ K · CDL(before)`) under `CDL` (`∀ K ≥ 2`).
3. **(4c)** Exact `O(m^2 + n m)`-size perspective LP (`LP-SCDL`) over `ℝ` equivalent to
   `SCDL_m ≤ ε`, weak duality, and purely algebraic Fourier–Motzkin Farkas strong duality
   (zero topology).
4. **(4d)** Exact logical equivalences with deterministic `SUBSET-SUM` (`0 ≤ ε < 1/(2M)`)
   and arbitrary fixed-`ε ∈ (0, 1/6)` `PARTITION` across all 5 metrics (with shifted
   `τ = 1/2 + 1/m` eliminating the `SCDL_m` dead-zone catch) + single-event `∞×`
   integrality gap (`2ε` vs. factor-2 `CDL` `ε`).
5. **`NV4`–`NV5`:** Concrete `m = 4` `LP-SCDL` optimum `1 > 3/4 = LP-ECE_1` with `ρ_opt = 0`
   and explicit `m = 4, τ = 1/2` `SUBSET-SUM` NO dead-zone trap vs. shifted `τ = 3/4` exactness.
-/

namespace PersuasiveCal

@[expose] public section

open Finset
open scoped Classical

/-! ### 1. Main Theorem 4(a): Exact Dyadic Collapse of Verbatim `A2 SCDL` -/

/-- Unconditional upper bound `SCDL_2(D) ≤ 1 / 2` for every valid distribution. -/
theorem scdl_m_two_le_half {r : ℕ} {D : CalDist r} (hD : D.Valid) :
    scdl_m D 2 ≤ 1 / 2 := by
  refine (scdl_m_le_iff D).mpr fun i => ?_
  have hsum := binMass_sum_one hD (m := 2) (by omega)
  have hbm : ∀ j : Fin 3, 0 ≤ binMass D 2 j := fun j => binMass_nonneg hD 2 j
  have hbo : ∀ j : Fin 3, 0 ≤ binOutcomeMass D 2 j ∧ binOutcomeMass D 2 j ≤ binMass D 2 j :=
    fun j => binOutcomeMass_bounds hD 2 j
  have hle1 : ∀ j : Fin 3, binMass D 2 j ≤ 1 := fun j =>
    le_trans (Finset.single_le_sum (f := fun t : Fin 3 => binMass D 2 t) (fun t _ => hbm t) (Finset.mem_univ j))
      (le_of_eq hsum)
  fin_cases i
  · unfold scfdl; rw [Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num only; simp only [↓reduceIte, one_mul, zero_mul, zero_sub]
    have h0 : max 0 (2 * binOutcomeMass D 2 0 - binMass D 2 0) ≤ binMass D 2 0 :=
      max_le (hbm 0) (by linarith [(hbo 0).2])
    have h1 : max 0 (-(2 * binOutcomeMass D 2 1)) = 0 := max_eq_left (by linarith [(hbo 1).1])
    have h2 : max 0 (-(2 * binOutcomeMass D 2 2)) = 0 := max_eq_left (by linarith [(hbo 2).1])
    linarith [hle1 0]
  · unfold scfdl; rw [Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num only; simp only [↓reduceIte, one_mul]
    have h0 : max 0 (2 * binOutcomeMass D 2 0 - 2 * binMass D 2 0) = 0 := max_eq_left (by linarith [(hbo 0).2])
    have h1 : max 0 (2 * binOutcomeMass D 2 1 - 2 * binMass D 2 1) = 0 := max_eq_left (by linarith [(hbo 1).2])
    have h2 : max 0 (binMass D 2 2 - 2 * binOutcomeMass D 2 2) ≤ binMass D 2 2 :=
      max_le (hbm 2) (by linarith [(hbo 2).1])
    linarith [hle1 2]
  · have htop := scfdl_top_eq_zero (m := 2) hD
    change scfdl D 2 ⟨2, Nat.lt_succ_self 2⟩ ≤ 1 / 2; linarith

/-- Complete discharge of **Main Theorem 4(a)**: unconditional `SCDL ≤ 1/2` and exact dyadic
collapse `SCDL(D) ≤ ε ↔ SCDL_{2^k}(D) ≤ ε`. -/
theorem mainTheorem4a_holds (r : ℕ) (D : CalDist r) (hD : D.Valid) :
    scdl D ≤ 1 / 2 ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ (2 ^ k : ℝ) * ε ∧
        (∀ j : ℕ, 1 ≤ j → j < k → (2 ^ j : ℝ) * ε < 1) ∧
        (scdl D ≤ ε ↔ scdl_m D (2 ^ k) ≤ ε) := by
  constructor
  · have h := scdl_le_dyadic D (k := 1) le_rfl
    simpa using le_trans h (max_le (scdl_m_two_le_half hD) (show 1 / ((2 : ℕ) : ℝ) ≤ 1 / 2 by norm_num))
  · intro ε hε0 _
    have hex : ∃ n : ℕ, 1 ≤ n ∧ 1 ≤ (2 ^ n : ℝ) * ε := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N + 1, by omega, le_of_lt ((div_lt_iff₀ hε0).mp (lt_trans hN ?_))⟩
      exact_mod_cast (show N < 2 ^ (N + 1) by have := Nat.lt_two_pow_self (n := N + 1); omega)
    let k : ℕ := Nat.find hex
    have hk_spec : 1 ≤ k ∧ 1 ≤ (2 ^ k : ℝ) * ε := Nat.find_spec hex
    have hk_min : ∀ j : ℕ, 1 ≤ j → j < k → (2 ^ j : ℝ) * ε < 1 := fun j hj1 hjk => by
      have hnot := Nat.find_min hex hjk; push Not at hnot; exact hnot hj1
    refine ⟨k, hk_spec.1, hk_spec.2, hk_min, ⟨fun hscdl => ?_, fun hle => ?_⟩⟩
    · by_contra hgt; push Not at hgt
      have hpow_pos : ∀ j : ℕ, (0 : ℝ) < (2 ^ j : ℝ) := fun j => by positivity
      by_cases hk1 : k = 1
      · have hlo : scdl_m D (2 ^ k) ≤ scdl D := le_csInf (scdl_nonempty D) fun x ⟨j, hj1, hx⟩ =>
          hx ▸ le_trans (scdl_m_pow_two_mono hD (by omega)) (le_max_left _ _)
        linarith
      · have hprev : (2 ^ (k - 1) : ℝ) * ε < 1 := hk_min (k - 1) (by omega) (by omega)
        have hprev_inv : ε < 1 / (2 ^ (k - 1) : ℝ) := (lt_div_iff₀ (hpow_pos (k - 1))).mpr (by linarith)
        have hM_le : min (scdl_m D (2 ^ k)) (1 / (2 ^ (k - 1) : ℝ)) ≤ scdl D := by
          refine le_csInf (scdl_nonempty D) fun x ⟨j, hj1, hx⟩ => hx ▸ ?_
          by_cases hjk : j < k
          · refine le_trans (min_le_right _ _) (le_trans ?_ (le_max_right _ _))
            have hple : (2 ^ j : ℝ) ≤ (2 ^ (k - 1) : ℝ) := by
              exact_mod_cast Nat.pow_le_pow_right (by omega) (show j ≤ k - 1 by omega)
            rw [show ((2 ^ j : ℕ) : ℝ) = (2 ^ j : ℝ) by norm_cast, div_le_div_iff₀ (hpow_pos (k - 1)) (hpow_pos j)]
            linarith
          · exact le_trans (min_le_left _ _) (le_trans (scdl_m_pow_two_mono hD (by omega)) (le_max_left _ _))
        linarith [lt_min hgt hprev_inv]
    · have hinv : 1 / ((2 ^ k : ℕ) : ℝ) ≤ ε := by
        rw [show ((2 ^ k : ℕ) : ℝ) = (2 ^ k : ℝ) by norm_cast, div_le_iff₀ (by positivity)]; linarith [hk_spec.2]
      exact le_trans (scdl_le_dyadic D hk_spec.1) (max_le hle hinv)

/-! ### 2. Reusable Grid `SCDL_m` Bounds & Main Theorem 4(b): Exact `K×` Failure of `A1 Lem. 5.2` -/

/-- Single-bin lower bound for `SCDL_m` when `i < j`. -/
private theorem scfdl_lower_term {r m : ℕ} (D : CalDist r) (i j : Fin (m + 1)) (hgt : i.val < j.val) :
    (1 / (m : ℝ)) * ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j) ≤ scdl_m D m := by
  refine le_trans ?_ (scfdl_le_scdl_m D i)
  unfold scfdl
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hterm : (i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j ≤
      if j.val ≤ i.val then max 0 ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
      else max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j) := by
    simp only [not_le.mpr hgt, ↓reduceIte]; exact le_max_right _ _
  exact le_trans hterm (Finset.single_le_sum
    (f := fun k : Fin (m + 1) =>
      if k.val ≤ i.val then max 0 ((m : ℝ) * binOutcomeMass D m k - ((i.val + 1 : ℕ) : ℝ) * binMass D m k)
      else max 0 ((i.val : ℝ) * binMass D m k - (m : ℝ) * binOutcomeMass D m k))
    (fun k _ => by split_ifs <;> exact le_max_left _ _) (Finset.mem_univ j))

/-- Reusable exact `SCDL_m` upper bound for distributions supported on two grid bins `{0, j0}`. -/
theorem scdl_m_two_grid_points {r m : ℕ} {D : CalDist r} (_hm : 1 ≤ m) {j0 : ℕ}
    (_hj0_pos : 1 ≤ j0) (hj0_le : j0 ≤ m)
    (hsupp : ∀ j : Fin (m + 1), j.val ≠ 0 → j.val ≠ j0 → binMass D m j = 0 ∧ binOutcomeMass D m j = 0)
    (h0_bm : 0 ≤ binMass D m ⟨0, Nat.zero_lt_succ m⟩)
    (h0_bo : binOutcomeMass D m ⟨0, Nat.zero_lt_succ m⟩ = 0)
    (hj0_bm : 0 ≤ binMass D m ⟨j0, Nat.lt_succ_of_le hj0_le⟩)
    (hj0_q : (m : ℝ) * binOutcomeMass D m ⟨j0, Nat.lt_succ_of_le hj0_le⟩ ≤
      (j0 : ℝ) * binMass D m ⟨j0, Nat.lt_succ_of_le hj0_le⟩) :
    scdl_m D m ≤ (1 / (m : ℝ)) * max 0 (((j0 - 1 : ℕ) : ℝ) * binMass D m ⟨j0, Nat.lt_succ_of_le hj0_le⟩ -
      (m : ℝ) * binOutcomeMass D m ⟨j0, Nat.lt_succ_of_le hj0_le⟩) := by
  let jFin : Fin (m + 1) := ⟨j0, Nat.lt_succ_of_le hj0_le⟩
  refine (scdl_m_le_iff D).mpr fun i => ?_
  unfold scfdl
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum : ∑ j : Fin (m + 1), (if j.val ≤ i.val then
      max 0 ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
    else max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j)) =
      (if jFin.val ≤ i.val then
        max 0 ((m : ℝ) * binOutcomeMass D m jFin - ((i.val + 1 : ℕ) : ℝ) * binMass D m jFin)
      else max 0 ((i.val : ℝ) * binMass D m jFin - (m : ℝ) * binOutcomeMass D m jFin)) := by
    rw [Finset.sum_eq_single jFin]
    · intro j _ hne
      by_cases hj0' : j.val = 0
      · have hj_eq : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0'
        rw [hj_eq, h0_bo]; simp only [Nat.zero_le, ↓reduceIte, mul_zero, zero_sub]
        exact max_eq_left (by nlinarith [show (0 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) by positivity])
      · have hjn : j.val ≠ j0 := fun h => hne (Fin.ext h)
        rw [(hsupp j hj0' hjn).1, (hsupp j hj0' hjn).2]; split_ifs <;> simp
    · simp
  rw [hsum]; dsimp only [jFin]
  split_ifs with hle
  · refine max_le (le_max_left _ _) ?_
    have hi : (j0 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hle
    have h1 : (m : ℝ) * binOutcomeMass D m ⟨j0, Nat.lt_succ_of_le hj0_le⟩ -
        ((i.val + 1 : ℕ) : ℝ) * binMass D m ⟨j0, Nat.lt_succ_of_le hj0_le⟩ ≤ 0 := by push_cast; nlinarith
    exact le_trans h1 (le_max_left _ _)
  · refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
    have hi : (i.val : ℝ) ≤ ((j0 - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.val ≤ j0 - 1 by omega)
    nlinarith

/-- Validity, range `[1/4, 3/4]`, and exact means of `revBefore K` and `revAfter K`. -/
theorem revBefore_after_basic {K : ℕ} (hK : 2 ≤ K) :
    (revBefore K).Valid ∧ (revAfter K).Valid ∧
    (∀ r : Fin K, 1 / 4 ≤ (revBefore K).p r ∧ (revBefore K).p r ≤ 3 / 4) ∧
    predMean (revBefore K) = (revAfter K).p ⟨0, Nat.zero_lt_one⟩ ∧
    outcomeMean (revBefore K) = (revAfter K).q ⟨0, Nat.zero_lt_one⟩ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hrange : ∀ r : Fin K, 1 / 4 ≤ (revBefore K).p r ∧ (revBefore K).p r ≤ 3 / 4 := fun r => by
    dsimp [revBefore]
    have hr1 : (2 * r.val + 1 : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (show 2 * r.val + 1 ≤ 2 * K by omega)
    exact ⟨by linarith [show (0 : ℝ) ≤ ((2 * r.val + 1 : ℕ) : ℝ) / (4 * (K : ℝ)) by positivity],
      by linarith [(div_le_iff₀ (show (0 : ℝ) < 4 * (K : ℝ) by positivity)).mpr (by push_cast; linarith : ((2 * r.val + 1 : ℕ) : ℝ) ≤ (1 / 2) * (4 * (K : ℝ)))]⟩
  have hqrange : ∀ r : Fin K, 0 ≤ (revBefore K).q r ∧ (revBefore K).q r ≤ 1 := fun r => by
    dsimp [revBefore]
    have hrle : (r.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt r.isLt
    exact ⟨by positivity, by linarith [(div_le_iff₀ (show (0 : ℝ) < 2 * (K : ℝ) by positivity)).mpr (by linarith : (r.val : ℝ) ≤ (1 / 2) * (2 * (K : ℝ)))]⟩
  have hBvalid : (revBefore K).Valid := by
    refine ⟨fun _ => by dsimp [revBefore]; positivity, ?_,
      fun r => ⟨by linarith [(hrange r).1], by linarith [(hrange r).2]⟩, hqrange, fun r1 r2 h => ?_⟩
    · dsimp [revBefore]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    · dsimp [revBefore] at h
      have h2 : ((2 * r1.val + 1 : ℕ) : ℝ) = ((2 * r2.val + 1 : ℕ) : ℝ) :=
        (div_left_inj₀ (show (4 * (K : ℝ)) ≠ 0 by positivity)).mp (by linarith)
      have h3 : 2 * r1.val + 1 = 2 * r2.val + 1 := by exact_mod_cast h2
      exact Fin.ext (by omega)
  have hAvalid : (revAfter K).Valid := by
    have hinv : 1 / (4 * (K : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [show (2 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK]
    exact ⟨fun _ => by dsimp [revAfter]; norm_num, by simp [revAfter], fun _ => by dsimp [revAfter]; norm_num,
      fun _ => by dsimp [revAfter]; constructor <;> linarith [show (0 : ℝ) ≤ 1 / (4 * (K : ℝ)) by positivity],
      fun x y _ => Subsingleton.elim x y⟩
  have hsum_fin : ∑ r : Fin K, (r.val : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
    have hnat_all : ∀ N : ℕ, 2 * (∑ i ∈ Finset.range N, i) = N * (N - 1) := fun N => by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
    have hnat : 2 * (∑ r : Fin K, r.val) = K * (K - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun x => x) K]; exact hnat_all K
    have hcast : 2 * (∑ r : Fin K, (r.val : ℝ)) = (K : ℝ) * ((K : ℝ) - 1) := by
      rw [show (K : ℝ) - 1 = ((K - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (show 1 ≤ K by omega), Nat.cast_one]]
      exact_mod_cast hnat
    linarith
  have hpred : predMean (revBefore K) = (revAfter K).p ⟨0, Nat.zero_lt_one⟩ := by
    unfold predMean; dsimp [revBefore, revAfter]
    have hrew : ∀ r : Fin K, 1 / (K : ℝ) * (1 / 4 + ((2 * r.val + 1 : ℕ) : ℝ) / (4 * (K : ℝ))) =
        1 / (4 * (K : ℝ)) + (2 * (r.val : ℝ) + 1) * (4 * (K : ℝ) ^ 2)⁻¹ := fun r => by push_cast; field_simp
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_fin]; field_simp; ring
  have hout : outcomeMean (revBefore K) = (revAfter K).q ⟨0, Nat.zero_lt_one⟩ := by
    unfold outcomeMean; dsimp [revBefore, revAfter]
    have hrew : ∀ r : Fin K, 1 / (K : ℝ) * (1 / 4 + (r.val : ℝ) / (2 * (K : ℝ))) =
        1 / (4 * (K : ℝ)) + (r.val : ℝ) * (2 * (K : ℝ) ^ 2)⁻¹ := fun r => by field_simp
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, hsum_fin]; field_simp; ring
  exact ⟨hBvalid, hAvalid, hrange, hpred, hout⟩

/-- Exact `K×` blowup under `VCDL` and `SCDL_{8K}` and `≥ K×` blowup under `CDL` upon mean contraction (`Main Theorem 4b`). -/
theorem mainTheorem4b_holds (K : ℕ) (hK : 2 ≤ K) :
    (revBefore K).Valid ∧ (revAfter K).Valid ∧
    (∀ r : Fin K, 1 / 4 ≤ (revBefore K).p r ∧ (revBefore K).p r ≤ 3 / 4) ∧
    predMean (revBefore K) = (revAfter K).p ⟨0, Nat.zero_lt_one⟩ ∧
    outcomeMean (revBefore K) = (revAfter K).q ⟨0, Nat.zero_lt_one⟩ ∧
    vcdl (revAfter K) = (K : ℝ) * vcdl (revBefore K) ∧
    scdl_m (revAfter K) (8 * K) = (K : ℝ) * scdl_m (revBefore K) (8 * K) ∧
    (K : ℝ) * cdl (revBefore K) ≤ cdl (revAfter K) := by
  have hbas := revBefore_after_basic hK
  have hBvalid := hbas.1
  have hAvalid := hbas.2.1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  -- Step 1: exact vcdl (revBefore K) = 1 / (4 * K^2)
  have hvB_le : vcdl (revBefore K) ≤ 1 / (4 * (K : ℝ) ^ 2) := by
    refine (vcdl_le_iff hBvalid).mpr fun μ _ _ => ?_
    have hdisj : ∀ r1 r2 : Fin K, (revBefore K).q r1 < μ → μ ≤ (revBefore K).p r1 →
        (revBefore K).q r2 < μ → μ ≤ (revBefore K).p r2 → r1 = r2 := fun r1 r2 hq1 hp1 hq2 hp2 => by
      have hlt_sep : ∀ a b : Fin K, a.val < b.val → (revBefore K).p a < (revBefore K).q b := fun a b hab => by
        dsimp [revBefore]
        have hcast : ((2 * a.val + 1 : ℕ) : ℝ) < 2 * (b.val : ℝ) := by exact_mod_cast (show 2 * a.val + 1 < 2 * b.val by omega)
        rw [add_lt_add_iff_left, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · linarith [hlt_sep r1 r2 hlt]
      · linarith [hlt_sep r2 r1 hgt]
    have hqp : ∀ r : Fin K, (revBefore K).q r < (revBefore K).p r ∧ (revBefore K).p r - (revBefore K).q r = 1 / (4 * (K : ℝ)) := fun r => by
      have hdiff : (revBefore K).p r - (revBefore K).q r = 1 / (4 * (K : ℝ)) := by dsimp [revBefore]; push_cast; field_simp; ring
      exact ⟨by linarith [show (0 : ℝ) < 1 / (4 * (K : ℝ)) by positivity], hdiff⟩
    have hsum_single : ∀ (f : Fin K → ℝ), (∀ r, 0 ≤ f r) →
        (∀ r, f r ≠ 0 → (revBefore K).q r < μ ∧ μ ≤ (revBefore K).p r) → (∀ r, f r ≤ 1 / (4 * (K : ℝ) ^ 2)) →
        ∑ r : Fin K, f r ≤ 1 / (4 * (K : ℝ) ^ 2) := fun f _ hsupp hbd => by
      by_cases hex : ∃ r0 : Fin K, f r0 ≠ 0
      · rcases hex with ⟨r0, hr0⟩
        rw [Finset.sum_eq_single r0]
        · exact hbd r0
        · intro r _ hne; by_contra hfr; exact hne (hdisj r r0 (hsupp r hfr).1 (hsupp r hfr).2 (hsupp r0 hr0).1 (hsupp r0 hr0).2)
        · simp
      · push Not at hex; rw [Finset.sum_eq_zero fun r _ => hex r]; positivity
    have hbound_lr : ∀ (cmp : ℝ → ℝ → Prop) [DecidableRel cmp], (∀ x y, cmp x y → x ≤ y) → (∀ x y, ¬ cmp x y → y ≤ x) →
        ∑ r : Fin K, (revBefore K).pi r * (if cmp ((revBefore K).p r) μ then max 0 ((revBefore K).q r - μ) else max 0 (μ - (revBefore K).q r)) ≤
          1 / (4 * (K : ℝ) ^ 2) := fun cmp _ hcmp_le hcmp_ge => by
      refine hsum_single _ (fun r => by dsimp [revBefore]; split_ifs <;> positivity) (fun r hne => ?_) (fun r => ?_)
      · by_cases hp : cmp ((revBefore K).p r) μ
        · exfalso; exact hne (by simp [hp, max_eq_left (show (revBefore K).q r - μ ≤ 0 by linarith [(hqp r).1, hcmp_le _ _ hp])])
        · refine ⟨?_, hcmp_ge _ _ hp⟩; by_contra hq; push Not at hq
          exact hne (by simp [hp, max_eq_left (show μ - (revBefore K).q r ≤ 0 by linarith)])
      · split_ifs with hp
        · rw [max_eq_left (show (revBefore K).q r - μ ≤ 0 by linarith [(hqp r).1, hcmp_le _ _ hp]), mul_zero]; positivity
        · have hmax : max 0 (μ - (revBefore K).q r) ≤ 1 / (4 * (K : ℝ)) := max_le (by positivity) (by linarith [(hqp r).2, hcmp_ge _ _ hp])
          calc (revBefore K).pi r * max 0 (μ - (revBefore K).q r) ≤ (1 / (K : ℝ)) * (1 / (4 * (K : ℝ))) :=
              mul_le_mul_of_nonneg_left hmax (hBvalid.1 r)
            _ = 1 / (4 * (K : ℝ) ^ 2) := by ring
    exact ⟨hbound_lr (· < ·) (fun _ _ h => le_of_lt h) (fun _ _ h => le_of_not_gt h),
      hbound_lr (· ≤ ·) (fun _ _ h => h) (fun _ _ h => le_of_lt (lt_of_not_ge h))⟩
  have hvB_ge : 1 / (4 * (K : ℝ) ^ 2) ≤ vcdl (revBefore K) := by
    let r0 : Fin K := ⟨0, by omega⟩
    refine le_trans ?_ (vcdlAtLeft_le_vcdl hBvalid (hBvalid.2.2.1 r0).1 (hBvalid.2.2.1 r0).2)
    unfold vcdlAtLeft
    have hterm : 1 / (4 * (K : ℝ) ^ 2) ≤ (revBefore K).pi r0 * (if (revBefore K).p r0 < (revBefore K).p r0 then
        max 0 ((revBefore K).q r0 - (revBefore K).p r0) else max 0 ((revBefore K).p r0 - (revBefore K).q r0)) := by
      simp only [lt_irrefl, ↓reduceIte, show (revBefore K).p r0 - (revBefore K).q r0 = 1 / (4 * (K : ℝ)) by dsimp [revBefore, r0]; field_simp; ring,
        max_eq_right (show (0 : ℝ) ≤ 1 / (4 * (K : ℝ)) by positivity)]; dsimp [revBefore]; ring_nf; exact le_rfl
    exact le_trans hterm (Finset.single_le_sum
      (f := fun k : Fin K => (revBefore K).pi k * (if (revBefore K).p k < (revBefore K).p r0 then max 0 ((revBefore K).q k - (revBefore K).p r0)
        else max 0 ((revBefore K).p r0 - (revBefore K).q k)))
      (fun r _ => mul_nonneg (hBvalid.1 r) (by split_ifs <;> exact le_max_left _ _)) (Finset.mem_univ r0))
  have hvB_eq : vcdl (revBefore K) = 1 / (4 * (K : ℝ) ^ 2) := le_antisymm hvB_le hvB_ge
  have hvA_half : vcdlAtLeft (revAfter K) (1 / 2) = 1 / (4 * (K : ℝ)) := by
    unfold vcdlAtLeft; rw [Fin.sum_univ_one]
    simp only [show ¬ (revAfter K).p 0 < 1 / 2 by dsimp [revAfter]; norm_num, ↓reduceIte]
    dsimp [revAfter]; rw [show (1 / 2 : ℝ) - (1 / 2 - 1 / (4 * (K : ℝ))) = 1 / (4 * (K : ℝ)) by ring, max_eq_right (by positivity), one_mul]
  have heceA : ece1 (revAfter K) = 1 / (4 * (K : ℝ)) := by
    unfold ece1; rw [Fin.sum_univ_one]; dsimp [revAfter]
    rw [show (1 / 2 : ℝ) - (1 / 2 - 1 / (4 * (K : ℝ))) = 1 / (4 * (K : ℝ)) by ring, abs_of_pos (by positivity), one_mul]
  have hvA_eq : vcdl (revAfter K) = 1 / (4 * (K : ℝ)) :=
    le_antisymm (heceA ▸ vcdl_le_ece1 hAvalid) (hvA_half ▸ vcdlAtLeft_le_vcdl hAvalid (by norm_num) (by norm_num))
  have hv_ratio : vcdl (revAfter K) = (K : ℝ) * vcdl (revBefore K) := by rw [hvA_eq, hvB_eq]; field_simp
  have hcdl_ratio : (K : ℝ) * cdl (revBefore K) ≤ cdl (revAfter K) := by
    have hB := hvB_eq ▸ cdl_le_two_vcdl hBvalid; have hA := hvA_half ▸ two_vcdl_half_le_cdl hAvalid
    have hmul := mul_le_mul_of_nonneg_left hB (le_of_lt hKpos)
    have hsimp : (K : ℝ) * (2 * (1 / (4 * (K : ℝ) ^ 2))) = 2 * (1 / (4 * (K : ℝ))) := by field_simp
    linarith
  -- Step 3: exact scdl_m at m = 8 * K for revBefore K and revAfter K
  have hm8 : 1 ≤ 8 * K := by omega
  have hB_bins : ∀ j : Fin (8 * K + 1),
      binMass (revBefore K) (8 * K) j =
        (if ∃ r : Fin K, j.val = 2 * K + 4 * r.val + 2 then 1 / (K : ℝ) else 0) ∧
      binOutcomeMass (revBefore K) (8 * K) j =
        (if ∃ r : Fin K, j.val = 2 * K + 4 * r.val + 2 then (((j.val - 2 : ℕ) : ℝ) / (8 * (K : ℝ) ^ 2)) else 0) := by
    intro j
    have hw : ∀ r : Fin K, softWeight (8 * K) ((revBefore K).p r) j = if j.val = 2 * K + 4 * r.val + 2 then 1 else 0 := fun r => by
      rw [show (revBefore K).p r = ((2 * K + 4 * r.val + 2 : ℕ) : ℝ) / ((8 * K : ℕ) : ℝ) by dsimp [revBefore]; push_cast; field_simp; ring]
      exact softWeight_grid hm8 (by omega) j
    by_cases hex : ∃ r : Fin K, j.val = 2 * K + 4 * r.val + 2
    · rcases hex with ⟨r0, hr0⟩
      have hhex : ∃ r : Fin K, j.val = 2 * K + 4 * r.val + 2 := ⟨r0, hr0⟩
      have hne0 : ∀ r : Fin K, r ≠ r0 → j.val ≠ 2 * K + 4 * r.val + 2 := fun r hne h => hne (Fin.ext (by omega))
      refine ⟨by unfold binMass; simp only [hhex, ↓reduceIte]; rw [Finset.sum_congr rfl fun r _ => by rw [hw r], Finset.sum_eq_single r0]
                 · simp [revBefore, hr0]
                 · intro r _ hne; simp [hne0 r hne]
                 · simp,
              by unfold binOutcomeMass; simp only [hhex, ↓reduceIte]; rw [Finset.sum_congr rfl fun r _ => by rw [hw r], Finset.sum_eq_single r0]
                 · simp only [revBefore, hr0, ↓reduceIte, mul_one, show 2 * K + 4 * r0.val + 2 - 2 = 2 * K + 4 * r0.val by omega]; push_cast; field_simp; ring
                 · intro r _ hne; simp [hne0 r hne]
                 · simp⟩
    · have hne0 : ∀ r : Fin K, j.val ≠ 2 * K + 4 * r.val + 2 := fun r h => hex ⟨r, h⟩
      exact ⟨by unfold binMass; simp only [hex, ↓reduceIte]; exact Finset.sum_eq_zero fun r _ => by simp [hw r, hne0 r],
             by unfold binOutcomeMass; simp only [hex, ↓reduceIte]; exact Finset.sum_eq_zero fun r _ => by simp [hw r, hne0 r]⟩
  have hsB_le : scdl_m (revBefore K) (8 * K) ≤ 1 / (8 * (K : ℝ) ^ 2) := by
    refine (scdl_m_le_iff _).mpr fun i => ?_; unfold scfdl
    have hterm : ∀ j : Fin (8 * K + 1),
        (if j.val ≤ i.val then max 0 (((8 * K : ℕ) : ℝ) * binOutcomeMass (revBefore K) (8 * K) j - ((i.val + 1 : ℕ) : ℝ) * binMass (revBefore K) (8 * K) j)
         else max 0 ((i.val : ℝ) * binMass (revBefore K) (8 * K) j - ((8 * K : ℕ) : ℝ) * binOutcomeMass (revBefore K) (8 * K) j)) =
        if (∃ r : Fin K, j.val = 2 * K + 4 * r.val + 2) ∧ j.val = i.val + 1 then 1 / (K : ℝ) else 0 := fun j => by
      rw [(hB_bins j).1, (hB_bins j).2]
      by_cases hex : ∃ r : Fin K, j.val = 2 * K + 4 * r.val + 2
      · rcases hex with ⟨r0, hr0⟩
        have hhex : ∃ r : Fin K, j.val = 2 * K + 4 * r.val + 2 := ⟨r0, hr0⟩
        simp only [hhex, ↓reduceIte, true_and]
        rw [show ((8 * K : ℕ) : ℝ) * (((j.val - 2 : ℕ) : ℝ) / (8 * (K : ℝ) ^ 2)) = ((j.val - 2 : ℕ) : ℝ) * (1 / (K : ℝ)) by push_cast; field_simp]
        by_cases hle : j.val ≤ i.val
        · simp only [hle, show j.val ≠ i.val + 1 by omega, ↓reduceIte]
          exact max_eq_left (by have : ((j.val - 2 : ℕ) : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega); nlinarith [show (0 : ℝ) < 1 / (K : ℝ) by positivity])
        · simp only [hle, ↓reduceIte]
          by_cases heq : j.val = i.val + 1
          · simp only [heq, ↓reduceIte, show i.val + 1 - 2 = i.val - 1 by omega]
            rw [Nat.cast_sub (show 1 ≤ i.val by omega), Nat.cast_one,
              show (i.val : ℝ) * (1 / (K : ℝ)) - ((i.val : ℝ) - 1) * (1 / (K : ℝ)) = 1 / (K : ℝ) by ring, max_eq_right (by positivity)]
          · simp only [heq, ↓reduceIte]
            exact max_eq_left (by have : (i.val : ℝ) ≤ ((j.val - 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega); nlinarith [show (0 : ℝ) < 1 / (K : ℝ) by positivity])
      · simp [hex]
    simp_rw [hterm]
    have hsum_le : ∑ j : Fin (8 * K + 1),
        (if (∃ r : Fin K, j.val = 2 * K + 4 * r.val + 2) ∧ j.val = i.val + 1 then 1 / (K : ℝ) else 0) ≤ 1 / (K : ℝ) := by
      by_cases hlt : i.val + 1 < 8 * K + 1
      · rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin (8 * K + 1))]
        · split_ifs; exact le_rfl; positivity
        · intro j _ hne; simp [show j.val ≠ i.val + 1 from fun h => hne (Fin.ext h)]
        · simp
      · rw [Finset.sum_eq_zero fun j _ => by simp [show j.val ≠ i.val + 1 by omega]]; positivity
    calc (1 / ((8 * K : ℕ) : ℝ)) * _ ≤ (1 / ((8 * K : ℕ) : ℝ)) * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 / (8 * (K : ℝ) ^ 2) := by push_cast; ring
  have hsB_ge : 1 / (8 * (K : ℝ) ^ 2) ≤ scdl_m (revBefore K) (8 * K) := by
    let j0 : Fin (8 * K + 1) := ⟨2 * K + 2, by omega⟩
    have h := scfdl_lower_term (revBefore K) ⟨2 * K + 1, by omega⟩ j0 (by dsimp [j0]; omega)
    rw [(hB_bins j0).1, (hB_bins j0).2] at h
    have hex : ∃ r : Fin K, j0.val = 2 * K + 4 * r.val + 2 := ⟨⟨0, by omega⟩, by dsimp [j0]⟩
    simp only [hex, ↓reduceIte, j0, show 2 * K + 2 - 2 = 2 * K by omega] at h
    have hEq : (1 / ((8 * K : ℕ) : ℝ)) * (((2 * K + 1 : ℕ) : ℝ) * (1 / (K : ℝ)) -
        ((8 * K : ℕ) : ℝ) * (((2 * K : ℕ) : ℝ) / (8 * (K : ℝ) ^ 2))) = 1 / (8 * (K : ℝ) ^ 2) := by push_cast; field_simp; ring
    linarith
  have hsB_eq : scdl_m (revBefore K) (8 * K) = 1 / (8 * (K : ℝ) ^ 2) := le_antisymm hsB_le hsB_ge
  have hA_bins : ∀ j : Fin (8 * K + 1),
      binMass (revAfter K) (8 * K) j = (if j.val = 4 * K then 1 else 0) ∧
      binOutcomeMass (revAfter K) (8 * K) j =
        (if j.val = 4 * K then 1 / 2 - 1 / (4 * (K : ℝ)) else 0) := by
    intro j
    have hw : softWeight (8 * K) ((revAfter K).p 0) j = if j.val = 4 * K then 1 else 0 := by
      have hp : (revAfter K).p 0 = ((4 * K : ℕ) : ℝ) / ((8 * K : ℕ) : ℝ) := by
        dsimp [revAfter]; push_cast; field_simp; ring
      rw [hp]; exact softWeight_grid hm8 (by omega) j
    exact ⟨by unfold binMass; rw [Fin.sum_univ_one, hw]; dsimp [revAfter]; simp,
      by unfold binOutcomeMass; rw [Fin.sum_univ_one, hw]; dsimp [revAfter]; split_ifs <;> ring⟩
  have hsA_le : scdl_m (revAfter K) (8 * K) ≤ 1 / (8 * (K : ℝ)) := by
    have h := scdl_m_two_grid_points (D := revAfter K) (m := 8 * K) hm8 (j0 := 4 * K) (by omega) (by omega)
      (fun j _ h1 => ⟨by rw [(hA_bins j).1]; simp [h1], by rw [(hA_bins j).2]; simp [h1]⟩)
      (by rw [(hA_bins ⟨0, by omega⟩).1]; simp [show (0 : ℕ) ≠ 4 * K by omega])
      (by rw [(hA_bins ⟨0, by omega⟩).2]; simp [show (0 : ℕ) ≠ 4 * K by omega])
      (by rw [(hA_bins ⟨4 * K, by omega⟩).1]; simp)
      (by rw [(hA_bins ⟨4 * K, by omega⟩).1, (hA_bins ⟨4 * K, by omega⟩).2]; simp only [↓reduceIte, mul_one]
          have hQ : ((8 * K : ℕ) : ℝ) * (1 / 2 - 1 / (4 * (K : ℝ))) = 4 * (K : ℝ) - 2 := by push_cast; field_simp; ring
          rw [hQ]; push_cast; linarith)
    rw [(hA_bins ⟨4 * K, by omega⟩).1, (hA_bins ⟨4 * K, by omega⟩).2] at h
    simp only [↓reduceIte, mul_one] at h
    have hEq : (((4 * K - 1 : ℕ) : ℝ)) - ((8 * K : ℕ) : ℝ) * (1 / 2 - 1 / (4 * (K : ℝ))) = 1 := by
      rw [Nat.cast_sub (show 1 ≤ 4 * K by omega)]; push_cast; field_simp; ring
    rw [hEq, max_eq_right (by norm_num)] at h
    have hR : (1 / ((8 * K : ℕ) : ℝ)) * 1 = 1 / (8 * (K : ℝ)) := by push_cast; ring
    linarith
  have hsA_ge : 1 / (8 * (K : ℝ)) ≤ scdl_m (revAfter K) (8 * K) := by
    have h := scfdl_lower_term (revAfter K) (⟨4 * K - 1, by omega⟩ : Fin (8 * K + 1))
      (⟨4 * K, by omega⟩ : Fin (8 * K + 1)) (by dsimp; omega)
    rw [(hA_bins ⟨4 * K, by omega⟩).1, (hA_bins ⟨4 * K, by omega⟩).2] at h
    simp only [↓reduceIte, mul_one] at h
    have hEq : (1 / ((8 * K : ℕ) : ℝ)) * (((4 * K - 1 : ℕ) : ℝ) -
        ((8 * K : ℕ) : ℝ) * (1 / 2 - 1 / (4 * (K : ℝ)))) = 1 / (8 * (K : ℝ)) := by
      rw [Nat.cast_sub (show 1 ≤ 4 * K by omega)]; push_cast; field_simp; ring
    linarith
  have hsA_eq : scdl_m (revAfter K) (8 * K) = 1 / (8 * (K : ℝ)) := le_antisymm hsA_le hsA_ge
  have hs_ratio : scdl_m (revAfter K) (8 * K) = (K : ℝ) * scdl_m (revBefore K) (8 * K) := by
    rw [hsA_eq, hsB_eq]; field_simp
  exact ⟨hBvalid, hAvalid, hbas.2.2.1, hbas.2.2.2.1, hbas.2.2.2.2, hv_ratio, hs_ratio, hcdl_ratio⟩

/-! ### 3. Main Theorem 4(c): Pure Algebraic Fourier–Motzkin Farkas & `LP-SCDL` Strong Duality -/

def LinearSysFeas {M N : ℕ} (A : Fin M → Fin N → ℝ) (b : Fin M → ℝ) : Prop :=
  ∃ x : Fin N → ℝ, ∀ i : Fin M, ∑ j : Fin N, A i j * x j ≤ b i

def FarkasRef {M N : ℕ} (A : Fin M → Fin N → ℝ) (b : Fin M → ℝ) : Prop :=
  ∃ y : Fin M → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j = 0) ∧ ∑ i, y i * b i < 0

private theorem sum_dite_sub {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (g : {a : α // P a} → ℝ) :
    ∑ a : α, (if h : P a then g ⟨a, h⟩ else 0) = ∑ u : {a : α // P a}, g u := by
  have h1 : (∑ a : α, if h : P a then g ⟨a, h⟩ else 0) =
      ∑ a ∈ Finset.univ.filter P, if h : P a then g ⟨a, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => by by_cases h : P a <;> simp [h]
  rw [h1]
  refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun u _ => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
    (fun a ha => by simp [(Finset.mem_filter.mp ha).2])

private theorem sum_mul_swap {M N : ℕ} (y : Fin M → ℝ) (A : Fin M → Fin N → ℝ) (x : Fin N → ℝ) :
    ∑ i : Fin M, y i * (∑ j : Fin N, A i j * x j) =
      ∑ j : Fin N, (∑ i : Fin M, y i * A i j) * x j := by
  calc ∑ i : Fin M, y i * (∑ j : Fin N, A i j * x j)
      = ∑ i : Fin M, ∑ j : Fin N, y i * A i j * x j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin N, ∑ i : Fin M, y i * A i j * x j := Finset.sum_comm
    _ = ∑ j : Fin N, (∑ i : Fin M, y i * A i j) * x j := by
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]

/-- Pure algebraic Strong Farkas Lemma via finite Fourier–Motzkin elimination on `ℝ^N`. -/
theorem algebraic_farkas_strong : ∀ {N M : ℕ} (A : Fin M → Fin N → ℝ) (b : Fin M → ℝ),
    ¬ LinearSysFeas A b → FarkasRef A b
  | 0, M, A, b, hinf => by
    have hex : ∃ i : Fin M, b i < 0 := by
      by_contra hno; push Not at hno
      exact hinf ⟨Fin.elim0, fun i => by simpa using hno i⟩
    rcases hex with ⟨i0, hi0⟩
    exact ⟨fun i => if i = i0 then 1 else 0,
      fun i => by by_cases h : i = i0 <;> simp [h], fun j => Fin.elim0 j, by simp [hi0]⟩
  | N + 1, M, A, b, hinf => by
    let E := {i : Fin M // A i 0 = 0} ⊕ ({i : Fin M // 0 < A i 0} × {k : Fin M // A k 0 < 0})
    let M' : ℕ := Fintype.card E
    let e : Fin M' ≃ E := (Fintype.equivFin E).symm
    let Ael : Fin M' → Fin N → ℝ := fun idx j => match e idx with
      | Sum.inl ⟨i, _⟩ => A i j.succ
      | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * A i j.succ + A i 0 * A k j.succ
    let bel : Fin M' → ℝ := fun idx => match e idx with
      | Sum.inl ⟨i, _⟩ => b i
      | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * b i + A i 0 * b k
    have hel_inf : ¬ LinearSysFeas Ael bel := by
      rintro ⟨x', hx'⟩
      let res : Fin M → ℝ := fun i => b i - ∑ j : Fin N, A i j.succ * x' j
      have hzero : ∀ i : Fin M, A i 0 = 0 → 0 ≤ res i := fun i hi => by
        have h := hx' (e.symm (Sum.inl ⟨i, hi⟩))
        dsimp only [Ael, bel] at h; rw [Equiv.apply_symm_apply] at h; dsimp only [res]; linarith
      have hpair : ∀ i k : Fin M, 0 < A i 0 → A k 0 < 0 → res k / A k 0 ≤ res i / A i 0 := by
        intro i k hi hk
        have h := hx' (e.symm (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩)))
        dsimp only [Ael, bel] at h; rw [Equiv.apply_symm_apply] at h
        have hsum : ∑ j : Fin N, ((-A k 0) * A i j.succ + A i 0 * A k j.succ) * x' j =
            (-A k 0) * (∑ j : Fin N, A i j.succ * x' j) + A i 0 * (∑ j : Fin N, A k j.succ * x' j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hneg : 0 < -A k 0 := by linarith
        rw [← neg_div_neg_eq, div_le_div_iff₀ hneg hi]; dsimp only [res]; linarith
      set Ipos := Finset.univ.filter (fun i : Fin M => 0 < A i 0)
      set Ineg := Finset.univ.filter (fun k : Fin M => A k 0 < 0)
      have hx0 : ∃ x0 : ℝ, (∀ i, 0 < A i 0 → x0 ≤ res i / A i 0) ∧
          (∀ k, A k 0 < 0 → res k / A k 0 ≤ x0) := by
        by_cases hne : Ineg.Nonempty
        · exact ⟨Ineg.sup' hne (fun k => res k / A k 0),
            fun i hi => Finset.sup'_le hne _ fun k hk => hpair i k hi (Finset.mem_filter.mp hk).2,
            fun k hk => Finset.le_sup' (fun k => res k / A k 0) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩
        · by_cases hpe : Ipos.Nonempty
          · exact ⟨Ipos.inf' hpe (fun i => res i / A i 0),
              fun i hi => Finset.inf'_le (fun i => res i / A i 0) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
              fun k hk => absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩ hne⟩
          · exact ⟨0, fun i hi => absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩ hpe,
              fun k hk => absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩ hne⟩
      rcases hx0 with ⟨x0, hup, hlo⟩
      apply hinf; refine ⟨Fin.cons x0 x', fun i => ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rcases lt_trichotomy (A i 0) 0 with hlt | heq | hgt
      · have hk := hlo i hlt; have hneg : 0 < -A i 0 := by linarith
        rw [← neg_div_neg_eq, div_le_iff₀ hneg] at hk; dsimp only [res] at hk; linarith
      · have hz := hzero i heq; dsimp only [res] at hz; rw [heq, zero_mul, zero_add]; linarith
      · have hi := hup i hgt; rw [le_div_iff₀ hgt] at hi; dsimp only [res] at hi; linarith
    rcases algebraic_farkas_strong Ael bel hel_inf with ⟨yel, hy0, hyA, hyb⟩
    let yZ : Fin M → ℝ := fun i => if h : A i 0 = 0 then yel (e.symm (Sum.inl ⟨i, h⟩)) else 0
    let yP : Fin M → Fin M → ℝ := fun i k =>
      if hi : 0 < A i 0 then if hk : A k 0 < 0 then yel (e.symm (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩))) else 0 else 0
    let y : Fin M → ℝ := fun r => yZ r + (∑ k, (-A k 0) * yP r k) + (∑ i, A i 0 * yP i r)
    have hlift : ∀ f : Fin M → ℝ, ∑ r : Fin M, y r * f r =
        ∑ idx : Fin M', yel idx * match e idx with
          | Sum.inl ⟨i, _⟩ => f i
          | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * f i + A i 0 * f k := by
      intro f
      have hsplit : ∑ r : Fin M, y r * f r = (∑ r, yZ r * f r) +
          (∑ r, ∑ k, (-A k 0) * yP r k * f r) + (∑ r, ∑ i, A i 0 * yP i r * f r) := by
        have h1 : ∀ r, y r * f r = yZ r * f r + (∑ k, (-A k 0) * yP r k * f r) +
            (∑ i, A i 0 * yP i r * f r) := fun r => by
          dsimp only [y]; rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        simp_rw [h1, Finset.sum_add_distrib]
      have htermZ : ∑ r : Fin M, yZ r * f r =
          ∑ u : {i : Fin M // A i 0 = 0}, yel (e.symm (Sum.inl u)) * f u.1 := by
        have hrew : ∀ r, yZ r * f r = if h : A r 0 = 0 then yel (e.symm (Sum.inl ⟨r, h⟩)) * f r else 0 :=
          fun r => by dsimp only [yZ]; split_ifs <;> simp
        simp_rw [hrew]
        exact sum_dite_sub (fun r : Fin M => A r 0 = 0) (fun u => yel (e.symm (Sum.inl u)) * f u.1)
      have htermP : (∑ r, ∑ k, (-A k 0) * yP r k * f r) + (∑ r, ∑ i, A i 0 * yP i r * f r) =
          ∑ p : {i : Fin M // 0 < A i 0} × {k : Fin M // A k 0 < 0},
            yel (e.symm (Sum.inr p)) * ((-A p.2.1 0) * f p.1.1 + A p.1.1 0 * f p.2.1) := by
        have hsw : (∑ r, ∑ i, A i 0 * yP i r * f r) = ∑ i, ∑ k, A i 0 * yP i k * f k := Finset.sum_comm
        rw [hsw, ← Finset.sum_add_distrib]
        have hcomb : ∀ i : Fin M, (∑ k, (-A k 0) * yP i k * f i) + (∑ k, A i 0 * yP i k * f k) =
            if hi : 0 < A i 0 then
              ∑ k : {k : Fin M // A k 0 < 0}, yel (e.symm (Sum.inr (⟨i, hi⟩, k))) * ((-A k.1 0) * f i + A i 0 * f k.1)
            else 0 := by
          intro i; rw [← Finset.sum_add_distrib]
          by_cases hi : 0 < A i 0
          · simp only [hi, ↓reduceDIte]
            have hin : ∀ k, (-A k 0) * yP i k * f i + A i 0 * yP i k * f k =
                if hk : A k 0 < 0 then yel (e.symm (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩))) * ((-A k 0) * f i + A i 0 * f k)
                else 0 := fun k => by dsimp only [yP]; simp only [hi, ↓reduceDIte]; split_ifs <;> ring
            simp_rw [hin]
            exact sum_dite_sub (fun k : Fin M => A k 0 < 0)
              (fun k => yel (e.symm (Sum.inr (⟨i, hi⟩, k))) * ((-A k.1 0) * f i + A i 0 * f k.1))
          · simp only [hi, ↓reduceDIte]; refine Finset.sum_eq_zero fun k _ => ?_
            dsimp only [yP]; simp only [hi, ↓reduceDIte]; ring
        simp_rw [hcomb]
        rw [sum_dite_sub (fun i : Fin M => 0 < A i 0)
          (fun i => ∑ k : {k : Fin M // A k 0 < 0},
            yel (e.symm (Sum.inr (i, k))) * ((-A k.1 0) * f i.1 + A i.1 0 * f k.1)),
          Fintype.sum_prod_type]
      rw [hsplit, add_assoc, htermZ, htermP]
      have heq := Equiv.sum_comp e.symm (fun idx : Fin M' => yel idx * match e idx with
        | Sum.inl ⟨i, _⟩ => f i
        | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * f i + A i 0 * f k)
      rw [← heq, Fintype.sum_sum_type]
      congr 1 <;> refine Finset.sum_congr rfl fun u _ => by simp
    refine ⟨y, fun r => ?_, fun j => ?_, ?_⟩
    · have hZ0 : 0 ≤ yZ r := by dsimp only [yZ]; split_ifs; exact hy0 _; exact le_rfl
      have hP1 : 0 ≤ ∑ k, (-A k 0) * yP r k := Finset.sum_nonneg fun k _ => by
        dsimp only [yP]; split_ifs with hi hk
        · exact mul_nonneg (by linarith) (hy0 _)
        · simp
        · simp
      have hP2 : 0 ≤ ∑ i, A i 0 * yP i r := Finset.sum_nonneg fun i _ => by
        dsimp only [yP]; split_ifs with hi hk
        · exact mul_nonneg (le_of_lt hi) (hy0 _)
        · simp
        · simp
      dsimp only [y]; linarith
    · refine Fin.cases ?_ ?_ j
      · rw [hlift (fun r => A r 0)]
        refine Finset.sum_eq_zero fun idx _ => by cases he : e idx with
          | inl u => simp [u.2]
          | inr p => ring
      · intro j'; rw [hlift (fun r => A r j'.succ)]; convert hyA j' using 1
    · rw [hlift b]; convert hyb using 1

/-- Pure algebraic Strong LP Duality via self-dual Farkas (zero topology / compactness). -/
theorem std_lp_strong_duality {M N : ℕ} (A : Fin M → Fin N → ℝ) (b : Fin M → ℝ) (c : Fin N → ℝ)
    (z0 : Fin N → ℝ) (hz0 : ∀ j, 0 ≤ z0 j) (hAz0 : ∀ i, ∑ j, A i j * z0 j ≤ b i)
    (y0 : Fin M → ℝ) (hy0 : ∀ i, 0 ≤ y0 i) (hAy0 : ∀ j, c j ≤ ∑ i, y0 i * A i j) :
    ∃ (z : Fin N → ℝ) (y : Fin M → ℝ),
      (∀ j, 0 ≤ z j) ∧ (∀ i, ∑ j, A i j * z j ≤ b i) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ j, c j ≤ ∑ i, y i * A i j) ∧
      ∑ j, c j * z j = ∑ i, y i * b i := by
  let R : ℕ := Fintype.card (Fin M ⊕ Fin N ⊕ Fin N ⊕ Fin M ⊕ Unit)
  let eR : Fin R ≃ (Fin M ⊕ Fin N ⊕ Fin N ⊕ Fin M ⊕ Unit) :=
    (Fintype.equivFin (Fin M ⊕ Fin N ⊕ Fin N ⊕ Fin M ⊕ Unit)).symm
  let Acomb : Fin R → Fin (N + M) → ℝ := fun r col =>
    Fin.addCases (m := N) (n := M)
      (fun j => match eR r with
        | Sum.inl i => A i j
        | Sum.inr (Sum.inl j') => if j' = j then -1 else 0
        | Sum.inr (Sum.inr (Sum.inl _)) => 0
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => -c j)
      (fun i => match eR r with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr (Sum.inl j')) => -A i j'
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl i'))) => if i' = i then -1 else 0
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => b i) col
  let bcomb : Fin R → ℝ := fun r => match eR r with
    | Sum.inl i => b i
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl j')) => -c j'
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => 0
  have hfeas : LinearSysFeas Acomb bcomb := by
    by_contra hinf
    rcases algebraic_farkas_strong Acomb bcomb hinf with ⟨Y, hY0, hYA, hYb⟩
    let v : Fin M → ℝ := fun i => Y (eR.symm (Sum.inl i))
    let r_m : Fin N → ℝ := fun j => Y (eR.symm (Sum.inr (Sum.inl j)))
    let w : Fin N → ℝ := fun j => Y (eR.symm (Sum.inr (Sum.inr (Sum.inl j))))
    let q_m : Fin M → ℝ := fun i => Y (eR.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    let t : ℝ := Y (eR.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
    have hv0 : ∀ i, 0 ≤ v i := fun i => hY0 _
    have hr0 : ∀ j, 0 ≤ r_m j := fun j => hY0 _
    have hw0 : ∀ j, 0 ≤ w j := fun j => hY0 _
    have hq0 : ∀ i, 0 ≤ q_m i := fun i => hY0 _
    have ht0 : 0 ≤ t := hY0 _
    have hAv : ∀ j, t * c j ≤ ∑ i, v i * A i j := fun j => by
      have hj := hYA (Fin.castAdd M j)
      rw [← Equiv.sum_comp eR.symm] at hj
      simp only [Acomb, Equiv.apply_symm_apply, Fin.addCases_left, Fintype.sum_sum_type,
        Fintype.sum_unique] at hj
      have hmul : ∑ x : Fin N, Y (eR.symm (Sum.inr (Sum.inl x))) * (if x = j then (-1 : ℝ) else 0) =
          -r_m j := by simp [r_m]
      simp only [mul_zero, Finset.sum_const_zero, zero_add] at hj
      rw [hmul] at hj
      dsimp only [v, t]; linarith [hr0 j]
    have hAw : ∀ i, ∑ j, A i j * w j ≤ t * b i := fun i => by
      have hi := hYA (Fin.natAdd N i)
      rw [← Equiv.sum_comp eR.symm] at hi
      simp only [Acomb, Equiv.apply_symm_apply, Fin.addCases_right, Fintype.sum_sum_type,
        Fintype.sum_unique] at hi
      have hmul : ∑ x : Fin M, Y (eR.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) *
          (if x = i then (-1 : ℝ) else 0) = -q_m i := by simp [q_m]
      have hneg : ∑ j : Fin N, w j * (-A i j) = -(∑ j : Fin N, A i j * w j) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      simp only [mul_zero, Finset.sum_const_zero, zero_add] at hi
      rw [hmul] at hi
      have hrew : ∑ j : Fin N, Y (eR.symm (Sum.inr (Sum.inr (Sum.inl j)))) * -A i j =
          -(∑ j : Fin N, A i j * w j) := hneg
      rw [hrew] at hi
      dsimp only [t] at *; linarith [hq0 i]
    have hstrict : ∑ i, v i * b i < ∑ j, c j * w j := by
      rw [← Equiv.sum_comp eR.symm] at hYb
      simp only [bcomb, Equiv.apply_symm_apply, Fintype.sum_sum_type,
        mul_zero, Finset.sum_const_zero, add_zero, zero_add] at hYb
      have hneg : ∑ j : Fin N, Y (eR.symm (Sum.inr (Sum.inr (Sum.inl j)))) * -c j =
          -(∑ j : Fin N, c j * w j) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by dsimp [w]; ring
      rw [hneg] at hYb; dsimp only [v]; linarith
    rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
    · have hcw0 : ∑ j, c j * w j ≤ 0 := by
        calc ∑ j, c j * w j
            ≤ ∑ j, (∑ i, y0 i * A i j) * w j :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAy0 j) (hw0 j)
          _ = ∑ i, y0 i * (∑ j, A i j * w j) := (sum_mul_swap y0 A w).symm
          _ ≤ ∑ i, y0 i * (t * b i) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAw i) (hy0 i)
          _ = 0 := by rw [← ht_eq]; simp
      have hvb0 : 0 ≤ ∑ i, v i * b i := by
        calc (0 : ℝ) = ∑ j, (t * c j) * z0 j := by rw [← ht_eq]; simp
          _ ≤ ∑ j, (∑ i, v i * A i j) * z0 j :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAv j) (hz0 j)
          _ = ∑ i, v i * (∑ j, A i j * z0 j) := (sum_mul_swap v A z0).symm
          _ ≤ ∑ i, v i * b i :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAz0 i) (hv0 i)
      linarith
    · have htcw : t * ∑ j, c j * w j ≤ t * ∑ i, v i * b i := by
        calc t * ∑ j, c j * w j
            = ∑ j, (t * c j) * w j := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j, (∑ i, v i * A i j) * w j :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAv j) (hw0 j)
          _ = ∑ i, v i * (∑ j, A i j * w j) := (sum_mul_swap v A w).symm
          _ ≤ ∑ i, v i * (t * b i) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAw i) (hv0 i)
          _ = t * ∑ i, v i * b i := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      nlinarith
  rcases hfeas with ⟨xy, hxy⟩
  let z : Fin N → ℝ := fun j => xy (Fin.castAdd M j)
  let y : Fin M → ℝ := fun i => xy (Fin.natAdd N i)
  have hz0' : ∀ j, 0 ≤ z j := fun j => by
    have h := hxy (eR.symm (Sum.inr (Sum.inl j)))
    rw [Fin.sum_univ_add] at h
    simp only [Acomb, bcomb, Equiv.apply_symm_apply, Fin.addCases_left, Fin.addCases_right,
      zero_mul, Finset.sum_const_zero, add_zero] at h
    have h1 : ∑ x : Fin N, (if j = x then (-1 : ℝ) else 0) * xy (Fin.castAdd M x) = -z j := by
      simp [z]
    linarith
  have hAz' : ∀ i, ∑ j, A i j * z j ≤ b i := fun i => by
    have h := hxy (eR.symm (Sum.inl i))
    rw [Fin.sum_univ_add] at h
    simpa [Acomb, bcomb, Equiv.apply_symm_apply, Fin.addCases_left, Fin.addCases_right, z] using h
  have hy0' : ∀ i, 0 ≤ y i := fun i => by
    have h := hxy (eR.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    rw [Fin.sum_univ_add] at h
    simp only [Acomb, bcomb, Equiv.apply_symm_apply, Fin.addCases_left, Fin.addCases_right,
      zero_mul, Finset.sum_const_zero, zero_add] at h
    have h1 : ∑ x : Fin M, (if i = x then (-1 : ℝ) else 0) * xy (Fin.natAdd N x) = -y i := by
      simp [y]
    linarith
  have hAy' : ∀ j, c j ≤ ∑ i, y i * A i j := fun j => by
    have h := hxy (eR.symm (Sum.inr (Sum.inr (Sum.inl j))))
    rw [Fin.sum_univ_add] at h
    simp only [Acomb, bcomb, Equiv.apply_symm_apply, Fin.addCases_left, Fin.addCases_right,
      zero_mul, Finset.sum_const_zero, zero_add] at h
    have h1 : ∑ i : Fin M, -A i j * xy (Fin.natAdd N i) = -(∑ i : Fin M, y i * A i j) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by dsimp [y]; ring
    linarith
  have hrev : ∑ i, y i * b i ≤ ∑ j, c j * z j := by
    have h := hxy (eR.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
    rw [Fin.sum_univ_add] at h
    simp only [Acomb, bcomb, Equiv.apply_symm_apply, Fin.addCases_left, Fin.addCases_right] at h
    have h1 : ∑ j : Fin N, -c j * xy (Fin.castAdd M j) = -(∑ j : Fin N, c j * z j) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by dsimp [z]; ring
    have h2 : ∑ i : Fin M, b i * xy (Fin.natAdd N i) = ∑ i : Fin M, y i * b i :=
      Finset.sum_congr rfl fun i _ => by dsimp [y]; ring
    linarith
  have hweak : ∑ j, c j * z j ≤ ∑ i, y i * b i := by
    calc ∑ j, c j * z j
        ≤ ∑ j, (∑ i, y i * A i j) * z j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAy' j) (hz0' j)
      _ = ∑ i, y i * (∑ j, A i j * z j) := (sum_mul_swap y A z).symm
      _ ≤ ∑ i, y i * b i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAz' i) (hy0' i)
  exact ⟨z, y, hz0', hAz', hy0', hAy', le_antisymm hweak hrev⟩

/-- Exact grid-channel validity, `binMass`/`binOutcomeMass` formulas, and `LP-SCDL` equivalence. -/
theorem gridChannelDist_equiv {n m : ℕ} {lam theta : Fin n → ℝ} {ε : ℝ}
    (hm : 1 ≤ m) (hθ : ∀ e, 0 ≤ theta e ∧ theta e ≤ 1) (hlam1 : ∑ e, lam e = 1) (hε : 0 ≤ ε)
    (x : Fin n → Fin (m + 1) → ℝ) (hx0 : ∀ e j, 0 ≤ x e j) (hxlam : ∀ e, ∑ j, x e j = lam e) :
    (gridChannelDist theta x).Valid ∧
    (∀ j, binMass (gridChannelDist theta x) m j = ∑ e, x e j) ∧
    (∀ j, binOutcomeMass (gridChannelDist theta x) m j = ∑ e, x e j * theta e) ∧
    ((∃ s, LPSCDLFeasible lam theta ε x s) ↔ scdl_m (gridChannelDist theta x) m ≤ ε) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hValid : (gridChannelDist theta x).Valid := by
    refine ⟨fun j => by dsimp [gridChannelDist]; exact Finset.sum_nonneg fun e _ => hx0 e j,
      ?_, fun j => ?_, fun j => ?_, ?_⟩
    · dsimp [gridChannelDist]; rw [Finset.sum_comm]; simp_rw [hxlam]; exact hlam1
    · dsimp [gridChannelDist]
      exact ⟨by positivity, (div_le_one hmpos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
    · dsimp [gridChannelDist]
      split_ifs with h0
      · norm_num
      · have hpi_pos : 0 < ∑ e : Fin n, x e j :=
          lt_of_le_of_ne (Finset.sum_nonneg fun e _ => hx0 e j) (Ne.symm h0)
        refine ⟨div_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (hx0 e j) (hθ e).1) (le_of_lt hpi_pos),
          (div_le_one hpi_pos).mpr (Finset.sum_le_sum fun e _ => ?_)⟩
        nlinarith [hx0 e j, (hθ e).2]
    · intro j1 j2 h; dsimp [gridChannelDist] at h
      have h1 : (j1.val : ℝ) = (j2.val : ℝ) := (div_left_inj₀ (ne_of_gt hmpos)).mp h
      exact Fin.ext (by exact_mod_cast h1)
  have hbm : ∀ j : Fin (m + 1), binMass (gridChannelDist theta x) m j = ∑ e, x e j := by
    intro j; unfold binMass
    have hw : ∀ k : Fin (m + 1), softWeight m ((gridChannelDist theta x).p k) j =
        if j.val = k.val then 1 else 0 := fun k => softWeight_grid hm (Nat.le_of_lt_succ k.isLt) j
    simp_rw [hw]; rw [Finset.sum_eq_single j]
    · simp [gridChannelDist]
    · intro k _ hne; have : j.val ≠ k.val := fun h => hne (Fin.ext h.symm); simp [this]
    · simp
  have hbo : ∀ j : Fin (m + 1), binOutcomeMass (gridChannelDist theta x) m j = ∑ e, x e j * theta e := by
    intro j; unfold binOutcomeMass
    have hw : ∀ k : Fin (m + 1), softWeight m ((gridChannelDist theta x).p k) j =
        if j.val = k.val then 1 else 0 := fun k => softWeight_grid hm (Nat.le_of_lt_succ k.isLt) j
    simp_rw [hw]; rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one, gridChannelDist]
      split_ifs with h0
      · rw [h0, zero_mul]
        symm; refine Finset.sum_eq_zero fun e _ => ?_
        have hxe : x e j = 0 := by
          have hle := Finset.single_le_sum (f := fun e' => x e' j) (fun e' _ => hx0 e' j) (Finset.mem_univ e)
          linarith [hx0 e j]
        rw [hxe, zero_mul]
      · exact mul_div_cancel₀ _ h0
    · intro k _ hne; have : j.val ≠ k.val := fun h => hne (Fin.ext h.symm); simp [this]
    · simp
  have hscfdl_eq : ∀ (i : Fin m),
      scfdl (gridChannelDist theta x) m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
      (1 / (m : ℝ)) * ∑ j : Fin (m + 1), max 0
        (if j.val ≤ i.val then ∑ e : Fin n, x e j * ((m : ℝ) * theta e - ((i.val + 1 : ℕ) : ℝ))
         else ∑ e : Fin n, x e j * ((i.val : ℝ) - (m : ℝ) * theta e)) := by
    intro i; unfold scfdl; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbm j, hbo j]; split_ifs <;>
      (congr 1; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ => by ring)
  refine ⟨hValid, hbm, hbo, ⟨fun ⟨s, _, hs0, _, hhinge, hbud⟩ => (scdl_m_le_iff _).mpr fun i => ?_, fun hscdl => ?_⟩⟩
  · by_cases him : i.val < m
    · let i' : Fin m := ⟨i.val, him⟩
      rw [show i = ⟨i'.val, Nat.lt_succ_of_lt i'.isLt⟩ from Fin.ext rfl, hscfdl_eq i']
      have hle : ∑ j : Fin (m + 1), max 0 _ ≤ ∑ j : Fin (m + 1), (m : ℝ) * s i' j :=
        Finset.sum_le_sum fun j _ => max_le (mul_nonneg (le_of_lt hmpos) (hs0 i' j)) (hhinge i' j)
      calc (1 / (m : ℝ)) * _ ≤ (1 / (m : ℝ)) * ∑ j : Fin (m + 1), (m : ℝ) * s i' j := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ∑ j : Fin (m + 1), s i' j := by rw [← Finset.mul_sum]; field_simp
        _ ≤ ε := hbud i'
    · rw [show i = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by dsimp; have := i.isLt; omega), scfdl_top_eq_zero hValid]; exact hε
  · let s : Fin m → Fin (m + 1) → ℝ := fun i j => (1 / (m : ℝ)) * max 0
      (if j.val ≤ i.val then ∑ e : Fin n, x e j * ((m : ℝ) * theta e - ((i.val + 1 : ℕ) : ℝ))
       else ∑ e : Fin n, x e j * ((i.val : ℝ) - (m : ℝ) * theta e))
    refine ⟨s, hx0, fun i j => by dsimp [s]; positivity, hxlam, fun i j => ?_, fun i => ?_⟩
    · dsimp only [s]
      set term : ℝ := if j.val ≤ i.val then ∑ e : Fin n, x e j * ((m : ℝ) * theta e - ((i.val + 1 : ℕ) : ℝ))
        else ∑ e : Fin n, x e j * ((i.val : ℝ) - (m : ℝ) * theta e)
      rw [show (m : ℝ) * ((1 / (m : ℝ)) * max 0 term) = max 0 term by field_simp]; exact le_max_right _ _
    · rw [show ∑ j : Fin (m + 1), s i j = scfdl (gridChannelDist theta x) m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ by
        rw [hscfdl_eq i, Finset.mul_sum]]; exact le_trans (scfdl_le_scdl_m _ _) hscdl

/-- Complete discharge of **Main Theorem 4(c)**: `LP-SCDL` equivalence, weak & strong duality. -/
theorem mainTheorem4c_holds (n m : ℕ) (lam theta : Fin n → ℝ) (u : Fin (m + 1) → ℝ) (ε : ℝ)
    (_hn : 1 ≤ n) (hm : 1 ≤ m) (hlam0 : ∀ e, 0 ≤ lam e) (hlam1 : ∑ e, lam e = 1)
    (hθ : ∀ e, 0 ≤ theta e ∧ theta e ≤ 1) (hε : 0 ≤ ε) :
    (∀ (x : Fin n → Fin (m + 1) → ℝ),
      (∀ e j, 0 ≤ x e j) → (∀ e, ∑ j, x e j = lam e) →
      (gridChannelDist theta x).Valid ∧
      ((∃ s, LPSCDLFeasible lam theta ε x s) ↔ scdl_m (gridChannelDist theta x) m ≤ ε)) ∧
    (∀ x s ψ α β, LPSCDLFeasible lam theta ε x s → LPSCDLDualFeasible theta u ψ α β →
      lpSCDLObj u x ≤ lpSCDLDualObj lam ε ψ α) ∧
    (∃ x s ψ α β, LPSCDLFeasible lam theta ε x s ∧ LPSCDLDualFeasible theta u ψ α β ∧
      lpSCDLObj u x = lpSCDLDualObj lam ε ψ α) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let c_ij : Fin n → Fin m → Fin (m + 1) → ℝ := fun e i j =>
    if j.val ≤ i.val then (m : ℝ) * theta e - ((i.val + 1 : ℕ) : ℝ)
    else (i.val : ℝ) - (m : ℝ) * theta e
  refine ⟨fun x hx0 hxlam => ?_, fun x s ψ α β hP hD => ?_, ?_⟩
  · have h := gridChannelDist_equiv hm hθ hlam1 hε x hx0 hxlam
    exact ⟨h.1, h.2.2.2⟩
  · rcases hP with ⟨hx0, hs0, hxlam, hhinge, hbud⟩
    rcases hD with ⟨hα0, hβ, hdual⟩
    have hstep1 : (m : ℝ) * lpSCDLObj u x ≤
        (m : ℝ) * (∑ e : Fin n, lam e * ψ e) +
        ∑ i : Fin m, ∑ j : Fin (m + 1), β i j * (∑ e : Fin n, x e j * c_ij e i j) := by
      have hsum_ineq : ∑ e : Fin n, ∑ j : Fin (m + 1), x e j * ((m : ℝ) * u j) ≤
          ∑ e : Fin n, ∑ j : Fin (m + 1),
            x e j * ((m : ℝ) * ψ e + ∑ i : Fin m, β i j * c_ij e i j) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hdual e j) (hx0 e j)
      have hlhs : ∑ e : Fin n, ∑ j : Fin (m + 1), x e j * ((m : ℝ) * u j) = (m : ℝ) * lpSCDLObj u x := by
        unfold lpSCDLObj; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hrhs : ∑ e : Fin n, ∑ j : Fin (m + 1),
            x e j * ((m : ℝ) * ψ e + ∑ i : Fin m, β i j * c_ij e i j) =
          (m : ℝ) * (∑ e : Fin n, lam e * ψ e) +
          ∑ i : Fin m, ∑ j : Fin (m + 1), β i j * (∑ e : Fin n, x e j * c_ij e i j) := by
        have hsp : ∀ e : Fin n, ∑ j : Fin (m + 1),
              x e j * ((m : ℝ) * ψ e + ∑ i : Fin m, β i j * c_ij e i j) =
            (m : ℝ) * (lam e * ψ e) +
            ∑ j : Fin (m + 1), ∑ i : Fin m, β i j * (x e j * c_ij e i j) := by
          intro e
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_mul, hxlam e]; ring
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        calc ∑ e : Fin n, ∑ j : Fin (m + 1), ∑ i : Fin m, β i j * (x e j * c_ij e i j)
            = ∑ j : Fin (m + 1), ∑ e : Fin n, ∑ i : Fin m, β i j * (x e j * c_ij e i j) := Finset.sum_comm
          _ = ∑ j : Fin (m + 1), ∑ i : Fin m, ∑ e : Fin n, β i j * (x e j * c_ij e i j) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ i : Fin m, ∑ j : Fin (m + 1), ∑ e : Fin n, β i j * (x e j * c_ij e i j) := Finset.sum_comm
          _ = ∑ i : Fin m, ∑ j : Fin (m + 1), β i j * (∑ e : Fin n, x e j * c_ij e i j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      linarith
    have hstep2 : ∑ i : Fin m, ∑ j : Fin (m + 1), β i j * (∑ e : Fin n, x e j * c_ij e i j) ≤
        (m : ℝ) * (ε * ∑ i : Fin m, α i) := by
      calc ∑ i : Fin m, ∑ j : Fin (m + 1), β i j * (∑ e : Fin n, x e j * c_ij e i j)
          ≤ ∑ i : Fin m, ∑ j : Fin (m + 1), β i j * ((m : ℝ) * s i j) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (by simpa [c_ij] using hhinge i j) (hβ i j).1
        _ ≤ ∑ i : Fin m, ∑ j : Fin (m + 1), α i * ((m : ℝ) * s i j) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hβ i j).2 (mul_nonneg (le_of_lt hmpos) (hs0 i j))
        _ = (m : ℝ) * ∑ i : Fin m, α i * (∑ j : Fin (m + 1), s i j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (m : ℝ) * ∑ i : Fin m, α i * ε :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hbud i) (hα0 i)) (le_of_lt hmpos)
        _ = (m : ℝ) * (ε * ∑ i : Fin m, α i) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
    unfold lpSCDLDualObj; nlinarith
  · -- Strong duality via std_lp_strong_duality
    let N : ℕ := Fintype.card ((Fin n × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1)))
    let eV : Fin N ≃ ((Fin n × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1))) :=
      (Fintype.equivFin ((Fin n × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1)))).symm
    let M : ℕ := Fintype.card (Fin n ⊕ Fin n ⊕ (Fin m × Fin (m + 1)) ⊕ Fin m)
    let eR : Fin M ≃ (Fin n ⊕ Fin n ⊕ (Fin m × Fin (m + 1)) ⊕ Fin m) :=
      (Fintype.equivFin (Fin n ⊕ Fin n ⊕ (Fin m × Fin (m + 1)) ⊕ Fin m)).symm
    let A : Fin M → Fin N → ℝ := fun r col => match eR r, eV col with
      | Sum.inl e, Sum.inl (e', _) => if e' = e then (m : ℝ) else 0
      | Sum.inr (Sum.inl e), Sum.inl (e', _) => if e' = e then -(m : ℝ) else 0
      | Sum.inr (Sum.inr (Sum.inl (i, j))), Sum.inl (e', j') => if j' = j then c_ij e' i j else 0
      | Sum.inr (Sum.inr (Sum.inl (i, j))), Sum.inr (i', j') => if i' = i ∧ j' = j then -(m : ℝ) else 0
      | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (i', _) => if i' = i then (m : ℝ) else 0
      | _, _ => 0
    let b : Fin M → ℝ := fun r => match eR r with
      | Sum.inl e => (m : ℝ) * lam e
      | Sum.inr (Sum.inl e) => -(m : ℝ) * lam e
      | Sum.inr (Sum.inr (Sum.inl _)) => 0
      | Sum.inr (Sum.inr (Sum.inr _)) => (m : ℝ) * ε
    let cvec : Fin N → ℝ := fun col => match eV col with
      | Sum.inl (_, j) => (m : ℝ) * u j
      | Sum.inr _ => 0
    -- Constructive primal feasible witness z0: soft-binned calibrated channel x_0(e, j) = lam e * softWeight m (theta e) j, s_0 = 0
    let z0 : Fin N → ℝ := fun col => match eV col with
      | Sum.inl (e, j) => lam e * softWeight m (theta e) j
      | Sum.inr _ => 0
    have hz0 : ∀ col, 0 ≤ z0 col := fun col => by
      dsimp only [z0]; cases eV col with
      | inl p => exact mul_nonneg (hlam0 p.1) (softWeight_nonneg m (theta p.1) p.2)
      | inr _ => exact le_rfl
    have hAz0 : ∀ r, ∑ col, A r col * z0 col ≤ b r := by
      intro r; rw [← Equiv.sum_comp eV.symm]
      cases hr : eR r with
      | inl e =>
        simp only [A, b, z0, hr, Equiv.apply_symm_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          zero_mul, Finset.sum_const_zero, add_zero]
        have h1 : ∑ e' : Fin n, ∑ j : Fin (m + 1), (if e' = e then (m : ℝ) else 0) * (lam e' * softWeight m (theta e') j) =
            (m : ℝ) * lam e * ∑ j : Fin (m + 1), softWeight m (theta e) j := by
          rw [Finset.sum_eq_single e]
          · simp only [↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          · intro e' _ hne; simp [hne]
          · simp
        rw [h1, (softWeight_moments hm (hθ e).1 (hθ e).2).1, mul_one]
      | inr r1 =>
        cases r1 with
        | inl e =>
          simp only [A, b, z0, hr, Equiv.apply_symm_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
            zero_mul, Finset.sum_const_zero, add_zero]
          have h1 : ∑ e' : Fin n, ∑ j : Fin (m + 1), (if e' = e then -(m : ℝ) else 0) * (lam e' * softWeight m (theta e') j) =
              -(m : ℝ) * lam e * ∑ j : Fin (m + 1), softWeight m (theta e) j := by
            rw [Finset.sum_eq_single e]
            · simp only [↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            · intro e' _ hne; simp [hne]
            · simp
          rw [h1, (softWeight_moments hm (hθ e).1 (hθ e).2).1, mul_one]
        | inr r2 =>
          cases r2 with
          | inl ij =>
            rcases ij with ⟨i, j⟩
            simp only [A, b, z0, hr, Equiv.apply_symm_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
              mul_zero, Finset.sum_const_zero, add_zero]
            refine Finset.sum_nonpos fun e _ => Finset.sum_nonpos fun j' _ => ?_
            by_cases hjeq : j' = j
            · subst hjeq; simp only [↓reduceIte]
              by_cases hsw : softWeight m (theta e) j' = 0
              · rw [hsw, mul_zero, mul_zero]
              · have hsw_pos : 0 < softWeight m (theta e) j' :=
                  lt_of_le_of_ne (softWeight_nonneg m (theta e) j') (Ne.symm hsw)
                unfold softWeight at hsw_pos
                have habs : |(m : ℝ) * theta e - (j'.val : ℝ)| < 1 := by
                  have hlt : 0 < 1 - |(m : ℝ) * theta e - (j'.val : ℝ)| := by
                    by_contra hle; push Not at hle; rw [max_eq_left hle] at hsw_pos; linarith
                  linarith
                rcases abs_lt.mp habs with ⟨hlo, hhi⟩
                have hc_le : c_ij e i j' ≤ 0 := by
                  dsimp only [c_ij]; split_ifs with hle
                  · have : (j'.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hle
                    push_cast; linarith
                  · push Not at hle
                    have : (i.val : ℝ) + 1 ≤ (j'.val : ℝ) := by exact_mod_cast hle
                    linarith
                exact mul_nonpos_of_nonpos_of_nonneg hc_le (mul_nonneg (hlam0 e) (le_of_lt hsw_pos))
            · simp [hjeq]
          | inr i =>
            simp only [A, b, z0, hr, Equiv.apply_symm_apply, Fintype.sum_sum_type,
              zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
            positivity
    -- Constructive dual feasible witness y0: ψ ≡ sup' u, α ≡ 0, β ≡ 0
    let Umax : ℝ := Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _⟩ u
    let y0 : Fin M → ℝ := fun r => match eR r with
      | Sum.inl _ => max 0 Umax
      | Sum.inr (Sum.inl _) => max 0 (-Umax)
      | Sum.inr (Sum.inr (Sum.inl _)) => 0
      | Sum.inr (Sum.inr (Sum.inr _)) => 0
    have hy0 : ∀ r, 0 ≤ y0 r := fun r => by
      dsimp only [y0]; cases eR r with
      | inl _ => exact le_max_left _ _
      | inr r1 => cases r1 with
        | inl _ => exact le_max_left _ _
        | inr r2 => cases r2 <;> exact le_rfl
    have hAy0 : ∀ col, cvec col ≤ ∑ r, y0 r * A r col := by
      intro col; rw [← Equiv.sum_comp eR.symm]
      cases hcol : eV col with
      | inl ej =>
        rcases ej with ⟨e, j⟩
        simp only [A, cvec, y0, hcol, Equiv.apply_symm_apply, Fintype.sum_sum_type,
          zero_mul, Finset.sum_const_zero, add_zero]
        have h1 : ∑ e' : Fin n, max 0 Umax * (if e = e' then (m : ℝ) else 0) = max 0 Umax * (m : ℝ) := by simp
        have h2 : ∑ e' : Fin n, max 0 (-Umax) * (if e = e' then -(m : ℝ) else 0) = -max 0 (-Umax) * (m : ℝ) := by simp
        rw [h1, h2]
        have hdiff : max 0 Umax - max 0 (-Umax) = Umax := by
          rcases le_total 0 Umax with h | h
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        have hle : u j ≤ Umax := Finset.le_sup' u (Finset.mem_univ j)
        have hmul : max 0 Umax * (m : ℝ) + -max 0 (-Umax) * (m : ℝ) = (m : ℝ) * Umax := by
          rw [show max 0 Umax * (m : ℝ) + -max 0 (-Umax) * (m : ℝ) = (m : ℝ) * (max 0 Umax - max 0 (-Umax)) by ring, hdiff]
        rw [hmul]; exact mul_le_mul_of_nonneg_left hle (le_of_lt hmpos)
      | inr ij =>
        simp only [A, cvec, y0, hcol, Equiv.apply_symm_apply, Fintype.sum_sum_type,
          zero_mul, mul_zero, Finset.sum_const_zero, add_zero]; exact le_rfl
    rcases std_lp_strong_duality A b cvec z0 hz0 hAz0 y0 hy0 hAy0 with ⟨z, y, hz, hAz, hy, hAy, heq⟩
    let x : Fin n → Fin (m + 1) → ℝ := fun e j => z (eV.symm (Sum.inl (e, j)))
    let s : Fin m → Fin (m + 1) → ℝ := fun i j => z (eV.symm (Sum.inr (i, j)))
    let ψ : Fin n → ℝ := fun e => y (eR.symm (Sum.inl e)) - y (eR.symm (Sum.inr (Sum.inl e)))
    let β : Fin m → Fin (m + 1) → ℝ := fun i j => y (eR.symm (Sum.inr (Sum.inr (Sum.inl (i, j)))))
    let α : Fin m → ℝ := fun i => y (eR.symm (Sum.inr (Sum.inr (Sum.inr i))))
    have hPfeas : LPSCDLFeasible lam theta ε x s := by
      refine ⟨fun e j => hz _, fun i j => hz _, fun e => ?_, fun i j => ?_, fun i => ?_⟩
      · have h1 := hAz (eR.symm (Sum.inl e))
        have h2 := hAz (eR.symm (Sum.inr (Sum.inl e)))
        rw [← Equiv.sum_comp eV.symm] at h1 h2
        simp only [A, b, Equiv.apply_symm_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          zero_mul, Finset.sum_const_zero, add_zero] at h1 h2
        have hs1 : ∑ e' : Fin n, ∑ j : Fin (m + 1), (if e' = e then (m : ℝ) else 0) * x e' j =
            (m : ℝ) * ∑ j : Fin (m + 1), x e j := by simp [Finset.mul_sum]
        have hs2 : ∑ e' : Fin n, ∑ j : Fin (m + 1), (if e' = e then -(m : ℝ) else 0) * x e' j =
            -(m : ℝ) * ∑ j : Fin (m + 1), x e j := by simp [Finset.mul_sum]
        dsimp only [x] at hs1 hs2; rw [hs1] at h1; rw [hs2] at h2; nlinarith
      · have h := hAz (eR.symm (Sum.inr (Sum.inr (Sum.inl (i, j)))))
        rw [← Equiv.sum_comp eV.symm] at h
        simp only [A, b, Equiv.apply_symm_apply, Fintype.sum_sum_type, Fintype.sum_prod_type] at h
        have h1 : ∑ e : Fin n, ∑ j' : Fin (m + 1), (if j' = j then c_ij e i j else 0) * x e j' =
            ∑ e : Fin n, x e j * c_ij e i j :=
          Finset.sum_congr rfl fun e _ => by simp [mul_comm]
        have h2 : ∑ i' : Fin m, ∑ j' : Fin (m + 1), (if i' = i ∧ j' = j then -(m : ℝ) else 0) * s i' j' =
            -(m : ℝ) * s i j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro i' _ hne; simp [hne]
          · simp
        dsimp only [x, s] at h1 h2; rw [h1, h2] at h; dsimp only [c_ij] at h
        by_cases hle : j.val ≤ i.val <;> (simp only [hle, ↓reduceIte] at h ⊢; linarith)
      · have h := hAz (eR.symm (Sum.inr (Sum.inr (Sum.inr i))))
        rw [← Equiv.sum_comp eV.symm] at h
        simp only [A, b, Equiv.apply_symm_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          zero_mul, Finset.sum_const_zero, zero_add] at h
        have h1 : ∑ i' : Fin m, ∑ j : Fin (m + 1), (if i' = i then (m : ℝ) else 0) * s i' j =
            (m : ℝ) * ∑ j : Fin (m + 1), s i j := by simp [Finset.mul_sum]
        dsimp only [s] at h1; rw [h1] at h; nlinarith
    have hDfeas : LPSCDLDualFeasible theta u ψ α β := by
      refine ⟨fun i => hy _, fun i j => ⟨hy _, ?_⟩, fun e j => ?_⟩
      · have h := hAy (eV.symm (Sum.inr (i, j)))
        rw [← Equiv.sum_comp eR.symm] at h
        simp only [A, cvec, Equiv.apply_symm_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          mul_zero, Finset.sum_const_zero, zero_add] at h
        have h1 : ∑ i' : Fin m, ∑ j' : Fin (m + 1), β i' j' * (if i = i' ∧ j = j' then -(m : ℝ) else 0) =
            -(m : ℝ) * β i j := by
          rw [Finset.sum_eq_single i]
          · simp [mul_comm]
          · intro i' _ hne; simp [Ne.symm hne]
          · simp
        have h2 : ∑ i' : Fin m, α i' * (if i = i' then (m : ℝ) else 0) = (m : ℝ) * α i := by simp [mul_comm]
        dsimp only [β, α] at h1 h2; rw [h1, h2] at h; nlinarith
      · have h := hAy (eV.symm (Sum.inl (e, j)))
        rw [← Equiv.sum_comp eR.symm] at h
        simp only [A, cvec, Equiv.apply_symm_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          mul_zero, Finset.sum_const_zero, add_zero] at h
        have h1 : ∑ e' : Fin n, y (eR.symm (Sum.inl e')) * (if e = e' then (m : ℝ) else 0) =
            (m : ℝ) * y (eR.symm (Sum.inl e)) := by simp [mul_comm]
        have h2 : ∑ e' : Fin n, y (eR.symm (Sum.inr (Sum.inl e'))) * (if e = e' then -(m : ℝ) else 0) =
            -(m : ℝ) * y (eR.symm (Sum.inr (Sum.inl e))) := by simp [mul_comm]
        have h3 : ∑ i : Fin m, ∑ j' : Fin (m + 1), β i j' * (if j = j' then c_ij e i j' else 0) =
            ∑ i : Fin m, β i j * c_ij e i j := Finset.sum_congr rfl fun i _ => by simp
        dsimp only [β] at h3; rw [h1, h2, h3] at h; dsimp only [ψ, c_ij] at *; linarith
    have hobj : lpSCDLObj u x = lpSCDLDualObj lam ε ψ α := by
      rw [← Equiv.sum_comp eV.symm, ← Equiv.sum_comp eR.symm] at heq
      simp only [cvec, b, Equiv.apply_symm_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at heq
      have hlhs : ∑ e : Fin n, ∑ j : Fin (m + 1), (m : ℝ) * u j * x e j = (m : ℝ) * lpSCDLObj u x := by
        unfold lpSCDLObj; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hrhs : (∑ e : Fin n, y (eR.symm (Sum.inl e)) * ((m : ℝ) * lam e)) +
          (∑ e : Fin n, y (eR.symm (Sum.inr (Sum.inl e))) * (-(m : ℝ) * lam e)) +
          (∑ i : Fin m, α i * ((m : ℝ) * ε)) = (m : ℝ) * lpSCDLDualObj lam ε ψ α := by
        unfold lpSCDLDualObj
        rw [← Finset.sum_add_distrib]
        have hA' : ∑ e : Fin n, (y (eR.symm (Sum.inl e)) * ((m : ℝ) * lam e) +
            y (eR.symm (Sum.inr (Sum.inl e))) * (-(m : ℝ) * lam e)) =
            (m : ℝ) * ∑ e : Fin n, lam e * ψ e := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by dsimp only [ψ]; ring
        have hB' : ∑ i : Fin m, α i * ((m : ℝ) * ε) = (m : ℝ) * (ε * ∑ i : Fin m, α i) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hA', hB']; ring
      have hmeq : (m : ℝ) * lpSCDLObj u x = (m : ℝ) * lpSCDLDualObj lam ε ψ α := by
        dsimp only [x, α] at hlhs hrhs ⊢; linarith
      nlinarith
    exact ⟨x, s, ψ, α, β, hPfeas, hDfeas, hobj⟩

/-! ### 4. Main Theorem 4(d): Deterministic `SUBSET-SUM`, Fixed-`ε` `PARTITION` & Single-Event `∞×` Gap -/

/-- Exact validity and fiber transfer identities for `detDist lam theta pred`. -/
theorem detDist_valid_and_fiber {n : ℕ} {lam theta pred : Fin n → ℝ}
    (hlam_pos : ∀ e, 0 < lam e) (hlam1 : ∑ e, lam e = 1)
    (hθ : ∀ e, 0 ≤ theta e ∧ theta e ≤ 1) (hpred : ∀ e, 0 ≤ pred e ∧ pred e ≤ 1) :
    let D := detDist lam theta pred
    D.Valid ∧
    (∀ g : ℝ → ℝ, ∑ k, D.pi k * g (D.p k) = ∑ e, lam e * g (pred e)) ∧
    (∀ g : ℝ → ℝ, ∑ k, D.pi k * D.q k * g (D.p k) = ∑ e, lam e * theta e * g (pred e)) := by
  let l := (Finset.univ.image pred).sort (· ≤ ·)
  have hl_nodup : l.Nodup := Finset.sort_nodup _ _
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ Finset.univ.image pred := fun x => Finset.mem_sort _
  have hfiber : ∀ f : Fin n → ℝ,
      ∑ k : Fin l.length, ∑ e : Fin n, (if pred e = l.get k then f e else 0) = ∑ e : Fin n, f e := by
    intro f; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hmem : pred e ∈ l := (hl_mem _).mpr (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
    rcases List.mem_iff_get.mp hmem with ⟨k0, hk0⟩
    rw [Finset.sum_eq_single k0]
    · simp only [List.get_eq_getElem] at hk0; simp [hk0]
    · intro k _ hne
      have hne_val : pred e ≠ l.get k := fun h => hne ((hl_nodup.get_inj_iff).mp (h.symm.trans hk0.symm))
      simp only [List.get_eq_getElem] at hne_val; simp [hne_val]
    · simp
  have hpi_pos : ∀ k : Fin l.length, 0 < (detDist lam theta pred).pi k := by
    intro k
    have hmem : l.get k ∈ Finset.univ.image pred := (hl_mem _).mp (List.get_mem l k)
    rcases Finset.mem_image.mp hmem with ⟨e0, _, he0⟩
    have hle : lam e0 ≤ (detDist lam theta pred).pi k := by
      change lam e0 ≤ ∑ e : Fin n, if pred e = l.get k then lam e else 0
      rw [show lam e0 = (if pred e0 = l.get k then lam e0 else 0) by simp [he0]]
      exact Finset.single_le_sum (f := fun e => if pred e = l.get k then lam e else 0)
        (fun e _ => by split_ifs; exact le_of_lt (hlam_pos e); exact le_rfl) (Finset.mem_univ e0)
    linarith [hlam_pos e0]
  have hpiq : ∀ k : Fin l.length,
      (detDist lam theta pred).pi k * (detDist lam theta pred).q k =
      ∑ e : Fin n, if pred e = l.get k then lam e * theta e else 0 := fun k => by
    change (∑ i : Fin n, if pred i = l.get k then lam i else 0) *
      ((∑ i : Fin n, if pred i = l.get k then lam i * theta i else 0) /
        (∑ i : Fin n, if pred i = l.get k then lam i else 0)) = _
    exact mul_div_cancel₀ _ (ne_of_gt (hpi_pos k))
  have hValid : (detDist lam theta pred).Valid := by
    refine ⟨fun k => le_of_lt (hpi_pos k), ?_, fun k => ?_, fun k => ?_, ?_⟩
    · change ∑ k : Fin l.length, ∑ e : Fin n, (if pred e = l.get k then lam e else 0) = 1
      rw [hfiber lam]; exact hlam1
    · have hmem : l.get k ∈ Finset.univ.image pred := (hl_mem _).mp (List.get_mem l k)
      rcases Finset.mem_image.mp hmem with ⟨e0, _, he0⟩
      change 0 ≤ l.get k ∧ l.get k ≤ 1
      rw [← he0]; exact hpred e0
    · have hpos : 0 < ∑ i : Fin n, if pred i = l.get k then lam i else 0 := hpi_pos k
      change 0 ≤ (∑ i : Fin n, if pred i = l.get k then lam i * theta i else 0) /
          (∑ i : Fin n, if pred i = l.get k then lam i else 0) ∧
        (∑ i : Fin n, if pred i = l.get k then lam i * theta i else 0) /
          (∑ i : Fin n, if pred i = l.get k then lam i else 0) ≤ 1
      refine ⟨div_nonneg (Finset.sum_nonneg fun e _ => by
          split_ifs; exact mul_nonneg (le_of_lt (hlam_pos e)) (hθ e).1; exact le_rfl) (le_of_lt hpos),
        (div_le_one hpos).mpr (Finset.sum_le_sum fun e _ => by
          split_ifs; nlinarith [hlam_pos e, (hθ e).2]; exact le_rfl)⟩
    · intro k1 k2 h; exact (hl_nodup.get_inj_iff).mp h
  refine ⟨hValid, fun g => ?_, fun g => ?_⟩
  · have h1 : ∀ k : Fin l.length, (detDist lam theta pred).pi k * g ((detDist lam theta pred).p k) =
        ∑ e : Fin n, if pred e = l.get k then lam e * g (pred e) else 0 := fun k => by
      change (∑ i : Fin n, if pred i = l.get k then lam i else 0) * g (l.get k) = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => by split_ifs with h; rw [h]; simp
    simp_rw [h1]; exact hfiber (fun e => lam e * g (pred e))
  · have h1 : ∀ k : Fin l.length,
        (detDist lam theta pred).pi k * (detDist lam theta pred).q k * g ((detDist lam theta pred).p k) =
        ∑ e : Fin n, if pred e = l.get k then lam e * theta e * g (pred e) else 0 := fun k => by
      rw [hpiq k]
      change (∑ i : Fin n, if pred i = l.get k then lam i * theta i else 0) * g (l.get k) = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => by split_ifs with h; rw [h]; simp
    simp_rw [h1]; exact hfiber (fun e => lam e * theta e * g (pred e))

/-- Universal threshold-audit lower bounds for any deterministic predictor `detDist`. -/
theorem detDist_audit_bounds {n : ℕ} {lam theta pred : Fin n → ℝ}
    (hlam_pos : ∀ e, 0 < lam e) (hlam1 : ∑ e, lam e = 1)
    (hθ : ∀ e, 0 ≤ theta e ∧ theta e ≤ 1) (hpred : ∀ e, 0 ≤ pred e ∧ pred e ≤ 1) :
    let D := detDist lam theta pred
    (∀ τ, 0 ≤ τ → τ ≤ 1 →
      τ * detActMass lam τ pred - (∑ e, if τ ≤ pred e then lam e * theta e else 0) ≤ vcdlAtLeft D τ) ∧
    (∀ τ ε, HasDecCEBound D (binThreshBR τ) ε →
      τ * detActMass lam τ pred - (∑ e, if τ ≤ pred e then lam e * theta e else 0) ≤ ε) ∧
    (∀ (k : ℕ) (t : ℕ) (ht : t < 2 * k), 1 ≤ k →
      ∑ e : Fin n, lam e * (∑ j : Fin (2 * k + 1), if t < j.val then softWeight (2 * k) (pred e) j else 0) *
        ((t : ℝ) / ((2 * k : ℕ) : ℝ) - theta e) ≤ scfdl D (2 * k) ⟨t, by omega⟩) := by
  have hf := detDist_valid_and_fiber hlam_pos hlam1 hθ hpred
  have hValid := hf.1
  have hfp := hf.2.1
  have hfq := hf.2.2
  refine ⟨fun τ hτ0 hτ1 => ?_, fun τ ε hdec => ?_, fun k t ht hk => ?_⟩
  · have h1 : τ * detActMass lam τ pred - (∑ e, if τ ≤ pred e then lam e * theta e else 0) =
        ∑ k, (detDist lam theta pred).pi k * (if τ ≤ (detDist lam theta pred).p k then τ - (detDist lam theta pred).q k else 0) := by
      have hp_eq := hfp (fun x => if τ ≤ x then τ else 0)
      have hq_eq := hfq (fun x => if τ ≤ x then 1 else 0)
      have hact : τ * detActMass lam τ pred = ∑ e, lam e * (if τ ≤ pred e then τ else 0) := by
        unfold detActMass; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      have hq' : ∑ e, (if τ ≤ pred e then lam e * theta e else 0) =
          ∑ e, lam e * theta e * (if τ ≤ pred e then 1 else 0) :=
        Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      rw [hact, hq', ← hp_eq, ← hq_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [h1]; unfold vcdlAtLeft
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hle : τ ≤ (detDist lam theta pred).p k
    · have hnot : ¬ (detDist lam theta pred).p k < τ := not_lt.mpr hle
      simp only [hle, hnot, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hValid.1 k)
    · have hlt : (detDist lam theta pred).p k < τ := lt_of_not_ge hle
      simp only [hle, hlt, ↓reduceIte, mul_zero]
      exact mul_nonneg (hValid.1 k) (le_max_left _ _)
  · have h1 := hdec ⟨1, Nat.lt_succ_self 1⟩
    have hiff : ∀ x : ℝ, binThreshBR τ x = ⟨1, Nat.lt_succ_self 1⟩ ↔ τ ≤ x := fun x => by
      unfold binThreshBR; split_ifs with h <;> simp [h]
    have hneg : -(∑ k, if τ ≤ (detDist lam theta pred).p k then
          (detDist lam theta pred).pi k * ((detDist lam theta pred).q k - (detDist lam theta pred).p k) else 0) ≤ ε := by
      have habs : |∑ k, if τ ≤ (detDist lam theta pred).p k then
          (detDist lam theta pred).pi k * ((detDist lam theta pred).q k - (detDist lam theta pred).p k) else 0| ≤ ε := by
        convert h1 using 2; refine Finset.sum_congr rfl fun k _ => by simp only [hiff]
      exact le_trans (neg_le_abs _) habs
    have hlb : τ * detActMass lam τ pred - (∑ e, if τ ≤ pred e then lam e * theta e else 0) ≤
        -(∑ k, if τ ≤ (detDist lam theta pred).p k then
          (detDist lam theta pred).pi k * ((detDist lam theta pred).q k - (detDist lam theta pred).p k) else 0) := by
      have hp_eq := hfp (fun x => if τ ≤ x then τ else 0)
      have hq_eq := hfq (fun x => if τ ≤ x then 1 else 0)
      have hact : τ * detActMass lam τ pred = ∑ e, lam e * (if τ ≤ pred e then τ else 0) := by
        unfold detActMass; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      have hq' : ∑ e, (if τ ≤ pred e then lam e * theta e else 0) =
          ∑ e, lam e * theta e * (if τ ≤ pred e then 1 else 0) :=
        Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      rw [hact, hq', ← hp_eq, ← hq_eq, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hle : τ ≤ (detDist lam theta pred).p k
      · simp only [hle, ↓reduceIte]; nlinarith [hValid.1 k]
      · simp [hle]
    linarith
  · have hmpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * k by omega)
    unfold scfdl
    have hlb1 : (1 / ((2 * k : ℕ) : ℝ)) * ∑ j : Fin (2 * k + 1),
          (if t < j.val then (t : ℝ) * binMass (detDist lam theta pred) (2 * k) j -
            ((2 * k : ℕ) : ℝ) * binOutcomeMass (detDist lam theta pred) (2 * k) j else 0) ≤
        (1 / ((2 * k : ℕ) : ℝ)) * ∑ j : Fin (2 * k + 1),
          (if j.val ≤ t then max 0 (((2 * k : ℕ) : ℝ) * binOutcomeMass (detDist lam theta pred) (2 * k) j -
              ((t + 1 : ℕ) : ℝ) * binMass (detDist lam theta pred) (2 * k) j)
           else max 0 ((t : ℝ) * binMass (detDist lam theta pred) (2 * k) j -
              ((2 * k : ℕ) : ℝ) * binOutcomeMass (detDist lam theta pred) (2 * k) j)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
      by_cases hle : j.val ≤ t
      · have hnt : ¬ t < j.val := by omega
        simp only [hle, hnt, ↓reduceIte]; exact le_max_left _ _
      · have hgt : t < j.val := by omega
        simp only [hle, hgt, ↓reduceIte]; exact le_max_right _ _
    have hrew : (1 / ((2 * k : ℕ) : ℝ)) * ∑ j : Fin (2 * k + 1),
          (if t < j.val then (t : ℝ) * binMass (detDist lam theta pred) (2 * k) j -
            ((2 * k : ℕ) : ℝ) * binOutcomeMass (detDist lam theta pred) (2 * k) j else 0) =
        ∑ e : Fin n, lam e * (∑ j : Fin (2 * k + 1), if t < j.val then softWeight (2 * k) (pred e) j else 0) *
          ((t : ℝ) / ((2 * k : ℕ) : ℝ) - theta e) := by
      have hbm : ∀ j, binMass (detDist lam theta pred) (2 * k) j =
          ∑ e, lam e * softWeight (2 * k) (pred e) j := fun j => hfp (fun x => softWeight (2 * k) x j)
      have hbo : ∀ j, binOutcomeMass (detDist lam theta pred) (2 * k) j =
          ∑ e, lam e * theta e * softWeight (2 * k) (pred e) j := fun j => by
        unfold binOutcomeMass
        rw [← hfq (fun x => softWeight (2 * k) x j)]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hbm, hbo]
      rw [Finset.mul_sum]
      have hinner : ∀ j : Fin (2 * k + 1),
          (1 / ((2 * k : ℕ) : ℝ)) * (if t < j.val then
            (t : ℝ) * (∑ e, lam e * softWeight (2 * k) (pred e) j) -
            ((2 * k : ℕ) : ℝ) * (∑ e, lam e * theta e * softWeight (2 * k) (pred e) j) else 0) =
          ∑ e : Fin n, if t < j.val then
            lam e * softWeight (2 * k) (pred e) j * ((t : ℝ) / ((2 * k : ℕ) : ℝ) - theta e) else 0 := by
        intro j; split_ifs with h
        · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by field_simp
        · simp
      simp_rw [hinner]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    linarith

/-- Complete discharge of **Main Theorem 4(d-i)**: `SUBSET-SUM` equivalence (`0 ≤ ε < 1/(2M)`)
across all 5 metrics (`ECE_1`, `VCDL`, `CDL`, `DecCE`, shifted `SCDL_{2k}`). -/
theorem mainTheorem4d_i_holds (n : ℕ) (w : Fin n → ℕ) (T : ℕ) (ε : ℝ)
    (hw : ∀ i, 0 < w i) (hT : 0 < T) (hε0 : 0 ≤ ε)
    (hεM : 2 * (((∑ i, w i) + T : ℕ) : ℝ) * ε < 1) :
    let lam := subsetSumLam w T
    let theta := subsetSumTheta (n := n)
    let target := 2 * (T : ℝ) / (((∑ i, w i) + T : ℕ) : ℝ)
    let hasSS := ∃ S : Finset (Fin n), ∑ i ∈ S, w i = T
    (hasSS ↔ ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
      ece1 (detDist lam theta pred) ≤ ε ∧ target ≤ detActMass lam (1 / 2) pred) ∧
    (hasSS ↔ ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
      vcdl (detDist lam theta pred) ≤ ε ∧ target ≤ detActMass lam (1 / 2) pred) ∧
    (hasSS ↔ ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
      cdl (detDist lam theta pred) ≤ ε ∧ target ≤ detActMass lam (1 / 2) pred) ∧
    (hasSS ↔ ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
      HasDecCEBound (detDist lam theta pred) (binThreshBR (1 / 2)) ε ∧
      target ≤ detActMass lam (1 / 2) pred) ∧
    (∀ k : ℕ, 2 ≤ k →
      (hasSS ↔ ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
        scdl_m (detDist lam theta pred) (2 * k) ≤ ε ∧
        target ≤ detActMass lam (1 / 2 + 1 / ((2 * k : ℕ) : ℝ)) pred)) := by
  let M : ℕ := (∑ i : Fin n, w i) + T
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let lam := subsetSumLam w T
  let theta := subsetSumTheta (n := n)
  have hlam0_eq : lam 0 = (T : ℝ) / (M : ℝ) := by simp [lam, subsetSumLam, M]
  have hlamS_eq : ∀ i : Fin n, lam i.succ = (w i : ℝ) / (M : ℝ) := fun i => by simp [lam, subsetSumLam, M]
  have hlam_pos : ∀ e, 0 < lam e := fun e => Fin.cases (by rw [hlam0_eq]; positivity)
    (fun i => by rw [hlamS_eq i]; exact div_pos (by exact_mod_cast hw i) hMpos) e
  have hlam1 : ∑ e, lam e = 1 := by
    rw [Fin.sum_univ_succ, hlam0_eq]; simp_rw [hlamS_eq]
    have hsum : ∑ i : Fin n, (w i : ℝ) / (M : ℝ) = ((∑ i : Fin n, w i : ℕ) : ℝ) / (M : ℝ) := by
      rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]; have hMc : (M : ℝ) = ((∑ i : Fin n, w i : ℕ) : ℝ) + (T : ℝ) := by dsimp [M]; push_cast; ring
    field_simp; linarith
  have hθ : ∀ e, 0 ≤ theta e ∧ theta e ≤ 1 := fun e => Fin.cases (by norm_num [theta, subsetSumTheta])
    (fun _ => by norm_num [theta, subsetSumTheta]) e
  -- Shared helper for subset mass in `SUBSET-SUM`
  have hSumS : ∀ (S : Finset (Fin n)), ∑ i ∈ S, w i = T →
      (∑ i : Fin n, if i ∈ S then lam i.succ else 0) = (T : ℝ) / (M : ℝ) := fun S hS => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcast : ∑ i ∈ S, (w i : ℝ) = (T : ℝ) := by exact_mod_cast hS
    rw [← hcast, div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [hlamS_eq i]; ring
  have hExtract : ∀ (pred : Fin (n + 1) → ℝ) (τ : ℝ),
      2 * (T : ℝ) / (M : ℝ) ≤ detActMass lam τ pred →
      (1 / 2 : ℝ) * ((∑ i : Fin n, if τ ≤ pred i.succ then lam i.succ else 0) - lam 0) ≤ ε →
      ∃ S : Finset (Fin n), ∑ i ∈ S, w i = T := fun pred τ htarg hbd => by
    let S : Finset (Fin n) := Finset.univ.filter (fun i => τ ≤ pred i.succ)
    have hWS : ∑ i : Fin n, (if τ ≤ pred i.succ then lam i.succ else 0) = ((∑ i ∈ S, w i : ℕ) : ℝ) / (M : ℝ) := by
      rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => by rw [hlamS_eq i]; split_ifs <;> ring
    have hact : detActMass lam τ pred = (if τ ≤ pred 0 then (T : ℝ) / (M : ℝ) else 0) + ((∑ i ∈ S, w i : ℕ) : ℝ) / (M : ℝ) := by
      unfold detActMass; rw [Fin.sum_univ_succ, hlam0_eq, hWS]
    have hWS_ge : T ≤ ∑ i ∈ S, w i := by
      rw [hact] at htarg; by_cases h0 : τ ≤ pred 0
      · simp only [h0, ↓reduceIte] at htarg
        have hle' : 2 * (T : ℝ) / (M : ℝ) ≤ ((T : ℝ) + ((∑ i ∈ S, w i : ℕ) : ℝ)) / (M : ℝ) := by
          have : (T : ℝ) / (M : ℝ) + ((∑ i ∈ S, w i : ℕ) : ℝ) / (M : ℝ) = ((T : ℝ) + ((∑ i ∈ S, w i : ℕ) : ℝ)) / (M : ℝ) := by ring
          linarith
        exact_mod_cast (show (T : ℝ) ≤ ((∑ i ∈ S, w i : ℕ) : ℝ) by linarith [(div_le_div_iff_of_pos_right hMpos).mp hle'])
      · simp only [h0, ↓reduceIte, zero_add] at htarg
        have : 2 * T ≤ ∑ i ∈ S, w i := by exact_mod_cast (div_le_div_iff_of_pos_right hMpos).mp htarg
        omega
    have hdiff_lt : ((∑ i ∈ S, w i : ℕ) : ℝ) - (T : ℝ) < 1 := by
      rw [hWS, hlam0_eq] at hbd
      have h1 : (((∑ i ∈ S, w i : ℕ) : ℝ) - (T : ℝ)) / (2 * (M : ℝ)) ≤ ε := by
        linarith [show (1 / 2 : ℝ) * (((∑ i ∈ S, w i : ℕ) : ℝ) / (M : ℝ) - (T : ℝ) / (M : ℝ)) =
          (((∑ i ∈ S, w i : ℕ) : ℝ) - (T : ℝ)) / (2 * (M : ℝ)) by ring]
      linarith [(div_le_iff₀ (show (0 : ℝ) < 2 * (M : ℝ) by positivity)).mp h1, hεM]
    have hWS_le : ∑ i ∈ S, w i ≤ T := by
      by_contra hgt; push Not at hgt; linarith [show (T : ℝ) + 1 ≤ ((∑ i ∈ S, w i : ℕ) : ℝ) by exact_mod_cast hgt]
    exact ⟨S, le_antisymm hWS_le hWS_ge⟩
  have hFromLin : ∀ (pred : Fin (n + 1) → ℝ), (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) →
      2 * (T : ℝ) / (M : ℝ) ≤ detActMass lam (1 / 2) pred →
      (1 / 2 : ℝ) * detActMass lam (1 / 2) pred - (∑ e, if (1 / 2 : ℝ) ≤ pred e then lam e * theta e else 0) ≤ ε →
      ∃ S : Finset (Fin n), ∑ i ∈ S, w i = T := fun pred _ htarg hlin => by
    refine hExtract pred (1 / 2) htarg ?_
    have hact_sp : detActMass lam (1 / 2) pred =
        (if (1 / 2 : ℝ) ≤ pred 0 then lam 0 else 0) + ∑ i : Fin n, if (1 / 2 : ℝ) ≤ pred i.succ then lam i.succ else 0 := by
      unfold detActMass; rw [Fin.sum_univ_succ]
    have hth_sp : (∑ e, if (1 / 2 : ℝ) ≤ pred e then lam e * theta e else 0) = if (1 / 2 : ℝ) ≤ pred 0 then lam 0 else 0 := by
      rw [Fin.sum_univ_succ]; simp [theta, subsetSumTheta]
    rw [hact_sp, hth_sp] at hlin
    by_cases h0 : (1 / 2 : ℝ) ≤ pred 0 <;> (simp only [h0, ↓reduceIte, zero_add, sub_zero] at hlin; linarith [hlam_pos 0])
  have hFwdCal : (∃ S : Finset (Fin n), ∑ i ∈ S, w i = T) →
      ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧ ece1 (detDist lam theta pred) = 0 ∧
        (∀ k, (detDist lam theta pred).p k = (detDist lam theta pred).q k) ∧
        2 * (T : ℝ) / (M : ℝ) ≤ detActMass lam (1 / 2) pred := by
    rintro ⟨S, hS⟩
    let pred : Fin (n + 1) → ℝ := Fin.cons (1 / 2) (fun i => if i ∈ S then 1 / 2 else 0)
    have hpred : ∀ e, 0 ≤ pred e ∧ pred e ≤ 1 := fun e => Fin.cases (by simp [pred]; norm_num)
      (fun i => by simp only [pred, Fin.cons_succ]; split_ifs <;> norm_num) e
    have hcal : ∀ k, (detDist lam theta pred).p k = (detDist lam theta pred).q k := fun k => by
      let l := (Finset.univ.image pred).sort (· ≤ ·)
      rcases Finset.mem_image.mp ((Finset.mem_sort _).mp (List.get_mem l k)) with ⟨e0, _, he0⟩
      have hval : l.get k = 1 / 2 ∨ l.get k = 0 := by
        rw [← he0]; exact Fin.cases (Or.inl (by simp [pred]))
          (fun i => by simp only [pred, Fin.cons_succ]; split_ifs; exact Or.inl rfl; exact Or.inr rfl) e0
      rcases hval with hhalf | hzero
      · have hpi_eq : (∑ e : Fin (n + 1), if pred e = l.get k then lam e else 0) = 2 * (T : ℝ) / (M : ℝ) := by
          simp only [hhalf]; rw [Fin.sum_univ_succ, hlam0_eq]
          have hrest : ∑ i : Fin n, (if pred i.succ = 1 / 2 then lam i.succ else 0) = (T : ℝ) / (M : ℝ) := by
            rw [← hSumS S hS]; refine Finset.sum_congr rfl fun i _ => by simp only [pred, Fin.cons_succ]; by_cases hi : i ∈ S <;> simp [hi]
          simp only [pred, Fin.cons_zero, ↓reduceIte, hrest]; ring
        have hq_num : (∑ e : Fin (n + 1), if pred e = l.get k then lam e * theta e else 0) = (T : ℝ) / (M : ℝ) := by
          simp only [hhalf]; rw [Fin.sum_univ_succ]; simp [pred, hlam0_eq, theta, subsetSumTheta]
        change l.get k = (∑ i : Fin (n + 1), if pred i = l.get k then lam i * theta i else 0) /
          (∑ i : Fin (n + 1), if pred i = l.get k then lam i else 0)
        rw [hq_num, hpi_eq, hhalf]; field_simp
      · have hq_num : (∑ e : Fin (n + 1), if pred e = l.get k then lam e * theta e else 0) = 0 := by
          simp only [hzero]; rw [Fin.sum_univ_succ]; simp [pred, theta, subsetSumTheta]
        change l.get k = (∑ i : Fin (n + 1), if pred i = l.get k then lam i * theta i else 0) /
          (∑ i : Fin (n + 1), if pred i = l.get k then lam i else 0)
        rw [hq_num, zero_div, hzero]
    have hece0 : ece1 (detDist lam theta pred) = 0 := Finset.sum_eq_zero fun k _ => by rw [hcal k, sub_self, abs_zero, mul_zero]
    have hact : detActMass lam (1 / 2) pred = 2 * (T : ℝ) / (M : ℝ) := by
      unfold detActMass; rw [Fin.sum_univ_succ, hlam0_eq]
      have hrest : ∑ i : Fin n, (if (1 / 2 : ℝ) ≤ pred i.succ then lam i.succ else 0) = (T : ℝ) / (M : ℝ) := by
        rw [← hSumS S hS]; refine Finset.sum_congr rfl fun i _ => by simp only [pred, Fin.cons_succ]; by_cases hi : i ∈ S <;> simp [hi]
      simp only [pred, Fin.cons_zero, le_refl, ↓reduceIte, hrest]; ring
    exact ⟨pred, hpred, hece0, hcal, by linarith⟩
  refine ⟨⟨fun h => by rcases hFwdCal h with ⟨p, hp, he0, _, ha⟩; exact ⟨p, hp, by linarith, ha⟩,
    fun ⟨p, hp, he, ha⟩ => hFromLin p hp ha (le_trans ((detDist_audit_bounds hlam_pos hlam1 hθ hp).1 (1 / 2) (by norm_num) (by norm_num))
      (le_trans (vcdlAtLeft_le_vcdl (detDist_valid_and_fiber hlam_pos hlam1 hθ hp).1 (by norm_num) (by norm_num))
        (le_trans (vcdl_le_ece1 (detDist_valid_and_fiber hlam_pos hlam1 hθ hp).1) he)))⟩,
    ⟨fun h => by
      rcases hFwdCal h with ⟨p, hp, he0, _, ha⟩
      exact ⟨p, hp, le_trans (vcdl_le_ece1 (detDist_valid_and_fiber hlam_pos hlam1 hθ hp).1) (by linarith), ha⟩,
    fun ⟨p, hp, hv, ha⟩ => hFromLin p hp ha (le_trans ((detDist_audit_bounds hlam_pos hlam1 hθ hp).1 (1 / 2) (by norm_num) (by norm_num))
      (le_trans (vcdlAtLeft_le_vcdl (detDist_valid_and_fiber hlam_pos hlam1 hθ hp).1 (by norm_num) (by norm_num)) hv))⟩,
    ⟨fun h => by
      rcases hFwdCal h with ⟨p, hp, he0, _, ha⟩
      exact ⟨p, hp, le_trans (cdl_le_two_ece1 (detDist_valid_and_fiber hlam_pos hlam1 hθ hp).1) (by linarith), ha⟩,
    fun ⟨p, hp, hc, ha⟩ => hFromLin p hp ha (le_trans ((detDist_audit_bounds hlam_pos hlam1 hθ hp).1 (1 / 2) (by norm_num) (by norm_num))
      (le_trans (vcdlAtLeft_le_vcdl (detDist_valid_and_fiber hlam_pos hlam1 hθ hp).1 (by norm_num) (by norm_num))
        (le_trans (vcdl_le_cdl (detDist_valid_and_fiber hlam_pos hlam1 hθ hp).1) hc)))⟩,
    ⟨fun h => by
      rcases hFwdCal h with ⟨p, hp, _, hcal, ha⟩
      refine ⟨p, hp, fun a => ?_, ha⟩
      rw [Finset.sum_eq_zero fun j _ => by split_ifs; rw [hcal j, sub_self, mul_zero]; rfl, abs_zero]; exact hε0,
    fun ⟨p, hp, hdec, ha⟩ => hFromLin p hp ha ((detDist_audit_bounds hlam_pos hlam1 hθ hp).2.1 (1 / 2) ε hdec)⟩,
    fun k hk => ?_⟩
  let τ : ℝ := 1 / 2 + 1 / ((2 * k : ℕ) : ℝ)
  have hτeq : τ = ((k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) := by dsimp [τ]; push_cast; field_simp
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  constructor
  · rintro ⟨S, hS⟩
    let pred : Fin (n + 1) → ℝ := Fin.cons τ (fun i => if i ∈ S then τ else 0)
    have hτpos : 0 < τ := by dsimp [τ]; positivity
    have hτ1 : τ ≤ 1 := by rw [hτeq, div_le_one (by positivity)]; exact_mod_cast (by omega : k + 1 ≤ 2 * k)
    have hpred : ∀ e, 0 ≤ pred e ∧ pred e ≤ 1 := fun e => Fin.cases (by simp [pred]; exact ⟨le_of_lt hτpos, hτ1⟩)
      (fun i => by simp only [pred, Fin.cons_succ]; split_ifs; exact ⟨le_of_lt hτpos, hτ1⟩; norm_num) e
    have hf := detDist_valid_and_fiber hlam_pos hlam1 hθ hpred
    have hact : detActMass lam τ pred = 2 * (T : ℝ) / (M : ℝ) := by
      unfold detActMass; rw [Fin.sum_univ_succ, hlam0_eq]
      have hrest : ∑ i : Fin n, (if τ ≤ pred i.succ then lam i.succ else 0) = (T : ℝ) / (M : ℝ) := by
        rw [← hSumS S hS]; refine Finset.sum_congr rfl fun i _ => by
          simp only [pred, Fin.cons_succ]; by_cases hi : i ∈ S <;> simp [hi, not_le.mpr hτpos]
      simp only [pred, Fin.cons_zero, le_refl, ↓reduceIte, hrest]; ring
    have hsw_τ : ∀ j : Fin (2 * k + 1), softWeight (2 * k) τ j = if j.val = k + 1 then 1 else 0 := fun j => by
      rw [hτeq]; exact softWeight_grid (m := 2 * k) (k := k + 1) (by omega) (by omega) j
    have hsw_0 : ∀ j : Fin (2 * k + 1), softWeight (2 * k) 0 j = if j.val = 0 then 1 else 0 := fun j => by
      simpa using softWeight_grid (m := 2 * k) (k := 0) (by omega) (by omega) j
    have hbm : ∀ j : Fin (2 * k + 1), binMass (detDist lam theta pred) (2 * k) j =
        (if j.val = k + 1 then 2 * (T : ℝ) / (M : ℝ) else 0) +
        (if j.val = 0 then ∑ r : Fin n, if r ∈ S then 0 else lam r.succ else 0) := fun j => by
      rw [show binMass (detDist lam theta pred) (2 * k) j = ∑ e, lam e * softWeight (2 * k) (pred e) j from hf.2.1 (fun x => softWeight (2 * k) x j),
        Fin.sum_univ_succ, hlam0_eq]; simp only [pred, Fin.cons_zero, Fin.cons_succ, hsw_τ j]
      have hrest : ∑ r : Fin n, lam r.succ * softWeight (2 * k) (if r ∈ S then τ else 0) j =
          (if j.val = k + 1 then (T : ℝ) / (M : ℝ) else 0) + (if j.val = 0 then ∑ r : Fin n, if r ∈ S then 0 else lam r.succ else 0) := by
        have h1 : ∀ r : Fin n, lam r.succ * softWeight (2 * k) (if r ∈ S then τ else 0) j =
            (if r ∈ S then lam r.succ * (if j.val = k + 1 then 1 else 0) else 0) +
            (if r ∈ S then 0 else lam r.succ * (if j.val = 0 then 1 else 0)) := fun r => by by_cases hr : r ∈ S <;> simp [hr, hsw_τ j, hsw_0 j]
        simp_rw [h1, Finset.sum_add_distrib]; congr 1
        · by_cases hj : j.val = k + 1
          · simp only [hj, ↓reduceIte, mul_one]; exact hSumS S hS
          · simp [hj]
        · by_cases hj : j.val = 0 <;> simp [hj]
      rw [hrest]; split_ifs <;> ring
    have hbo : ∀ j : Fin (2 * k + 1), binOutcomeMass (detDist lam theta pred) (2 * k) j =
        if j.val = k + 1 then (T : ℝ) / (M : ℝ) else 0 := fun j => by
      have hbo_eq : binOutcomeMass (detDist lam theta pred) (2 * k) j = ∑ e, lam e * theta e * softWeight (2 * k) (pred e) j := by
        unfold binOutcomeMass; rw [← hf.2.2 (fun x => softWeight (2 * k) x j)]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hbo_eq, Fin.sum_univ_succ]; simp [pred, hlam0_eq, theta, subsetSumTheta, hsw_τ j]
    have hscdl_le := scdl_m_two_grid_points (D := detDist lam theta pred) (m := 2 * k) (by omega)
      (j0 := k + 1) (by omega) (by omega) (fun j h0 h1 => ⟨by rw [hbm j]; simp [h0, h1], by rw [hbo j]; simp [h1]⟩)
      (binMass_nonneg hf.1 (2 * k) _) (by rw [hbo ⟨0, by omega⟩]; simp) (binMass_nonneg hf.1 (2 * k) _)
      (by rw [hbm ⟨k + 1, by omega⟩, hbo ⟨k + 1, by omega⟩]; simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_zero]
          push_cast; rw [show 2 * (T : ℝ) / (M : ℝ) = 2 * ((T : ℝ) / (M : ℝ)) by ring]; nlinarith [show (0 : ℝ) ≤ (T : ℝ) / (M : ℝ) by positivity])
    rw [hbm ⟨k + 1, by omega⟩, hbo ⟨k + 1, by omega⟩] at hscdl_le
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_zero, Nat.add_sub_cancel] at hscdl_le
    rw [show (k : ℝ) * (2 * (T : ℝ) / (M : ℝ)) - ((2 * k : ℕ) : ℝ) * ((T : ℝ) / (M : ℝ)) = 0 by push_cast; ring, max_self, mul_zero] at hscdl_le
    exact ⟨pred, hpred, le_trans hscdl_le hε0, by linarith⟩
  · rintro ⟨pred, hp, hscdl, hact⟩
    have hsc := le_trans ((detDist_audit_bounds hlam_pos hlam1 hθ hp).2.2 k k (by omega) (by omega)) (le_trans (scfdl_le_scdl_m _ _) hscdl)
    refine hExtract pred τ hact ?_
    rw [Fin.sum_univ_succ, show (k : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 by push_cast; field_simp] at hsc
    have h0 : -(1 / 2 : ℝ) * lam 0 ≤ lam 0 * (∑ j : Fin (2 * k + 1), if k < j.val then softWeight (2 * k) (pred 0) j else 0) * (1 / 2 - theta 0) := by
      have hsum_le1 : (∑ j : Fin (2 * k + 1), if k < j.val then softWeight (2 * k) (pred 0) j else 0) ≤ 1 := by
        rw [← (softWeight_moments (m := 2 * k) (by omega) (hp 0).1 (hp 0).2).1]
        exact Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact softWeight_nonneg _ _ _
      rw [show theta 0 = 1 from rfl]; nlinarith [hlam_pos 0]
    have hrest : (1 / 2 : ℝ) * (∑ i : Fin n, if τ ≤ pred i.succ then lam i.succ else 0) ≤
        ∑ i : Fin n, lam i.succ * (∑ j : Fin (2 * k + 1), if k < j.val then softWeight (2 * k) (pred i.succ) j else 0) * (1 / 2 - theta i.succ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      rw [show theta i.succ = 0 from rfl, sub_zero]
      by_cases hi : τ ≤ pred i.succ
      · simp only [hi, ↓reduceIte, softWeight_tail_eq_one (m := 2 * k) (t := k) (by omega) (hp i.succ).1 (hp i.succ).2 (hτeq ▸ hi)]; ring_nf; exact le_rfl
      · simp only [hi, ↓reduceIte, mul_zero]
        exact mul_nonneg (mul_nonneg (le_of_lt (hlam_pos _))
          (Finset.sum_nonneg fun j _ => by split_ifs; exact softWeight_nonneg _ _ _; exact le_rfl)) (by norm_num)
    linarith

/-- Complete discharge of **Main Theorem 4(d-ii)**: arbitrary fixed-`ε ∈ (0, 1/6)` `PARTITION`
equivalence across all 5 metrics (`ECE_1`, `VCDL`, `DecCE`, shifted `SCDL_{2k}`, factor-2 `CDL`). -/
theorem mainTheorem4d_ii_holds (n : ℕ) (w : Fin n → ℕ) (T : ℕ) (ε : ℝ)
    (hw : ∀ i, 0 < w i) (hT : 0 < T) (hsumW : ∑ i, w i = 2 * T) (hε0 : 0 < ε) (hε6 : ε < 1 / 6) :
    let theta : Fin (n + 1) → ℝ := fun _ => 0
    let lam2 := partLam w T 2 ε
    let lam1 := partLam w T 1 ε
    let hasPart := ∃ S : Finset (Fin n), ∑ i ∈ S, w i = T
    (hasPart ↔ ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
      ece1 (detDist lam2 theta pred) ≤ ε ∧ 2 * ε ≤ detActMass lam2 (1 / 2) pred) ∧
    (hasPart ↔ ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
      vcdl (detDist lam2 theta pred) ≤ ε ∧ 2 * ε ≤ detActMass lam2 (1 / 2) pred) ∧
    (hasPart ↔ ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
      HasDecCEBound (detDist lam2 theta pred) (binThreshBR (1 / 2)) ε ∧
      2 * ε ≤ detActMass lam2 (1 / 2) pred) ∧
    (∀ k : ℕ, 2 ≤ k →
      (hasPart ↔ ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
        scdl_m (detDist lam2 theta pred) (2 * k) ≤ ε ∧
        2 * ε ≤ detActMass lam2 (1 / 2 + 1 / ((2 * k : ℕ) : ℝ)) pred)) ∧
    (hasPart ↔ ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
      cdl (detDist lam1 theta pred) ≤ ε ∧ ε ≤ detActMass lam1 (1 / 2) pred) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  let θ0 : Fin (n + 1) → ℝ := fun _ => 0
  have hθ0 : ∀ e, 0 ≤ θ0 e ∧ θ0 e ≤ 1 := fun _ => by norm_num [θ0]
  have hPartLam : ∀ (c : ℝ), 0 < c → c ≤ 2 →
      (∀ e, 0 < partLam w T c ε e) ∧ (∑ e, partLam w T c ε e = 1) ∧
      (c * ε < partLam w T c ε 0) ∧
      (∀ (pred : Fin (n + 1) → ℝ) (τ : ℝ), c * ε ≤ detActMass (partLam w T c ε) τ pred →
        detActMass (partLam w T c ε) τ pred ≤ c * ε → ∃ S : Finset (Fin n), ∑ i ∈ S, w i = T) ∧
      (∀ (S : Finset (Fin n)), ∑ i ∈ S, w i = T → ∀ (pHi : ℝ), 0 < pHi → pHi ≤ 1 →
        let pred : Fin (n + 1) → ℝ := Fin.cons 0 (fun i => if i ∈ S then pHi else 0)
        (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧ detActMass (partLam w T c ε) pHi pred = c * ε ∧
        ece1 (detDist (partLam w T c ε) θ0 pred) = c * ε * pHi) := by
    intro c hc0 hc2
    have h0 : partLam w T c ε 0 = 1 - 2 * c * ε := by simp [partLam]
    have hS : ∀ i : Fin n, partLam w T c ε i.succ = c * ε * (w i : ℝ) / (T : ℝ) := fun i => by simp [partLam]
    have hpos : ∀ e, 0 < partLam w T c ε e := fun e => Fin.cases (by rw [h0]; nlinarith)
      (fun i => by rw [hS i]; exact div_pos (mul_pos (mul_pos hc0 hε0) (by exact_mod_cast hw i)) hTpos) e
    have hsum1 : ∑ e, partLam w T c ε e = 1 := by
      rw [Fin.sum_univ_succ, h0]; simp_rw [hS]
      have hwR : ∑ i : Fin n, (w i : ℝ) = 2 * (T : ℝ) := by exact_mod_cast hsumW
      have hrest : ∑ i : Fin n, c * ε * (w i : ℝ) / (T : ℝ) = c * ε / (T : ℝ) * ∑ i : Fin n, (w i : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrest, hwR]; field_simp; ring
    refine ⟨hpos, hsum1, by rw [h0]; nlinarith, fun pred τ hlo hhi => ?_, fun S hST pHi hp0 hp1 => ?_⟩
    · have heq : detActMass (partLam w T c ε) τ pred = c * ε := le_antisymm hhi hlo
      have hnot0 : ¬ τ ≤ pred 0 := by
        intro hle; unfold detActMass at heq; rw [Fin.sum_univ_succ] at heq
        have hnn : 0 ≤ ∑ i : Fin n, if τ ≤ pred i.succ then partLam w T c ε i.succ else 0 :=
          Finset.sum_nonneg fun i _ => by split_ifs; exact le_of_lt (hpos _); exact le_rfl
        simp only [hle, ↓reduceIte, h0] at heq; nlinarith
      let S : Finset (Fin n) := Finset.univ.filter (fun i => τ ≤ pred i.succ)
      unfold detActMass at heq; rw [Fin.sum_univ_succ] at heq
      simp only [hnot0, ↓reduceIte, zero_add] at heq
      have hWS : ∑ i : Fin n, (if τ ≤ pred i.succ then partLam w T c ε i.succ else 0) =
          (c * ε / (T : ℝ)) * ((∑ i ∈ S, w i : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => by rw [hS i]; split_ifs <;> ring
      rw [hWS] at heq
      have hR : ((∑ i ∈ S, w i : ℕ) : ℝ) = (T : ℝ) := by
        have := congrArg (· * (T : ℝ)) heq; field_simp at this; exact this
      exact ⟨S, by exact_mod_cast hR⟩
    · let pred : Fin (n + 1) → ℝ := Fin.cons 0 (fun i => if i ∈ S then pHi else 0)
      have hpred : ∀ e, 0 ≤ pred e ∧ pred e ≤ 1 := fun e => Fin.cases (by simp [pred])
        (fun i => by simp only [pred, Fin.cons_succ]; split_ifs; exact ⟨le_of_lt hp0, hp1⟩; norm_num) e
      have hf := detDist_valid_and_fiber hpos hsum1 hθ0 hpred
      have hsumS : ∑ i : Fin n, (if i ∈ S then partLam w T c ε i.succ else 0) = c * ε := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hST_R : ∑ i ∈ S, (w i : ℝ) = (T : ℝ) := by exact_mod_cast hST
        calc ∑ i ∈ S, partLam w T c ε i.succ = (c * ε / (T : ℝ)) * ∑ i ∈ S, (w i : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hS i]; ring
          _ = c * ε := by rw [hST_R]; field_simp
      have hact : detActMass (partLam w T c ε) pHi pred = c * ε := by
        unfold detActMass; rw [Fin.sum_univ_succ]; simp only [pred, Fin.cons_zero, Fin.cons_succ, not_le.mpr hp0, ↓reduceIte, zero_add]
        rw [← hsumS]; refine Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi, not_le.mpr hp0]
      have hece : ece1 (detDist (partLam w T c ε) θ0 pred) = c * ε * pHi := by
        have hq0 : ∀ k, (detDist (partLam w T c ε) θ0 pred).q k = 0 := fun k => by
          dsimp [detDist, θ0]; simp
        have h1 : ece1 (detDist (partLam w T c ε) θ0 pred) =
            ∑ k, (detDist (partLam w T c ε) θ0 pred).pi k * (detDist (partLam w T c ε) θ0 pred).p k := by
          unfold ece1; refine Finset.sum_congr rfl fun k _ => by
            rw [hq0 k, sub_zero, abs_of_nonneg (hf.1.2.2.1 k).1]
        have hfp_id : ∑ k, (detDist (partLam w T c ε) θ0 pred).pi k * (detDist (partLam w T c ε) θ0 pred).p k =
            ∑ e, partLam w T c ε e * pred e := hf.2.1 id
        rw [h1, hfp_id, Fin.sum_univ_succ]; simp only [pred, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
        have h2 : ∑ i : Fin n, partLam w T c ε i.succ * (if i ∈ S then pHi else 0) =
            (∑ i : Fin n, if i ∈ S then partLam w T c ε i.succ else 0) * pHi := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        rw [h2, hsumS]
      exact ⟨hpred, hact, hece⟩
  have hP2 := hPartLam 2 (by norm_num) le_rfl
  have hP1 := hPartLam 1 (by norm_num) (by norm_num)
  have hRev2 : ∀ (pred : Fin (n + 1) → ℝ) (τ : ℝ), (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) →
      2 * ε ≤ detActMass (partLam w T 2 ε) τ pred →
      (1 / 2 : ℝ) * detActMass (partLam w T 2 ε) τ pred ≤ ε → ∃ S : Finset (Fin n), ∑ i ∈ S, w i = T :=
    fun pred τ _ hlo hle => hP2.2.2.2.1 pred τ hlo (by linarith)
  refine ⟨?_, ?_, ?_, fun k hk => ?_, ?_⟩
  · constructor
    · rintro ⟨S, hS⟩; rcases hP2.2.2.2.2 S hS (1 / 2) (by norm_num) (by norm_num) with ⟨hp, ha, he⟩
      exact ⟨_, hp, by linarith, by linarith⟩
    · rintro ⟨pred, hp, he, ha⟩
      have hD := (detDist_valid_and_fiber hP2.1 hP2.2.1 hθ0 hp).1
      have hbd := (detDist_audit_bounds hP2.1 hP2.2.1 hθ0 hp).1 (1 / 2) (by norm_num) (by norm_num)
      simp only [θ0, mul_zero, ite_self, Finset.sum_const_zero, sub_zero] at hbd
      exact hRev2 pred (1 / 2) hp ha (le_trans hbd (le_trans (vcdlAtLeft_le_vcdl hD (by norm_num) (by norm_num)) (le_trans (vcdl_le_ece1 hD) he)))
  · constructor
    · rintro ⟨S, hS⟩; rcases hP2.2.2.2.2 S hS (1 / 2) (by norm_num) (by norm_num) with ⟨hp, ha, he⟩
      have hD := (detDist_valid_and_fiber hP2.1 hP2.2.1 hθ0 hp).1
      exact ⟨_, hp, le_trans (vcdl_le_ece1 hD) (by linarith), by linarith⟩
    · rintro ⟨pred, hp, hv, ha⟩
      have hD := (detDist_valid_and_fiber hP2.1 hP2.2.1 hθ0 hp).1
      have hbd := (detDist_audit_bounds hP2.1 hP2.2.1 hθ0 hp).1 (1 / 2) (by norm_num) (by norm_num)
      simp only [θ0, mul_zero, ite_self, Finset.sum_const_zero, sub_zero] at hbd
      exact hRev2 pred (1 / 2) hp ha (le_trans hbd (le_trans (vcdlAtLeft_le_vcdl hD (by norm_num) (by norm_num)) hv))
  · constructor
    · rintro ⟨S, hS⟩; rcases hP2.2.2.2.2 S hS (1 / 2) (by norm_num) (by norm_num) with ⟨hp, ha, he⟩
      refine ⟨_, hp, fun a => ?_, by linarith⟩
      have hD := (detDist_valid_and_fiber hP2.1 hP2.2.1 hθ0 hp).1
      calc |∑ k, if binThreshBR (1 / 2) ((detDist (partLam w T 2 ε) θ0 _).p k) = a then
              (detDist (partLam w T 2 ε) θ0 _).pi k * ((detDist (partLam w T 2 ε) θ0 _).q k - (detDist (partLam w T 2 ε) θ0 _).p k) else 0|
          ≤ ∑ k, |if binThreshBR (1 / 2) ((detDist (partLam w T 2 ε) θ0 _).p k) = a then
              (detDist (partLam w T 2 ε) θ0 _).pi k * ((detDist (partLam w T 2 ε) θ0 _).q k - (detDist (partLam w T 2 ε) θ0 _).p k) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ece1 (detDist (partLam w T 2 ε) θ0 _) := Finset.sum_le_sum fun k _ => by
            split_ifs; rw [abs_mul, abs_of_nonneg (hD.1 k), abs_sub_comm]; rw [abs_zero]; exact mul_nonneg (hD.1 k) (abs_nonneg _)
        _ ≤ ε := by linarith
    · rintro ⟨pred, hp, hdec, ha⟩
      have hbd := (detDist_audit_bounds hP2.1 hP2.2.1 hθ0 hp).2.1 (1 / 2) ε hdec
      simp only [θ0, mul_zero, ite_self, Finset.sum_const_zero, sub_zero] at hbd
      exact hRev2 pred (1 / 2) hp ha hbd
  · let τ : ℝ := 1 / 2 + 1 / ((2 * k : ℕ) : ℝ)
    have hτeq : τ = ((k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) := by dsimp [τ]; push_cast; field_simp
    have hτpos : 0 < τ := by dsimp [τ]; positivity
    have hτ1 : τ ≤ 1 := by rw [hτeq, div_le_one (by positivity)]; exact_mod_cast (by omega : k + 1 ≤ 2 * k)
    constructor
    · rintro ⟨S, hS⟩
      set pred : Fin (n + 1) → ℝ := Fin.cons 0 (fun i => if i ∈ S then τ else 0)
      rcases hP2.2.2.2.2 S hS τ hτpos hτ1 with ⟨hp, ha, _⟩
      have hf := detDist_valid_and_fiber hP2.1 hP2.2.1 hθ0 hp
      have hsw_τ : ∀ j : Fin (2 * k + 1), softWeight (2 * k) τ j = if j.val = k + 1 then 1 else 0 := fun j => by
        rw [hτeq]; exact softWeight_grid (m := 2 * k) (k := k + 1) (by omega) (by omega) j
      have hsw_0 : ∀ j : Fin (2 * k + 1), softWeight (2 * k) 0 j = if j.val = 0 then 1 else 0 := fun j => by
        simpa using softWeight_grid (m := 2 * k) (k := 0) (by omega) (by omega) j
      have hbo : ∀ j, binOutcomeMass (detDist (partLam w T 2 ε) θ0 pred) (2 * k) j = 0 := fun j => by
        unfold binOutcomeMass
        have hq := hf.2.2 (fun x => softWeight (2 * k) x j)
        simp only [θ0, mul_zero, zero_mul, Finset.sum_const_zero] at hq
        rw [← hq]; refine Finset.sum_congr rfl fun r _ => by ring
      have hbm_eq : ∀ j, binMass (detDist (partLam w T 2 ε) θ0 pred) (2 * k) j =
          ∑ e, partLam w T 2 ε e * softWeight (2 * k) (pred e) j := fun j => hf.2.1 (fun x => softWeight (2 * k) x j)
      have hbm_supp : ∀ j : Fin (2 * k + 1), j.val ≠ 0 → j.val ≠ k + 1 →
          binMass (detDist (partLam w T 2 ε) θ0 pred) (2 * k) j = 0 := fun j h0 h1 => by
        rw [hbm_eq j]
        refine Finset.sum_eq_zero fun e _ => Fin.cases (by simp [pred, hsw_0 j, h0])
          (fun i => by simp only [pred, Fin.cons_succ]; split_ifs <;> simp [hsw_τ j, hsw_0 j, h0, h1]) e
      have hbm_k1 : binMass (detDist (partLam w T 2 ε) θ0 pred) (2 * k) ⟨k + 1, by omega⟩ = 2 * ε := by
        rw [hbm_eq, ← ha]; unfold detActMass; refine Finset.sum_congr rfl fun e _ => Fin.cases
          (by simp [pred, hsw_0 ⟨k + 1, by omega⟩, not_le.mpr hτpos])
          (fun i => by simp only [pred, Fin.cons_succ]; by_cases hi : i ∈ S <;> simp [hi, hsw_τ ⟨k + 1, by omega⟩, hsw_0 ⟨k + 1, by omega⟩, not_le.mpr hτpos]) e
      have hsc := scdl_m_two_grid_points (D := detDist (partLam w T 2 ε) θ0 pred) (m := 2 * k) (by omega)
        (j0 := k + 1) (by omega) (by omega) (fun j h0 h1 => ⟨hbm_supp j h0 h1, hbo j⟩)
        (binMass_nonneg hf.1 _ _) (hbo _) (binMass_nonneg hf.1 _ _)
        (by rw [hbo, mul_zero]; exact mul_nonneg (by positivity) (binMass_nonneg hf.1 _ _))
      rw [hbm_k1, hbo] at hsc; simp only [Nat.add_sub_cancel, mul_zero, sub_zero] at hsc
      have hrhs : (1 / ((2 * k : ℕ) : ℝ)) * max 0 ((k : ℝ) * (2 * ε)) = ε := by
        rw [max_eq_right (by positivity)]; push_cast; field_simp
      exact ⟨pred, hp, by linarith, by linarith⟩
    · rintro ⟨pred, hp, hsc, ha⟩
      have hbd := le_trans ((detDist_audit_bounds hP2.1 hP2.2.1 hθ0 hp).2.2 k k (by omega) (by omega))
        (le_trans (scfdl_le_scdl_m _ _) hsc)
      have hhalf : (k : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp
      rw [hhalf] at hbd
      have hge : (1 / 2 : ℝ) * detActMass (partLam w T 2 ε) τ pred ≤
          ∑ e : Fin (n + 1), partLam w T 2 ε e *
            (∑ j : Fin (2 * k + 1), if k < j.val then softWeight (2 * k) (pred e) j else 0) * (1 / 2 - θ0 e) := by
        unfold detActMass; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e _ => ?_
        simp only [θ0, sub_zero]; by_cases he : τ ≤ pred e
        · simp only [he, ↓reduceIte, softWeight_tail_eq_one (m := 2 * k) (t := k) (by omega) (hp e).1 (hp e).2 (hτeq ▸ he)]; ring_nf; exact le_rfl
        · simp only [he, ↓reduceIte, mul_zero]
          exact mul_nonneg (mul_nonneg (le_of_lt (hP2.1 e))
            (Finset.sum_nonneg fun j _ => by split_ifs; exact softWeight_nonneg _ _ _; exact le_rfl)) (by norm_num)
      exact hRev2 pred τ hp ha (le_trans hge hbd)
  · constructor
    · rintro ⟨S, hS⟩; rcases hP1.2.2.2.2 S hS (1 / 2) (by norm_num) (by norm_num) with ⟨hp, ha, he⟩
      have hD := (detDist_valid_and_fiber hP1.1 hP1.2.1 hθ0 hp).1
      exact ⟨_, hp, le_trans (cdl_le_two_ece1 hD) (by linarith), by linarith⟩
    · rintro ⟨pred, hp, hc, ha⟩
      have hD := (detDist_valid_and_fiber hP1.1 hP1.2.1 hθ0 hp).1
      have hbd := (detDist_audit_bounds hP1.1 hP1.2.1 hθ0 hp).1 (1 / 2) (by norm_num) (by norm_num)
      simp only [θ0, mul_zero, ite_self, Finset.sum_const_zero, sub_zero] at hbd
      have h2v := two_vcdl_half_le_cdl hD
      exact hP1.2.2.2.1 pred (1 / 2) (by linarith) (by linarith)

/-- Helper 2-point `q = 0` distribution `((1 - v, 0, 0), (v, p1, 0))` for Main Theorem 4(d-iii). -/
private def twoPtZero (v p1 : ℝ) : CalDist 2 where
  pi := ![1 - v, v]
  p := ![0, p1]
  q := ![0, 0]

/-- Complete discharge of **Main Theorem 4(d-iii)**: single-event `∞×` integrality gap
(`2ε` linear / shifted `SCDL_{2k}` vs. factor-2 `CDL` `ε` vs. unshifted `SCDL_{2k}`). -/
theorem mainTheorem4d_iii_holds (ε : ℝ) (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    let lam : Fin 1 → ℝ := fun _ => 1
    let theta : Fin 1 → ℝ := fun _ => 0
    (∀ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) →
      (ece1 (detDist lam theta pred) ≤ ε ∨ vcdl (detDist lam theta pred) ≤ ε ∨
       cdl (detDist lam theta pred) ≤ ε ∨
       HasDecCEBound (detDist lam theta pred) (binThreshBR (1 / 2)) ε) →
      detActMass lam (1 / 2) pred = 0) ∧
    (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 0 →
      (ece1 D ≤ ε ∨ vcdl D ≤ ε ∨ HasDecCEBound D (binThreshBR (1 / 2)) ε) →
      (∑ k : Fin r, if 1 / 2 ≤ D.p k then D.pi k else 0) ≤ 2 * ε) ∧
    (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = 0 ∧ ece1 D = ε ∧ vcdl D = ε ∧
      HasDecCEBound D (binThreshBR (1 / 2)) ε ∧
      (∑ k : Fin 2, if 1 / 2 ≤ D.p k then D.pi k else 0) = 2 * ε) ∧
    (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 0 → cdl D ≤ ε →
      (∑ k : Fin r, if 1 / 2 ≤ D.p k then D.pi k else 0) ≤ ε) ∧
    (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = 0 ∧ cdl D = ε ∧
      (∑ k : Fin 2, if 1 / 2 ≤ D.p k then D.pi k else 0) = ε) ∧
    (∀ k : ℕ, 2 ≤ k →
      (∀ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) →
        scdl_m (detDist lam theta pred) (2 * k) ≤ ε →
        detActMass lam (1 / 2 + 1 / ((2 * k : ℕ) : ℝ)) pred = 0) ∧
      (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 0 → scdl_m D (2 * k) ≤ ε →
        (∑ j : Fin r, if 1 / 2 + 1 / ((2 * k : ℕ) : ℝ) ≤ D.p j then D.pi j else 0) ≤ 2 * ε) ∧
      (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = 0 ∧ scdl_m D (2 * k) = ε ∧
        (∑ j : Fin 2, if 1 / 2 + 1 / ((2 * k : ℕ) : ℝ) ≤ D.p j then D.pi j else 0) = 2 * ε) ∧
      (ε < 1 / 2 - 1 / ((2 * k : ℕ) : ℝ) →
        (∀ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) →
          scdl_m (detDist lam theta pred) (2 * k) ≤ ε →
          detActMass lam (1 / 2) pred = 0) ∧
        (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 0 → scdl_m D (2 * k) ≤ ε →
          (∑ j : Fin r, if 1 / 2 ≤ D.p j then D.pi j else 0) ≤
            min 1 (2 * ((2 * k : ℕ) : ℝ) * ε / (((2 * k - 2 : ℕ) : ℝ)))) ∧
        (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = 0 ∧ scdl_m D (2 * k) ≤ ε ∧
          (∑ j : Fin 2, if 1 / 2 ≤ D.p j then D.pi j else 0) =
            min 1 (2 * ((2 * k : ℕ) : ℝ) * ε / (((2 * k - 2 : ℕ) : ℝ)))))) := by
  let lam : Fin 1 → ℝ := fun _ => 1
  let theta : Fin 1 → ℝ := fun _ => 0
  have hlam_pos : ∀ e : Fin 1, 0 < lam e := fun _ => by norm_num [lam]
  have hlam1 : ∑ e : Fin 1, lam e = 1 := by simp [lam]
  have hθ : ∀ e : Fin 1, 0 ≤ theta e ∧ theta e ≤ 1 := fun _ => by norm_num [theta]
  have h2pt : ∀ (v p1 : ℝ), 0 ≤ v → v ≤ 1 → 0 < p1 → p1 ≤ 1 →
      (twoPtZero v p1).Valid ∧ outcomeMean (twoPtZero v p1) = 0 ∧
      ece1 (twoPtZero v p1) = v * p1 ∧ vcdlAtLeft (twoPtZero v p1) p1 = v * p1 ∧
      vcdl (twoPtZero v p1) = v * p1 ∧
      (∀ τ, 0 < τ → τ ≤ p1 → (∑ k : Fin 2, if τ ≤ (twoPtZero v p1).p k then (twoPtZero v p1).pi k else 0) = v) := by
    intro v p1 hv0 hv1 hp0 hp1
    have hV : (twoPtZero v p1).Valid := by
      refine ⟨fun k => by fin_cases k <;> simp [twoPtZero] <;> linarith,
        by rw [Fin.sum_univ_two]; simp [twoPtZero],
        fun k => by fin_cases k <;> simp [twoPtZero]; exact ⟨le_of_lt hp0, hp1⟩,
        fun k => by fin_cases k <;> simp [twoPtZero],
        fun k1 k2 h => by fin_cases k1 <;> fin_cases k2 <;> simp [twoPtZero] at h ⊢; all_goals linarith⟩
    have hm : outcomeMean (twoPtZero v p1) = 0 := by unfold outcomeMean; rw [Fin.sum_univ_two]; simp [twoPtZero]
    have he : ece1 (twoPtZero v p1) = v * p1 := by
      unfold ece1; rw [Fin.sum_univ_two]; simp [twoPtZero, abs_of_pos hp0]
    have hvl : vcdlAtLeft (twoPtZero v p1) p1 = v * p1 := by
      unfold vcdlAtLeft; rw [Fin.sum_univ_two]; simp [twoPtZero, hp0, max_eq_left (by linarith : -p1 ≤ 0), max_eq_right (le_of_lt hp0)]
    have hv : vcdl (twoPtZero v p1) = v * p1 :=
      le_antisymm (he ▸ vcdl_le_ece1 hV) (hvl ▸ vcdlAtLeft_le_vcdl hV (le_of_lt hp0) hp1)
    refine ⟨hV, hm, he, hvl, hv, fun τ hτ0 hτp => ?_⟩
    rw [Fin.sum_univ_two]; simp [twoPtZero, not_le.mpr hτ0, hτp]
  refine ⟨fun pred hp haud => ?_,
    fun _ D hD hmean haud => (zero_mean_active_mass_bounds hD hmean).2.1 ε haud, ?_,
    fun _ D hD hmean hcdl => by linarith [(zero_mean_active_mass_bounds hD hmean).1, two_vcdl_half_le_cdl hD],
    ?_, fun k hk => ?_⟩
  · have hD := (detDist_valid_and_fiber hlam_pos hlam1 hθ hp).1
    have hbd := detDist_audit_bounds hlam_pos hlam1 hθ hp
    have hle : (1 / 2 : ℝ) * detActMass lam (1 / 2) pred ≤ ε := by
      have h1 := hbd.1 (1 / 2) (by norm_num) (by norm_num)
      simp only [theta, mul_zero, ite_self, Finset.sum_const_zero, sub_zero] at h1
      rcases haud with h | h | h | h
      · exact le_trans h1 (le_trans (vcdlAtLeft_le_vcdl hD (by norm_num) (by norm_num)) (le_trans (vcdl_le_ece1 hD) h))
      · exact le_trans h1 (le_trans (vcdlAtLeft_le_vcdl hD (by norm_num) (by norm_num)) h)
      · exact le_trans h1 (le_trans (vcdlAtLeft_le_vcdl hD (by norm_num) (by norm_num)) (le_trans (vcdl_le_cdl hD) h))
      · have h2 := hbd.2.1 (1 / 2) ε h; simp only [theta, mul_zero, ite_self, Finset.sum_const_zero, sub_zero] at h2; exact h2
    unfold detActMass at hle ⊢; rw [Fin.sum_univ_one] at hle ⊢
    by_cases h0 : (1 / 2 : ℝ) ≤ pred 0
    · simp only [h0, ↓reduceIte, lam] at hle; linarith
    · simp only [h0, ↓reduceIte]
  · rcases h2pt (2 * ε) (1 / 2) (by linarith) (by linarith) (by norm_num) (by norm_num) with ⟨hV, hm, he, _, hv, hact⟩
    refine ⟨twoPtZero (2 * ε) (1 / 2), hV, hm, by linarith, by linarith, fun a => ?_, hact (1 / 2) (by norm_num) le_rfl⟩
    rw [Fin.sum_univ_two]; fin_cases a <;> (simp [twoPtZero, binThreshBR]; norm_num [abs_of_pos hε0]; linarith)
  · rcases h2pt ε (1 / 2) (le_of_lt hε0) (by linarith) (by norm_num) (by norm_num) with ⟨hV, hm, he, hvl, _, hact⟩
    exact ⟨twoPtZero ε (1 / 2), hV, hm,
      le_antisymm (le_trans (cdl_le_two_ece1 hV) (by linarith)) (by linarith [two_vcdl_half_le_cdl hV]),
      hact (1 / 2) (by norm_num) le_rfl⟩
  · let τ : ℝ := 1 / 2 + 1 / ((2 * k : ℕ) : ℝ)
    have hτeq : τ = ((k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) := by dsimp [τ]; push_cast; field_simp
    have hτpos : 0 < τ := by dsimp [τ]; positivity
    have hτ1 : τ ≤ 1 := by rw [hτeq, div_le_one (by positivity)]; exact_mod_cast (by omega : k + 1 ≤ 2 * k)
    have h2pt_scdl : ∀ (v : ℝ) (j0 : ℕ) (hj1 : 1 ≤ j0) (hjle : j0 ≤ 2 * k), 0 ≤ v → v ≤ 1 →
        let D := twoPtZero v ((j0 : ℝ) / ((2 * k : ℕ) : ℝ))
        (∀ j, binMass D (2 * k) j = (if j.val = 0 then 1 - v else 0) + (if j.val = j0 then v else 0)) ∧
        (∀ j, binOutcomeMass D (2 * k) j = 0) := by
      intro v j0 hj1 hjle _ _
      refine ⟨fun j => ?_, fun j => by unfold binOutcomeMass; rw [Fin.sum_univ_two]; simp [twoPtZero]⟩
      unfold binMass; rw [Fin.sum_univ_two]; simp only [twoPtZero, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show softWeight (2 * k) 0 j = if j.val = 0 then 1 else 0 by simpa using softWeight_grid (m := 2 * k) (k := 0) (by omega) (by omega) j,
        softWeight_grid (m := 2 * k) (k := j0) (by omega) hjle j]; split_ifs <;> ring
    refine ⟨fun pred hp hsc => ?_, fun r D hD hmean hsc => ?_, ?_,
      fun hεk => ⟨fun pred hp hsc => ?_, fun r D hD hmean hsc => ?_, ?_⟩⟩
    · have hbd := le_trans ((detDist_audit_bounds hlam_pos hlam1 hθ hp).2.2 k k (by omega) (by omega)) (le_trans (scfdl_le_scdl_m _ _) hsc)
      rw [Fin.sum_univ_one] at hbd; unfold detActMass; rw [Fin.sum_univ_one]
      by_cases h0 : τ ≤ pred 0
      · rw [softWeight_tail_eq_one (m := 2 * k) (t := k) (by omega) (hp 0).1 (hp 0).2 (hτeq ▸ h0)] at hbd
        have hh : (k : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp
        simp only [lam, theta, mul_one, one_mul, sub_zero, hh] at hbd; linarith
      · change (if τ ≤ pred 0 then lam 0 else 0) = 0; simp only [h0, ↓reduceIte]
    · have hbd := (zero_mean_active_mass_bounds hD hmean).2.2 (2 * k) k (by omega) (by omega) ε hsc
      have hh : (k : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp
      rw [hh, ← hτeq] at hbd; linarith
    · rcases h2pt (2 * ε) τ (by linarith) (by linarith) hτpos hτ1 with ⟨hV, hm, _, _, _, hact⟩
      have hbins := h2pt_scdl (2 * ε) (k + 1) (by omega) (by omega) (by linarith) (by linarith)
      rw [← hτeq] at hbins
      have hup := scdl_m_two_grid_points (D := twoPtZero (2 * ε) τ) (m := 2 * k) (by omega) (j0 := k + 1) (by omega) (by omega)
        (fun j h0 h1 => ⟨by rw [hbins.1 j]; simp [h0, h1], hbins.2 j⟩)
        (binMass_nonneg hV _ _) (hbins.2 _) (binMass_nonneg hV _ _)
        (by rw [hbins.2, mul_zero]; exact mul_nonneg (by positivity) (binMass_nonneg hV _ _))
      rw [hbins.1 ⟨k + 1, by omega⟩, hbins.2] at hup
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add, Nat.add_sub_cancel, mul_zero, sub_zero] at hup
      have hup_eq : (1 / ((2 * k : ℕ) : ℝ)) * max 0 ((k : ℝ) * (2 * ε)) = ε := by
        rw [max_eq_right (by positivity)]; push_cast; field_simp
      have hlo := scfdl_lower_term (twoPtZero (2 * ε) τ) (⟨k, by omega⟩ : Fin (2 * k + 1))
        (⟨k + 1, by omega⟩ : Fin (2 * k + 1)) (by simp)
      rw [hbins.1 ⟨k + 1, by omega⟩, hbins.2] at hlo
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add, mul_zero, sub_zero] at hlo
      have hlo_eq : (1 / ((2 * k : ℕ) : ℝ)) * ((k : ℝ) * (2 * ε)) = ε := by push_cast; field_simp
      exact ⟨twoPtZero (2 * ε) τ, hV, hm, le_antisymm (by linarith) (by linarith), hact τ hτpos le_rfl⟩
    · have hbd := le_trans ((detDist_audit_bounds hlam_pos hlam1 hθ hp).2.2 k (k - 1) (by omega) (by omega)) (le_trans (scfdl_le_scdl_m _ _) hsc)
      rw [Fin.sum_univ_one] at hbd; unfold detActMass; rw [Fin.sum_univ_one]
      by_cases h0 : (1 / 2 : ℝ) ≤ pred 0
      · have hhalf : (((k - 1) + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by
          rw [Nat.sub_add_cancel (by omega)]; push_cast; field_simp
        rw [softWeight_tail_eq_one (m := 2 * k) (t := k - 1) (by omega) (hp 0).1 (hp 0).2 (hhalf.symm ▸ h0)] at hbd
        have hval : ((k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 - 1 / ((2 * k : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; field_simp
        simp only [lam, theta, mul_one, one_mul, sub_zero, hval] at hbd; linarith
      · simp only [h0, ↓reduceIte]
    · have hbd := (zero_mean_active_mass_bounds hD hmean).2.2 (2 * k) (k - 1) (by omega) (by omega) ε hsc
      have hhalf : (((k - 1) + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by
        rw [Nat.sub_add_cancel (by omega)]; push_cast; field_simp
      have hden_pos : (0 : ℝ) < (((2 * k - 2 : ℕ) : ℝ)) := by exact_mod_cast (show 0 < 2 * k - 2 by omega)
      have hcoeff : ((k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) =
          (((2 * k - 2 : ℕ) : ℝ)) / (2 * ((2 * k : ℕ) : ℝ)) := by
        rw [show 2 * k - 2 = 2 * (k - 1) by omega]; push_cast; field_simp
      rw [hhalf, hcoeff, div_mul_eq_mul_div, div_le_iff₀ (show (0 : ℝ) < 2 * ((2 * k : ℕ) : ℝ) by positivity)] at hbd
      refine le_min ?_ ((le_div_iff₀ hden_pos).mpr (by linarith))
      calc (∑ j : Fin r, if 1 / 2 ≤ D.p j then D.pi j else 0)
          ≤ ∑ j : Fin r, D.pi j := Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact hD.1 j
        _ = 1 := hD.2.1
    · let V : ℝ := min 1 (2 * ((2 * k : ℕ) : ℝ) * ε / (((2 * k - 2 : ℕ) : ℝ)))
      have hden_pos : (0 : ℝ) < (((2 * k - 2 : ℕ) : ℝ)) := by exact_mod_cast (show 0 < 2 * k - 2 by omega)
      have hV0 : 0 ≤ V := le_min (by norm_num) (by positivity)
      have hV1 : V ≤ 1 := min_le_left _ _
      rcases h2pt V (1 / 2) hV0 hV1 (by norm_num) (by norm_num) with ⟨hV, hm, _, _, _, hact⟩
      have hhalf : ((k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp
      have hbins := h2pt_scdl V k (by omega) (by omega) hV0 hV1
      rw [hhalf] at hbins
      have hup := scdl_m_two_grid_points (D := twoPtZero V (1 / 2)) (m := 2 * k) (by omega) (j0 := k) (by omega) (by omega)
        (fun j h0 h1 => ⟨by rw [hbins.1 j]; simp [h0, h1], hbins.2 j⟩)
        (binMass_nonneg hV _ _) (hbins.2 _) (binMass_nonneg hV _ _)
        (by rw [hbins.2, mul_zero]; exact mul_nonneg (by positivity) (binMass_nonneg hV _ _))
      rw [hbins.1 ⟨k, by omega⟩, hbins.2] at hup
      simp only [show k ≠ 0 by omega, ↓reduceIte, zero_add, mul_zero, sub_zero] at hup
      have hVle : V ≤ 2 * ((2 * k : ℕ) : ℝ) * ε / (((2 * k - 2 : ℕ) : ℝ)) := min_le_right _ _
      have hVmul : (((2 * k - 2 : ℕ) : ℝ)) * V ≤ 2 * ((2 * k : ℕ) : ℝ) * ε := by
        have := (le_div_iff₀ hden_pos).mp hVle; linarith
      have h2k2 : (((2 * k - 2 : ℕ) : ℝ)) = 2 * ((k - 1 : ℕ) : ℝ) := by
        rw [show 2 * k - 2 = 2 * (k - 1) by omega]; push_cast; ring
      have hfin : (1 / ((2 * k : ℕ) : ℝ)) * max 0 (((k - 1 : ℕ) : ℝ) * V) ≤ ε := by
        rw [max_eq_right (mul_nonneg (by positivity) hV0)]
        rw [one_div, inv_mul_le_iff₀ (show (0 : ℝ) < ((2 * k : ℕ) : ℝ) by positivity)]
        rw [h2k2] at hVmul; linarith
      exact ⟨twoPtZero V (1 / 2), hV, hm, le_trans hup hfin, hact (1 / 2) (by norm_num) le_rfl⟩

/-- Complete discharge of **Main Theorem 4** (`MainTheorem4_Prop`). -/
theorem mainTheorem4_holds : MainTheorem4_Prop :=
  ⟨mainTheorem4a_holds, mainTheorem4b_holds, mainTheorem4c_holds,
   mainTheorem4d_i_holds, mainTheorem4d_ii_holds, mainTheorem4d_iii_holds⟩

/-! ### 5. Constructive Rational Witnesses `NV4` & `NV5` -/

/-- `NV4`: concrete `m = 4` `LP-SCDL` optimum `1 > 3/4 = LP-ECE_1` with exact primal-dual witness
and zero calibrated mass `ρ_opt = 0`. -/
theorem nv4_holds :
    let lam : Fin 5 → ℝ := fun _ => 1 / 5
    let theta : Fin 5 → ℝ := fun e => (e.val : ℝ) / 4
    let u : Fin 5 → ℝ := fun j => (j.val : ℝ) / 4
    (∃ x s ψ α β, LPSCDLFeasible lam theta (1 / 4) x s ∧ LPSCDLDualFeasible theta u ψ α β ∧
      lpSCDLObj u x = 1 ∧ lpSCDLDualObj lam (1 / 4) ψ α = 1 ∧
      binCalMass (gridChannelDist theta x) 4 = 0) ∧
    (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 1 / 2 → ece1 D ≤ 1 / 4 →
      predMean D ≤ 3 / 4) := by
  let lam : Fin 5 → ℝ := fun _ => 1 / 5
  let theta : Fin 5 → ℝ := fun e => (e.val : ℝ) / 4
  let u : Fin 5 → ℝ := fun j => (j.val : ℝ) / 4
  let x : Fin 5 → Fin 5 → ℝ := fun _ j => if j.val = 4 then 1 / 5 else 0
  let s : Fin 4 → Fin 5 → ℝ := fun i j => if i.val = 3 ∧ j.val = 4 then 1 / 4 else 0
  refine ⟨⟨x, s, fun _ => 1, fun _ => 0, fun _ _ => 0, ?_, ?_, ?_, ?_, ?_⟩, fun r D hD hmean hece => ?_⟩
  · refine ⟨fun _ j => by dsimp [x]; split_ifs <;> norm_num,
      fun i j => by dsimp [s]; split_ifs <;> norm_num,
      fun e => by rw [Fin.sum_univ_five]; simp [x],
      fun i j => by fin_cases i <;> fin_cases j <;> simp [x, s, Fin.sum_univ_five]; all_goals norm_num,
      fun i => by fin_cases i <;> simp [s, Fin.sum_univ_five]⟩
  · refine ⟨fun _ => le_rfl, fun _ _ => ⟨le_rfl, le_rfl⟩, fun e j => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero, add_zero, mul_one]
    have hj : (j.val : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith
  · unfold lpSCDLObj; simp [Fin.sum_univ_five, x]
  · unfold lpSCDLDualObj; simp
  · have heq := gridChannelDist_equiv (n := 5) (m := 4) (lam := lam) (theta := theta) (ε := 1 / 4)
      (by omega) (fun e => by fin_cases e <;> norm_num [theta]) (by rw [Fin.sum_univ_five]; norm_num [lam])
      (by norm_num) x (fun _ j => by dsimp [x]; split_ifs <;> norm_num) (fun e => by rw [Fin.sum_univ_five]; simp [x, lam])
    unfold binCalMass; rw [Fin.sum_univ_five]
    simp only [heq.2.1, heq.2.2.1, Fin.sum_univ_five, x, theta]; norm_num
  · have hdiff : predMean D - outcomeMean D ≤ ece1 D := by
      unfold predMean outcomeMean ece1; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (hD.1 k)
    linarith

/-- `NV5`: explicit `m = 4, τ = 1/2` `SUBSET-SUM` NO dead-zone trap (`scdl_m = 0, mass = 7/9`)
vs. shifted `τ = 3/4` exactness + `PARTITION` YES (`[2,3,5]`) vs. NO (`[1,3,6]`). -/
theorem nv5_holds :
    let wNo : Fin 3 → ℕ := fun _ => 2
    let lamNo := subsetSumLam wNo 3
    let thetaNo := subsetSumTheta (n := 3)
    (¬ ∃ S : Finset (Fin 3), ∑ i ∈ S, wNo i = 3) ∧
    (∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
      scdl_m (detDist lamNo thetaNo pred) 4 = 0 ∧ 7 / 9 ≤ detActMass lamNo (1 / 2) pred) ∧
    (¬ ∃ pred, (∀ e, 0 ≤ pred e ∧ pred e ≤ 1) ∧
      scdl_m (detDist lamNo thetaNo pred) 4 ≤ 0 ∧ 2 / 3 ≤ detActMass lamNo (3 / 4) pred) ∧
    (let wYes : Fin 3 → ℕ := ![2, 3, 5]
     let wPNo : Fin 3 → ℕ := ![1, 3, 6]
     (∃ S : Finset (Fin 3), ∑ i ∈ S, wYes i = 5) ∧
     (¬ ∃ S : Finset (Fin 3), ∑ i ∈ S, wPNo i = 5)) := by
  let wNo : Fin 3 → ℕ := fun _ => 2
  let lamNo := subsetSumLam wNo 3
  let thetaNo := subsetSumTheta (n := 3)
  have hNoSS : ¬ ∃ S : Finset (Fin 3), ∑ i ∈ S, wNo i = 3 := by
    rintro ⟨S, hS⟩; simp only [wNo, Finset.sum_const, smul_eq_mul] at hS; omega
  refine ⟨hNoSS, ?_, ?_, ⟨⟨{2}, by decide⟩, ?_⟩⟩
  · let pred : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 0]
    have hp : ∀ e, 0 ≤ pred e ∧ pred e ≤ 1 := fun e => by fin_cases e <;> norm_num [pred]
    have hlamS : ∀ i : Fin 3, lamNo i.succ = 2 / 9 := fun _ => by simp [lamNo, subsetSumLam, wNo]
    have hlam_vals : lamNo 0 = 1 / 3 ∧ lamNo 1 = 2 / 9 ∧ lamNo 2 = 2 / 9 ∧ lamNo 3 = 2 / 9 :=
      ⟨by simp [lamNo, subsetSumLam, wNo]; norm_num, hlamS 0, hlamS 1, hlamS 2⟩
    have hthS : ∀ i : Fin 3, thetaNo i.succ = 0 := fun _ => rfl
    have hth_vals : thetaNo 0 = 1 ∧ thetaNo 1 = 0 ∧ thetaNo 2 = 0 ∧ thetaNo 3 = 0 := ⟨rfl, hthS 0, hthS 1, hthS 2⟩
    have hpv : pred 0 = 1 / 2 ∧ pred 1 = 1 / 2 ∧ pred 2 = 1 / 2 ∧ pred 3 = 0 := by simp [pred]
    have hf := detDist_valid_and_fiber (lam := lamNo) (theta := thetaNo) (fun e => by fin_cases e <;> norm_num [hlam_vals])
      (by rw [Fin.sum_univ_four]; norm_num [hlam_vals]) (fun e => by fin_cases e <;> norm_num [hth_vals]) hp
    have hsw2 : ∀ j : Fin 5, softWeight 4 (1 / 2) j = if j.val = 2 then 1 else 0 := fun j => by
      simpa [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by norm_num] using softWeight_grid (m := 4) (k := 2) (by omega) (by omega) j
    have hsw0 : ∀ j : Fin 5, softWeight 4 0 j = if j.val = 0 then 1 else 0 := fun j => by
      simpa using softWeight_grid (m := 4) (k := 0) (by omega) (by omega) j
    have hbm : ∀ j : Fin 5, binMass (detDist lamNo thetaNo pred) 4 j = (if j.val = 2 then 7 / 9 else 0) + (if j.val = 0 then 2 / 9 else 0) := fun j => by
      rw [show binMass (detDist lamNo thetaNo pred) 4 j = ∑ e, lamNo e * softWeight 4 (pred e) j from hf.2.1 (fun x => softWeight 4 x j),
        Fin.sum_univ_four, hlam_vals.1, hlam_vals.2.1, hlam_vals.2.2.1, hlam_vals.2.2.2, hpv.1, hpv.2.1, hpv.2.2.1, hpv.2.2.2, hsw2 j, hsw0 j]
      fin_cases j <;> norm_num
    have hbo : ∀ j : Fin 5, binOutcomeMass (detDist lamNo thetaNo pred) 4 j = if j.val = 2 then 1 / 3 else 0 := fun j => by
      have hbo_eq : binOutcomeMass (detDist lamNo thetaNo pred) 4 j = ∑ e, lamNo e * thetaNo e * softWeight 4 (pred e) j := by
        unfold binOutcomeMass; rw [← hf.2.2 (fun x => softWeight 4 x j)]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hbo_eq, Fin.sum_univ_four, hlam_vals.1, hth_vals.1, hth_vals.2.1, hth_vals.2.2.1, hth_vals.2.2.2, hpv.1, hsw2 j]
      fin_cases j <;> norm_num
    have hsc := scdl_m_two_grid_points (D := detDist lamNo thetaNo pred) (m := 4) (by omega) (j0 := 2) (by omega) (by omega)
      (fun j h0 h2 => ⟨by rw [hbm j]; simp [h0, h2], by rw [hbo j]; simp [h2]⟩)
      (binMass_nonneg hf.1 _ _) (by rw [hbo]; simp) (binMass_nonneg hf.1 _ _) (by rw [hbm, hbo]; norm_num)
    rw [hbm, hbo] at hsc; norm_num at hsc
    have hact : detActMass lamNo (1 / 2) pred = 7 / 9 := by
      unfold detActMass; rw [Fin.sum_univ_four, hlam_vals.1, hlam_vals.2.1, hlam_vals.2.2.1, hlam_vals.2.2.2,
        hpv.1, hpv.2.1, hpv.2.2.1, hpv.2.2.2]; norm_num
    exact ⟨pred, hp, le_antisymm hsc (scdl_m_nonneg _), by linarith [hact]⟩
  · intro h; apply hNoSS
    have hiff := (mainTheorem4d_i_holds 3 wNo 3 0 (fun _ => by norm_num [wNo]) (by omega) le_rfl (by norm_num)).2.2.2.2 2 le_rfl
    rw [show 2 * ((3 : ℕ) : ℝ) / (((∑ i : Fin 3, wNo i) + 3 : ℕ) : ℝ) = 2 / 3 by simp [wNo]; norm_num,
        show (1 / 2 : ℝ) + 1 / ((2 * 2 : ℕ) : ℝ) = 3 / 4 by norm_num] at hiff
    exact hiff.mpr h
  · rintro ⟨S, hS⟩
    have h012 : ∑ i ∈ S, (![1, 3, 6] : Fin 3 → ℕ) i =
        (if (0 : Fin 3) ∈ S then 1 else 0) + (if (1 : Fin 3) ∈ S then 3 else 0) + (if (2 : Fin 3) ∈ S then 6 else 0) := by
      rw [← Finset.univ_inter S, ← Finset.sum_ite_mem, Fin.sum_univ_three]; simp
    rw [h012] at hS; split_ifs at hS <;> omega

end

end PersuasiveCal
