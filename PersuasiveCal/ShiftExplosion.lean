module

public import PersuasiveCal.HingeIntegral
/-!
# Audited Persuasive Calibration
## Module 3: Uniform Shift Quadratic Explosion & Strict 3-Way Separation (`PersuasiveCal/ShiftExplosion.lean`)

Discharges **Main Theorem 1(b)** from `PersuasiveCal/Statement.lean` and exports
reusable grid-idempotence, uniform-shift, quadratic-utility, and `dStar` lemmas for
Modules 4, 6, and 7:
1. **Soft-rounding invariance:** `scdl_m (softBinnedDist D m) m = scdl_m D m`,
   `manipGain (softBinnedDist D m) = manipGain D`, and `manipGain D ≤ binECE1 D m`.
2. **Main Theorem 1(b-i):** Exact domain-guarded closed forms for `shiftDist m L d`
   (`VCDL`, `SCDL_m`, `ECE_1`, `manipGain`) and the `d = 1` `SCDL_m = 0` dead-zone regime.
3. **Main Theorem 1(b-ii):** Strict 3-way separation `ECE_1 < CDL < SCDL` on the same
   uniform-ladder instance (`∀ k ≥ 3, m = 2^k ≥ 8`) with `gridQuadUtil m` realization.
-/

namespace PersuasiveCal

@[expose] public section

open Finset
open scoped Classical

/-! ### 1. Grid `softWeight` Kronecker Identity & `softBinnedDist` Invariance -/

/-- On exact grid points `k / m`, linear hat weights reduce to the Kronecker delta. -/
theorem softWeight_grid {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : k ≤ m) (j : Fin (m + 1)) :
    softWeight m ((k : ℝ) / (m : ℝ)) j = if j.val = k then 1 else 0 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold softWeight
  have hmul : (m : ℝ) * ((k : ℝ) / (m : ℝ)) = (k : ℝ) := mul_div_cancel₀ _ (ne_of_gt hmR)
  rw [hmul]
  split_ifs with hjk
  · subst hjk; simp
  · have hge : (1 : ℝ) ≤ |(k : ℝ) - (j.val : ℝ)| := by
      rcases lt_or_gt_of_ne (Ne.symm hjk) with hlt | hgt
      · have h1 : ((k + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hlt
        push_cast at h1
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h1 : ((j.val + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hgt
        push_cast at h1
        rw [abs_of_nonneg (by linarith)]; linarith
    exact max_eq_left (by linarith)

/-- Soft-binning a distribution that is already supported on `G_m` preserves `binMass`
and `binOutcomeMass`, hence `scfdl` and `scdl_m` identically. -/
theorem softBinnedDist_idempotent {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m) :
    (∀ j : Fin (m + 1), binMass (softBinnedDist D m) m j = binMass D m j) ∧
    (∀ j : Fin (m + 1), binOutcomeMass (softBinnedDist D m) m j = binOutcomeMass D m j) ∧
    (scdl_m (softBinnedDist D m) m = scdl_m D m) := by
  have hmass : ∀ j : Fin (m + 1), binMass (softBinnedDist D m) m j = binMass D m j := by
    intro j
    unfold binMass
    dsimp [softBinnedDist]
    rw [Finset.sum_congr rfl fun k _ => by
      rw [softWeight_grid hm (Nat.lt_succ_iff.mp k.isLt) j]]
    rw [Finset.sum_eq_single j]
    · simp [binMass]
    · intro k _ hkj
      have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
      simp [hne]
    · simp
  have hout : ∀ j : Fin (m + 1),
      binOutcomeMass (softBinnedDist D m) m j = binOutcomeMass D m j := by
    intro j
    unfold binOutcomeMass
    dsimp [softBinnedDist]
    rw [Finset.sum_congr rfl fun k _ => by
      rw [softWeight_grid hm (Nat.lt_succ_iff.mp k.isLt) j]]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
      split_ifs with hz
      · have hb := binOutcomeMass_bounds hD m j
        rw [hz] at hb
        have hzero : binOutcomeMass D m j = 0 := le_antisymm hb.2 hb.1
        rw [hz, zero_mul, ← hzero]; rfl
      · exact mul_div_cancel₀ _ hz
    · intro k _ hkj
      have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
      simp [hne]
    · simp
  refine ⟨hmass, hout, ?_⟩
  unfold scdl_m
  congr 1
  funext i
  unfold scfdl
  simp only [hmass, hout]

/-- Soft rounding preserves `predMean`, `outcomeMean`, and `manipGain`, and `manipGain ≤ binECE1`. -/
theorem manipGain_softBinnedDist {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m) :
    manipGain (softBinnedDist D m) = manipGain D ∧
    manipGain D ≤ binECE1 D m := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpred : predMean (softBinnedDist D m) = predMean D := by
    unfold predMean
    dsimp [softBinnedDist]
    unfold binMass
    have h1 : ∑ j : Fin (m + 1), (∑ k : Fin r, D.pi k * softWeight m (D.p k) j) * ((j.val : ℝ) / (m : ℝ)) =
        ∑ k : Fin r, D.pi k * ((∑ j : Fin (m + 1), softWeight m (D.p k) j * (j.val : ℝ)) / (m : ℝ)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(softWeight_moments hm (hD.2.2.1 k).1 (hD.2.2.1 k).2).2.1, mul_div_cancel_left₀ _ (ne_of_gt hmR)]
  have hout : outcomeMean (softBinnedDist D m) = outcomeMean D := by
    unfold outcomeMean
    dsimp [softBinnedDist]
    have hterm : ∀ j : Fin (m + 1),
        binMass D m j * (if binMass D m j = 0 then 0 else binOutcomeMass D m j / binMass D m j) =
        binOutcomeMass D m j := by
      intro j
      split_ifs with hz
      · have hb := binOutcomeMass_bounds hD m j; rw [hz] at hb; linarith
      · exact mul_div_cancel₀ _ hz
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    unfold binOutcomeMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpull : ∑ j : Fin (m + 1), D.pi k * softWeight m (D.p k) j * D.q k =
        D.pi k * D.q k * ∑ j : Fin (m + 1), softWeight m (D.p k) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, (softWeight_moments hm (hD.2.2.1 k).1 (hD.2.2.1 k).2).1, mul_one]
  have hgain_eq : ∀ {s : ℕ} (E : CalDist s), manipGain E = predMean E - outcomeMean E := by
    intro s E
    unfold manipGain predMean outcomeMean
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hinv : manipGain (softBinnedDist D m) = manipGain D := by
    rw [hgain_eq, hgain_eq, hpred, hout]
  refine ⟨hinv, ?_⟩
  rw [← hinv]
  unfold manipGain binECE1
  dsimp [softBinnedDist]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hq : binMass D m j * (if binMass D m j = 0 then 0 else binOutcomeMass D m j / binMass D m j) =
      binOutcomeMass D m j := by
    split_ifs with hz
    · have hb := binOutcomeMass_bounds hD m j; rw [hz] at hb; linarith
    · exact mul_div_cancel₀ _ hz
  have hrew : binMass D m j * ((j.val : ℝ) / (m : ℝ) -
      (if binMass D m j = 0 then 0 else binOutcomeMass D m j / binMass D m j)) =
      (1 / (m : ℝ)) * ((j.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j) := by
    have hmul : binMass D m j * ((j.val : ℝ) / (m : ℝ) -
        (if binMass D m j = 0 then 0 else binOutcomeMass D m j / binMass D m j)) =
        binMass D m j * ((j.val : ℝ) / (m : ℝ)) - binOutcomeMass D m j := by
      rw [mul_sub, hq]
    rw [hmul]
    field_simp [ne_of_gt hmR]
  rw [hrew]
  have habs : (j.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j ≤
      |(m : ℝ) * binOutcomeMass D m j - (j.val : ℝ) * binMass D m j| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  exact mul_le_mul_of_nonneg_left habs (by positivity)

/-! ### 2. Basic Properties & Exact `VCDL` of Uniform `d`-Step Shifts (`shiftDist`) -/

theorem shiftDist_valid {m L d : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hLd : L + d ≤ m + 1) :
    (shiftDist m L d).Valid := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _; dsimp [shiftDist]; positivity
  · dsimp [shiftDist]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hLR)
  · intro r
    dsimp [shiftDist]
    exact ⟨by positivity, (div_le_one hmR).mpr (Nat.cast_le.mpr (by omega))⟩
  · intro r
    dsimp [shiftDist]
    exact ⟨by positivity, (div_le_one hmR).mpr (Nat.cast_le.mpr (by omega))⟩
  · intro r1 r2 h
    dsimp [shiftDist] at h
    have h1 : ((r1.val + d : ℕ) : ℝ) = ((r2.val + d : ℕ) : ℝ) :=
      (div_left_inj₀ (ne_of_gt hmR)).mp h
    have h2 : r1.val + d = r2.val + d := Nat.cast_injective h1
    exact Fin.ext (by omega)

theorem shiftDist_manipGain_ece1 {m L d : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    manipGain (shiftDist m L d) = (d : ℝ) / (m : ℝ) ∧
    ece1 (shiftDist m L d) = (d : ℝ) / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ∀ r : Fin L, ((r.val + d : ℕ) : ℝ) / (m : ℝ) - (r.val : ℝ) / (m : ℝ) =
      (d : ℝ) / (m : ℝ) := by
    intro r; push_cast; field_simp [ne_of_gt hmR]; ring
  constructor
  · unfold manipGain; dsimp [shiftDist]
    simp_rw [hsub]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hLR, ne_of_gt hmR]
  · unfold ece1; dsimp [shiftDist]
    simp_rw [hsub, abs_of_nonneg (show (0 : ℝ) ≤ (d : ℝ) / (m : ℝ) by positivity)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hLR, ne_of_gt hmR]

theorem shiftDist_outcomeMean_indep (m L d1 d2 : ℕ) :
    outcomeMean (shiftDist m L d1) = outcomeMean (shiftDist m L d2) := rfl

/-- Pointwise integer-ceiling dominance for `VCDL` on `shiftDist`: every `μ ∈ [0, 1]`
is dominated by `vcdlAtLeft` at the grid ceiling `⌈m μ⌉₊ / m`. -/
theorem shiftDist_vcdlAt_le_ceil {m L d : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hd : 1 ≤ d)
    {μ : ℝ} (_hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    let c := Nat.ceil ((m : ℝ) * μ)
    c ≤ m ∧
    vcdlAtRight (shiftDist m L d) μ ≤ vcdlAtLeft (shiftDist m L d) μ ∧
    vcdlAtLeft (shiftDist m L d) μ ≤ vcdlAtLeft (shiftDist m L d) ((c : ℝ) / (m : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  set c := Nat.ceil ((m : ℝ) * μ) with hc_def
  have hc_le : c ≤ m := Nat.ceil_le.mpr (by nlinarith)
  have hmu_le_c : (m : ℝ) * μ ≤ (c : ℝ) := Nat.le_ceil _
  have hμ_le_cm : μ ≤ (c : ℝ) / (m : ℝ) := (le_div_iff₀ hmR).mpr (by linarith)
  refine ⟨hc_le, ?_, ?_⟩
  · simp only [vcdlAtRight, vcdlAtLeft, shiftDist]
    refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hqp : (r.val : ℝ) / (m : ℝ) < ((r.val + d : ℕ) : ℝ) / (m : ℝ) := by
      refine div_lt_div_of_pos_right ?_ hmR
      push_cast; linarith [show (1 : ℝ) ≤ (d : ℝ) from Nat.one_le_cast.mpr hd]
    by_cases h1 : ((r.val + d : ℕ) : ℝ) / (m : ℝ) ≤ μ
    · have hz : max 0 ((r.val : ℝ) / (m : ℝ) - μ) = 0 := max_eq_left (by linarith)
      simp only [h1, ↓reduceIte, hz]
      split_ifs <;> positivity
    · have h2 : ¬ ((r.val + d : ℕ) : ℝ) / (m : ℝ) < μ := fun h => h1 (le_of_lt h)
      simp only [h1, h2, ↓reduceIte, le_rfl]
  · simp only [vcdlAtLeft, shiftDist]
    refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hqp : (r.val : ℝ) / (m : ℝ) < ((r.val + d : ℕ) : ℝ) / (m : ℝ) := by
      refine div_lt_div_of_pos_right ?_ hmR
      push_cast; linarith [show (1 : ℝ) ≤ (d : ℝ) from Nat.one_le_cast.mpr hd]
    by_cases h1 : ((r.val + d : ℕ) : ℝ) / (m : ℝ) < μ
    · have hz : max 0 ((r.val : ℝ) / (m : ℝ) - μ) = 0 := max_eq_left (by linarith)
      simp only [h1, ↓reduceIte, hz]
      by_cases h2 : ((r.val + d : ℕ) : ℝ) / (m : ℝ) < (c : ℝ) / (m : ℝ)
      · simp only [h2, ↓reduceIte, le_max_left]
      · simp only [h2, ↓reduceIte, le_max_left]
    · have h2 : ¬ ((r.val + d : ℕ) : ℝ) / (m : ℝ) < (c : ℝ) / (m : ℝ) := by
        have hle_m : (m : ℝ) * μ ≤ ((r.val + d : ℕ) : ℝ) := by
          have hnot : μ ≤ ((r.val + d : ℕ) : ℝ) / (m : ℝ) := le_of_not_gt h1
          have := (le_div_iff₀ hmR).mp hnot; linarith
        have hc_le_rd : c ≤ r.val + d := Nat.ceil_le.mpr hle_m
        have hcm_le : (c : ℝ) / (m : ℝ) ≤ ((r.val + d : ℕ) : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hc_le_rd) (le_of_lt hmR)
        linarith
      simp only [h1, h2, ↓reduceIte]
      exact max_le_max_left (0 : ℝ) (by linarith)

/-- Exact formula for `m * L * vcdlAtLeft (shiftDist m L d) (k / m)` at any integer `k`. -/
theorem shiftDist_vcdlAtLeft_grid {m L d : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hd : 1 ≤ d) (k : ℕ) :
    (m : ℝ) * (L : ℝ) * vcdlAtLeft (shiftDist m L d) ((k : ℝ) / (m : ℝ)) =
      ∑ r : Fin L, if k ≤ r.val + d ∧ r.val < k then ((k - r.val : ℕ) : ℝ) else 0 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [vcdlAtLeft, shiftDist]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hscale : ∀ x : ℝ, (m : ℝ) * (L : ℝ) * (1 / (L : ℝ) * x) = (m : ℝ) * x := fun x => by
    field_simp [ne_of_gt hLR]
  rw [hscale]
  by_cases hlt : ((r.val + d : ℕ) : ℝ) / (m : ℝ) < (k : ℝ) / (m : ℝ)
  · have hltN : r.val + d < k := by
      have h1 : ((r.val + d : ℕ) : ℝ) < (k : ℝ) := (div_lt_div_iff_of_pos_right hmR).mp hlt
      exact Nat.cast_lt.mp h1
    have hnot : ¬ (k ≤ r.val + d ∧ r.val < k) := by omega
    simp only [hlt, hnot, ↓reduceIte]
    have hz : max 0 ((r.val : ℝ) / (m : ℝ) - (k : ℝ) / (m : ℝ)) = 0 := by
      refine max_eq_left ?_
      have : (r.val : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
      have := div_le_div_of_nonneg_right this (le_of_lt hmR)
      linarith
    rw [hz, mul_zero]
  · have hleN : k ≤ r.val + d := by
      have h1 : (k : ℝ) / (m : ℝ) ≤ ((r.val + d : ℕ) : ℝ) / (m : ℝ) := le_of_not_gt hlt
      have h2 : (k : ℝ) ≤ ((r.val + d : ℕ) : ℝ) := (div_le_div_iff_of_pos_right hmR).mp h1
      exact Nat.cast_le.mp h2
    simp only [hlt, ↓reduceIte]
    by_cases hrk : r.val < k
    · simp only [hleN, hrk, and_self, ↓reduceIte]
      have hpos : 0 ≤ (k : ℝ) / (m : ℝ) - (r.val : ℝ) / (m : ℝ) := by
        have := div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hrk)) (le_of_lt hmR)
        linarith
      rw [max_eq_right hpos, Nat.cast_sub (le_of_lt hrk)]
      field_simp [ne_of_gt hmR]
    · have hnot : ¬ (k ≤ r.val + d ∧ r.val < k) := by omega
      simp only [hnot, ↓reduceIte]
      have hz : max 0 ((k : ℝ) / (m : ℝ) - (r.val : ℝ) / (m : ℝ)) = 0 := by
        refine max_eq_left ?_
        have := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_not_lt hrk)) (le_of_lt hmR)
        linarith
      rw [hz, mul_zero]

theorem sum_Icc_one_real (n : ℕ) :
    (∑ s ∈ Finset.Icc 1 n, (s : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    push_cast; ring

/-- Universal upper bound `2 m L VCDL(shiftDist m L d) ≤ d (d + 1)` (valid for all `L, d`). -/
theorem shiftDist_vcdl_le_tri {m L d : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hLd : L + d ≤ m + 1) :
    2 * (m : ℝ) * (L : ℝ) * vcdl (shiftDist m L d) ≤ (d : ℝ) * ((d : ℝ) + 1) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD := shiftDist_valid hm hL hLd
  have htri := sum_Icc_one_real d
  have hgrid : ∀ k : ℕ, 2 * (m : ℝ) * (L : ℝ) * vcdlAtLeft (shiftDist m L d) ((k : ℝ) / (m : ℝ)) ≤
      (d : ℝ) * ((d : ℝ) + 1) := by
    intro k
    have hmul : 2 * (m : ℝ) * (L : ℝ) * vcdlAtLeft (shiftDist m L d) ((k : ℝ) / (m : ℝ)) =
        2 * ((m : ℝ) * (L : ℝ) * vcdlAtLeft (shiftDist m L d) ((k : ℝ) / (m : ℝ))) := by ring
    rw [hmul, shiftDist_vcdlAtLeft_grid hm hL hd k]
    let A : Finset (Fin L) := Finset.univ.filter (fun r => k ≤ r.val + d ∧ r.val < k)
    have hsumA : (∑ r : Fin L, if k ≤ r.val + d ∧ r.val < k then ((k - r.val : ℕ) : ℝ) else 0) =
        ∑ r ∈ A, ((k - r.val : ℕ) : ℝ) := by
      rw [Finset.sum_filter]
    rw [hsumA]
    have hinj : Set.InjOn (fun r : Fin L => k - r.val) (A : Set (Fin L)) := by
      intro r1 hr1 r2 hr2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      exact Fin.ext (by omega)
    have hsub : A.image (fun r : Fin L => k - r.val) ⊆ Finset.Icc 1 d := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle : ∑ r ∈ A, ((k - r.val : ℕ) : ℝ) ≤ ∑ s ∈ Finset.Icc 1 d, (s : ℝ) := by
      rw [← Finset.sum_image (f := fun s : ℕ => (s : ℝ)) (g := fun r : Fin L => k - r.val) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => Nat.cast_nonneg s
    linarith
  have hle_vcdl : vcdl (shiftDist m L d) ≤ (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ) * (L : ℝ)) := by
    refine (vcdl_le_iff hD).mpr fun μ hμ0 hμ1 => ?_
    have hdom := shiftDist_vcdlAt_le_ceil hm hL hd hμ0 hμ1
    have hpos : (0 : ℝ) < 2 * (m : ℝ) * (L : ℝ) := by positivity
    have htop : vcdlAtLeft (shiftDist m L d) ((Nat.ceil ((m : ℝ) * μ) : ℝ) / (m : ℝ)) ≤
        (d : ℝ) * ((d : ℝ) + 1) / (2 * (m : ℝ) * (L : ℝ)) :=
      (le_div_iff₀' hpos).mpr (hgrid _)
    exact ⟨le_trans hdom.2.2 htop, le_trans hdom.2.1 (le_trans hdom.2.2 htop)⟩
  have hpos : (0 : ℝ) < 2 * (m : ℝ) * (L : ℝ) := by positivity
  exact (le_div_iff₀' hpos).mp hle_vcdl

/-- Exact `VCDL` in the low-shift regime `d ≤ L` (`2 d ≤ m + 1` when `L = m - d + 1`). -/
theorem shiftDist_vcdl_eq_low {m L d : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hLd : L + d ≤ m + 1) (hdL : d ≤ L) :
    2 * (m : ℝ) * (L : ℝ) * vcdl (shiftDist m L d) = (d : ℝ) * ((d : ℝ) + 1) := by
  have hD := shiftDist_valid hm hL hLd
  have hle := shiftDist_vcdl_le_tri hm hL hd hLd
  have hdm0 : (0 : ℝ) ≤ (d : ℝ) / (m : ℝ) := by positivity
  have hdm1 : (d : ℝ) / (m : ℝ) ≤ 1 := by
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_le_one hmR).mpr (Nat.cast_le.mpr (by omega))
  have hge_vcdl : vcdlAtLeft (shiftDist m L d) ((d : ℝ) / (m : ℝ)) ≤ vcdl (shiftDist m L d) :=
    vcdlAtLeft_le_vcdl hD hdm0 hdm1
  have hgrid := shiftDist_vcdlAtLeft_grid hm hL hd d
  let A : Finset (Fin L) := Finset.univ.filter (fun r => r.val < d)
  have hsumA : (∑ r : Fin L, if d ≤ r.val + d ∧ r.val < d then ((d - r.val : ℕ) : ℝ) else 0) =
      ∑ r ∈ A, ((d - r.val : ℕ) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => by
      have hle_rd : d ≤ r.val + d := by omega
      simp only [hle_rd, true_and]
  have himg : A.image (fun r : Fin L => d - r.val) = Finset.Icc 1 d := by
    ext s
    simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨r, hr, rfl⟩; omega
    · intro ⟨h1, h2⟩
      refine ⟨⟨d - s, by omega⟩, by dsimp; omega, by dsimp; omega⟩
  have hinj : Set.InjOn (fun r : Fin L => d - r.val) (A : Set (Fin L)) := by
    intro r1 hr1 r2 hr2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    exact Fin.ext (by omega)
  have heval : (∑ r ∈ A, ((d - r.val : ℕ) : ℝ)) = ∑ s ∈ Finset.Icc 1 d, (s : ℝ) := by
    rw [← himg, Finset.sum_image (f := fun s : ℕ => (s : ℝ)) hinj]
  have htri := sum_Icc_one_real d
  have hge : (d : ℝ) * ((d : ℝ) + 1) ≤ 2 * (m : ℝ) * (L : ℝ) * vcdl (shiftDist m L d) := by
    have hmL_nn : (0 : ℝ) ≤ 2 * (m : ℝ) * (L : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hge_vcdl hmL_nn
    have hrew : 2 * (m : ℝ) * (L : ℝ) * vcdlAtLeft (shiftDist m L d) ((d : ℝ) / (m : ℝ)) =
        2 * ((m : ℝ) * (L : ℝ) * vcdlAtLeft (shiftDist m L d) ((d : ℝ) / (m : ℝ))) := by ring
    rw [hrew, hgrid, hsumA, heval] at hmul
    linarith
  linarith

/-- Exact `VCDL` in the high-shift regime `L < d` (`m + 1 < 2 d` when `L = m - d + 1`). -/
theorem shiftDist_vcdl_eq_high {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m)
    (hhigh : m + 1 < 2 * d) :
    2 * (m : ℝ) * vcdl (shiftDist m (m - d + 1) d) = 3 * (d : ℝ) - (m : ℝ) := by
  set L := m - d + 1 with hL_def
  have hL : 1 ≤ L := by omega
  have hLd : L + d ≤ m + 1 := by omega
  have hLt : L < d := by omega
  have hD := shiftDist_valid hm hL hLd
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_dr : (∑ r : Fin L, ((d - r.val : ℕ) : ℝ)) * 2 = (L : ℝ) * (3 * (d : ℝ) - (m : ℝ)) := by
    have hcast : ∀ r : Fin L, ((d - r.val : ℕ) : ℝ) = (d : ℝ) - (r.val : ℝ) := fun r =>
      Nat.cast_sub (by omega)
    rw [Finset.sum_congr rfl fun r _ => hcast r, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_r : (∑ r : Fin L, (r.val : ℝ)) * 2 = (L : ℝ) * ((L : ℝ) - 1) := by
      have himg : (Finset.univ : Finset (Fin L)).image (fun r : Fin L => r.val) = Finset.range L := by
        ext x; simp [Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨r, hr⟩ => hr ▸ r.isLt, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
      have hinj : Set.InjOn (fun r : Fin L => r.val) ((Finset.univ : Finset (Fin L)) : Set (Fin L)) :=
        fun r1 _ r2 _ h => Fin.ext h
      have h1 : (∑ r : Fin L, (r.val : ℝ)) = ∑ x ∈ Finset.range L, (x : ℝ) := by
        rw [← himg, Finset.sum_image (f := fun x : ℕ => (x : ℝ)) hinj]
      rw [h1]
      have hrange : ∀ n : ℕ, (∑ x ∈ Finset.range n, (x : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
        intro n
        induction n with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
      exact hrange L
    have hL_eq : (L : ℝ) = (m : ℝ) - (d : ℝ) + 1 := by
      rw [hL_def, Nat.cast_add, Nat.cast_sub hdm]; push_cast; ring
    nlinarith
  have hgrid_le : ∀ k : ℕ,
      (m : ℝ) * (L : ℝ) * vcdlAtLeft (shiftDist m L d) ((k : ℝ) / (m : ℝ)) ≤
      ∑ r : Fin L, ((d - r.val : ℕ) : ℝ) := by
    intro k
    rw [shiftDist_vcdlAtLeft_grid hm hL hd k]
    by_cases hkd : k ≤ d
    · refine Finset.sum_le_sum fun r _ => ?_
      split_ifs with h
      · exact Nat.cast_le.mpr (by omega)
      · exact Nat.cast_nonneg _
    · let A : Finset (Fin L) := Finset.univ.filter (fun r => k ≤ r.val + d ∧ r.val < k)
      rw [← Finset.sum_filter]
      have hinj : Set.InjOn (fun r : Fin L => (⟨r.val - (k - d), by omega⟩ : Fin L)) (A : Set (Fin L)) := by
        intro r1 hr1 r2 hr2 heq
        simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        have hval : r1.val - (k - d) = r2.val - (k - d) := congrArg Fin.val heq
        exact Fin.ext (by omega)
      have hterm : ∀ r ∈ A, ((k - r.val : ℕ) : ℝ) =
          ((d - (⟨r.val - (k - d), by omega⟩ : Fin L).val : ℕ) : ℝ) := by
        intro r hr
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact congrArg Nat.cast (by dsimp only; omega)
      rw [Finset.sum_congr rfl hterm,
        ← Finset.sum_image (f := fun r' : Fin L => ((d - r'.val : ℕ) : ℝ)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        Nat.cast_nonneg _
  have hle_vcdl : 2 * (m : ℝ) * vcdl (shiftDist m L d) ≤ 3 * (d : ℝ) - (m : ℝ) := by
    have hpos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    refine (le_div_iff₀' hpos).mp ((vcdl_le_iff hD).mpr fun μ hμ0 hμ1 => ?_)
    have hdom := shiftDist_vcdlAt_le_ceil hm hL hd hμ0 hμ1
    have htop : vcdlAtLeft (shiftDist m L d) ((Nat.ceil ((m : ℝ) * μ) : ℝ) / (m : ℝ)) ≤
        (3 * (d : ℝ) - (m : ℝ)) / (2 * (m : ℝ)) := by
      refine (le_div_iff₀' hpos).mpr ?_
      have hg := hgrid_le (Nat.ceil ((m : ℝ) * μ))
      have h2L : (L : ℝ) * (2 * (m : ℝ) * vcdlAtLeft (shiftDist m L d)
          ((Nat.ceil ((m : ℝ) * μ) : ℝ) / (m : ℝ))) ≤ (L : ℝ) * (3 * (d : ℝ) - (m : ℝ)) := by
        nlinarith
      exact le_of_mul_le_mul_left h2L hLR
    exact ⟨le_trans hdom.2.2 htop, le_trans hdom.2.1 (le_trans hdom.2.2 htop)⟩
  have hge_vcdl : 3 * (d : ℝ) - (m : ℝ) ≤ 2 * (m : ℝ) * vcdl (shiftDist m L d) := by
    have hdm0 : (0 : ℝ) ≤ (d : ℝ) / (m : ℝ) := by positivity
    have hdm1 : (d : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (Nat.cast_le.mpr hdm)
    have hle1 := vcdlAtLeft_le_vcdl hD hdm0 hdm1
    have hgrid := shiftDist_vcdlAtLeft_grid hm hL hd d
    have hall : (∑ r : Fin L, if d ≤ r.val + d ∧ r.val < d then ((d - r.val : ℕ) : ℝ) else 0) =
        ∑ r : Fin L, ((d - r.val : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hcond : d ≤ r.val + d ∧ r.val < d := ⟨by omega, by omega⟩
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    rw [hall] at hgrid
    have h2L : (L : ℝ) * (3 * (d : ℝ) - (m : ℝ)) ≤ (L : ℝ) * (2 * (m : ℝ) * vcdl (shiftDist m L d)) := by
      have hmL : (0 : ℝ) ≤ 2 * (m : ℝ) * (L : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hle1 hmL
      nlinarith
    exact le_of_mul_le_mul_left h2L hLR
  linarith

/-! ### 3. Exact `SCDL_m` Closed Form, `d = 1` Dead Zone & Main Theorem 1(b-i) -/

/-- Exact `binMass` and `binOutcomeMass` of `shiftDist m L d` on grid `G_m`. -/
theorem shiftDist_binMass_outcome {m L d : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hLd : L + d ≤ m + 1)
    (j : Fin (m + 1)) :
    binMass (shiftDist m L d) m j =
      (if d ≤ j.val ∧ j.val < d + L then 1 / (L : ℝ) else 0) ∧
    binOutcomeMass (shiftDist m L d) m j =
      (if d ≤ j.val ∧ j.val < d + L then ((j.val - d : ℕ) : ℝ) / ((m : ℝ) * (L : ℝ)) else 0) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw : ∀ r : Fin L, softWeight m ((shiftDist m L d).p r) j =
      if j.val = r.val + d then 1 else 0 := fun r =>
    softWeight_grid hm (by omega) j
  by_cases hj : d ≤ j.val ∧ j.val < d + L
  · let r0 : Fin L := ⟨j.val - d, by omega⟩
    have hr0_eq : j.val = r0.val + d := by dsimp [r0]; omega
    constructor
    · unfold binMass
      simp only [hj.1, hj.2, and_self, ↓reduceIte]
      rw [Finset.sum_congr rfl fun r _ => by rw [hw r]]
      rw [Finset.sum_eq_single r0]
      · simp [shiftDist, hr0_eq]
      · intro r _ hne
        have hne' : j.val ≠ r.val + d := fun h => hne (Fin.ext (by dsimp [r0]; omega))
        simp [hne']
      · simp
    · unfold binOutcomeMass
      simp only [hj.1, hj.2, and_self, ↓reduceIte]
      rw [Finset.sum_congr rfl fun r _ => by rw [hw r]]
      rw [Finset.sum_eq_single r0]
      · simp only [shiftDist, hr0_eq, ↓reduceIte, mul_one]
        dsimp [r0]
        have hsub : j.val - d + d - d = j.val - d := by omega
        rw [hsub]; field_simp [ne_of_gt hmR, ne_of_gt hLR]
      · intro r _ hne
        have hne' : j.val ≠ r.val + d := fun h => hne (Fin.ext (by dsimp [r0]; omega))
        simp [hne']
      · simp
  · constructor
    · unfold binMass
      simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hw r]
      have hne : j.val ≠ r.val + d := by omega
      simp [hne]
    · unfold binOutcomeMass
      simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hw r]
      have hne : j.val ≠ r.val + d := by omega
      simp [hne]

/-- Exact formula for `m * L * scfdl (shiftDist m L d) m i`. -/
theorem shiftDist_scfdl_eq {m L d : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hLd : L + d ≤ m + 1) (i : Fin (m + 1)) :
    (m : ℝ) * (L : ℝ) * scfdl (shiftDist m L d) m i =
      ∑ r : Fin L, if i.val + 1 ≤ r.val + d ∧ r.val < i.val then ((i.val - r.val : ℕ) : ℝ) else 0 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold scfdl
  have hpull : (m : ℝ) * (L : ℝ) * ((1 / (m : ℝ)) * ∑ j : Fin (m + 1),
      if j.val ≤ i.val then
        max 0 ((m : ℝ) * binOutcomeMass (shiftDist m L d) m j -
          ((i.val + 1 : ℕ) : ℝ) * binMass (shiftDist m L d) m j)
      else
        max 0 ((i.val : ℝ) * binMass (shiftDist m L d) m j -
          (m : ℝ) * binOutcomeMass (shiftDist m L d) m j)) =
      ∑ j : Fin (m + 1), (L : ℝ) * (if j.val ≤ i.val then
        max 0 ((m : ℝ) * binOutcomeMass (shiftDist m L d) m j -
          ((i.val + 1 : ℕ) : ℝ) * binMass (shiftDist m L d) m j)
      else
        max 0 ((i.val : ℝ) * binMass (shiftDist m L d) m j -
          (m : ℝ) * binOutcomeMass (shiftDist m L d) m j)) := by
    have hc : (m : ℝ) * (L : ℝ) * (1 / (m : ℝ)) = (L : ℝ) := by field_simp [ne_of_gt hmR]
    rw [← mul_assoc, hc, Finset.mul_sum]
  rw [hpull]
  let f : Fin (m + 1) → ℝ := fun j =>
    if d ≤ j.val ∧ j.val < d + L then
      if i.val + 1 ≤ j.val ∧ j.val - d < i.val then ((i.val - (j.val - d) : ℕ) : ℝ) else 0
    else 0
  have hcongr : ∀ j : Fin (m + 1),
      (L : ℝ) * (if j.val ≤ i.val then
        max 0 ((m : ℝ) * binOutcomeMass (shiftDist m L d) m j -
          ((i.val + 1 : ℕ) : ℝ) * binMass (shiftDist m L d) m j)
      else
        max 0 ((i.val : ℝ) * binMass (shiftDist m L d) m j -
          (m : ℝ) * binOutcomeMass (shiftDist m L d) m j)) = f j := by
    intro j
    have hb := shiftDist_binMass_outcome hm hL hLd j
    dsimp [f]
    by_cases hj : d ≤ j.val ∧ j.val < d + L
    · rw [hb.1, hb.2]
      simp only [hj.1, hj.2, and_self, ↓reduceIte]
      have hQ : (m : ℝ) * (((j.val - d : ℕ) : ℝ) / ((m : ℝ) * (L : ℝ))) =
          ((j.val - d : ℕ) : ℝ) / (L : ℝ) := by field_simp [ne_of_gt hmR, ne_of_gt hLR]
      rw [hQ]
      by_cases hji : j.val ≤ i.val
      · have hnot : ¬ (i.val + 1 ≤ j.val ∧ j.val - d < i.val) := by omega
        simp only [hji, hnot, ↓reduceIte]
        have hneg : ((j.val - d : ℕ) : ℝ) / (L : ℝ) - ((i.val + 1 : ℕ) : ℝ) * (1 / (L : ℝ)) ≤ 0 := by
          have h1 : ((j.val - d : ℕ) : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have h2 : ((j.val - d : ℕ) : ℝ) / (L : ℝ) - ((i.val + 1 : ℕ) : ℝ) * (1 / (L : ℝ)) =
              (((j.val - d : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ)) / (L : ℝ) := by ring
          rw [h2]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hLR)
        rw [max_eq_left hneg, mul_zero]
      · simp only [hji, ↓reduceIte]
        have hge : i.val + 1 ≤ j.val := by omega
        by_cases hlt : j.val - d < i.val
        · simp only [hge, hlt, and_self, ↓reduceIte]
          have hpos : 0 ≤ (i.val : ℝ) * (1 / (L : ℝ)) - ((j.val - d : ℕ) : ℝ) / (L : ℝ) := by
            have h1 : ((j.val - d : ℕ) : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr (by omega)
            have h2 : (i.val : ℝ) * (1 / (L : ℝ)) - ((j.val - d : ℕ) : ℝ) / (L : ℝ) =
                ((i.val : ℝ) - ((j.val - d : ℕ) : ℝ)) / (L : ℝ) := by ring
            rw [h2]; exact div_nonneg (by linarith) (le_of_lt hLR)
          rw [max_eq_right hpos, Nat.cast_sub (le_of_lt hlt)]
          field_simp [ne_of_gt hLR]
        · have hnot : ¬ (i.val + 1 ≤ j.val ∧ j.val - d < i.val) := by omega
          simp only [hnot, ↓reduceIte]
          have hneg : (i.val : ℝ) * (1 / (L : ℝ)) - ((j.val - d : ℕ) : ℝ) / (L : ℝ) ≤ 0 := by
            have h1 : (i.val : ℝ) ≤ ((j.val - d : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
            have h2 : (i.val : ℝ) * (1 / (L : ℝ)) - ((j.val - d : ℕ) : ℝ) / (L : ℝ) =
                ((i.val : ℝ) - ((j.val - d : ℕ) : ℝ)) / (L : ℝ) := by ring
            rw [h2]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hLR)
          rw [max_eq_left hneg, mul_zero]
    · rw [hb.1, hb.2]
      simp only [hj, ↓reduceIte, mul_zero, sub_self, max_self, ite_self]
  rw [Finset.sum_congr rfl fun j _ => hcongr j]
  let g : Fin L → Fin (m + 1) := fun r => ⟨r.val + d, by omega⟩
  have hginj : Function.Injective g := fun r1 r2 h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [g] at this; omega)
  have houtside : ∀ j : Fin (m + 1), j ∉ Finset.univ.image g → f j = 0 := by
    intro j hj
    dsimp [f]
    have hnot : ¬ (d ≤ j.val ∧ j.val < d + L) := by
      intro ⟨h1, h2⟩
      apply hj
      exact Finset.mem_image.mpr ⟨⟨j.val - d, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [g]; omega)⟩
    simp [hnot]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) (fun j _ hj => houtside j hj),
    Finset.sum_image (fun r1 _ r2 _ h => hginj h)]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp [f, g]
  have hcond : d ≤ r.val + d ∧ r.val + d < d + L := ⟨by omega, by omega⟩
  have hsub : r.val + d - d = r.val := by omega
  simp only [hcond.1, hcond.2, and_self, hsub, ↓reduceIte]

/-- Exact `SCDL_m` upper bound `2 m L SCDL_m ≤ d (d - 1)`, equality when `d - 1 ≤ L`, and `d = 1` dead zone. -/
theorem shiftDist_scdl_m_exact {m L d : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hLd : L + d ≤ m + 1) :
    2 * (m : ℝ) * (L : ℝ) * scdl_m (shiftDist m L d) m ≤ (d : ℝ) * ((d : ℝ) - 1) ∧
    (d - 1 ≤ L → 2 * (m : ℝ) * (L : ℝ) * scdl_m (shiftDist m L d) m = (d : ℝ) * ((d : ℝ) - 1)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have htri : (∑ s ∈ Finset.Icc 1 (d - 1), (s : ℝ)) * 2 = (d : ℝ) * ((d : ℝ) - 1) := by
    have h := sum_Icc_one_real (d - 1)
    rw [Nat.cast_sub hd] at h
    push_cast at h; linarith
  have hle_all : ∀ i : Fin (m + 1),
      2 * (m : ℝ) * (L : ℝ) * scfdl (shiftDist m L d) m i ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    intro i
    have hmul : 2 * (m : ℝ) * (L : ℝ) * scfdl (shiftDist m L d) m i =
        2 * ((m : ℝ) * (L : ℝ) * scfdl (shiftDist m L d) m i) := by ring
    rw [hmul, shiftDist_scfdl_eq hm hL hd hLd i]
    let A : Finset (Fin L) := Finset.univ.filter (fun r => i.val + 1 ≤ r.val + d ∧ r.val < i.val)
    have hsumA : (∑ r : Fin L, if i.val + 1 ≤ r.val + d ∧ r.val < i.val then ((i.val - r.val : ℕ) : ℝ) else 0) =
        ∑ r ∈ A, ((i.val - r.val : ℕ) : ℝ) := by rw [Finset.sum_filter]
    rw [hsumA]
    have hinj : Set.InjOn (fun r : Fin L => i.val - r.val) (A : Set (Fin L)) := by
      intro r1 hr1 r2 hr2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      exact Fin.ext (by omega)
    have hsub : A.image (fun r : Fin L => i.val - r.val) ⊆ Finset.Icc 1 (d - 1) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle : ∑ r ∈ A, ((i.val - r.val : ℕ) : ℝ) ≤ ∑ s ∈ Finset.Icc 1 (d - 1), (s : ℝ) := by
      rw [← Finset.sum_image (f := fun s : ℕ => (s : ℝ)) (g := fun r : Fin L => i.val - r.val) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => Nat.cast_nonneg s
    linarith
  have hpos : (0 : ℝ) < 2 * (m : ℝ) * (L : ℝ) := by positivity
  have hup : 2 * (m : ℝ) * (L : ℝ) * scdl_m (shiftDist m L d) m ≤ (d : ℝ) * ((d : ℝ) - 1) :=
    (le_div_iff₀' hpos).mp ((scdl_m_le_iff _).mpr fun i => (le_div_iff₀' hpos).mpr (hle_all i))
  refine ⟨hup, fun hdL => ?_⟩
  let i0 : Fin (m + 1) := ⟨d - 1, by omega⟩
  have hge1 := scfdl_le_scdl_m (shiftDist m L d) i0
  have heq_i0 := shiftDist_scfdl_eq hm hL hd hLd i0
  let A : Finset (Fin L) := Finset.univ.filter (fun r => r.val < d - 1)
  have hsumA : (∑ r : Fin L, if i0.val + 1 ≤ r.val + d ∧ r.val < i0.val
      then ((i0.val - r.val : ℕ) : ℝ) else 0) = ∑ r ∈ A, ((d - 1 - r.val : ℕ) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => by
      have h2 : i0.val = d - 1 := rfl
      rw [h2]
      have h1 : d - 1 + 1 ≤ r.val + d := by omega
      simp only [h1, true_and]
  have himg : A.image (fun r : Fin L => d - 1 - r.val) = Finset.Icc 1 (d - 1) := by
    ext s
    simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨r, hr, rfl⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨⟨d - 1 - s, by omega⟩, by dsimp; omega, by dsimp; omega⟩
  have hinj : Set.InjOn (fun r : Fin L => d - 1 - r.val) (A : Set (Fin L)) := by
    intro r1 hr1 r2 hr2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    exact Fin.ext (by omega)
  have heval : ∑ r ∈ A, ((d - 1 - r.val : ℕ) : ℝ) = ∑ s ∈ Finset.Icc 1 (d - 1), (s : ℝ) := by
    rw [← himg, Finset.sum_image (f := fun s : ℕ => (s : ℝ)) hinj]
  have hge : (d : ℝ) * ((d : ℝ) - 1) ≤ 2 * (m : ℝ) * (L : ℝ) * scdl_m (shiftDist m L d) m := by
    have := mul_le_mul_of_nonneg_left hge1 (le_of_lt hpos)
    nlinarith [heq_i0, hsumA, heval, htri]
  linarith

/-- Complete discharge of **Main Theorem 1(b-i)**. -/
theorem mainTheorem1b_i_holds (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) :
    let L := m - d + 1
    let D := shiftDist m L d
    D.Valid ∧
    scdl_m (softBinnedDist D m) m = scdl_m D m ∧
    manipGain (softBinnedDist D m) = manipGain D ∧
    manipGain D = (d : ℝ) / (m : ℝ) ∧ ece1 D = (d : ℝ) / (m : ℝ) ∧
    (2 * d ≤ m + 1 → 2 * (m : ℝ) * (L : ℝ) * vcdl D = (d : ℝ) * ((d : ℝ) + 1)) ∧
    (m + 1 < 2 * d → 2 * (m : ℝ) * vcdl D = 3 * (d : ℝ) - (m : ℝ)) ∧
    (2 * d ≤ m + 2 → 2 * (m : ℝ) * (L : ℝ) * scdl_m D m = (d : ℝ) * ((d : ℝ) - 1)) ∧
    scdl_m (shiftDist m m 1) m = 0 ∧ manipGain (shiftDist m m 1) = 1 / (m : ℝ) := by
  have hL : 1 ≤ m - d + 1 := by omega
  have hLd : m - d + 1 + d ≤ m + 1 := by omega
  have hD := shiftDist_valid hm hL hLd
  have hdz_eq := (shiftDist_scdl_m_exact hm hm le_rfl (by omega : m + 1 ≤ m + 1)).2 (by omega)
  have hdz : scdl_m (shiftDist m m 1) m = 0 := by
    have hpos : (0 : ℝ) < 2 * (m : ℝ) * (m : ℝ) := by
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    nlinarith [show ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) = 0 by norm_num]
  refine ⟨hD, (softBinnedDist_idempotent hD hm).2.2, (manipGain_softBinnedDist hD hm).1,
    (shiftDist_manipGain_ece1 hm hL).1, (shiftDist_manipGain_ece1 hm hL).2,
    fun hlow => shiftDist_vcdl_eq_low hm hL hd hLd (by omega),
    fun hhigh => shiftDist_vcdl_eq_high hm hd hdm hhigh,
    fun hle => (shiftDist_scdl_m_exact hm hL hd hLd).2 (by omega),
    hdz, ?_⟩
  simpa using (shiftDist_manipGain_ece1 (d := 1) hm hm).1

/-! ### 4. Quadratic Utility Realization, Dyadic `SCDL` Bounds, `dStar` & Main Theorem 1(b-ii) -/

/-- `(m + 1)`-action quadratic utility `gridQuadUtil m` is `[0, 1]`-bounded and uniquely
selects action `j` at grid point `j / m`. -/
theorem gridQuadUtil_spec {m : ℕ} (hm : 1 ≤ m) :
    IsBoundedTask (gridQuadUtil m) ∧
    (∀ br : ℝ → Fin (m + 1), IsBestResp (gridQuadUtil m) br →
      ∀ j : Fin (m + 1), br ((j.val : ℝ) / (m : ℝ)) = j) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbnd : IsBoundedTask (gridQuadUtil m) := by
    intro a b
    unfold gridQuadUtil
    have ha0 : 0 ≤ (a.val : ℝ) / (m : ℝ) := by positivity
    have ha1 : (a.val : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one hmR).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp a.isLt))
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith
  refine ⟨hbnd, fun br hbr j => ?_⟩
  have hj0 : 0 ≤ (j.val : ℝ) / (m : ℝ) := by positivity
  have hj1 : (j.val : ℝ) / (m : ℝ) ≤ 1 :=
    (div_le_one hmR).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt))
  have hexp : ∀ (a : Fin (m + 1)) (p : ℝ),
      expUtil (gridQuadUtil m) a p = 1 - p + p ^ 2 - ((a.val : ℝ) / (m : ℝ) - p) ^ 2 := by
    intro a p
    unfold expUtil gridQuadUtil
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  have hopt := hbr ((j.val : ℝ) / (m : ℝ)) hj0 hj1 j
  rw [hexp, hexp] at hopt
  have hsq : (((br ((j.val : ℝ) / (m : ℝ))).val : ℝ) / (m : ℝ) - (j.val : ℝ) / (m : ℝ)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (((br ((j.val : ℝ) / (m : ℝ))).val : ℝ) / (m : ℝ) - (j.val : ℝ) / (m : ℝ))]
  have hsub : ((br ((j.val : ℝ) / (m : ℝ))).val : ℝ) / (m : ℝ) = (j.val : ℝ) / (m : ℝ) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hval : ((br ((j.val : ℝ) / (m : ℝ))).val : ℝ) = (j.val : ℝ) :=
    (div_left_inj₀ (ne_of_gt hmR)).mp hsub
  exact Fin.ext (Nat.cast_injective hval)

/-- Iterated `A2 Lem. 3.2` doubling monotonicity: `SCDL_{2^k}(D) ≤ SCDL_{2^j}(D)` for `k ≤ j`. -/
theorem scdl_m_pow_two_mono {r : ℕ} {D : CalDist r} (hD : D.Valid) {k j : ℕ} (hkj : k ≤ j) :
    scdl_m D (2 ^ k) ≤ scdl_m D (2 ^ j) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction t with
  | zero => simp
  | succ s ih =>
    have hpow : 1 ≤ 2 ^ (k + s) := Nat.one_le_pow _ 2 (by omega)
    have hstep : scdl_m D (2 ^ (k + s)) ≤ scdl_m D (2 * 2 ^ (k + s)) :=
      scdl_m_le_double hD hpow
    have heq : 2 * 2 ^ (k + s) = 2 ^ (k + (s + 1)) := by
      rw [show k + (s + 1) = (k + s) + 1 by omega, pow_succ']
    rw [heq] at hstep
    exact le_trans (ih (by omega)) hstep

/-- Dyadic threshold extraction: `SCDL(D) ≤ 2^{-k}` implies `SCDL_{2^k}(D) ≤ 2^{-k}`. -/
theorem scdl_m_le_of_scdl_le_inv_pow {r k : ℕ} {D : CalDist r} (hD : D.Valid) (_hk : 1 ≤ k)
    (hscdl : scdl D ≤ 1 / ((2 ^ k : ℕ) : ℝ)) :
    scdl_m D (2 ^ k) ≤ 1 / ((2 ^ k : ℕ) : ℝ) := by
  have hmR : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
  have hlb : min (2 / ((2 ^ k : ℕ) : ℝ)) (scdl_m D (2 ^ k)) ≤ scdl D := by
    refine le_csInf (scdl_nonempty D) ?_
    rintro x ⟨j, hj, rfl⟩
    by_cases hjk : j < k
    · refine le_trans (min_le_left _ _) (le_trans ?_ (le_max_right _ _))
      have hpow : 2 * 2 ^ j ≤ 2 ^ k := by
        have h1 : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hjk
        rw [pow_succ'] at h1; exact h1
      have hjR : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
      have hcast : 2 * ((2 ^ j : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hpow
      rw [div_le_div_iff₀ hmR hjR]
      linarith
    · refine le_trans (min_le_right _ _) (le_trans ?_ (le_max_left _ _))
      exact scdl_m_pow_two_mono hD (Nat.le_of_not_lt hjk)
  have hlt : 1 / ((2 ^ k : ℕ) : ℝ) < 2 / ((2 ^ k : ℕ) : ℝ) :=
    div_lt_div_of_pos_right (by norm_num) hmR
  by_contra hgt
  push Not at hgt
  have hmin : 1 / ((2 ^ k : ℕ) : ℝ) < min (2 / ((2 ^ k : ℕ) : ℝ)) (scdl_m D (2 ^ k)) :=
    lt_min hlt hgt
  linarith

/-- Universal manipulation upper bounds under `ECE_1`, `CDL`, and `SCDL` at budget `1 / 2^k`. -/
theorem manipGain_universal_bounds {r k : ℕ} {D : CalDist r} (hD : D.Valid) (hk : 1 ≤ k) :
    let m : ℕ := 2 ^ k
    (ece1 D ≤ 1 / (m : ℝ) → manipGain D ≤ 1 / (m : ℝ)) ∧
    (cdl D ≤ 1 / (m : ℝ) → manipGain D ^ 2 ≤ 1 / (m : ℝ)) ∧
    (scdl D ≤ 1 / (m : ℝ) → manipGain D ≤ Real.sqrt (2 / (m : ℝ)) + 1 / (m : ℝ)) := by
  dsimp only
  set m : ℕ := 2 ^ k with hm_def
  have hm : 1 ≤ m := Nat.one_le_pow k 2 (by omega)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs_le : |manipGain D| ≤ ece1 D := by
    unfold manipGain ece1
    calc
      |∑ i : Fin r, D.pi i * (D.p i - D.q i)|
          ≤ ∑ i : Fin r, |D.pi i * (D.p i - D.q i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin r, D.pi i * |D.p i - D.q i| := by
        refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hD.1 i)]
  refine ⟨fun he => le_trans (le_abs_self _) (le_trans habs_le he), fun hc => ?_, fun hs => ?_⟩
  · have hsq : manipGain D ^ 2 ≤ ece1 D ^ 2 := by
      rw [← sq_abs (manipGain D)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    exact le_trans hsq (le_trans (foundation_f2 D hD).2.2.2.1 hc)
  · have hsm : scdl_m D m ≤ 1 / (m : ℝ) := scdl_m_le_of_scdl_le_inv_pow hD hk hs
    have hbin := binECE1_scdl_m_bound hD hm
    have hsq_le : (max 0 ((m : ℝ) * binECE1 D m - 1)) ^ 2 ≤ 2 * (m : ℝ) := by
      have h1 : 2 * (m : ℝ) ^ 2 * scdl_m D m ≤ 2 * (m : ℝ) ^ 2 * (1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hsm (by positivity)
      have h2 : 2 * (m : ℝ) ^ 2 * (1 / (m : ℝ)) = 2 * (m : ℝ) := by field_simp [ne_of_gt hmR]
      linarith
    have hrt : (m : ℝ) * binECE1 D m - 1 ≤ Real.sqrt (2 * (m : ℝ)) :=
      le_trans (le_max_right 0 _) (Real.le_sqrt_of_sq_le hsq_le)
    have hrt_eq : Real.sqrt (2 * (m : ℝ)) = (m : ℝ) * Real.sqrt (2 / (m : ℝ)) := by
      have hrew : 2 * (m : ℝ) = (m : ℝ) ^ 2 * (2 / (m : ℝ)) := by field_simp [ne_of_gt hmR]
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hmR)]
    rw [hrt_eq] at hrt
    have hbin_le : binECE1 D m ≤ Real.sqrt (2 / (m : ℝ)) + 1 / (m : ℝ) := by
      have h1 := (le_div_iff₀' hmR).mpr (show (m : ℝ) * binECE1 D m ≤ (m : ℝ) * Real.sqrt (2 / (m : ℝ)) + 1 by linarith)
      have h2 : ((m : ℝ) * Real.sqrt (2 / (m : ℝ)) + 1) / (m : ℝ) =
          Real.sqrt (2 / (m : ℝ)) + 1 / (m : ℝ) := by field_simp [ne_of_gt hmR]
      linarith
    exact le_trans (manipGain_softBinnedDist hD hm).2 hbin_le

/-- Exact structural properties of `dStar m` for all `m ≥ 8`. -/
theorem dStar_spec {m : ℕ} (hm : 8 ≤ m) :
    3 ≤ dStar m ∧
    dStar m ≤ m / 2 ∧
    dStar m + 5 ≤ m ∧
    dStar m * (dStar m - 1) ≤ 2 * (m - dStar m + 1) ∧
    m < dStar m ^ 2 := by
  set S : Finset ℕ := (Finset.range ((m + 2) / 2 + 1)).filter (fun d => d * (d - 1) ≤ 2 * (m - d + 1))
  have h3_mem : 3 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]; omega
  have hne : S.Nonempty := ⟨3, h3_mem⟩
  obtain ⟨d0, hd0_mem, hd0_eq⟩ := Finset.exists_mem_eq_sup S hne id
  have hd_mem : dStar m ∈ S := by
    change S.sup id ∈ S
    rw [hd0_eq]; exact hd0_mem
  have hd_le_sup : ∀ d ∈ S, d ≤ dStar m := fun d hd => Finset.le_sup (f := id) hd
  have h3_le : 3 ≤ dStar m := hd_le_sup 3 h3_mem
  simp only [S, Finset.mem_filter, Finset.mem_range] at hd_mem
  have hd_half : dStar m ≤ m / 2 := by
    by_contra hgt
    have heq : dStar m = m / 2 + 1 := by omega
    rw [heq] at hd_mem
    have hq : 4 ≤ m / 2 := by omega
    have hmul : (m / 2 + 1) * (m / 2) ≤ 2 * (m - (m / 2 + 1) + 1) := by
      simpa using hd_mem.2
    have hsub : m - (m / 2 + 1) + 1 ≤ m / 2 + 1 := by omega
    nlinarith
  have hd_5 : dStar m + 5 ≤ m := by
    by_contra hgt
    have hm8 : m = 8 ∨ m = 9 := by omega
    rcases hm8 with rfl | rfl
    · have : dStar 8 = 4 := by omega
      rw [this] at hd_mem; omega
    · omega
  have hmax : m < dStar m ^ 2 := by
    have hnot : dStar m + 1 ∉ S := fun hmem => by
      have := hd_le_sup (dStar m + 1) hmem; omega
    simp only [S, Finset.mem_filter, Finset.mem_range] at hnot
    have hlt_range : dStar m + 1 < (m + 2) / 2 + 1 := by omega
    have hfail : ¬ ((dStar m + 1) * (dStar m + 1 - 1) ≤ 2 * (m - (dStar m + 1) + 1)) :=
      fun h => hnot ⟨hlt_range, h⟩
    have hsub : m - (dStar m + 1) + 1 = m - dStar m := by omega
    have hsimp : dStar m + 1 - 1 = dStar m := by omega
    rw [hsub, hsimp] at hfail
    have hstrict : 2 * (m - dStar m) < (dStar m + 1) * dStar m := Nat.lt_of_not_le hfail
    have h2m : 2 * m < (dStar m + 1) * dStar m + 2 * dStar m := by omega
    have hsq3 : 3 * dStar m ≤ dStar m * dStar m := by nlinarith
    have hpow : dStar m ^ 2 = dStar m * dStar m := sq _
    nlinarith
  exact ⟨h3_le, hd_half, hd_5, hd_mem.2, hmax⟩

/-- Complete discharge of **Main Theorem 1(b-ii)**: strict 3-way separation
`ECE_1 < CDL < SCDL` on the same uniform-ladder instance (`m = 2^k ≥ 8`). -/
theorem mainTheorem1b_ii_holds (k : ℕ) (hk : 3 ≤ k) :
    let m := 2 ^ k
    let dS := dStar m
    let L := m - dS + 1
    IsBoundedTask (gridQuadUtil m) ∧
    (∀ br : ℝ → Fin (m + 1), IsBestResp (gridQuadUtil m) br →
      ∀ j : Fin (m + 1), br ((j.val : ℝ) / (m : ℝ)) = j) ∧
    (∀ (r : ℕ) (D : CalDist r), D.Valid → ece1 D ≤ 1 / (m : ℝ) → manipGain D ≤ 1 / (m : ℝ)) ∧
    (∀ (r : ℕ) (D : CalDist r), D.Valid → cdl D ≤ 1 / (m : ℝ) → manipGain D ^ 2 ≤ 1 / (m : ℝ)) ∧
    (∀ (r : ℕ) (D : CalDist r), D.Valid → scdl D ≤ 1 / (m : ℝ) →
      manipGain D ≤ Real.sqrt (2 / (m : ℝ)) + 1 / (m : ℝ)) ∧
    (shiftDist m L 1).Valid ∧ ece1 (shiftDist m L 1) = 1 / (m : ℝ) ∧
      manipGain (shiftDist m L 1) = 1 / (m : ℝ) ∧
    (shiftDist m L 2).Valid ∧ cdl (shiftDist m L 2) ≤ 1 / (m : ℝ) ∧
      manipGain (shiftDist m L 2) = 2 / (m : ℝ) ∧
    (shiftDist m L dS).Valid ∧ scdl (shiftDist m L dS) ≤ 1 / (m : ℝ) ∧
      manipGain (shiftDist m L dS) = (dS : ℝ) / (m : ℝ) ∧
    outcomeMean (shiftDist m L 1) = outcomeMean (shiftDist m L 2) ∧
    outcomeMean (shiftDist m L 1) = outcomeMean (shiftDist m L dS) ∧
    (m : ℝ) < (dS : ℝ) ^ 2 := by
  set m := 2 ^ k
  set dS := dStar m
  set L := m - dS + 1
  have hm8 : 8 ≤ m := by
    have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa [m] using h1
  have hm1 : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdS := dStar_spec hm8
  have hL6 : 6 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV1 := shiftDist_valid (d := 1) hm1 hL1 (by omega)
  have hV2 := shiftDist_valid (d := 2) hm1 hL1 (by omega)
  have hVd := shiftDist_valid (d := dS) hm1 hL1 (by omega)
  have hcdl2 : cdl (shiftDist m L 2) ≤ 1 / (m : ℝ) := by
    have hv := shiftDist_vcdl_le_tri (d := 2) hm1 hL1 (by omega) (by omega)
    have hf2 := (foundation_f2 (shiftDist m L 2) hV2).2.1
    have hL6R : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL6
    have hmL_pos : (0 : ℝ) < (m : ℝ) * (L : ℝ) := by positivity
    have h2 : 2 * (m : ℝ) * (L : ℝ) * vcdl (shiftDist m L 2) ≤ 6 := by
      norm_num at hv; linarith
    have hmul : (m : ℝ) * cdl (shiftDist m L 2) ≤ 1 := by
      have h1 : (L : ℝ) * ((m : ℝ) * cdl (shiftDist m L 2)) ≤ (L : ℝ) * 1 := by
        nlinarith [mul_le_mul_of_nonneg_left hf2 (le_of_lt hmL_pos)]
      exact le_of_mul_le_mul_left h1 hLR
    exact (le_div_iff₀' hmR).mpr hmul
  have hscdl_d : scdl (shiftDist m L dS) ≤ 1 / (m : ℝ) := by
    have hsm := (shiftDist_scdl_m_exact (m := m) (L := L) (d := dS) hm1 hL1 (by omega) (by omega)).1
    have hineq : (dS : ℝ) * ((dS : ℝ) - 1) ≤ 2 * (L : ℝ) := by
      have hnat : dS * (dS - 1) ≤ 2 * L := hdS.2.2.2.1
      have hcast : ((dS * (dS - 1) : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul] at hcast
      simpa using hcast
    have hsm_le : scdl_m (shiftDist m L dS) m ≤ 1 / (m : ℝ) := by
      have hmul : (m : ℝ) * scdl_m (shiftDist m L dS) m ≤ 1 := by
        have h2L : (2 * (L : ℝ)) * ((m : ℝ) * scdl_m (shiftDist m L dS) m) ≤ (2 * (L : ℝ)) * 1 := by
          nlinarith
        exact le_of_mul_le_mul_left h2L (by positivity)
      exact (le_div_iff₀' hmR).mpr hmul
    exact le_trans (scdl_le_dyadic (shiftDist m L dS) (by omega : 1 ≤ k)) (max_le hsm_le le_rfl)
  refine ⟨(gridQuadUtil_spec hm1).1, (gridQuadUtil_spec hm1).2,
    fun r D hD => (manipGain_universal_bounds hD (by omega : 1 ≤ k)).1,
    fun r D hD => (manipGain_universal_bounds hD (by omega : 1 ≤ k)).2.1,
    fun r D hD => (manipGain_universal_bounds hD (by omega : 1 ≤ k)).2.2,
    hV1, by simpa using (shiftDist_manipGain_ece1 (d := 1) hm1 hL1).2,
    by simpa using (shiftDist_manipGain_ece1 (d := 1) hm1 hL1).1,
    hV2, hcdl2, by simpa using (shiftDist_manipGain_ece1 (d := 2) hm1 hL1).1,
    hVd, hscdl_d, (shiftDist_manipGain_ece1 (d := dS) hm1 hL1).1,
    rfl, rfl, ?_⟩
  exact_mod_cast hdS.2.2.2.2

/-- Exact `dStar` evaluations and `NV1` concrete witness (`m = 8, d⋆ = 3, L = 6`). -/
theorem dStar_8_and_64 : dStar 8 = 3 ∧ dStar 64 = 10 := by
  constructor
  · have h := dStar_spec (m := 8) le_rfl
    by_contra hne
    have h4 : dStar 8 = 4 := by omega
    have hbd := h.2.2.2.1; rw [h4] at hbd; omega
  · have h := dStar_spec (m := 64) (by omega)
    have hge : 10 ≤ dStar 64 := by
      refine Finset.le_sup (f := id) ?_
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hle : dStar 64 ≤ 10 := by
      by_contra hgt
      have h11 : 11 ≤ dStar 64 := by omega
      have h10 : 10 ≤ dStar 64 - 1 := by omega
      have hbd := h.2.2.2.1
      have hsub : 64 - dStar 64 + 1 ≤ 54 := by omega
      have hprod : 110 ≤ dStar 64 * (dStar 64 - 1) := by nlinarith
      omega
    omega

theorem nv1_holds :
    dStar 8 = 3 ∧ scdl_m (shiftDist 8 6 3) 8 = 1 / 16 ∧ scdl_m (shiftDist 8 6 3) 16 = 3 / 32 ∧
    scdl (shiftDist 8 6 3) = 3 / 32 ∧ scdl (shiftDist 8 6 3) < 1 / 8 := by
  have hD : (shiftDist 8 6 3).Valid := shiftDist_valid (by omega) (by omega) (by omega)
  have hs8 : scdl_m (shiftDist 8 6 3) 8 = 1 / 16 := by
    have h := (shiftDist_scdl_m_exact (m := 8) (L := 6) (d := 3) (by omega) (by omega) (by omega) (by omega)).2 (by omega)
    norm_num at h; linarith
  have h16_mass : ∀ j : Fin 17,
      binMass (shiftDist 8 6 3) 16 j =
        (if ∃ r : Fin 6, j.val = 2 * r.val + 6 then 1 / 6 else 0) ∧
      binOutcomeMass (shiftDist 8 6 3) 16 j =
        (if ∃ r : Fin 6, j.val = 2 * r.val + 6 then (((j.val - 6) / 2 : ℕ) : ℝ) / 48 else 0) := by
    intro j
    have hw : ∀ r : Fin 6, softWeight 16 ((shiftDist 8 6 3).p r) j =
        if j.val = 2 * r.val + 6 then 1 else 0 := by
      intro r
      have hp : (shiftDist 8 6 3).p r = ((2 * r.val + 6 : ℕ) : ℝ) / (16 : ℝ) := by
        dsimp [shiftDist]; push_cast; ring
      rw [hp]
      exact softWeight_grid (m := 16) (by omega) (by omega) j
    by_cases hex : ∃ r : Fin 6, j.val = 2 * r.val + 6
    · rcases hex with ⟨r0, hr0⟩
      have hhex : ∃ r : Fin 6, j.val = 2 * r.val + 6 := ⟨r0, hr0⟩
      constructor
      · unfold binMass
        simp only [hhex, ↓reduceIte]
        rw [Finset.sum_congr rfl fun r _ => by rw [hw r], Finset.sum_eq_single r0]
        · simp [shiftDist, hr0]
        · intro r _ hne
          have : j.val ≠ 2 * r.val + 6 := fun h => hne (Fin.ext (by omega))
          simp [this]
        · simp
      · unfold binOutcomeMass
        simp only [hhex, ↓reduceIte]
        rw [Finset.sum_congr rfl fun r _ => by rw [hw r], Finset.sum_eq_single r0]
        · simp only [shiftDist, hr0, ↓reduceIte, mul_one]
          have hdiv : (2 * r0.val + 6 - 6) / 2 = r0.val := by omega
          rw [hdiv]; ring
        · intro r _ hne
          have : j.val ≠ 2 * r.val + 6 := fun h => hne (Fin.ext (by omega))
          simp [this]
        · simp
    · constructor
      · unfold binMass; simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hw r]; have : j.val ≠ 2 * r.val + 6 := fun h => hex ⟨r, h⟩; simp [this]
      · unfold binOutcomeMass; simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hw r]; have : j.val ≠ 2 * r.val + 6 := fun h => hex ⟨r, h⟩; simp [this]
  have hscfdl16 : ∀ i : Fin 17, scfdl (shiftDist 8 6 3) 16 i =
      (1 / 96 : ℝ) * ∑ r : Fin 6,
        if 2 * r.val + 6 ≤ i.val then max 0 (2 * (r.val : ℝ) - ((i.val + 1 : ℕ) : ℝ))
        else max 0 ((i.val : ℝ) - 2 * (r.val : ℝ)) := by
    intro i
    unfold scfdl
    let g : Fin 6 → Fin 17 := fun r => ⟨2 * r.val + 6, by omega⟩
    have hginj : Function.Injective g := fun r1 r2 h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [g] at this; omega)
    have hzero : ∀ j : Fin 17, j ∉ Finset.univ.image g →
        (if j.val ≤ i.val then
          max 0 ((16 : ℝ) * binOutcomeMass (shiftDist 8 6 3) 16 j -
            ((i.val + 1 : ℕ) : ℝ) * binMass (shiftDist 8 6 3) 16 j)
        else
          max 0 ((i.val : ℝ) * binMass (shiftDist 8 6 3) 16 j -
            (16 : ℝ) * binOutcomeMass (shiftDist 8 6 3) 16 j)) = 0 := by
      intro j hj
      have hno : ¬ ∃ r : Fin 6, j.val = 2 * r.val + 6 := by
        rintro ⟨r, hr⟩; exact hj (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, Fin.ext (by dsimp [g]; omega)⟩)
      rw [(h16_mass j).1, (h16_mass j).2]
      simp [hno]
    norm_num only
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) (fun j _ hj => hzero j hj),
      Finset.sum_image (fun r1 _ r2 _ h => hginj h)]
    have hterm : ∀ r : Fin 6,
        (if (g r).val ≤ i.val then
          max 0 ((16 : ℝ) * binOutcomeMass (shiftDist 8 6 3) 16 (g r) -
            ((i.val + 1 : ℕ) : ℝ) * binMass (shiftDist 8 6 3) 16 (g r))
        else
          max 0 ((i.val : ℝ) * binMass (shiftDist 8 6 3) 16 (g r) -
            (16 : ℝ) * binOutcomeMass (shiftDist 8 6 3) 16 (g r))) =
        (1 / 6 : ℝ) * (if 2 * r.val + 6 ≤ i.val then max 0 (2 * (r.val : ℝ) - ((i.val + 1 : ℕ) : ℝ))
          else max 0 ((i.val : ℝ) - 2 * (r.val : ℝ))) := by
      intro r
      have hex : ∃ r' : Fin 6, (g r).val = 2 * r'.val + 6 := ⟨r, rfl⟩
      rw [(h16_mass (g r)).1, (h16_mass (g r)).2]
      simp only [hex, ↓reduceIte]
      have hdiv : ((g r).val - 6) / 2 = r.val := by dsimp [g]; omega
      rw [hdiv]
      dsimp [g]
      split_ifs
      · rw [← max_zero_mul_of_nonneg (show (0 : ℝ) ≤ 1 / 6 by norm_num)]; congr 1; ring
      · rw [← max_zero_mul_of_nonneg (show (0 : ℝ) ≤ 1 / 6 by norm_num)]; congr 1; ring
    rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
    ring
  have hs16 : scdl_m (shiftDist 8 6 3) 16 = 3 / 32 := by
    have hle : scdl_m (shiftDist 8 6 3) 16 ≤ 3 / 32 := by
      refine (scdl_m_le_iff _).mpr fun i => ?_
      rw [hscfdl16 i, Fin.sum_univ_six]
      fin_cases i <;> norm_num
    have hge : 3 / 32 ≤ scdl_m (shiftDist 8 6 3) 16 := by
      have h5 := scfdl_le_scdl_m (shiftDist 8 6 3) (⟨5, by omega⟩ : Fin 17)
      rw [hscfdl16 ⟨5, by omega⟩, Fin.sum_univ_six] at h5
      norm_num at h5; exact h5
    linarith
  have hscdl_eq : scdl (shiftDist 8 6 3) = 3 / 32 := by
    have hup : scdl (shiftDist 8 6 3) ≤ 3 / 32 := by
      have h := scdl_le_dyadic (shiftDist 8 6 3) (k := 4) (by omega)
      rw [show (2 ^ 4 : ℕ) = 16 by norm_num, hs16] at h
      have hmax : max (3 / 32 : ℝ) (1 / ((16 : ℕ) : ℝ)) = 3 / 32 := by norm_num
      linarith
    have hlo : 3 / 32 ≤ scdl (shiftDist 8 6 3) := by
      refine le_csInf (scdl_nonempty _) ?_
      rintro x ⟨k, hk, rfl⟩
      by_cases hk4 : k < 4
      · refine le_trans ?_ (le_max_right _ _)
        have hpow : 2 ^ k ≤ 8 := by
          have : k ≤ 3 := by omega
          exact le_trans (Nat.pow_le_pow_right (by omega) this) (by norm_num)
        have hkR : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
        have hcast : ((2 ^ k : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hpow
        rw [div_le_div_iff₀ (by norm_num) hkR]; linarith
      · refine le_trans ?_ (le_max_left _ _)
        have hmono := scdl_m_pow_two_mono hD (show 4 ≤ k by omega)
        norm_num [hs16] at hmono ⊢
        exact hmono
    linarith
  exact ⟨dStar_8_and_64.1, hs8, hs16, hscdl_eq, by linarith⟩

end

end PersuasiveCal
