module

public import PersuasiveCal.ShiftExplosion
/-!
# Audited Persuasive Calibration
## Module 4: Single-Instance 4-Way Hierarchy, `Ω(K ε)` Welfare Collapse & Sharp `(N, d)` Dichotomy (`PersuasiveCal/MultiReceiverDecCal.lean`)

Discharges **Main Theorem 2** (`2a-i`, `2a-ii`, `2b-i`, `2b-ii`) and the `NV2`
extremal witness from `PersuasiveCal/Statement.lean`:
1. **(2a-i)** Single-instance 4-way audit separation `ECE_1 < CDL < SCDL < DecCE`
   on the uniform-ladder instance (`m = 2^k ≥ 64`).
2. **(2a-ii)** Halved-slope clustered-threshold `K`-action family inflicting both
   swap regret and receiver welfare loss `≥ 3(K - 1)ε / 16` below `R_0 = 1/2`.
3. **(2b-i)** Universal 1D (`d = 1`, `∀ N ≥ 1`) convex-fiber positive extension
   of `A3 Lem. 4.2` at exact `DecCE = 0`.
4. **(2b-ii)** Sharp universal `(N = 2, d = 2)` breakdown at exact `DecCE = 0`
   via two 7-term division-free polynomial dual identities, closed-form 4-signal
   primal attainment of `π_01⋆(τ_1, τ_2; θ̄)`, and strict-interior approximation.
-/

namespace PersuasiveCal

@[expose] public section

open Finset
open scoped Classical

/-! ### 1. Main Theorem 2(a-i): Single-Instance 4-Way Audit Separation (`m = 2^k ≥ 64`) -/

/-- Exact validity, mean matching, constant per-point bias `-1 / (2L)`, and manipulation gain
of the half-shifted grid-collapsed ladder distribution `decLadderDist h L`. -/
theorem decLadderDist_core {h L : ℕ} (hh : 1 ≤ h) (hLt : h < L) (hL2 : L < 2 * h) :
    let D := decLadderDist h L
    D.Valid ∧
    outcomeMean D = outcomeMean (shiftDist (2 * h) L 1) ∧
    (∀ k : Fin h, D.pi k * (D.q k - D.p k) = -(1 / (2 * (L : ℝ)))) ∧
    manipGain D = ((2 * h : ℕ) : ℝ) / (4 * (L : ℝ)) := by
  have hhR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2hR : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4hR : (0 : ℝ) < ((4 * h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : (Finset.univ.filter (fun k : Fin h => h + k.val < L)).card = L - h := by
    have himg : (Finset.univ.filter (fun k : Fin h => h + k.val < L)).image Fin.val =
        Finset.range (L - h) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩; omega
      · intro hx; exact ⟨⟨x, by omega⟩, by dsimp; omega, rfl⟩
    have hinj : Set.InjOn (Fin.val : Fin h → ℕ)
        ((Finset.univ.filter (fun k : Fin h => h + k.val < L)) : Set (Fin h)) :=
      fun _ _ _ _ heq => Fin.ext heq
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
  have hsum_pi : ∑ k : Fin h, (decLadderDist h L).pi k = 1 := by
    dsimp [decLadderDist]
    have hsplit : ∀ k : Fin h, (if h + k.val < L then 2 / (L : ℝ) else 1 / (L : ℝ)) =
        1 / (L : ℝ) + if h + k.val < L then 1 / (L : ℝ) else 0 := by
      intro k; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
      hcard, nsmul_eq_mul, Nat.cast_sub (le_of_lt hLt)]
    field_simp [ne_of_gt hLR]; ring
  have hvalid : (decLadderDist h L).Valid := by
    refine ⟨?_, hsum_pi, ?_, ?_, ?_⟩
    · intro k; dsimp [decLadderDist]; split_ifs <;> positivity
    · intro k; dsimp [decLadderDist]
      exact ⟨by positivity, (div_le_one h2hR).mpr (Nat.cast_le.mpr (by omega))⟩
    · intro k; dsimp [decLadderDist]
      split_ifs
      · exact ⟨by positivity, (div_le_one h4hR).mpr (Nat.cast_le.mpr (by omega))⟩
      · exact ⟨by positivity, (div_le_one h2hR).mpr (Nat.cast_le.mpr (by omega))⟩
    · intro k1 k2 heq; dsimp [decLadderDist] at heq
      have h1 : ((h + k1.val : ℕ) : ℝ) = ((h + k2.val : ℕ) : ℝ) :=
        (div_left_inj₀ (ne_of_gt h2hR)).mp heq
      have h2 : h + k1.val = h + k2.val := Nat.cast_injective h1
      exact Fin.ext (by omega)
  have hmean : outcomeMean (decLadderDist h L) = outcomeMean (shiftDist (2 * h) L 1) := by
    unfold outcomeMean; dsimp [decLadderDist, shiftDist]
    have hterm : ∀ k : Fin h,
        (if h + k.val < L then 2 / (L : ℝ) else 1 / (L : ℝ)) *
          (if h + k.val < L then ((2 * k.val + h : ℕ) : ℝ) / ((4 * h : ℕ) : ℝ)
          else (k.val : ℝ) / ((2 * h : ℕ) : ℝ)) =
        (1 / (L : ℝ)) * ((k.val : ℝ) / ((2 * h : ℕ) : ℝ)) +
          if h + k.val < L then (1 / (L : ℝ)) * (((h + k.val : ℕ) : ℝ) / ((2 * h : ℕ) : ℝ)) else 0 := by
      intro k
      split_ifs
      · push_cast; field_simp [ne_of_gt hLR, ne_of_gt hhR]; ring
      · ring
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, ← Finset.sum_filter]
    let A : Finset (Fin L) := Finset.univ.filter (fun r => r.val < h)
    let B : Finset (Fin L) := Finset.univ.filter (fun r => ¬ r.val < h)
    have hsplitL : ∑ r : Fin L, (1 / (L : ℝ)) * ((r.val : ℝ) / ((2 * h : ℕ) : ℝ)) =
        (∑ r ∈ A, (1 / (L : ℝ)) * ((r.val : ℝ) / ((2 * h : ℕ) : ℝ))) +
        (∑ r ∈ B, (1 / (L : ℝ)) * ((r.val : ℝ) / ((2 * h : ℕ) : ℝ))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin L => r.val < h)]
    rw [hsplitL]
    congr 1
    · refine Finset.sum_bij (fun (k : Fin h) _ => (⟨k.val, by omega⟩ : Fin L)) ?_ ?_ ?_ ?_
      · intro k _; simp [A]
      · intro k1 _ k2 _ heq; exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) heq)
      · intro r hr
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨⟨r.val, hr⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro k _; rfl
    · refine Finset.sum_bij (fun (k : Fin h) hk => (⟨h + k.val, (Finset.mem_filter.mp hk).2⟩ : Fin L))
        ?_ ?_ ?_ ?_
      · intro k hk; simp [B]
      · intro k1 _ k2 _ heq
        have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)
      · intro r hr
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨⟨r.val - h, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro k _; rfl
  have hbias : ∀ k : Fin h,
      (decLadderDist h L).pi k * ((decLadderDist h L).q k - (decLadderDist h L).p k) =
        -(1 / (2 * (L : ℝ))) := by
    intro k; dsimp [decLadderDist]
    split_ifs <;> (push_cast; field_simp [ne_of_gt hLR, ne_of_gt hhR]; ring)
  have hgain : manipGain (decLadderDist h L) = ((2 * h : ℕ) : ℝ) / (4 * (L : ℝ)) := by
    unfold manipGain
    have hflip : ∀ k : Fin h,
        (decLadderDist h L).pi k * ((decLadderDist h L).p k - (decLadderDist h L).q k) =
          1 / (2 * (L : ℝ)) := fun k => by linarith [hbias k]
    rw [Finset.sum_congr rfl fun k _ => hflip k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [ne_of_gt hLR]; ring
  exact ⟨hvalid, hmean, hbias, hgain⟩

/-- Complete discharge of **Main Theorem 2(a-i)**: single-instance 4-way separation on `m = 2^k ≥ 64`. -/
theorem mainTheorem2a_i_holds (k : ℕ) (hk : 6 ≤ k) :
    let m := 2 ^ k
    let h := 2 ^ (k - 1)
    let L := m - dStar m + 1
    let D := decLadderDist h L
    D.Valid ∧
    outcomeMean D = outcomeMean (shiftDist m L 1) ∧
    (∀ br : ℝ → Fin (m + 1), IsBestResp (gridQuadUtil m) br →
      HasDecCEBound D br (1 / (2 * (L : ℝ)))) ∧
    1 / (2 * (L : ℝ)) < 1 / (m : ℝ) ∧
    manipGain D = (m : ℝ) / (4 * (L : ℝ)) ∧
    Real.sqrt (2 / (m : ℝ)) + 1 / (m : ℝ) < 1 / 4 ∧
    1 / 4 < manipGain D := by
  dsimp only
  set m : ℕ := 2 ^ k
  set h : ℕ := 2 ^ (k - 1)
  set L : ℕ := m - dStar m + 1
  have hm64 : 64 ≤ m := by
    have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa [m] using h1
  have hm_eq : m = 2 * h := by
    have hsub : k = (k - 1) + 1 := by omega
    calc
      m = 2 ^ ((k - 1) + 1) := by rw [← hsub]
      _ = 2 * 2 ^ (k - 1) := by rw [pow_succ']
  have hh1 : 1 ≤ h := by omega
  have hdS := dStar_spec (by omega : 8 ≤ m)
  have hLt : h < L := by omega
  have hL2 : L < 2 * h := by omega
  have hcore := decLadderDist_core hh1 hLt hL2
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdec : ∀ br : ℝ → Fin (m + 1), IsBestResp (gridQuadUtil m) br →
      HasDecCEBound (decLadderDist h L) br (1 / (2 * (L : ℝ))) := by
    intro br hbr a
    have hbr_pt : ∀ j : Fin h, br ((decLadderDist h L).p j) = ⟨h + j.val, by omega⟩ := by
      intro j
      have hgrid := (gridQuadUtil_spec (m := m) (by omega)).2 br hbr ⟨h + j.val, by omega⟩
      dsimp [decLadderDist]
      rw [← hm_eq]
      exact hgrid
    by_cases ha : h ≤ a.val ∧ a.val < 2 * h
    · let j0 : Fin h := ⟨a.val - h, by omega⟩
      have hsum : (∑ j : Fin h, if br ((decLadderDist h L).p j) = a
          then (decLadderDist h L).pi j * ((decLadderDist h L).q j - (decLadderDist h L).p j) else 0) =
          (decLadderDist h L).pi j0 * ((decLadderDist h L).q j0 - (decLadderDist h L).p j0) := by
        rw [Finset.sum_eq_single j0]
        · have heq : br ((decLadderDist h L).p j0) = a := by
            rw [hbr_pt j0]; exact Fin.ext (by dsimp [j0]; omega)
          simp only [heq, ↓reduceIte]
        · intro j _ hne
          have hneq : br ((decLadderDist h L).p j) ≠ a := by
            rw [hbr_pt j]; intro heq
            have hval := congrArg Fin.val heq; dsimp at hval
            exact hne (Fin.ext (by dsimp [j0]; omega))
          simp only [hneq, ↓reduceIte]
        · simp
      rw [hsum, hcore.2.2.1 j0, abs_neg, abs_of_pos (by positivity)]
    · have hsum : (∑ j : Fin h, if br ((decLadderDist h L).p j) = a
          then (decLadderDist h L).pi j * ((decLadderDist h L).q j - (decLadderDist h L).p j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hneq : br ((decLadderDist h L).p j) ≠ a := by
          rw [hbr_pt j]; intro heq
          have hval := congrArg Fin.val heq; dsimp at hval; omega
        simp only [hneq, ↓reduceIte]
      rw [hsum, abs_zero]; positivity
  have hsep_dec : 1 / (2 * (L : ℝ)) < 1 / (m : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hmR]
    have hcast : (m : ℝ) < 2 * (L : ℝ) := by exact_mod_cast (show m < 2 * L by omega)
    linarith
  have hgain_eq : manipGain (decLadderDist h L) = (m : ℝ) / (4 * (L : ℝ)) := by
    rw [hcore.2.2.2, ← hm_eq]
  have hrt_lt : Real.sqrt (2 / (m : ℝ)) + 1 / (m : ℝ) < 1 / 4 := by
    have hm64R : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm64
    have h1m : 1 / (m : ℝ) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ hmR (by norm_num)]; linarith
    have h2m : 2 / (m : ℝ) < (15 / 64 : ℝ) ^ 2 := by
      have hle : 2 / (m : ℝ) ≤ 2 / 64 := by
        rw [div_le_div_iff₀ hmR (by norm_num)]; linarith
      linarith [show (2 / 64 : ℝ) < (15 / 64 : ℝ) ^ 2 by norm_num]
    have hrt : Real.sqrt (2 / (m : ℝ)) < 15 / 64 := by
      calc
        Real.sqrt (2 / (m : ℝ)) < Real.sqrt ((15 / 64 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) h2m
        _ = 15 / 64 := Real.sqrt_sq (by norm_num)
    linarith
  have hquarter : 1 / 4 < manipGain (decLadderDist h L) := by
    rw [hgain_eq, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hcast : (L : ℝ) < (m : ℝ) := by exact_mod_cast (show L < m by omega)
    linarith
  refine ⟨hcore.1, ?_, hdec, hsep_dec, hgain_eq, hrt_lt, hquarter⟩
  rw [hm_eq]; exact hcore.2.1

/-! ### 2. Main Theorem 2(a-ii): Halved-Slope Clustered-Threshold `Ω(K ε)` Welfare Collapse -/

/-- Exact expected utility `c_a + s_a p` and adjacent threshold difference for `clusteredUtil`. -/
theorem clusteredUtil_exp_and_step {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} :
    (∀ (a : Fin K) (p : ℝ),
      expUtil (clusteredUtil K ε) a p = clusteredIntercept K ε a + clusteredSlope K a * p) ∧
    (∀ (a : Fin K) (ha : 1 ≤ a.val) (p : ℝ),
      let aPrev : Fin K := ⟨a.val - 1, by omega⟩
      let τa : ℝ := 1 / 2 + ((a.val - 1 : ℕ) : ℝ) * ε / 4
      0 < clusteredSlope K a - clusteredSlope K aPrev ∧
      expUtil (clusteredUtil K ε) a p - expUtil (clusteredUtil K ε) aPrev p =
        (clusteredSlope K a - clusteredSlope K aPrev) * (p - τa)) := by
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : ∀ (a : Fin K) (p : ℝ),
      expUtil (clusteredUtil K ε) a p = clusteredIntercept K ε a + clusteredSlope K a * p := by
    intro a p
    unfold expUtil clusteredUtil
    simp only [Bool.false_eq_true, ↓reduceIte]; ring
  refine ⟨hexp, ?_⟩
  intro a ha p
  dsimp only
  rw [hexp, hexp]
  unfold clusteredSlope clusteredIntercept
  by_cases ha1 : a.val = 1
  · simp only [ha1, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
      mul_zero, zero_mul, zero_div, sub_zero, add_zero]
    constructor
    · positivity
    · field_simp [ne_of_gt hKR]; ring
  · have ha2 : 2 ≤ a.val := by omega
    have ha0 : a.val ≠ 0 := by omega
    have hprev_ne : (⟨a.val - 1, by omega⟩ : Fin K).val ≠ 0 := by dsimp; omega
    simp only [ha0, hprev_ne, ↓reduceIte]
    have hval1 : ((a.val - 1 : ℕ) : ℝ) = (a.val : ℝ) - 1 := by
      rw [Nat.cast_sub ha, Nat.cast_one]
    have hval2 : (((a.val - 1) * (a.val - 1 - 1) : ℕ) : ℝ) = ((a.val : ℝ) - 1) * ((a.val : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub (by omega : 1 ≤ a.val - 1), Nat.cast_sub ha]
      push_cast; ring
    have hval3 : ((a.val * (a.val - 1) : ℕ) : ℝ) = (a.val : ℝ) * ((a.val : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub ha]; push_cast; ring
    rw [hval1, hval2, hval3]
    constructor
    · have hdiff : 1 / 4 + (a.val : ℝ) / (4 * (K : ℝ)) -
          (1 / 4 + ((a.val : ℝ) - 1) / (4 * (K : ℝ))) = 1 / (4 * (K : ℝ)) := by
        field_simp [ne_of_gt hKR]; ring
      rw [hdiff]; positivity
    · field_simp [ne_of_gt hKR]; ring

/-- Complete discharge of **Main Theorem 2(a-ii)**: halved-slope clustered-threshold `Ω(K ε)`
swap regret and receiver welfare loss below `R_0 = 1/2`. -/
theorem mainTheorem2a_ii_holds (K : ℕ) (hK : 2 ≤ K) (ε : ℝ) (hε : 0 < ε)
    (hKε : 4 * (K : ℝ) * ε ≤ 1) :
    (∀ a b, 7 / 32 ≤ clusteredUtil K ε a b ∧ clusteredUtil K ε a b ≤ 3 / 4) ∧
    IsBoundedTask (clusteredUtil K ε) ∧
    (clusteredDist K ε).Valid ∧
    outcomeMean (clusteredDist K ε) < 1 / 2 ∧
    (∀ a : Fin K, expUtil (clusteredUtil K ε) a (outcomeMean (clusteredDist K ε)) ≤ 1 / 2) ∧
    ∃ br : ℝ → Fin K,
      IsBestResp (clusteredUtil K ε) br ∧
      (∀ a : Fin K, br ((clusteredDist K ε).p a) = a) ∧
      HasDecCEBound (clusteredDist K ε) br ε ∧
      3 * ((K : ℝ) - 1) * ε / 16 ≤
        taskSwapRegret (clusteredDist K ε) (clusteredUtil K ε) br
          (fun _ => ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hK⟩) ∧
      3 * ((K : ℝ) - 1) * ε / 16 ≤
        1 / 2 - ∑ a : Fin K,
          (clusteredDist K ε).pi a *
            expUtil (clusteredUtil K ε) a ((clusteredDist K ε).q a) := by
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep := clusteredUtil_exp_and_step (K := K) hK (ε := ε)
  -- (1) Utility range [7/32, 3/4] ⊆ [0, 1]
  have hrange : ∀ (a : Fin K) (b : Bool),
      7 / 32 ≤ clusteredUtil K ε a b ∧ clusteredUtil K ε a b ≤ 3 / 4 := by
    intro a b
    unfold clusteredUtil clusteredIntercept clusteredSlope
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceIte]; cases b <;> norm_num
    · simp only [ha0, ↓reduceIte]
      have ha_lt : (a.val : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_of_lt a.isLt)
      have ha1_lt : ((a.val - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by omega)
      have ha_div : (a.val : ℝ) / (8 * (K : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hquad_nn : 0 ≤ ((a.val * (a.val - 1) : ℕ) : ℝ) * ε / (32 * (K : ℝ)) := by positivity
      have hquad_le : ((a.val * (a.val - 1) : ℕ) : ℝ) * ε / (32 * (K : ℝ)) ≤ 1 / 128 := by
        rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (a.val : ℝ) * ((a.val - 1 : ℕ) : ℝ) * ε ≤ (K : ℝ) * ((K : ℝ) * ε) := by
          have : (a.val : ℝ) * ((a.val - 1 : ℕ) : ℝ) ≤ (K : ℝ) * (K : ℝ) := by
            exact mul_le_mul ha_lt ha1_lt (Nat.cast_nonneg _) (le_of_lt hKR)
          nlinarith
        nlinarith
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        constructor <;> linarith [show (0 : ℝ) ≤ (a.val : ℝ) / (8 * (K : ℝ)) by positivity]
      · simp only [↓reduceIte]
        have hsimp : 3 / 8 - (a.val : ℝ) / (8 * (K : ℝ)) -
            ((a.val * (a.val - 1) : ℕ) : ℝ) * ε / (32 * (K : ℝ)) +
            (1 / 4 + (a.val : ℝ) / (4 * (K : ℝ))) =
            5 / 8 + (a.val : ℝ) / (8 * (K : ℝ)) -
            ((a.val * (a.val - 1) : ℕ) : ℝ) * ε / (32 * (K : ℝ)) := by
          field_simp [ne_of_gt hKR]; ring
        rw [hsimp]
        constructor <;> linarith [show (0 : ℝ) ≤ (a.val : ℝ) / (8 * (K : ℝ)) by positivity]
  have hbnd : IsBoundedTask (clusteredUtil K ε) := fun a b =>
    ⟨by linarith [(hrange a b).1], by linarith [(hrange a b).2]⟩
  -- (2) Validity of clusteredDist K ε & outcomeMean < 1/2
  have hvalid : (clusteredDist K ε).Valid := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _; dsimp [clusteredDist]; positivity
    · dsimp [clusteredDist]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (ne_of_gt hKR)
    · intro a; dsimp [clusteredDist]
      split_ifs with ha0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hle : (((a.val - 1 : ℕ) : ℝ) * 2 + 1) ≤ 2 * (K : ℝ) := by
          have : ((a.val - 1 : ℕ) : ℝ) ≤ (K : ℝ) - 1 := by
            have hnat : a.val - 1 + 1 ≤ K := by omega
            have hcast : ((a.val - 1 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hnat
            linarith
          linarith
        constructor <;> nlinarith
    · intro a; dsimp [clusteredDist]
      split_ifs with ha0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hle : (((a.val - 1 : ℕ) : ℝ) * 2 + 1) ≤ 2 * (K : ℝ) := by
          have hnat : a.val - 1 + 1 ≤ K := by omega
          have hcast : ((a.val - 1 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hnat
          linarith
        constructor <;> nlinarith
    · intro a1 a2 heq; dsimp [clusteredDist] at heq
      by_cases h1 : a1.val = 0 <;> by_cases h2 : a2.val = 0
      · exact Fin.ext (by omega)
      · simp only [h1, h2, ↓reduceIte] at heq
        have hpos : (0 : ℝ) < 1 / 2 + (((a2.val - 1 : ℕ) : ℝ) * 2 + 1) * ε / 8 := by positivity
        linarith
      · simp only [h1, h2, ↓reduceIte] at heq
        have hpos : (0 : ℝ) < 1 / 2 + (((a1.val - 1 : ℕ) : ℝ) * 2 + 1) * ε / 8 := by positivity
        linarith
      · simp only [h1, h2, ↓reduceIte] at heq
        have hval : ((a1.val - 1 : ℕ) : ℝ) = ((a2.val - 1 : ℕ) : ℝ) := by nlinarith
        have hnat : a1.val - 1 = a2.val - 1 := Nat.cast_injective hval
        exact Fin.ext (by omega)
  have hmean_lt : outcomeMean (clusteredDist K ε) < 1 / 2 := by
    unfold outcomeMean; dsimp [clusteredDist]
    have hq_lt : ∀ a : Fin K, (clusteredDist K ε).q a < 1 / 2 := by
      intro a; dsimp [clusteredDist]
      split_ifs with ha0
      · norm_num
      · have hnat : a.val - 1 + 1 ≤ K := by omega
        have hcast : ((a.val - 1 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hnat
        nlinarith
    calc
      ∑ a : Fin K, (1 / (K : ℝ)) * (clusteredDist K ε).q a
          < ∑ _a : Fin K, (1 / (K : ℝ)) * (1 / 2) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          fun a _ => mul_lt_mul_of_pos_left (hq_lt a) (by positivity)
      _ = 1 / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hKR]
  have hprior_le : ∀ a : Fin K,
      expUtil (clusteredUtil K ε) a (outcomeMean (clusteredDist K ε)) ≤ 1 / 2 := by
    intro a
    rw [hstep.1]
    unfold clusteredIntercept clusteredSlope
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceIte]; linarith
    · simp only [ha0, ↓reduceIte]
      have hsl_nn : 0 ≤ 1 / 4 + (a.val : ℝ) / (4 * (K : ℝ)) := by positivity
      have hquad_nn : 0 ≤ ((a.val * (a.val - 1) : ℕ) : ℝ) * ε / (32 * (K : ℝ)) := by positivity
      have hhalf : 3 / 8 - (a.val : ℝ) / (8 * (K : ℝ)) +
          (1 / 4 + (a.val : ℝ) / (4 * (K : ℝ))) * (1 / 2) = 1 / 2 := by
        field_simp [ne_of_gt hKR]; ring
      nlinarith
  -- (3) Explicit threshold best-response rule br
  let τ : Fin K → ℝ := fun a => 1 / 2 + ((a.val - 1 : ℕ) : ℝ) * ε / 4
  let actSet : ℝ → Finset (Fin K) := fun p =>
    Finset.univ.filter (fun a : Fin K => a.val = 0 ∨ τ a ≤ p)
  have hact_ne : ∀ p : ℝ, (actSet p).Nonempty := fun p =>
    ⟨⟨0, by omega⟩, by simp [actSet]⟩
  let br : ℝ → Fin K := fun p => (actSet p).max' (hact_ne p)
  have hbr_opt : IsBestResp (clusteredUtil K ε) br := by
    intro p _ _ a'
    set a0 : Fin K := br p
    have ha0_mem : a0 ∈ actSet p := Finset.max'_mem (actSet p) (hact_ne p)
    simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha0_mem
    have hup : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjK : j < K), j ≤ a0.val →
        expUtil (clusteredUtil K ε) ⟨j - 1, by omega⟩ p ≤
          expUtil (clusteredUtil K ε) ⟨j, hjK⟩ p := by
      intro j hj1 hjK hja0
      have hs := hstep.2 ⟨j, hjK⟩ hj1 p
      have hτ_le : 1 / 2 + ((j - 1 : ℕ) : ℝ) * ε / 4 ≤ p := by
        rcases ha0_mem with h0 | hle
        · omega
        · have hj_le : ((j - 1 : ℕ) : ℝ) ≤ ((a0.val - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          dsimp [τ] at hle; nlinarith
      nlinarith [hs.1, hs.2]
    have hdn : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjK : j < K), a0.val < j →
        expUtil (clusteredUtil K ε) ⟨j, hjK⟩ p ≤
          expUtil (clusteredUtil K ε) ⟨j - 1, by omega⟩ p := by
      intro j hj1 hjK ha0j
      have hs := hstep.2 ⟨j, hjK⟩ hj1 p
      have hnot : (⟨j, hjK⟩ : Fin K) ∉ actSet p := fun hmem => by
        have hle := Finset.le_max' (actSet p) ⟨j, hjK⟩ hmem
        change j ≤ a0.val at hle; omega
      simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
      have hτ_gt : p < 1 / 2 + ((j - 1 : ℕ) : ℝ) * ε / 4 := lt_of_not_ge hnot.2
      nlinarith [hs.1, hs.2]
    rcases le_total a'.val a0.val with hle | hle
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      have hchain : ∀ (s : ℕ) (hs : a'.val + s ≤ a0.val),
          expUtil (clusteredUtil K ε) a' p ≤
            expUtil (clusteredUtil K ε) ⟨a'.val + s, by omega⟩ p := by
        intro s
        induction s with
        | zero => intro _; exact le_rfl
        | succ n ih =>
          intro hns
          have h1 := ih (by omega)
          have h2 := hup (a'.val + n + 1) (by omega) (by omega) (by omega)
          have hprev : (⟨a'.val + n + 1 - 1, by omega⟩ : Fin K) = ⟨a'.val + n, by omega⟩ :=
            Fin.ext (Nat.add_sub_cancel _ 1)
          rw [hprev] at h2
          exact le_trans h1 h2
      have hfin := hchain t (by omega)
      have heq : (⟨a'.val + t, by omega⟩ : Fin K) = a0 := Fin.ext (by dsimp; omega)
      rw [heq] at hfin; exact hfin
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      have hchain : ∀ (s : ℕ) (hs : a0.val + s < K),
          expUtil (clusteredUtil K ε) ⟨a0.val + s, hs⟩ p ≤
            expUtil (clusteredUtil K ε) a0 p := by
        intro s
        induction s with
        | zero => intro _; exact le_rfl
        | succ n ih =>
          intro hns
          have h1 := ih (by omega)
          have h2 := hdn (a0.val + n + 1) (by omega) (by omega) (by omega)
          have hprev : (⟨a0.val + n + 1 - 1, by omega⟩ : Fin K) = ⟨a0.val + n, by omega⟩ :=
            Fin.ext (Nat.add_sub_cancel _ 1)
          rw [hprev] at h2
          exact le_trans h2 h1
      have hfin := hchain t (by omega)
      have heq : (⟨a0.val + t, by omega⟩ : Fin K) = a' := Fin.ext (by dsimp; omega)
      rw [heq] at hfin; exact hfin
  have hbr_exact : ∀ a : Fin K, br ((clusteredDist K ε).p a) = a := by
    intro a
    refine le_antisymm ?_ ?_
    · refine Finset.max'_le _ _ _ fun b hb => ?_
      simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with hb0 | hble
      · exact Fin.mk_le_mk.mpr (by omega)
      · by_cases ha0 : a.val = 0
        · simp only [clusteredDist, ha0, ↓reduceIte, τ] at hble
          have hnn : (0 : ℝ) ≤ ((b.val - 1 : ℕ) : ℝ) * ε / 4 := by positivity
          linarith
        · simp only [clusteredDist, ha0, ↓reduceIte, τ] at hble
          have hlt : ((b.val - 1 : ℕ) : ℝ) < ((a.val - 1 : ℕ) : ℝ) + 1 := by nlinarith
          have hnat : b.val - 1 < a.val - 1 + 1 := by exact_mod_cast hlt
          exact Fin.mk_le_mk.mpr (by omega)
    · refine Finset.le_max' (actSet _) a ?_
      simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ha0 : a.val = 0
      · exact Or.inl ha0
      · right; simp only [clusteredDist, ha0, ↓reduceIte, τ]; linarith
  have hdec : HasDecCEBound (clusteredDist K ε) br ε := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [hbr_exact a, ↓reduceIte]
      dsimp [clusteredDist]
      by_cases ha0 : a.val = 0
      · simp only [ha0, ↓reduceIte, sub_self, mul_zero, abs_zero]; exact le_of_lt hε
      · simp only [ha0, ↓reduceIte]
        have hval : 1 / (K : ℝ) * (1 / 2 + (((a.val - 1 : ℕ) : ℝ) * 2 + 1) * ε / 8 - (K : ℝ) * ε -
            (1 / 2 + (((a.val - 1 : ℕ) : ℝ) * 2 + 1) * ε / 8)) = -ε := by
          field_simp [ne_of_gt hKR]; ring
        rw [hval, abs_neg, abs_of_pos hε]
    · intro b _ hne
      have hneq : br ((clusteredDist K ε).p b) ≠ a := by rw [hbr_exact b]; exact hne
      simp only [hneq, ↓reduceIte]
    · simp
  -- (4) Exact welfare loss = swap regret ≥ 3(K - 1)ε / 16
  have hwelfare : 3 * ((K : ℝ) - 1) * ε / 16 ≤
      1 / 2 - ∑ a : Fin K, (clusteredDist K ε).pi a *
        expUtil (clusteredUtil K ε) a ((clusteredDist K ε).q a) := by
    have hrewrite : 1 / 2 - ∑ a : Fin K, (clusteredDist K ε).pi a *
        expUtil (clusteredUtil K ε) a ((clusteredDist K ε).q a) =
        ∑ a : Fin K, (1 / (K : ℝ)) * (1 / 2 -
          expUtil (clusteredUtil K ε) a ((clusteredDist K ε).q a)) := by
      have hsum1 : ∑ _a : Fin K, (1 / (K : ℝ)) * (1 / 2 : ℝ) = 1 / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hKR]
      have hsub : 1 / 2 - ∑ a : Fin K, (clusteredDist K ε).pi a *
          expUtil (clusteredUtil K ε) a ((clusteredDist K ε).q a) =
          (∑ _a : Fin K, (1 / (K : ℝ)) * (1 / 2 : ℝ)) -
          ∑ a : Fin K, (clusteredDist K ε).pi a *
            expUtil (clusteredUtil K ε) a ((clusteredDist K ε).q a) := by rw [hsum1]
      rw [hsub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by dsimp [clusteredDist]; ring
    rw [hrewrite]
    have hterm : ∀ a : Fin K,
        (if a.val = 0 then (0 : ℝ) else 3 * ε / 16) ≤
        (1 / (K : ℝ)) * (1 / 2 - expUtil (clusteredUtil K ε) a ((clusteredDist K ε).q a)) := by
      intro a
      rw [hstep.1]
      unfold clusteredIntercept clusteredSlope
      dsimp [clusteredDist]
      by_cases ha0 : a.val = 0
      · simp only [ha0, ↓reduceIte]; norm_num
      · simp only [ha0, ↓reduceIte]
        have hgap_id : 1 / 2 - (3 / 8 - (a.val : ℝ) / (8 * (K : ℝ)) -
            ((a.val * (a.val - 1) : ℕ) : ℝ) * ε / (32 * (K : ℝ)) +
            (1 / 4 + (a.val : ℝ) / (4 * (K : ℝ))) *
              (1 / 2 + (((a.val - 1 : ℕ) : ℝ) * 2 + 1) * ε / 8 - (K : ℝ) * ε)) =
            ε * ((1 / 4 + (a.val : ℝ) / (4 * (K : ℝ))) *
              ((K : ℝ) - (((a.val - 1 : ℕ) : ℝ) * 2 + 1) / 8) +
              ((a.val * (a.val - 1) : ℕ) : ℝ) / (32 * (K : ℝ))) := by
          field_simp [ne_of_gt hKR]; ring
        rw [hgap_id]
        have hnat : a.val - 1 + 1 ≤ K := by omega
        have hcast : ((a.val - 1 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hnat
        have h1 : 3 * (K : ℝ) / 4 ≤ (K : ℝ) - (((a.val - 1 : ℕ) : ℝ) * 2 + 1) / 8 := by linarith
        have h2 : (1 / 4 : ℝ) ≤ 1 / 4 + (a.val : ℝ) / (4 * (K : ℝ)) := by
          have : (0 : ℝ) ≤ (a.val : ℝ) / (4 * (K : ℝ)) := by positivity
          linarith
        have h3 : (0 : ℝ) ≤ ((a.val * (a.val - 1) : ℕ) : ℝ) / (32 * (K : ℝ)) := by positivity
        have hprod : 3 * (K : ℝ) / 16 ≤
            (1 / 4 + (a.val : ℝ) / (4 * (K : ℝ))) *
              ((K : ℝ) - (((a.val - 1 : ℕ) : ℝ) * 2 + 1) / 8) +
            ((a.val * (a.val - 1) : ℕ) : ℝ) / (32 * (K : ℝ)) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (le_of_lt hε))
          (show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity)
        have hsimp : 1 / (K : ℝ) * (ε * (3 * (K : ℝ) / 16)) = 3 * ε / 16 := by
          field_simp [ne_of_gt hKR]
        linarith
    have hsum_ge := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun a _ => hterm a
    have hcard_nz : (Finset.univ.filter (fun a : Fin K => a.val ≠ 0)).card = K - 1 := by
      have heq : Finset.univ.filter (fun a : Fin K => a.val ≠ 0) =
          (Finset.univ : Finset (Fin K)).erase ⟨0, by omega⟩ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
          Fin.ext_iff]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hsum_lhs : (∑ a : Fin K, if a.val = 0 then (0 : ℝ) else 3 * ε / 16) =
        3 * ((K : ℝ) - 1) * ε / 16 := by
      have hrew : (∑ a : Fin K, if a.val = 0 then (0 : ℝ) else 3 * ε / 16) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin K => a.val ≠ 0), (3 * ε / 16) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => by by_cases h : a.val = 0 <;> simp [h]
      rw [hrew, Finset.sum_const, hcard_nz, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K)]
      push_cast; ring
    linarith
  have hswap_eq : taskSwapRegret (clusteredDist K ε) (clusteredUtil K ε) br
      (fun _ => ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hK⟩) =
      1 / 2 - ∑ a : Fin K, (clusteredDist K ε).pi a *
        expUtil (clusteredUtil K ε) a ((clusteredDist K ε).q a) := by
    unfold taskSwapRegret
    have h0 : ∀ q : ℝ, expUtil (clusteredUtil K ε) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hK⟩ q = 1 / 2 := by
      intro q; rw [hstep.1]; simp [clusteredIntercept, clusteredSlope]
    have hsum1 : ∑ a : Fin K, (clusteredDist K ε).pi a * (1 / 2 : ℝ) = 1 / 2 := by
      dsimp [clusteredDist]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hKR]
    rw [← hsum1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by rw [hbr_exact a, h0]; ring
  exact ⟨hrange, hbnd, hvalid, hmean_lt, hprior_le, br, hbr_opt, hbr_exact, hdec,
    by rw [hswap_eq]; exact hwelfare, hwelfare⟩

/-! ### 3. Main Theorem 2(b-i): Universal 1D (`d = 1`, `∀ N ≥ 1`) Convex-Fiber Extension of `A3 Lem. 4.2` -/

/-- Complete discharge of **Main Theorem 2(b-i)**: in 1D (`d = 1`), exact `DecCE = 0` for
any `N ≥ 1` convex-fiber receivers forces zero bias on every atomic joint-action profile
and admits an equivalent perfectly calibrated (`ECE_1 = 0`) pooled predictor. -/
theorem mainTheorem2b_i_holds (r N : ℕ) (K : Fin N → ℕ) (act : ∀ i : Fin N, ℝ → Fin (K i))
    (D : CalDist r) (hD : D.Valid) (hN : 1 ≤ N)
    (hconv : ∀ i, HasConvexFibers (act i)) (hdec : ∀ i, HasDecCEBound D (act i) 0) :
    (∀ α : (∀ i : Fin N, Fin (K i)),
      (∑ k : Fin r, if (∀ i, act i (D.p k) = α i) then D.pi k * (D.q k - D.p k) else 0) = 0) ∧
    ∃ (r' : ℕ) (D' : CalDist r'),
      D'.Valid ∧ ece1 D' = 0 ∧ outcomeMean D' = outcomeMean D ∧
      ∀ α : (∀ i : Fin N, Fin (K i)),
        (∑ k' : Fin r', if (∀ i, act i (D'.p k') = α i) then D'.pi k' else 0) =
        (∑ k : Fin r, if (∀ i, act i (D.p k) = α i) then D.pi k else 0) := by
  -- Step 1: Sort prediction points strictly via Finset.sort
  let S : Finset ℝ := Finset.univ.image D.p
  let l : List ℝ := S.sort (· ≤ ·)
  have hl_len : l.length = r := by
    dsimp [l, S]
    rw [Finset.length_sort, Finset.card_image_of_injective _ hD.2.2.2.2,
      Finset.card_univ, Fintype.card_fin]
  have hl_nodup : l.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hl_sorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hl_strict : ∀ (j1 j2 : Fin r), j1 < j2 →
      l.get ⟨j1.val, by omega⟩ < l.get ⟨j2.val, by omega⟩ := by
    intro j1 j2 hlt
    have hle : l.get ⟨j1.val, by omega⟩ ≤ l.get ⟨j2.val, by omega⟩ :=
      List.pairwise_iff_get.mp hl_sorted ⟨j1.val, by omega⟩ ⟨j2.val, by omega⟩ hlt
    have hne : l.get ⟨j1.val, by omega⟩ ≠ l.get ⟨j2.val, by omega⟩ := by
      intro heq
      have hidx := (List.Nodup.get_inj_iff hl_nodup).mp heq
      have hval := congrArg Fin.val hidx
      dsimp at hval; exact absurd hval (ne_of_lt hlt)
    exact lt_of_le_of_ne hle hne
  have hex_ord : ∀ j : Fin r, ∃ k : Fin r, D.p k = l.get ⟨j.val, by omega⟩ := by
    intro j
    have hmem : l.get ⟨j.val, by omega⟩ ∈ S :=
      (Finset.mem_sort (r := (· ≤ ·))).mp (List.get_mem l ⟨j.val, by omega⟩)
    rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  let ord : Fin r → Fin r := fun j => Classical.choose (hex_ord j)
  have hord_p : ∀ j : Fin r, D.p (ord j) = l.get ⟨j.val, by omega⟩ :=
    fun j => Classical.choose_spec (hex_ord j)
  have hord_strict : StrictMono (fun j : Fin r => D.p (ord j)) := by
    intro j1 j2 hlt; dsimp only; rw [hord_p j1, hord_p j2]; exact hl_strict j1 j2 hlt
  have hord_inj : Function.Injective ord := fun j1 j2 heq => by
    have hp : D.p (ord j1) = D.p (ord j2) := congrArg D.p heq
    exact hord_strict.injective hp
  have hord_bij : Function.Bijective ord := Finite.injective_iff_bijective.mp hord_inj
  -- Step 2: Single-receiver DecCE = 0 sums vanish in sorted coordinates
  let err : Fin r → ℝ := fun j => D.pi (ord j) * (D.q (ord j) - D.p (ord j))
  have hsum_ord : ∀ (f : Fin r → ℝ), ∑ j : Fin r, f (ord j) = ∑ k : Fin r, f k :=
    fun f => Fintype.sum_bijective ord hord_bij (fun j => f (ord j)) f (fun _ => rfl)
  have hrec_zero : ∀ (i : Fin N) (a : Fin (K i)),
      (∑ j : Fin r, if act i (D.p (ord j)) = a then err j else 0) = 0 := by
    intro i a
    have hrew := hsum_ord (fun k => if act i (D.p k) = a then D.pi k * (D.q k - D.p k) else 0)
    have hbound := hdec i a
    have hzero : (∑ k : Fin r, if act i (D.p k) = a then D.pi k * (D.q k - D.p k) else 0) = 0 :=
      abs_nonpos_iff.mp hbound
    exact hrew.trans hzero
  -- Step 3: Prefix sums F(t) vanish at 0, r, and every receiver action-transition boundary
  let F : ℕ → ℝ := fun t => ∑ j : Fin r, if j.val < t then err j else 0
  have hF0 : F 0 = 0 := by simp [F]
  have hFr : F r = 0 := by
    let i0 : Fin N := ⟨0, by omega⟩
    have hall : F r = ∑ j : Fin r, err j := by
      refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    rw [hall]
    have hpart : (∑ j : Fin r, err j) =
        ∑ a : Fin (K i0), ∑ j : Fin r, if act i0 (D.p (ord j)) = a then err j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (act i0 (D.p (ord j)))]
      · simp
      · intro a _ hne; simp [Ne.symm hne]
      · simp
    rw [hpart]
    exact Finset.sum_eq_zero fun a _ => hrec_zero i0 a
  have hF_jump : ∀ (t : ℕ) (ht1 : 1 ≤ t) (htr : t < r),
      (∃ i : Fin N, act i (D.p (ord ⟨t - 1, by omega⟩)) ≠ act i (D.p (ord ⟨t, htr⟩))) →
      F t = 0 := by
    rintro t ht1 htr ⟨i, hne⟩
    let Aleft : Finset (Fin (K i)) :=
      (Finset.univ.filter (fun j : Fin r => j.val < t)).image (fun j => act i (D.p (ord j)))
    have hiff : ∀ j : Fin r, j.val < t ↔ act i (D.p (ord j)) ∈ Aleft := by
      intro j
      constructor
      · intro hlt
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨j0, hj0, hact_eq⟩
        have hj0_lt : j0.val < t := (Finset.mem_filter.mp hj0).2
        by_contra hge
        have h1 : D.p (ord j0) ≤ D.p (ord ⟨t - 1, by omega⟩) :=
          hord_strict.monotone (Fin.mk_le_mk.mpr (by omega))
        have h2 : D.p (ord ⟨t - 1, by omega⟩) ≤ D.p (ord j) :=
          hord_strict.monotone (Fin.mk_le_mk.mpr (by omega))
        have h3 : D.p (ord j0) ≤ D.p (ord ⟨t, htr⟩) :=
          hord_strict.monotone (Fin.mk_le_mk.mpr (by omega))
        have h4 : D.p (ord ⟨t, htr⟩) ≤ D.p (ord j) :=
          hord_strict.monotone (Fin.mk_le_mk.mpr (by omega))
        have ha1 := hconv i (act i (D.p (ord j))) _ _ _ h1 h2 hact_eq rfl
        have ha2 := hconv i (act i (D.p (ord j))) _ _ _ h3 h4 hact_eq rfl
        exact hne (ha1.trans ha2.symm)
    have hrew : F t = ∑ a ∈ Aleft, ∑ j : Fin r, if act i (D.p (ord j)) = a then err j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : j.val < t
      · have hmem : act i (D.p (ord j)) ∈ Aleft := (hiff j).mp hlt
        simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single (act i (D.p (ord j)))]
        · simp
        · intro a _ hne'; simp [Ne.symm hne']
        · intro hno; exact absurd hmem hno
      · have hnot : act i (D.p (ord j)) ∉ Aleft := fun hm => hlt ((hiff j).mpr hm)
        simp only [hlt, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a ha => ?_
        have hne' : act i (D.p (ord j)) ≠ a := fun heq => hnot (heq ▸ ha)
        simp [hne']
    rw [hrew]
    exact Finset.sum_eq_zero fun a _ => hrec_zero i a
  -- Step 4: Every atomic joint-action profile α has exact zero bias
  have hjoint_zero : ∀ α : (∀ i : Fin N, Fin (K i)),
      (∑ k : Fin r, if (∀ i, act i (D.p k) = α i) then D.pi k * (D.q k - D.p k) else 0) = 0 := by
    intro α
    rw [← hsum_ord (fun k => if (∀ i, act i (D.p k) = α i) then D.pi k * (D.q k - D.p k) else 0)]
    let C : Finset (Fin r) := Finset.univ.filter (fun j => ∀ i, act i (D.p (ord j)) = α i)
    rw [← Finset.sum_filter]
    by_cases hC : C.Nonempty
    · let lo : Fin r := C.min' hC
      let hi : Fin r := C.max' hC
      have hlo_mem : lo ∈ C := Finset.min'_mem C hC
      have hhi_mem : hi ∈ C := Finset.max'_mem C hC
      have hlo_act : ∀ i, act i (D.p (ord lo)) = α i := (Finset.mem_filter.mp hlo_mem).2
      have hhi_act : ∀ i, act i (D.p (ord hi)) = α i := (Finset.mem_filter.mp hhi_mem).2
      have hC_int : ∀ j : Fin r, j ∈ C ↔ lo.val ≤ j.val ∧ j.val ≤ hi.val := by
        intro j
        constructor
        · intro hj
          exact ⟨Finset.min'_le C j hj, Finset.le_max' C j hj⟩
        · rintro ⟨h1, h2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
          exact hconv i (α i) _ _ _ (hord_strict.monotone (Fin.mk_le_mk.mpr h1))
            (hord_strict.monotone (Fin.mk_le_mk.mpr h2)) (hlo_act i) (hhi_act i)
      have hdiff : ∑ j ∈ C, err j = F (hi.val + 1) - F lo.val := by
        have hadd : F lo.val + ∑ j ∈ C, err j = F (hi.val + 1) := by
          rw [Finset.sum_filter]
          dsimp [F]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hlo_le_hi : lo.val ≤ hi.val := Finset.min'_le C hi hhi_mem
          have hmem_iff : (∀ i, act i (D.p (ord j)) = α i) ↔ lo.val ≤ j.val ∧ j.val ≤ hi.val := by
            have := hC_int j
            simpa [C] using this
          by_cases hlt : j.val < lo.val
          · have hnot : ¬ (∀ i, act i (D.p (ord j)) = α i) := by rw [hmem_iff]; omega
            have hlt2 : j.val < hi.val + 1 := by omega
            simp only [hlt, hnot, hlt2, ↓reduceIte, add_zero]
          · by_cases hle : j.val ≤ hi.val
            · have hyes : ∀ i, act i (D.p (ord j)) = α i := hmem_iff.mpr ⟨by omega, hle⟩
              have hlt2 : j.val < hi.val + 1 := by omega
              simp only [hlt, hyes, implies_true, hlt2, ↓reduceIte, zero_add]
            · have hnot : ¬ (∀ i, act i (D.p (ord j)) = α i) := by rw [hmem_iff]; omega
              have hlt2 : ¬ (j.val < hi.val + 1) := by omega
              simp only [hlt, hnot, hlt2, ↓reduceIte, add_zero]
        linarith
      have hFlo : F lo.val = 0 := by
        by_cases h0 : lo.val = 0
        · rw [h0]; exact hF0
        · refine hF_jump lo.val (by omega) lo.isLt ?_
          by_contra hall
          push Not at hall
          have hprev_mem : (⟨lo.val - 1, by omega⟩ : Fin r) ∈ C :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (hall i).trans (hlo_act i)⟩
          have hle := Finset.min'_le C ⟨lo.val - 1, by omega⟩ hprev_mem
          change lo.val ≤ lo.val - 1 at hle; omega
      have hFhi : F (hi.val + 1) = 0 := by
        by_cases hr : hi.val + 1 = r
        · rw [hr]; exact hFr
        · refine hF_jump (hi.val + 1) (by omega) (by omega) ?_
          by_contra hall
          push Not at hall
          have hnext_mem : (⟨hi.val + 1, by omega⟩ : Fin r) ∈ C :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
              have hEq := hall i
              have hidx : (⟨hi.val + 1 - 1, by omega⟩ : Fin r) = hi := Fin.ext (Nat.add_sub_cancel _ 1)
              rw [hidx, hhi_act i] at hEq
              exact hEq.symm⟩
          have hle := Finset.le_max' C ⟨hi.val + 1, by omega⟩ hnext_mem
          change hi.val + 1 ≤ hi.val at hle; omega
      rw [hdiff, hFhi, hFlo, sub_self]
    · change ∑ j ∈ C, err j = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hC, Finset.sum_empty]
  -- Step 5: Construct pooled perfectly calibrated distribution D' over positive-mass joint profiles
  let prof : Fin r → (∀ i : Fin N, Fin (K i)) := fun k i => act i (D.p k)
  let M : (∀ i : Fin N, Fin (K i)) → ℝ := fun α =>
    ∑ k : Fin r, if prof k = α then D.pi k else 0
  let Psum : (∀ i : Fin N, Fin (K i)) → ℝ := fun α =>
    ∑ k : Fin r, if prof k = α then D.pi k * D.p k else 0
  let Qsum : (∀ i : Fin N, Fin (K i)) → ℝ := fun α =>
    ∑ k : Fin r, if prof k = α then D.pi k * D.q k else 0
  have hprof_eq : ∀ (k : Fin r) (α : ∀ i : Fin N, Fin (K i)),
      (prof k = α) ↔ (∀ i, act i (D.p k) = α i) := fun k α => funext_iff
  have hQ_eq_P : ∀ α, Qsum α = Psum α := by
    intro α
    have hzero := hjoint_zero α
    have hsub : Qsum α - Psum α =
        ∑ k : Fin r, if (∀ i, act i (D.p k) = α i) then D.pi k * (D.q k - D.p k) else 0 := by
      dsimp [Qsum, Psum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : prof k = α
      · have h' : ∀ i, act i (D.p k) = α i := (hprof_eq k α).mp h
        simp only [h, h', implies_true, ↓reduceIte]; ring
      · have h' : ¬ ∀ i, act i (D.p k) = α i := fun hp => h ((hprof_eq k α).mpr hp)
        simp only [h, h', ↓reduceIte, sub_self]
    linarith
  let Spos : Finset (∀ i : Fin N, Fin (K i)) :=
    (Finset.univ.image prof).filter (fun α => 0 < M α)
  have hmean_act : ∀ α ∈ Spos,
      0 < M α ∧ 0 ≤ Psum α / M α ∧ Psum α / M α ≤ 1 ∧
      (∀ i, act i (Psum α / M α) = α i) := by
    intro α hα
    have hMpos : 0 < M α := (Finset.mem_filter.mp hα).2
    let Kα : Finset (Fin r) := Finset.univ.filter (fun k => prof k = α ∧ 0 < D.pi k)
    have hKα_ne : Kα.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hM0 : M α = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hp : prof k = α
        · simp only [hp, ↓reduceIte]
          have hnot : ¬ (0 < D.pi k) := fun hpos => by
            have hmem : k ∈ Kα := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hpos⟩
            rw [hempty] at hmem; exact Finset.notMem_empty k hmem
          exact le_antisymm (le_of_not_gt hnot) (hD.1 k)
        · simp [hp]
      linarith
    let Pset : Finset ℝ := Kα.image D.p
    have hPset_ne : Pset.Nonempty := hKα_ne.image D.p
    set pmin : ℝ := Pset.min' hPset_ne
    set pmax : ℝ := Pset.max' hPset_ne
    obtain ⟨kmin, hkmin, hpmin⟩ := Finset.mem_image.mp (Finset.min'_mem Pset hPset_ne)
    obtain ⟨kmax, hkmax, hpmax⟩ := Finset.mem_image.mp (Finset.max'_mem Pset hPset_ne)
    change D.p kmin = pmin at hpmin
    change D.p kmax = pmax at hpmax
    have hkmin_p : prof kmin = α := (Finset.mem_filter.mp hkmin).2.1
    have hkmax_p : prof kmax = α := (Finset.mem_filter.mp hkmax).2.1
    have hlo_sum : pmin * M α ≤ Psum α := by
      dsimp [M, Psum]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hp : prof k = α
      · simp only [hp, ↓reduceIte]
        by_cases hpi : 0 < D.pi k
        · have hmem : D.p k ∈ Pset :=
            Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hpi⟩, rfl⟩
          have hle : pmin ≤ D.p k := Finset.min'_le Pset (D.p k) hmem
          nlinarith
        · have hpi0 : D.pi k = 0 := le_antisymm (le_of_not_gt hpi) (hD.1 k)
          rw [hpi0]; ring_nf; exact le_rfl
      · simp [hp]
    have hhi_sum : Psum α ≤ pmax * M α := by
      dsimp [M, Psum]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hp : prof k = α
      · simp only [hp, ↓reduceIte]
        by_cases hpi : 0 < D.pi k
        · have hmem : D.p k ∈ Pset :=
            Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hpi⟩, rfl⟩
          have hle : D.p k ≤ pmax := Finset.le_max' Pset (D.p k) hmem
          nlinarith
        · have hpi0 : D.pi k = 0 := le_antisymm (le_of_not_gt hpi) (hD.1 k)
          rw [hpi0]; ring_nf; exact le_rfl
      · simp [hp]
    have hlo_div : pmin ≤ Psum α / M α := (le_div_iff₀ hMpos).mpr hlo_sum
    have hhi_div : Psum α / M α ≤ pmax := (div_le_iff₀ hMpos).mpr hhi_sum
    refine ⟨hMpos, le_trans (hpmin ▸ (hD.2.2.1 kmin).1) hlo_div,
      le_trans hhi_div (hpmax ▸ (hD.2.2.1 kmax).2), fun i => ?_⟩
    exact hconv i (α i) pmin (Psum α / M α) pmax hlo_div hhi_div
      (by rw [← hpmin]; exact congrFun hkmin_p i)
      (by rw [← hpmax]; exact congrFun hkmax_p i)
  let eqv : Fin Spos.card ≃ { α // α ∈ Spos } := (Finset.equivFin Spos).symm
  let D' : CalDist Spos.card :=
    { pi := fun j => M (eqv j).val
      p := fun j => Psum (eqv j).val / M (eqv j).val
      q := fun j => Psum (eqv j).val / M (eqv j).val }
  have hsum_Spos : ∀ (f : Fin r → ℝ), (∀ k, D.pi k = 0 → f k = 0) →
      ∑ α ∈ Spos, (∑ k : Fin r, if prof k = α then f k else 0) = ∑ k : Fin r, f k := by
    intro f hf0
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hmem : prof k ∈ Spos
    · rw [Finset.sum_eq_single (prof k)]
      · simp
      · intro α _ hne; simp [Ne.symm hne]
      · intro hno; exact absurd hmem hno
    · have hM0 : M (prof k) = 0 := by
        have hnotpos : ¬ (0 < M (prof k)) := fun hpos =>
          hmem (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hpos⟩)
        have hMnn : 0 ≤ M (prof k) :=
          Finset.sum_nonneg fun k' _ => by split_ifs <;> [exact hD.1 k'; exact le_rfl]
        exact le_antisymm (le_of_not_gt hnotpos) hMnn
      have hpi0 : D.pi k = 0 := by
        have hle : D.pi k ≤ M (prof k) := by
          have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin r)))
            (f := fun k' => if prof k' = prof k then D.pi k' else 0)
            (fun k' _ => by split_ifs <;> [exact hD.1 k'; exact le_rfl]) (Finset.mem_univ k)
          simpa using hsingle
        exact le_antisymm (by linarith) (hD.1 k)
      rw [hf0 k hpi0]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hne : prof k ≠ α := fun heq => hmem (heq ▸ hα)
      simp [hne]
  have hD'_valid : D'.Valid := by
    refine ⟨fun j => le_of_lt (hmean_act (eqv j).val (eqv j).property).1, ?_,
      fun j => ⟨(hmean_act (eqv j).val (eqv j).property).2.1, (hmean_act (eqv j).val (eqv j).property).2.2.1⟩,
      fun j => ⟨(hmean_act (eqv j).val (eqv j).property).2.1, (hmean_act (eqv j).val (eqv j).property).2.2.1⟩, ?_⟩
    · dsimp [D']
      rw [Fintype.sum_equiv eqv (fun j => M (eqv j).val) (fun x : { α // α ∈ Spos } => M x.val) (fun _ => rfl),
        Finset.sum_coe_sort Spos M]
      exact (hsum_Spos D.pi (fun _ h => h)).trans hD.2.1
    · intro j1 j2 heq
      dsimp [D'] at heq
      have hval_eq : (eqv j1).val = (eqv j2).val := by
        funext i
        have h1 := (hmean_act (eqv j1).val (eqv j1).property).2.2.2 i
        have h2 := (hmean_act (eqv j2).val (eqv j2).property).2.2.2 i
        rw [← h1, heq, h2]
      exact eqv.injective (Subtype.ext hval_eq)
  have hD'_ece : ece1 D' = 0 := by
    unfold ece1; dsimp [D']; simp
  have hD'_mean : outcomeMean D' = outcomeMean D := by
    unfold outcomeMean; dsimp [D']
    have hterm : ∀ j : Fin Spos.card,
        M (eqv j).val * (Psum (eqv j).val / M (eqv j).val) = Qsum (eqv j).val := by
      intro j
      rw [mul_div_cancel₀ _ (ne_of_gt (hmean_act (eqv j).val (eqv j).property).1), hQ_eq_P]
    rw [Finset.sum_congr rfl fun j _ => hterm j,
      Fintype.sum_equiv eqv (fun j => Qsum (eqv j).val) (fun x : { α // α ∈ Spos } => Qsum x.val) (fun _ => rfl),
      Finset.sum_coe_sort Spos Qsum]
    exact hsum_Spos (fun k => D.pi k * D.q k) (fun k h => by rw [h, zero_mul])
  refine ⟨hjoint_zero, Spos.card, D', hD'_valid, hD'_ece, hD'_mean, fun α => ?_⟩
  have hrhs : (∑ k : Fin r, if (∀ i, act i (D.p k) = α i) then D.pi k else 0) = M α :=
    Finset.sum_congr rfl fun k _ => by by_cases h : prof k = α <;> simp only [← hprof_eq, h, ↓reduceIte]
  rw [hrhs]
  by_cases hα : α ∈ Spos
  · let j0 : Fin Spos.card := eqv.symm ⟨α, hα⟩
    rw [Finset.sum_eq_single j0]
    · have hact : ∀ i, act i (D'.p j0) = α i := by
        intro i; dsimp [D']
        have h1 := (hmean_act (eqv j0).val (eqv j0).property).2.2.2 i
        have h2 : (eqv j0).val = α := by dsimp [j0]; simp
        rw [h1, h2]
      simp only [hact, implies_true, ↓reduceIte, D']
      have h2 : (eqv j0).val = α := by dsimp [j0]; simp
      rw [h2]
    · intro j _ hne
      have hnot : ¬ ∀ i, act i (D'.p j) = α i := by
        intro hall
        have hval : (eqv j).val = α := by
          funext i
          rw [← (hmean_act (eqv j).val (eqv j).property).2.2.2 i]
          exact hall i
        apply hne
        exact eqv.injective (Subtype.ext (by
          have h2 : (eqv j0).val = α := by dsimp [j0]; simp
          rw [hval, h2]))
      simp only [hnot, ↓reduceIte]
    · simp
  · have hlhs : (∑ k' : Fin Spos.card, if (∀ i, act i (D'.p k') = α i) then D'.pi k' else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ ∀ i, act i (D'.p j) = α i := by
        intro hall
        have hval : (eqv j).val = α := by
          funext i
          rw [← (hmean_act (eqv j).val (eqv j).property).2.2.2 i]
          exact hall i
        exact hα (hval ▸ (eqv j).property)
      simp only [hnot, ↓reduceIte]
    rw [hlhs]
    symm
    by_cases himg : α ∈ Finset.univ.image prof
    · have hnotpos : ¬ (0 < M α) := fun hpos => hα (Finset.mem_filter.mpr ⟨himg, hpos⟩)
      have hMnn : 0 ≤ M α :=
        Finset.sum_nonneg fun k _ => by split_ifs <;> [exact hD.1 k; exact le_rfl]
      exact le_antisymm (le_of_not_gt hnotpos) hMnn
    · refine Finset.sum_eq_zero fun k _ => ?_
      have hne : prof k ≠ α := fun heq => himg (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, heq⟩)
      simp [hne]

/-! ### 4. Main Theorem 2(b-ii): Sharp Universal `N = 2, d = 2` Breakdown at `DecCE = 0` -/

/-- Any perfectly calibrated (`p_1 = q = p_2`) correlated 2D predictor has `mass01 = 0`. -/
theorem corrPred2D_perfect_cal_zero {r : ℕ} {τ1 τ2 θbar : ℝ} (h12 : τ1 < τ2)
    (P : CorrPred2D r) (hV : P.ValidClosed τ1 τ2 θbar)
    (hcal : ∀ k, P.p1 k = P.q k ∧ P.p2 k = P.q k) : P.mass01 = 0 := by
  unfold CorrPred2D.mass01
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : P.a1 k = false ∧ P.a2 k = true
  · exfalso
    have h1 := (hV.2.2.2.2.2.2.1 k).1 h.1
    have h2 := (hV.2.2.2.2.2.2.2 k).2 h.2
    linarith [(hcal k).1, (hcal k).2]
  · simp [h]

private theorem cell_pos_exists {r : ℕ} (P : CorrPred2D r) (b1 b2 : Bool)
    (hpos : 0 < ∑ k : Fin r, if P.a1 k = b1 ∧ P.a2 k = b2 then P.pi k else 0) :
    ∃ k : Fin r, P.a1 k = b1 ∧ P.a2 k = b2 ∧ 0 < P.pi k := by
  by_contra hnone; push Not at hnone
  have hle : (∑ k : Fin r, if P.a1 k = b1 ∧ P.a2 k = b2 then P.pi k else 0) ≤ 0 :=
    Finset.sum_nonpos fun k _ => by split_ifs with h; exact hnone k h.1 h.2; exact le_rfl
  linarith

private theorem cell_eq_of_slack_zero {r : ℕ} (P : CorrPred2D r) (b1 b2 : Bool)
    (g : Fin r → ℝ) (B : ℝ)
    (hnn : ∀ k : Fin r, P.a1 k = b1 ∧ P.a2 k = b2 → 0 ≤ P.pi k * g k)
    (hsum : (∑ k : Fin r, if P.a1 k = b1 ∧ P.a2 k = b2 then P.pi k * g k else 0) = 0)
    (k : Fin r) (ha1 : P.a1 k = b1) (ha2 : P.a2 k = b2) (hpi : 0 < P.pi k)
    (hB : g k = 0 → B = 0) : B = 0 := by
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
    split_ifs with h; exact hnn j h; exact le_rfl).mp hsum k (Finset.mem_univ k)
  simp only [ha1, ha2, and_self, ↓reduceIte] at h0
  exact hB ((mul_eq_zero.mp h0).resolve_left (ne_of_gt hpi))

private theorem cell_slack_zero_sub {r : ℕ} (P : CorrPred2D r) (b1 b2 : Bool)
    (g : Fin r → ℝ) (B : ℝ)
    (h0 : B * (∑ k : Fin r, if P.a1 k = b1 ∧ P.a2 k = b2 then P.pi k else 0) -
      (∑ k : Fin r, if P.a1 k = b1 ∧ P.a2 k = b2 then P.pi k * g k else 0) = 0)
    (hB : ∀ k : Fin r, P.a1 k = b1 ∧ P.a2 k = b2 → g k ≤ B)
    (hpi_nn : ∀ k : Fin r, 0 ≤ P.pi k)
    (k : Fin r) (ha1 : P.a1 k = b1) (ha2 : P.a2 k = b2) (hpi : 0 < P.pi k) :
    g k = B := by
  have hsum : (∑ j : Fin r, if P.a1 j = b1 ∧ P.a2 j = b2 then P.pi j * (B - g j) else 0) = 0 := by
    have heq : (∑ j : Fin r, if P.a1 j = b1 ∧ P.a2 j = b2 then P.pi j * (B - g j) else 0) =
        B * (∑ j : Fin r, if P.a1 j = b1 ∧ P.a2 j = b2 then P.pi j else 0) -
        (∑ j : Fin r, if P.a1 j = b1 ∧ P.a2 j = b2 then P.pi j * g j else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [heq, h0]
  have := cell_eq_of_slack_zero P b1 b2 (fun j => B - g j) (g k - B)
    (fun j h => mul_nonneg (hpi_nn j) (sub_nonneg.mpr (hB j h))) hsum k ha1 ha2 hpi
    (fun h => by linarith)
  linarith

private theorem cell_slack_zero_ge {r : ℕ} (P : CorrPred2D r) (b1 b2 : Bool)
    (g : Fin r → ℝ) (B : ℝ)
    (h0 : (∑ k : Fin r, if P.a1 k = b1 ∧ P.a2 k = b2 then P.pi k * g k else 0) -
      B * (∑ k : Fin r, if P.a1 k = b1 ∧ P.a2 k = b2 then P.pi k else 0) = 0)
    (hB : ∀ k : Fin r, P.a1 k = b1 ∧ P.a2 k = b2 → B ≤ g k)
    (hpi_nn : ∀ k : Fin r, 0 ≤ P.pi k)
    (k : Fin r) (ha1 : P.a1 k = b1) (ha2 : P.a2 k = b2) (hpi : 0 < P.pi k) :
    g k = B := by
  have hsum : (∑ j : Fin r, if P.a1 j = b1 ∧ P.a2 j = b2 then P.pi j * (g j - B) else 0) = 0 := by
    have heq : (∑ j : Fin r, if P.a1 j = b1 ∧ P.a2 j = b2 then P.pi j * (g j - B) else 0) =
        (∑ j : Fin r, if P.a1 j = b1 ∧ P.a2 j = b2 then P.pi j * g j else 0) -
        B * (∑ j : Fin r, if P.a1 j = b1 ∧ P.a2 j = b2 then P.pi j else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [heq, h0]
  have := cell_eq_of_slack_zero P b1 b2 (fun j => g j - B) (g k - B)
    (fun j h => mul_nonneg (hpi_nn j) (sub_nonneg.mpr (hB j h))) hsum k ha1 ha2 hpi id
  linarith

private theorem corrPred2D_slack_contradiction {r : ℕ} {τ1 τ2 θbar : ℝ}
    (P : CorrPred2D r) (hV : P.ValidClosed τ1 τ2 θbar)
    (hunmed : ∀ k1 k2 : Fin r, 0 < P.pi k1 → 0 < P.pi k2 →
      P.p1 k1 = P.p1 k2 → P.p2 k1 = P.p2 k2 → P.a1 k1 = P.a1 k2 ∧ P.a2 k1 = P.a2 k2)
    (hpos01 : 0 < ∑ k : Fin r, if P.a1 k = false ∧ P.a2 k = true then P.pi k else 0)
    (hpos10 : 0 < ∑ k : Fin r, if P.a1 k = true ∧ P.a2 k = false then P.pi k else 0)
    (hs3 : τ1 * (∑ k : Fin r, if P.a1 k = false ∧ P.a2 k = true then P.pi k else 0) -
      (∑ k : Fin r, if P.a1 k = false ∧ P.a2 k = true then P.pi k * P.p1 k else 0) = 0)
    (hs4 : (∑ k : Fin r, if P.a1 k = false ∧ P.a2 k = true then P.pi k * P.p2 k else 0) -
      τ2 * (∑ k : Fin r, if P.a1 k = false ∧ P.a2 k = true then P.pi k else 0) = 0)
    (hs5 : (∑ k : Fin r, if P.a1 k = true ∧ P.a2 k = false then P.pi k * P.p1 k else 0) -
      τ1 * (∑ k : Fin r, if P.a1 k = true ∧ P.a2 k = false then P.pi k else 0) = 0)
    (hs6 : τ2 * (∑ k : Fin r, if P.a1 k = true ∧ P.a2 k = false then P.pi k else 0) -
      (∑ k : Fin r, if P.a1 k = true ∧ P.a2 k = false then P.pi k * P.p2 k else 0) = 0) :
    False := by
  rcases cell_pos_exists P false true hpos01 with ⟨k1, h1a, h1b, hpi1⟩
  rcases cell_pos_exists P true false hpos10 with ⟨k2, h2a, h2b, hpi2⟩
  have hp1_k1 := cell_slack_zero_sub P false true P.p1 τ1 hs3
    (fun k h => (hV.2.2.2.2.2.2.1 k).1 h.1) hV.1 k1 h1a h1b hpi1
  have hp2_k1 := cell_slack_zero_ge P false true P.p2 τ2 hs4
    (fun k h => (hV.2.2.2.2.2.2.2 k).2 h.2) hV.1 k1 h1a h1b hpi1
  have hp1_k2 := cell_slack_zero_ge P true false P.p1 τ1 hs5
    (fun k h => (hV.2.2.2.2.2.2.1 k).2 h.1) hV.1 k2 h2a h2b hpi2
  have hp2_k2 := cell_slack_zero_sub P true false P.p2 τ2 hs6
    (fun k h => (hV.2.2.2.2.2.2.2 k).1 h.2) hV.1 k2 h2a h2b hpi2
  have hsame := hunmed k1 k2 hpi1 hpi2 (hp1_k1.trans hp1_k2.symm) (hp2_k1.trans hp2_k2.symm)
  rw [h1a, h2a] at hsame; exact Bool.false_ne_true hsame.1

/-- Exact 7-term polynomial dual upper bounds on `P.mass01` for every finite-support
closed-cell `DecCE = 0` predictor `P : CorrPred2D r`. -/
theorem corrPred2D_dual_bounds {r : ℕ} {τ1 τ2 θbar : ℝ}
    (hτ1 : 0 < τ1) (h12 : τ1 < τ2) (hτ2 : τ2 < 1)
    (P : CorrPred2D r) (hV : P.ValidClosed τ1 τ2 θbar) (hdec : P.IsDecCalZero) :
    P.mass01 * ((1 - τ1) * (τ1 + τ2)) ≤ τ1 * (1 - θbar) ∧
    P.mass01 * (τ2 * (2 - τ1 - τ2)) ≤ (1 - τ2) * θbar ∧
    ((∀ k1 k2 : Fin r, 0 < P.pi k1 → 0 < P.pi k2 →
        P.p1 k1 = P.p1 k2 → P.p2 k1 = P.p2 k2 → P.a1 k1 = P.a1 k2 ∧ P.a2 k1 = P.a2 k2) →
      0 < P.mass01 →
      P.mass01 * ((1 - τ1) * (τ1 + τ2)) < τ1 * (1 - θbar) ∧
      P.mass01 * (τ2 * (2 - τ1 - τ2)) < (1 - τ2) * θbar) := by
  let cell (b1 b2 : Bool) (f : Fin r → ℝ) : ℝ :=
    ∑ k : Fin r, if P.a1 k = b1 ∧ P.a2 k = b2 then f k else 0
  have hpart4 : ∀ f : Fin r → ℝ,
      cell false false f + cell false true f + cell true false f + cell true true f = ∑ k : Fin r, f k := by
    intro f; dsimp [cell]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by cases P.a1 k <;> cases P.a2 k <;> simp
  have hpart_a1 : ∀ (b1 : Bool) (f : Fin r → ℝ),
      cell b1 false f + cell b1 true f = ∑ k : Fin r, if P.a1 k = b1 then f k else 0 := by
    intro b1 f; dsimp [cell]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by cases P.a1 k <;> cases P.a2 k <;> cases b1 <;> simp
  have hpart_a2 : ∀ (b2 : Bool) (f : Fin r → ℝ),
      cell false b2 f + cell true b2 f = ∑ k : Fin r, if P.a2 k = b2 then f k else 0 := by
    intro b2 f; dsimp [cell]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by cases P.a1 k <;> cases P.a2 k <;> cases b2 <;> simp
  set pi00 := cell false false P.pi
  set pi01 := cell false true P.pi
  set pi10 := cell true false P.pi
  set pi11 := cell true true P.pi
  set Q00 := cell false false (fun k => P.pi k * P.q k)
  set Q01 := cell false true (fun k => P.pi k * P.q k)
  set Q10 := cell true false (fun k => P.pi k * P.q k)
  set Q11 := cell true true (fun k => P.pi k * P.q k)
  set P1_00 := cell false false (fun k => P.pi k * P.p1 k)
  set P1_01 := cell false true (fun k => P.pi k * P.p1 k)
  set P1_10 := cell true false (fun k => P.pi k * P.p1 k)
  set P1_11 := cell true true (fun k => P.pi k * P.p1 k)
  set P2_00 := cell false false (fun k => P.pi k * P.p2 k)
  set P2_01 := cell false true (fun k => P.pi k * P.p2 k)
  set P2_10 := cell true false (fun k => P.pi k * P.p2 k)
  set P2_11 := cell true true (fun k => P.pi k * P.p2 k)
  have hmass : P.mass01 = pi01 := rfl
  have hsum_pi : pi00 + pi01 + pi10 + pi11 = 1 := (hpart4 P.pi).trans hV.2.1
  have hsum_Q : Q00 + Q01 + Q10 + Q11 = θbar := (hpart4 (fun k => P.pi k * P.q k)).trans hV.2.2.2.2.2.1
  have hcell_sub : ∀ (b1 b2 : Bool) (g : Fin r → ℝ),
      cell b1 b2 (fun k => P.pi k * (P.q k - g k)) =
        cell b1 b2 (fun k => P.pi k * P.q k) - cell b1 b2 (fun k => P.pi k * g k) := by
    intro b1 b2 g; dsimp [cell]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  set c1 := Q00 - P1_00
  set c2 := Q00 - P2_00
  have hE1_01 : Q01 - P1_01 = -c1 := by
    have h := hdec.1 false
    rw [← hpart_a1 false, hcell_sub, hcell_sub] at h; linarith
  have hE1_10 : Q10 - P1_10 = -c1 := by
    have h := hdec.2.2.1 false
    rw [← hpart_a2 false, hcell_sub, hcell_sub] at h; linarith
  have hE1_11 : Q11 - P1_11 = c1 := by
    have h := hdec.1 true
    rw [← hpart_a1 true, hcell_sub, hcell_sub] at h; linarith
  have hE2_01 : Q01 - P2_01 = -c2 := by
    have h := hdec.2.1 false
    rw [← hpart_a1 false, hcell_sub, hcell_sub] at h; linarith
  have hE2_10 : Q10 - P2_10 = -c2 := by
    have h := hdec.2.2.2 false
    rw [← hpart_a2 false, hcell_sub, hcell_sub] at h; linarith
  have hE2_11 : Q11 - P2_11 = c2 := by
    have h := hdec.2.1 true
    rw [← hpart_a1 true, hcell_sub, hcell_sub] at h; linarith
  -- 8 cell inequalities directly from ValidClosed
  have hcell_le : ∀ (b1 b2 : Bool) (g : Fin r → ℝ) (B : ℝ),
      (∀ k, P.a1 k = b1 ∧ P.a2 k = b2 → g k ≤ B) →
      cell b1 b2 (fun k => P.pi k * g k) ≤ B * cell b1 b2 P.pi := by
    intro b1 b2 g B hB; dsimp [cell]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : P.a1 k = b1 ∧ P.a2 k = b2
    · simp only [h.1, h.2, and_self, ↓reduceIte]; nlinarith [hV.1 k, hB k h]
    · simp [h]
  have hcell_ge : ∀ (b1 b2 : Bool) (g : Fin r → ℝ) (B : ℝ),
      (∀ k, P.a1 k = b1 ∧ P.a2 k = b2 → B ≤ g k) →
      B * cell b1 b2 P.pi ≤ cell b1 b2 (fun k => P.pi k * g k) := by
    intro b1 b2 g B hB; dsimp [cell]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : P.a1 k = b1 ∧ P.a2 k = b2
    · simp only [h.1, h.2, and_self, ↓reduceIte]; nlinarith [hV.1 k, hB k h]
    · simp [h]
  have hs1 : 0 ≤ τ1 * pi00 - P1_00 :=
    sub_nonneg.mpr (hcell_le false false P.p1 τ1 fun k h => (hV.2.2.2.2.2.2.1 k).1 h.1)
  have hs2 : 0 ≤ P2_00 := by
    have h := hcell_ge false false P.p2 0 fun k _ => (hV.2.2.2.1 k).1
    linarith
  have hs3 : 0 ≤ τ1 * pi01 - P1_01 :=
    sub_nonneg.mpr (hcell_le false true P.p1 τ1 fun k h => (hV.2.2.2.2.2.2.1 k).1 h.1)
  have hs4 : 0 ≤ P2_01 - τ2 * pi01 :=
    sub_nonneg.mpr (hcell_ge false true P.p2 τ2 fun k h => (hV.2.2.2.2.2.2.2 k).2 h.2)
  have hs5 : 0 ≤ P1_10 - τ1 * pi10 :=
    sub_nonneg.mpr (hcell_ge true false P.p1 τ1 fun k h => (hV.2.2.2.2.2.2.1 k).2 h.1)
  have hs6 : 0 ≤ τ2 * pi10 - P2_10 :=
    sub_nonneg.mpr (hcell_le true false P.p2 τ2 fun k h => (hV.2.2.2.2.2.2.2 k).1 h.2)
  have hs7 : 0 ≤ pi11 - P1_11 := by
    have h := hcell_le true true P.p1 1 fun k _ => (hV.2.2.1 k).2
    linarith
  have hs8 : 0 ≤ P2_11 - τ2 * pi11 :=
    sub_nonneg.mpr (hcell_ge true true P.p2 τ2 fun k h => (hV.2.2.2.2.2.2.2 k).2 h.2)
  have hP1 : P1_00 = Q00 - c1 ∧ P1_01 = Q01 + c1 ∧ P1_10 = Q10 + c1 ∧ P1_11 = Q11 - c1 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hP2 : P2_00 = Q00 - c2 ∧ P2_01 = Q01 + c2 ∧ P2_10 = Q10 + c2 ∧ P2_11 = Q11 - c2 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- Two exact 7-term division-free polynomial dual identities
  have h1m : 1 - θbar = (pi00 - Q00) + (pi01 - Q01) + (pi10 - Q10) + (pi11 - Q11) := by linarith
  have hdual1 : (τ2 - τ1) * (τ1 * (1 - θbar) - pi01 * ((1 - τ1) * (τ1 + τ2))) =
      (τ2 - τ1) * (τ1 * pi00 - P1_00) +
      ((1 - τ1) * (τ2 - τ1)) * P2_00 +
      (τ2 - τ1 ^ 2) * (τ1 * pi01 - P1_01) +
      (τ2 * (1 - τ1)) * (P2_01 - τ2 * pi01) +
      (τ1 * (1 - τ2)) * (P1_10 - τ1 * pi10) +
      (τ1 * (1 - τ1)) * (τ2 * pi10 - P2_10) +
      (τ1 * (τ2 - τ1)) * (pi11 - P1_11) := by
    rw [h1m, hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2,
      hP2.1, hP2.2.1, hP2.2.2.1]
    ring
  have hdual2 : (τ2 - τ1) * ((1 - τ2) * θbar - pi01 * (τ2 * (2 - τ1 - τ2))) =
      ((1 - τ2) * (τ2 - τ1)) * P2_00 +
      (τ2 * (1 - τ1)) * (τ1 * pi01 - P1_01) +
      (2 * τ2 - τ1 - τ2 ^ 2) * (P2_01 - τ2 * pi01) +
      (τ2 * (1 - τ2)) * (P1_10 - τ1 * pi10) +
      (τ1 * (1 - τ2)) * (τ2 * pi10 - P2_10) +
      (τ2 * (τ2 - τ1)) * (pi11 - P1_11) +
      (τ2 - τ1) * (P2_11 - τ2 * pi11) := by
    rw [← hsum_Q, hP1.2.1, hP1.2.2.1, hP1.2.2.2,
      hP2.1, hP2.2.1, hP2.2.2.1, hP2.2.2.2]
    ring
  have hw1 : 0 ≤ τ2 - τ1 := by linarith
  have hw2 : 0 ≤ (1 - τ1) * (τ2 - τ1) := mul_nonneg (by linarith) (by linarith)
  have hw3 : 0 ≤ τ2 - τ1 ^ 2 := by
    have h1 : 0 ≤ τ1 * (1 - τ1) := mul_nonneg (le_of_lt hτ1) (by linarith)
    linarith [show τ2 - τ1 ^ 2 = (τ2 - τ1) + τ1 * (1 - τ1) by ring]
  have hw4 : 0 ≤ τ2 * (1 - τ1) := mul_nonneg (by linarith) (by linarith)
  have hw5 : 0 ≤ τ1 * (1 - τ2) := mul_nonneg (by linarith) (by linarith)
  have hw6 : 0 ≤ τ1 * (1 - τ1) := mul_nonneg (by linarith) (by linarith)
  have hw7 : 0 ≤ τ1 * (τ2 - τ1) := mul_nonneg (by linarith) (by linarith)
  have hu1 : 0 ≤ (1 - τ2) * (τ2 - τ1) := mul_nonneg (by linarith) (by linarith)
  have hu3 : 0 ≤ 2 * τ2 - τ1 - τ2 ^ 2 := by
    have h1 : 0 ≤ τ2 * (1 - τ2) := mul_nonneg (by linarith) (by linarith)
    linarith [show 2 * τ2 - τ1 - τ2 ^ 2 = (τ2 - τ1) + τ2 * (1 - τ2) by ring]
  have hu4 : 0 ≤ τ2 * (1 - τ2) := mul_nonneg (by linarith) (by linarith)
  have hu6 : 0 ≤ τ2 * (τ2 - τ1) := mul_nonneg (by linarith) (by linarith)
  have hnn1 : 0 ≤ (τ2 - τ1) * (τ1 * (1 - θbar) - pi01 * ((1 - τ1) * (τ1 + τ2))) := by
    rw [hdual1]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg hw1 hs1) (mul_nonneg hw2 hs2)) (mul_nonneg hw3 hs3)) (mul_nonneg hw4 hs4))
      (mul_nonneg hw5 hs5)) (mul_nonneg hw6 hs6)) (mul_nonneg hw7 hs7)
  have hnn2 : 0 ≤ (τ2 - τ1) * ((1 - τ2) * θbar - pi01 * (τ2 * (2 - τ1 - τ2))) := by
    rw [hdual2]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg hu1 hs2) (mul_nonneg hw4 hs3)) (mul_nonneg hu3 hs4)) (mul_nonneg hu4 hs5))
      (mul_nonneg hw5 hs6)) (mul_nonneg hu6 hs7)) (mul_nonneg hw1 hs8)
  have hpos_gap : 0 < τ2 - τ1 := by linarith
  have hb1 : 0 ≤ τ1 * (1 - θbar) - pi01 * ((1 - τ1) * (τ1 + τ2)) :=
    nonneg_of_mul_nonneg_right hnn1 hpos_gap
  have hb2 : 0 ≤ (1 - τ2) * θbar - pi01 * (τ2 * (2 - τ1 - τ2)) :=
    nonneg_of_mul_nonneg_right hnn2 hpos_gap
  rw [hmass]
  refine ⟨sub_nonneg.mp hb1, sub_nonneg.mp hb2, fun hunmed hpos01 => ?_⟩
  have hw3_pos : 0 < τ2 - τ1 ^ 2 := by
    have h1 : 0 < τ1 * (1 - τ1) := mul_pos hτ1 (by linarith)
    linarith [show τ2 - τ1 ^ 2 = (τ2 - τ1) + τ1 * (1 - τ1) by ring]
  have hw4_pos : 0 < τ2 * (1 - τ1) := mul_pos (by linarith) (by linarith)
  have hw5_pos : 0 < τ1 * (1 - τ2) := mul_pos hτ1 (by linarith)
  have hw6_pos : 0 < τ1 * (1 - τ1) := mul_pos hτ1 (by linarith)
  have hu3_pos : 0 < 2 * τ2 - τ1 - τ2 ^ 2 := by
    have h1 : 0 < τ2 * (1 - τ2) := mul_pos (by linarith) (by linarith)
    linarith [show 2 * τ2 - τ1 - τ2 ^ 2 = (τ2 - τ1) + τ2 * (1 - τ2) by ring]
  have hu4_pos : 0 < τ2 * (1 - τ2) := mul_pos (by linarith) (by linarith)
  have hcontra : τ1 * pi01 - P1_01 = 0 → P2_01 - τ2 * pi01 = 0 →
      P1_10 - τ1 * pi10 = 0 → τ2 * pi10 - P2_10 = 0 → False := by
    intro hs3_0 hs4_0 hs5_0 hs6_0
    have hpi10_eq : pi10 = pi01 := by
      have h1 : (τ2 - τ1) * pi01 = c2 - c1 := by linarith [hP1.2.1, hP2.2.1]
      have h2 : (τ2 - τ1) * pi10 = c2 - c1 := by linarith [hP1.2.2.1, hP2.2.2.1]
      have hmul : (τ2 - τ1) * (pi10 - pi01) = 0 := by linarith
      have hsub := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos_gap)
      linarith
    have hpos10 : 0 < pi10 := hpi10_eq ▸ hpos01
    exact corrPred2D_slack_contradiction P hV hunmed hpos01 hpos10
      hs3_0 hs4_0 hs5_0 hs6_0
  refine ⟨lt_of_le_of_ne (sub_nonneg.mp hb1) fun heq => ?_,
    lt_of_le_of_ne (sub_nonneg.mp hb2) fun heq => ?_⟩
  · have hz : (τ2 - τ1) * (τ1 * (1 - θbar) - pi01 * ((1 - τ1) * (τ1 + τ2))) = 0 := by rw [heq]; ring
    rw [hdual1] at hz
    have ht1 := mul_nonneg hw1 hs1; have ht2 := mul_nonneg hw2 hs2
    have ht3 := mul_nonneg hw3 hs3; have ht4 := mul_nonneg hw4 hs4
    have ht5 := mul_nonneg hw5 hs5; have ht6 := mul_nonneg hw6 hs6
    have ht7 := mul_nonneg hw7 hs7
    exact hcontra
      ((mul_eq_zero.mp (by linarith only [hz, ht1, ht2, ht3, ht4, ht5, ht6, ht7])).resolve_left (ne_of_gt hw3_pos))
      ((mul_eq_zero.mp (by linarith only [hz, ht1, ht2, ht3, ht4, ht5, ht6, ht7])).resolve_left (ne_of_gt hw4_pos))
      ((mul_eq_zero.mp (by linarith only [hz, ht1, ht2, ht3, ht4, ht5, ht6, ht7])).resolve_left (ne_of_gt hw5_pos))
      ((mul_eq_zero.mp (by linarith only [hz, ht1, ht2, ht3, ht4, ht5, ht6, ht7])).resolve_left (ne_of_gt hw6_pos))
  · have hz : (τ2 - τ1) * ((1 - τ2) * θbar - pi01 * (τ2 * (2 - τ1 - τ2))) = 0 := by rw [heq]; ring
    rw [hdual2] at hz
    have ht1 := mul_nonneg hu1 hs2; have ht2 := mul_nonneg hw4 hs3
    have ht3 := mul_nonneg hu3 hs4; have ht4 := mul_nonneg hu4 hs5
    have ht5 := mul_nonneg hw5 hs6; have ht6 := mul_nonneg hu6 hs7
    have ht7 := mul_nonneg hw1 hs8
    exact hcontra
      ((mul_eq_zero.mp (by linarith only [hz, ht1, ht2, ht3, ht4, ht5, ht6, ht7])).resolve_left (ne_of_gt hw4_pos))
      ((mul_eq_zero.mp (by linarith only [hz, ht1, ht2, ht3, ht4, ht5, ht6, ht7])).resolve_left (ne_of_gt hu3_pos))
      ((mul_eq_zero.mp (by linarith only [hz, ht1, ht2, ht3, ht4, ht5, ht6, ht7])).resolve_left (ne_of_gt hu4_pos))
      ((mul_eq_zero.mp (by linarith only [hz, ht1, ht2, ht3, ht4, ht5, ht6, ht7])).resolve_left (ne_of_gt hw5_pos))

/-- Canonical 4-cell constructor from positive cell masses `π`, outcome masses `Q`, and
checkerboard offsets `(c1, c2)` — automatically discharges `IsDecCalZero` and `mass01`. -/
noncomputable def mkCellPred2D (π00 π01 π10 π11 Q00 Q01 Q10 Q11 c1 c2 : ℝ) : CorrPred2D 4 where
  pi := ![π00, π01, π10, π11]
  p1 := ![(Q00 - c1) / π00, (Q01 + c1) / π01, (Q10 + c1) / π10, (Q11 - c1) / π11]
  p2 := ![(Q00 - c2) / π00, (Q01 + c2) / π01, (Q10 + c2) / π10, (Q11 - c2) / π11]
  q := ![Q00 / π00, Q01 / π01, Q10 / π10, Q11 / π11]
  a1 := ![false, false, true, true]
  a2 := ![false, true, false, true]

theorem mkCellPred2D_core {π00 π01 π10 π11 Q00 Q01 Q10 Q11 c1 c2 : ℝ}
    (h00 : 0 < π00) (h01 : 0 < π01) (h10 : 0 < π10) (h11 : 0 < π11) :
    let P := mkCellPred2D π00 π01 π10 π11 Q00 Q01 Q10 Q11 c1 c2
    P.IsDecCalZero ∧ P.mass01 = π01 ∧
    (∑ k : Fin 4, P.pi k = π00 + π01 + π10 + π11) ∧
    (∑ k : Fin 4, P.pi k * P.q k = Q00 + Q01 + Q10 + Q11) := by
  dsimp only
  set P := mkCellPred2D π00 π01 π10 π11 Q00 Q01 Q10 Q11 c1 c2
  have hdec : P.IsDecCalZero := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro b <;> cases b <;>
      simp [P, mkCellPred2D, Fin.sum_univ_four] <;>
      field_simp [ne_of_gt h00, ne_of_gt h01, ne_of_gt h10, ne_of_gt h11] <;> ring
  refine ⟨hdec, ?_, ?_, ?_⟩
  · simp [CorrPred2D.mass01, P, mkCellPred2D, Fin.sum_univ_four]
  · simp [P, mkCellPred2D, Fin.sum_univ_four]
  · simp [P, mkCellPred2D, Fin.sum_univ_four]
    field_simp [ne_of_gt h00, ne_of_gt h01, ne_of_gt h10, ne_of_gt h11]

/-- Exact closed-cell 4-signal primal witness attaining `piStar` on both branches. -/
theorem corrPred2D_closed_primal {τ1 τ2 θbar : ℝ}
    (hτ1 : 0 < τ1) (h12 : τ1 < τ2) (hτ2 : τ2 < 1) (hθ0 : 0 < θbar) (hθ1 : θbar < 1) :
    let piStar := min (τ1 * (1 - θbar) / ((1 - τ1) * (τ1 + τ2)))
      ((1 - τ2) * θbar / (τ2 * (2 - τ1 - τ2)))
    0 < piStar ∧
    ∃ P : CorrPred2D 4, P.ValidClosed τ1 τ2 θbar ∧ P.IsDecCalZero ∧ P.mass01 = piStar ∧
      P.a1 = ![false, false, true, true] ∧ P.a2 = ![false, true, false, true] := by
  dsimp only
  set B1 := τ1 * (1 - θbar) / ((1 - τ1) * (τ1 + τ2))
  set B2 := (1 - τ2) * θbar / (τ2 * (2 - τ1 - τ2))
  have hτ2_pos : 0 < τ2 := by linarith
  have h1mτ1 : 0 < 1 - τ1 := by linarith
  have h1mτ2 : 0 < 1 - τ2 := by linarith
  have hsum_τ : 0 < τ1 + τ2 := by linarith
  have h2m_τ : 0 < 2 - τ1 - τ2 := by linarith
  have hden1 : 0 < (1 - τ1) * (τ1 + τ2) := mul_pos h1mτ1 hsum_τ
  have hden2 : 0 < τ2 * (2 - τ1 - τ2) := mul_pos hτ2_pos h2m_τ
  have hB1_pos : 0 < B1 := div_pos (mul_pos hτ1 (by linarith)) hden1
  have hB2_pos : 0 < B2 := div_pos (mul_pos h1mτ2 hθ0) hden2
  refine ⟨lt_min hB1_pos hB2_pos, ?_⟩
  rcases le_total B1 B2 with hle | hle
  · -- Branch 1: piStar = B1
    rw [min_eq_left hle]
    have hcross : τ1 * (1 - θbar) * (τ2 * (2 - τ1 - τ2)) ≤
        (1 - τ2) * θbar * ((1 - τ1) * (τ1 + τ2)) :=
      (div_le_div_iff₀ hden1 hden2).mp hle
    have hθ_gt_τ1 : τ1 < θbar := by
      by_contra hnot
      have hθle : θbar ≤ τ1 := le_of_not_gt hnot
      have hcoef : 0 < (1 - τ2) * (1 - τ1) * (τ1 + τ2) + τ1 * τ2 * (2 - τ1 - τ2) :=
        add_pos (mul_pos (mul_pos h1mτ2 h1mτ1) hsum_τ) (mul_pos (mul_pos hτ1 hτ2_pos) h2m_τ)
      have hrem : 0 < τ1 * (1 - τ1) * (τ2 - τ1) := mul_pos (mul_pos hτ1 h1mτ1) (by linarith)
      have hdiff_id : (1 - τ2) * θbar * ((1 - τ1) * (τ1 + τ2)) -
          τ1 * (1 - θbar) * (τ2 * (2 - τ1 - τ2)) =
          (θbar - τ1) * ((1 - τ2) * (1 - τ1) * (τ1 + τ2) + τ1 * τ2 * (2 - τ1 - τ2)) -
          τ1 * (1 - τ1) * (τ2 - τ1) := by ring
      nlinarith
    let π00 : ℝ := (τ2 - τ1) / τ1 * B1
    let π01 : ℝ := B1
    let π10 : ℝ := B1
    let π11 : ℝ := (θbar - τ1) / (1 - τ1)
    let c1 : ℝ := -(τ2 - τ1) * B1
    let Q00 : ℝ := 0
    let Q01 : ℝ := τ2 * B1
    let Q10 : ℝ := τ2 * B1
    let Q11 : ℝ := π11 + c1
    have hπ00 : 0 < π00 := mul_pos (div_pos (by linarith) hτ1) hB1_pos
    have hπ01 : 0 < π01 := hB1_pos
    have hπ10 : 0 < π10 := hB1_pos
    have hπ11 : 0 < π11 := div_pos (by linarith) h1mτ1
    have hcore := mkCellPred2D_core (Q00 := Q00) (Q01 := Q01) (Q10 := Q10) (Q11 := Q11)
      (c1 := c1) (c2 := 0) hπ00 hπ01 hπ10 hπ11
    have hsum_pi : π00 + π01 + π10 + π11 = 1 := by
      dsimp [π00, π01, π10, π11, B1]
      field_simp [ne_of_gt hτ1, ne_of_gt h1mτ1, ne_of_gt hsum_τ]; ring
    have hsum_Q : Q00 + Q01 + Q10 + Q11 = θbar := by
      dsimp [Q00, Q01, Q10, Q11, π11, c1, B1]
      field_simp [ne_of_gt h1mτ1, ne_of_gt hsum_τ]; ring
    have hQ11_ge : τ2 * π11 ≤ Q11 := by
      have hid : Q11 - τ2 * π11 =
          ((1 - τ2) * θbar * ((1 - τ1) * (τ1 + τ2)) -
            τ1 * (1 - θbar) * (τ2 * (2 - τ1 - τ2))) / ((1 - τ1) * (τ1 + τ2)) := by
        dsimp [Q11, π11, c1, B1]
        field_simp [ne_of_gt h1mτ1, ne_of_gt hsum_τ]; ring
      exact sub_nonneg.mp (by rw [hid]; exact div_nonneg (by linarith) (le_of_lt hden1))
    have hQ11_le : Q11 ≤ π11 := by dsimp [Q11, c1]; nlinarith
    have hP1_00 : (Q00 - c1) / π00 = τ1 := by
      dsimp [Q00, c1, π00]; field_simp [ne_of_gt hτ1, ne_of_gt hB1_pos, show τ2 - τ1 ≠ 0 by linarith]; ring
    have hP1_01 : (Q01 + c1) / π01 = τ1 := by
      dsimp [Q01, c1, π01]; field_simp [ne_of_gt hB1_pos]; ring
    have hQ01_div : Q01 / π01 = τ2 := by
      dsimp [Q01, π01]; field_simp [ne_of_gt hB1_pos]
    have hQ10_div : Q10 / π10 = τ2 := by
      dsimp [Q10, π10]; field_simp [ne_of_gt hB1_pos]
    have hP1_11 : (Q11 - c1) / π11 = 1 := by
      dsimp [Q11]; field_simp [ne_of_gt hπ11]; ring
    refine ⟨mkCellPred2D π00 π01 π10 π11 Q00 Q01 Q10 Q11 c1 0, ?_, hcore.1, hcore.2.1, rfl, rfl⟩
    refine ⟨?_, hcore.2.2.1.trans hsum_pi, ?_, ?_, ?_, hcore.2.2.2.trans hsum_Q, ?_, ?_⟩
    · intro k; fin_cases k <;> simp [mkCellPred2D] <;> linarith
    · intro k; fin_cases k <;> simp [mkCellPred2D, hP1_00, hP1_01, hP1_11] <;> constructor <;> linarith
    · intro k; fin_cases k <;> simp [mkCellPred2D, Q00, hQ01_div, hQ10_div]
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨div_nonneg (by nlinarith) (le_of_lt hπ11), (div_le_one hπ11).mpr hQ11_le⟩
    · intro k; fin_cases k <;> simp [mkCellPred2D, Q00, hQ01_div, hQ10_div]
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨div_nonneg (by nlinarith) (le_of_lt hπ11), (div_le_one hπ11).mpr hQ11_le⟩
    · intro k; fin_cases k <;> simp [mkCellPred2D, hP1_00, hP1_01, hP1_11] <;> linarith
    · intro k; fin_cases k <;> simp [mkCellPred2D, Q00, hQ01_div, hQ10_div]
      · linarith
      · exact (le_div_iff₀ hπ11).mpr hQ11_ge
  · -- Branch 2: piStar = B2
    rw [min_eq_right hle]
    have hcross : (1 - τ2) * θbar * ((1 - τ1) * (τ1 + τ2)) ≤
        τ1 * (1 - θbar) * (τ2 * (2 - τ1 - τ2)) :=
      (div_le_div_iff₀ hden2 hden1).mp hle
    have hθ_lt_τ2 : θbar < τ2 := by
      by_contra hnot
      have hθge : τ2 ≤ θbar := le_of_not_gt hnot
      have hcoef : 0 < (1 - τ2) * (1 - τ1) * (τ1 + τ2) + τ1 * τ2 * (2 - τ1 - τ2) :=
        add_pos (mul_pos (mul_pos h1mτ2 h1mτ1) hsum_τ) (mul_pos (mul_pos hτ1 hτ2_pos) h2m_τ)
      have hrem : 0 < (1 - τ2) * τ2 * (τ2 - τ1) := mul_pos (mul_pos h1mτ2 hτ2_pos) (by linarith)
      have hdiff_id : (1 - τ2) * θbar * ((1 - τ1) * (τ1 + τ2)) -
          τ1 * (1 - θbar) * (τ2 * (2 - τ1 - τ2)) =
          (θbar - τ2) * ((1 - τ2) * (1 - τ1) * (τ1 + τ2) + τ1 * τ2 * (2 - τ1 - τ2)) +
          (1 - τ2) * τ2 * (τ2 - τ1) := by ring
      nlinarith
    let π00 : ℝ := (τ2 - θbar) / τ2
    let π01 : ℝ := B2
    let π10 : ℝ := B2
    let π11 : ℝ := (τ2 - τ1) / (1 - τ2) * B2
    let c1 : ℝ := -(τ2 - τ1) * B2
    let Q00 : ℝ := 0
    let Q01 : ℝ := τ2 * B2
    let Q10 : ℝ := τ2 * B2
    let Q11 : ℝ := τ2 * π11
    have hπ00 : 0 < π00 := div_pos (by linarith) hτ2_pos
    have hπ01 : 0 < π01 := hB2_pos
    have hπ10 : 0 < π10 := hB2_pos
    have hπ11 : 0 < π11 := mul_pos (div_pos (by linarith) h1mτ2) hB2_pos
    have hcore := mkCellPred2D_core (Q00 := Q00) (Q01 := Q01) (Q10 := Q10) (Q11 := Q11)
      (c1 := c1) (c2 := 0) hπ00 hπ01 hπ10 hπ11
    have hsum_pi : π00 + π01 + π10 + π11 = 1 := by
      dsimp [π00, π01, π10, π11, B2]
      field_simp [ne_of_gt hτ2_pos, ne_of_gt h1mτ2, ne_of_gt h2m_τ]; ring
    have hsum_Q : Q00 + Q01 + Q10 + Q11 = θbar := by
      dsimp [Q00, Q01, Q10, Q11, π11, B2]
      field_simp [ne_of_gt hτ2_pos, ne_of_gt h1mτ2, ne_of_gt h2m_τ]; ring
    have hP1_00_le : Q00 - c1 ≤ τ1 * π00 := by
      have hid : τ1 * π00 - (Q00 - c1) =
          (τ1 * (1 - θbar) * (τ2 * (2 - τ1 - τ2)) -
            (1 - τ2) * θbar * ((1 - τ1) * (τ1 + τ2))) / (τ2 * (2 - τ1 - τ2)) := by
        dsimp [Q00, c1, π00, B2]
        field_simp [ne_of_gt hτ2_pos, ne_of_gt h2m_τ]; ring
      have hnn : 0 ≤ τ1 * π00 - (Q00 - c1) := by
        rw [hid]; exact div_nonneg (by linarith) (le_of_lt hden2)
      linarith
    have hP1_01 : (Q01 + c1) / π01 = τ1 := by
      dsimp [Q01, c1, π01]; field_simp [ne_of_gt hB2_pos]; ring
    have hP1_10 : (Q10 + c1) / π10 = τ1 := by
      dsimp [Q10, c1, π10]; field_simp [ne_of_gt hB2_pos]; ring
    have hQ01_div : Q01 / π01 = τ2 := by
      dsimp [Q01, π01]; field_simp [ne_of_gt hB2_pos]
    have hQ10_div : Q10 / π10 = τ2 := by
      dsimp [Q10, π10]; field_simp [ne_of_gt hB2_pos]
    have hP1_11 : (Q11 - c1) / π11 = 1 := by
      dsimp [Q11, c1, π11]
      field_simp [ne_of_gt hB2_pos, ne_of_gt h1mτ2, show τ2 - τ1 ≠ 0 by linarith]; ring
    have hQ11_div : Q11 / π11 = τ2 := by
      dsimp [Q11]; field_simp [ne_of_gt hπ11]
    refine ⟨mkCellPred2D π00 π01 π10 π11 Q00 Q01 Q10 Q11 c1 0, ?_, hcore.1, hcore.2.1, rfl, rfl⟩
    refine ⟨?_, hcore.2.2.1.trans hsum_pi, ?_, ?_, ?_, hcore.2.2.2.trans hsum_Q, ?_, ?_⟩
    · intro k; fin_cases k <;> simp [mkCellPred2D] <;> linarith
    · intro k; fin_cases k <;> simp [mkCellPred2D, hP1_01, hP1_10, hP1_11]
      · have h0 : 0 ≤ (Q00 - c1) / π00 := div_nonneg (by dsimp [Q00, c1]; nlinarith) (le_of_lt hπ00)
        have h1 : (Q00 - c1) / π00 ≤ τ1 := (div_le_iff₀ hπ00).mpr hP1_00_le
        exact ⟨h0, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · intro k; fin_cases k <;> simp [mkCellPred2D, Q00, hQ01_div, hQ10_div, hQ11_div] <;>
        constructor <;> linarith
    · intro k; fin_cases k <;> simp [mkCellPred2D, Q00, hQ01_div, hQ10_div, hQ11_div] <;>
        constructor <;> linarith
    · intro k; fin_cases k <;> simp [mkCellPred2D, hP1_01, hP1_10, hP1_11]
      · exact (div_le_iff₀ hπ00).mpr hP1_00_le
      · linarith
    · intro k; fin_cases k <;> simp [mkCellPred2D, Q00, hQ01_div, hQ10_div, hQ11_div]; linarith

/-- Opaque-parameter strict-interior validator for `mkCellPred2D` (avoids nested `let` unfolding). -/
theorem mkCellPred2D_validStrict {τ1 τ2 θbar π00 π01 π10 π11 Q00 Q01 Q10 Q11 c1 c2 : ℝ}
    (hτ1 : 0 < τ1) (h12 : τ1 < τ2) (hτ2 : τ2 < 1)
    (hπ00 : 0 < π00) (hπ01 : 0 < π01) (hπ10 : 0 < π10) (hπ11 : 0 < π11)
    (hsum_pi : π00 + π01 + π10 + π11 = 1) (hsum_Q : Q00 + Q01 + Q10 + Q11 = θbar)
    (hQ00 : 0 ≤ Q00 ∧ Q00 ≤ π00) (hQ01 : 0 ≤ Q01 ∧ Q01 ≤ π01)
    (hQ10 : 0 ≤ Q10 ∧ Q10 ≤ π10) (hQ11 : 0 ≤ Q11 ∧ Q11 ≤ π11)
    (hp1_00 : 0 ≤ Q00 - c1 ∧ Q00 - c1 < τ1 * π00)
    (hp1_01 : 0 ≤ Q01 + c1 ∧ Q01 + c1 < τ1 * π01)
    (hp1_10 : τ1 * π10 < Q10 + c1 ∧ Q10 + c1 ≤ π10)
    (hp1_11 : τ1 * π11 < Q11 - c1 ∧ Q11 - c1 ≤ π11)
    (hp2_00 : 0 ≤ Q00 - c2 ∧ Q00 - c2 < τ2 * π00)
    (hp2_01 : τ2 * π01 < Q01 + c2 ∧ Q01 + c2 ≤ π01)
    (hp2_10 : 0 ≤ Q10 + c2 ∧ Q10 + c2 < τ2 * π10)
    (hp2_11 : τ2 * π11 < Q11 - c2 ∧ Q11 - c2 ≤ π11) :
    (mkCellPred2D π00 π01 π10 π11 Q00 Q01 Q10 Q11 c1 c2).ValidStrict τ1 τ2 θbar := by
  have hcore := mkCellPred2D_core (Q00 := Q00) (Q01 := Q01) (Q10 := Q10) (Q11 := Q11)
    (c1 := c1) (c2 := c2) hπ00 hπ01 hπ10 hπ11
  have hlt1_00 : (Q00 - c1) / π00 < τ1 := (div_lt_iff₀ hπ00).mpr hp1_00.2
  have hlt1_01 : (Q01 + c1) / π01 < τ1 := (div_lt_iff₀ hπ01).mpr hp1_01.2
  have hgt1_10 : τ1 < (Q10 + c1) / π10 := (lt_div_iff₀ hπ10).mpr hp1_10.1
  have hgt1_11 : τ1 < (Q11 - c1) / π11 := (lt_div_iff₀ hπ11).mpr hp1_11.1
  have hlt2_00 : (Q00 - c2) / π00 < τ2 := (div_lt_iff₀ hπ00).mpr hp2_00.2
  have hgt2_01 : τ2 < (Q01 + c2) / π01 := (lt_div_iff₀ hπ01).mpr hp2_01.1
  have hlt2_10 : (Q10 + c2) / π10 < τ2 := (div_lt_iff₀ hπ10).mpr hp2_10.2
  have hgt2_11 : τ2 < (Q11 - c2) / π11 := (lt_div_iff₀ hπ11).mpr hp2_11.1
  refine ⟨⟨?_, hcore.2.2.1.trans hsum_pi, ?_, ?_, ?_, hcore.2.2.2.trans hsum_Q, ?_, ?_⟩, ?_, ?_⟩
  · intro k; fin_cases k <;> simp [mkCellPred2D] <;> linarith
  · intro k; fin_cases k <;> simp [mkCellPred2D]
    · exact ⟨div_nonneg hp1_00.1 (le_of_lt hπ00), by linarith⟩
    · exact ⟨div_nonneg hp1_01.1 (le_of_lt hπ01), by linarith⟩
    · exact ⟨by linarith, (div_le_one hπ10).mpr hp1_10.2⟩
    · exact ⟨by linarith, (div_le_one hπ11).mpr hp1_11.2⟩
  · intro k; fin_cases k <;> simp [mkCellPred2D]
    · exact ⟨div_nonneg hp2_00.1 (le_of_lt hπ00), by linarith⟩
    · exact ⟨by linarith, (div_le_one hπ01).mpr hp2_01.2⟩
    · exact ⟨div_nonneg hp2_10.1 (le_of_lt hπ10), by linarith⟩
    · exact ⟨by linarith, (div_le_one hπ11).mpr hp2_11.2⟩
  · intro k; fin_cases k <;> simp [mkCellPred2D]
    · exact ⟨div_nonneg hQ00.1 (le_of_lt hπ00), (div_le_one hπ00).mpr hQ00.2⟩
    · exact ⟨div_nonneg hQ01.1 (le_of_lt hπ01), (div_le_one hπ01).mpr hQ01.2⟩
    · exact ⟨div_nonneg hQ10.1 (le_of_lt hπ10), (div_le_one hπ10).mpr hQ10.2⟩
    · exact ⟨div_nonneg hQ11.1 (le_of_lt hπ11), (div_le_one hπ11).mpr hQ11.2⟩
  · intro k; fin_cases k <;> simp [mkCellPred2D] <;> linarith
  · intro k; fin_cases k <;> simp [mkCellPred2D] <;> linarith
  · intro k; fin_cases k <;> simp [mkCellPred2D] <;> assumption
  · intro k; fin_cases k <;> simp [mkCellPred2D] <;> assumption

/-- Explicit strict-interior (`ValidStrict`, zero tie-breaking) 4-cell `DecCE = 0` predictor
with strictly positive mass in every cell, for arbitrary `0 < τ1 < τ2 < 1`, `0 < θbar < 1`. -/
theorem corrPred2D_strict_interior {τ1 τ2 θbar : ℝ}
    (hτ1 : 0 < τ1) (h12 : τ1 < τ2) (hτ2 : τ2 < 1) (hθ0 : 0 < θbar) (hθ1 : θbar < 1) :
    ∃ Q : CorrPred2D 4,
      Q.ValidStrict τ1 τ2 θbar ∧ Q.IsDecCalZero ∧
      (∀ k, 0 < Q.pi k) ∧ Q.a1 = ![false, false, true, true] ∧ Q.a2 = ![false, true, false, true] := by
  have ha0_ex : ∃ a0 : ℝ, 0 < a0 ∧ a0 < θbar ∧ a0 < τ1 :=
    ⟨min θbar τ1 / 2, by linarith [lt_min hθ0 hτ1],
      by linarith [min_le_left θbar τ1, lt_min hθ0 hτ1],
      by linarith [min_le_right θbar τ1, lt_min hθ0 hτ1]⟩
  rcases ha0_ex with ⟨a0, ha0_pos, ha0_lt_θ, ha0_lt_τ1⟩
  have ha1_ex : ∃ a1 : ℝ, θbar < a1 ∧ τ2 < a1 ∧ a1 < 1 :=
    ⟨(1 + max θbar τ2) / 2, by linarith [le_max_left θbar τ2, max_lt hθ1 hτ2],
      by linarith [le_max_right θbar τ2, max_lt hθ1 hτ2], by linarith [max_lt hθ1 hτ2]⟩
  rcases ha1_ex with ⟨a1, ha1_gt_θ, ha1_gt_τ2, ha1_lt_1⟩
  have hmMid_ex : ∃ mMid : ℝ, mMid = (τ1 + τ2) / 2 := ⟨(τ1 + τ2) / 2, rfl⟩
  rcases hmMid_ex with ⟨mMid, hmMid_eq⟩
  have hd_ex : ∃ d : ℝ, (τ2 - τ1) / 2 < d ∧ d < mMid ∧ d < 1 - mMid :=
    ⟨(τ2 - τ1) / 2 + min τ1 (1 - τ2) / 2,
      by linarith [lt_min hτ1 (show 0 < 1 - τ2 by linarith)],
      by linarith [min_le_left τ1 (1 - τ2)],
      by linarith [min_le_right τ1 (1 - τ2)]⟩
  rcases hd_ex with ⟨d, hd_gt, hd_lt_lo, hd_lt_hi⟩
  have ha_gap : 0 < a1 - a0 := by linarith
  have ha_gap1 : a1 - a0 < 1 := by linarith
  have hd_pos : 0 < d := by linarith
  have hK_ex : ∃ K : ℝ, K = 1 / d + 4 / (τ2 - τ1) ∧ 0 < K :=
    ⟨1 / d + 4 / (τ2 - τ1), rfl, add_pos (div_pos one_pos hd_pos) (div_pos (by norm_num) (by linarith))⟩
  rcases hK_ex with ⟨K, hK_eq, hK_pos⟩
  have hm0_ex : ∃ m0 : ℝ, 0 < m0 ∧ m0 ≤ a0 ∧ m0 ≤ τ1 - a0 :=
    ⟨min a0 (τ1 - a0), lt_min ha0_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
  rcases hm0_ex with ⟨m0, hm0_pos, hm0_le1, hm0_le2⟩
  have hm1_ex : ∃ m1 : ℝ, 0 < m1 ∧ m1 ≤ 1 - a1 ∧ m1 ≤ a1 - τ2 :=
    ⟨min (1 - a1) (a1 - τ2), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  rcases hm1_ex with ⟨m1, hm1_pos, hm1_le1, hm1_le2⟩
  have hη_ex : ∃ η : ℝ, 0 < η ∧ K * η ≤ (a1 - θbar) / 2 ∧ K * η ≤ (θbar - a0) / 2 ∧
      η ≤ m0 * (a1 - θbar) / 4 ∧ η ≤ m1 * (θbar - a0) / 4 := by
    let η0 : ℝ := min (min (a1 - θbar) (θbar - a0) / (2 * K))
      (min (m0 * (a1 - θbar) / 4) (m1 * (θbar - a0) / 4))
    have hη0_pos : 0 < η0 := lt_min (div_pos (lt_min (by linarith) (by linarith)) (by linarith))
      (lt_min (div_pos (mul_pos hm0_pos (by linarith)) (by norm_num))
        (div_pos (mul_pos hm1_pos (by linarith)) (by norm_num)))
    have hbase : η0 ≤ min (a1 - θbar) (θbar - a0) / (2 * K) := min_le_left _ _
    have h1 : K * η0 ≤ (a1 - θbar) / 2 := by
      have ha : η0 ≤ (a1 - θbar) / (2 * K) := le_trans hbase
        (div_le_div_of_nonneg_right (min_le_left _ _) (by linarith : (0 : ℝ) ≤ 2 * K))
      have hb : (2 * K) * η0 ≤ a1 - θbar := (le_div_iff₀' (by linarith : (0 : ℝ) < 2 * K)).mp ha
      linarith
    have h2 : K * η0 ≤ (θbar - a0) / 2 := by
      have ha : η0 ≤ (θbar - a0) / (2 * K) := le_trans hbase
        (div_le_div_of_nonneg_right (min_le_right _ _) (by linarith : (0 : ℝ) ≤ 2 * K))
      have hb : (2 * K) * η0 ≤ θbar - a0 := (le_div_iff₀' (by linarith : (0 : ℝ) < 2 * K)).mp ha
      linarith
    exact ⟨η0, hη0_pos, h1, h2, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  rcases hη_ex with ⟨η, hη_pos, hKη_le1, hKη_le2, hη_m0, hη_m1⟩
  have hπ_ex : ∃ (π00 π01 π10 π11 : ℝ),
      π01 = η / d ∧ π10 = 4 * η / (τ2 - τ1) ∧
      π00 = ((a1 - θbar) - (a1 - mMid) * (K * η)) / (a1 - a0) ∧
      π11 = ((θbar - a0) - (mMid - a0) * (K * η)) / (a1 - a0) :=
    ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  rcases hπ_ex with ⟨π00, π01, π10, π11, hπ01_eq, hπ10_eq, hπ00_eq, hπ11_eq⟩
  have hπ01 : 0 < π01 := by rw [hπ01_eq]; exact div_pos hη_pos hd_pos
  have hπ10 : 0 < π10 := by rw [hπ10_eq]; exact div_pos (by linarith) (by linarith)
  have hπ00_ge : (a1 - θbar) / 2 < π00 := by
    rw [hπ00_eq]
    have hnum : (a1 - θbar) / 2 ≤ (a1 - θbar) - (a1 - mMid) * (K * η) := by
      have : (a1 - mMid) * (K * η) ≤ 1 * ((a1 - θbar) / 2) :=
        mul_le_mul (by linarith) hKη_le1 (mul_nonneg (le_of_lt hK_pos) (le_of_lt hη_pos)) zero_le_one
      linarith
    have hdiv : ((a1 - θbar) / 2) * (a1 - a0) < (a1 - θbar) / 2 := by nlinarith
    exact (lt_div_iff₀ ha_gap).mpr (by linarith)
  have hπ11_ge : (θbar - a0) / 2 < π11 := by
    rw [hπ11_eq]
    have hnum : (θbar - a0) / 2 ≤ (θbar - a0) - (mMid - a0) * (K * η) := by
      have : (mMid - a0) * (K * η) ≤ 1 * ((θbar - a0) / 2) :=
        mul_le_mul (by linarith) hKη_le2 (mul_nonneg (le_of_lt hK_pos) (le_of_lt hη_pos)) zero_le_one
      linarith
    have hdiv : ((θbar - a0) / 2) * (a1 - a0) < (θbar - a0) / 2 := by nlinarith
    exact (lt_div_iff₀ ha_gap).mpr (by linarith)
  have hπ00 : 0 < π00 := by linarith
  have hπ11 : 0 < π11 := by linarith
  have hη_lt00 : η < m0 * π00 := by
    have h1 : m0 * ((a1 - θbar) / 2) < m0 * π00 := mul_lt_mul_of_pos_left hπ00_ge hm0_pos
    have h2 : m0 * (a1 - θbar) / 4 < m0 * ((a1 - θbar) / 2) := by
      have : 0 < m0 * (a1 - θbar) := mul_pos hm0_pos (by linarith)
      linarith
    linarith
  have hη_lt11 : η < m1 * π11 := by
    have h1 : m1 * ((θbar - a0) / 2) < m1 * π11 := mul_lt_mul_of_pos_left hπ11_ge hm1_pos
    have h2 : m1 * (θbar - a0) / 4 < m1 * ((θbar - a0) / 2) := by
      have : 0 < m1 * (θbar - a0) := mul_pos hm1_pos (by linarith)
      linarith
    linarith
  have hm0_a : η < a0 * π00 := lt_of_lt_of_le hη_lt00 (mul_le_mul_of_nonneg_right hm0_le1 (le_of_lt hπ00))
  have hm0_b : η < (τ1 - a0) * π00 := lt_of_lt_of_le hη_lt00 (mul_le_mul_of_nonneg_right hm0_le2 (le_of_lt hπ00))
  have hm1_a : η < (1 - a1) * π11 := lt_of_lt_of_le hη_lt11 (mul_le_mul_of_nonneg_right hm1_le1 (le_of_lt hπ11))
  have hm1_b : η < (a1 - τ2) * π11 := lt_of_lt_of_le hη_lt11 (mul_le_mul_of_nonneg_right hm1_le2 (le_of_lt hπ11))
  have hη_eq_d : η = d * π01 := by rw [hπ01_eq]; field_simp [ne_of_gt hd_pos]
  have hη_eq_4 : η = ((τ2 - τ1) / 4) * π10 := by
    rw [hπ10_eq]; field_simp [show τ2 - τ1 ≠ 0 by linarith]
  have hπ01_10 : π01 + π10 = K * η := by
    rw [hπ01_eq, hπ10_eq, hK_eq]; field_simp [ne_of_gt hd_pos, show τ2 - τ1 ≠ 0 by linarith]
  have hsum_pi : π00 + π01 + π10 + π11 = 1 := by
    have hpair : π00 + π11 = 1 - K * η := by
      rw [hπ00_eq, hπ11_eq]; field_simp [ne_of_gt ha_gap]; ring
    linarith
  have hsum_Q : a0 * π00 + mMid * π01 + mMid * π10 + a1 * π11 = θbar := by
    have hpair : a0 * π00 + a1 * π11 = θbar - mMid * (K * η) := by
      rw [hπ00_eq, hπ11_eq]; field_simp [ne_of_gt ha_gap]; ring
    have hmid : mMid * π01 + mMid * π10 = mMid * (K * η) := by rw [← mul_add, hπ01_10]
    linarith
  have hcore := mkCellPred2D_core (Q00 := a0 * π00) (Q01 := mMid * π01)
    (Q10 := mMid * π10) (Q11 := a1 * π11) (c1 := -η) (c2 := η) hπ00 hπ01 hπ10 hπ11
  have hstrict : (mkCellPred2D π00 π01 π10 π11 (a0 * π00) (mMid * π01)
      (mMid * π10) (a1 * π11) (-η) η).ValidStrict τ1 τ2 θbar :=
    mkCellPred2D_validStrict hτ1 h12 hτ2 hπ00 hπ01 hπ10 hπ11 hsum_pi hsum_Q
      ⟨mul_nonneg (le_of_lt ha0_pos) (le_of_lt hπ00), mul_le_of_le_one_left (le_of_lt hπ00) (by linarith)⟩
      ⟨mul_nonneg (by linarith) (le_of_lt hπ01), mul_le_of_le_one_left (le_of_lt hπ01) (by linarith)⟩
      ⟨mul_nonneg (by linarith) (le_of_lt hπ10), mul_le_of_le_one_left (le_of_lt hπ10) (by linarith)⟩
      ⟨mul_nonneg (by linarith) (le_of_lt hπ11), mul_le_of_le_one_left (le_of_lt hπ11) (by linarith)⟩
      ⟨by linarith [mul_nonneg (le_of_lt ha0_pos) (le_of_lt hπ00)], by linarith⟩
      ⟨by rw [hη_eq_d]; have := mul_nonneg (show 0 ≤ mMid - d by linarith) (le_of_lt hπ01); linarith,
       by rw [hη_eq_d, hmMid_eq]; have := mul_pos (show 0 < d - (τ2 - τ1) / 2 by linarith) hπ01; linarith⟩
      ⟨by rw [hη_eq_4, hmMid_eq]; have := mul_pos (show 0 < (τ2 - τ1) / 4 by linarith) hπ10; linarith,
       by rw [hη_eq_4]; have := mul_nonneg (show 0 ≤ 1 - (mMid - (τ2 - τ1) / 4) by linarith) (le_of_lt hπ10); linarith⟩
      ⟨by have := mul_pos (show 0 < a1 - τ1 by linarith) hπ11; linarith, by linarith⟩
      ⟨by linarith, by have := mul_pos (show 0 < τ2 - a0 by linarith) hπ00; linarith⟩
      ⟨by rw [hη_eq_d, hmMid_eq]; have := mul_pos (show 0 < d - (τ2 - τ1) / 2 by linarith) hπ01; linarith,
       by rw [hη_eq_d]; have := mul_nonneg (show 0 ≤ 1 - (mMid + d) by linarith) (le_of_lt hπ01); linarith⟩
      ⟨by rw [hη_eq_4]; have := mul_nonneg (show 0 ≤ mMid + (τ2 - τ1) / 4 by linarith) (le_of_lt hπ10); linarith,
       by rw [hη_eq_4, hmMid_eq]; have := mul_pos (show 0 < (τ2 - τ1) / 4 by linarith) hπ10; linarith⟩
      ⟨by linarith, by have := mul_nonneg (show 0 ≤ 1 - a1 by linarith) (le_of_lt hπ11); linarith⟩
  refine ⟨mkCellPred2D π00 π01 π10 π11 (a0 * π00) (mMid * π01)
    (mMid * π10) (a1 * π11) (-η) η, hstrict, hcore.1, ?_, rfl, rfl⟩
  intro k; fin_cases k <;> simp [mkCellPred2D] <;> assumption

/-- Convex combination of a closed-cell predictor `P` and a strict-interior positive-mass
predictor `Q` sharing the same action labels produces a strict-interior `DecCE = 0` predictor. -/
noncomputable def mixCorrPred2D (t : ℝ) (P Q : CorrPred2D 4) : CorrPred2D 4 where
  pi := fun k => (1 - t) * P.pi k + t * Q.pi k
  p1 := fun k => ((1 - t) * (P.pi k * P.p1 k) + t * (Q.pi k * Q.p1 k)) /
    ((1 - t) * P.pi k + t * Q.pi k)
  p2 := fun k => ((1 - t) * (P.pi k * P.p2 k) + t * (Q.pi k * Q.p2 k)) /
    ((1 - t) * P.pi k + t * Q.pi k)
  q := fun k => ((1 - t) * (P.pi k * P.q k) + t * (Q.pi k * Q.q k)) /
    ((1 - t) * P.pi k + t * Q.pi k)
  a1 := P.a1
  a2 := P.a2

theorem mixCorrPred2D_strict {τ1 τ2 θbar t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {P Q : CorrPred2D 4} (hP : P.ValidClosed τ1 τ2 θbar) (hQ : Q.ValidStrict τ1 τ2 θbar)
    (hPd : P.IsDecCalZero) (hQd : Q.IsDecCalZero)
    (hQpos : ∀ k, 0 < Q.pi k) (ha1 : P.a1 = Q.a1) (ha2 : P.a2 = Q.a2) :
    (mixCorrPred2D t P Q).ValidStrict τ1 τ2 θbar ∧
    (mixCorrPred2D t P Q).IsDecCalZero ∧
    (mixCorrPred2D t P Q).mass01 = (1 - t) * P.mass01 + t * Q.mass01 := by
  have hpi_pos : ∀ k, 0 < (mixCorrPred2D t P Q).pi k := fun k => by
    dsimp [mixCorrPred2D]; nlinarith [hP.1 k, hQpos k]
  have hmul_p1 : ∀ k, (mixCorrPred2D t P Q).pi k * (mixCorrPred2D t P Q).p1 k =
      (1 - t) * (P.pi k * P.p1 k) + t * (Q.pi k * Q.p1 k) := fun k =>
    mul_div_cancel₀ _ (ne_of_gt (hpi_pos k))
  have hmul_p2 : ∀ k, (mixCorrPred2D t P Q).pi k * (mixCorrPred2D t P Q).p2 k =
      (1 - t) * (P.pi k * P.p2 k) + t * (Q.pi k * Q.p2 k) := fun k =>
    mul_div_cancel₀ _ (ne_of_gt (hpi_pos k))
  have hmul_q : ∀ k, (mixCorrPred2D t P Q).pi k * (mixCorrPred2D t P Q).q k =
      (1 - t) * (P.pi k * P.q k) + t * (Q.pi k * Q.q k) := fun k =>
    mul_div_cancel₀ _ (ne_of_gt (hpi_pos k))
  have hstrict1 : ∀ k, ((mixCorrPred2D t P Q).a1 k = false → (mixCorrPred2D t P Q).p1 k < τ1) ∧
      ((mixCorrPred2D t P Q).a1 k = true → τ1 < (mixCorrPred2D t P Q).p1 k) := by
    intro k
    have haQ1 : P.a1 k = Q.a1 k := congrFun ha1 k
    constructor
    · intro hf
      refine (div_lt_iff₀ (hpi_pos k)).mpr ?_
      change (1 - t) * (P.pi k * P.p1 k) + t * (Q.pi k * Q.p1 k) < τ1 * ((1 - t) * P.pi k + t * Q.pi k)
      have h1 := (hP.2.2.2.2.2.2.1 k).1 hf
      have h2 := (hQ.2.1 k).1 (haQ1 ▸ hf)
      have hQmul : Q.pi k * Q.p1 k < τ1 * Q.pi k := by nlinarith [hQpos k]
      have hPmul : P.pi k * P.p1 k ≤ τ1 * P.pi k := by nlinarith [hP.1 k]
      nlinarith
    · intro ht
      refine (lt_div_iff₀ (hpi_pos k)).mpr ?_
      change τ1 * ((1 - t) * P.pi k + t * Q.pi k) < (1 - t) * (P.pi k * P.p1 k) + t * (Q.pi k * Q.p1 k)
      have h1 := (hP.2.2.2.2.2.2.1 k).2 ht
      have h2 := (hQ.2.1 k).2 (haQ1 ▸ ht)
      have hQmul : τ1 * Q.pi k < Q.pi k * Q.p1 k := by nlinarith [hQpos k]
      have hPmul : τ1 * P.pi k ≤ P.pi k * P.p1 k := by nlinarith [hP.1 k]
      nlinarith
  have hstrict2 : ∀ k, ((mixCorrPred2D t P Q).a2 k = false → (mixCorrPred2D t P Q).p2 k < τ2) ∧
      ((mixCorrPred2D t P Q).a2 k = true → τ2 < (mixCorrPred2D t P Q).p2 k) := by
    intro k
    have haQ2 : P.a2 k = Q.a2 k := congrFun ha2 k
    constructor
    · intro hf
      refine (div_lt_iff₀ (hpi_pos k)).mpr ?_
      change (1 - t) * (P.pi k * P.p2 k) + t * (Q.pi k * Q.p2 k) < τ2 * ((1 - t) * P.pi k + t * Q.pi k)
      have h1 := (hP.2.2.2.2.2.2.2 k).1 hf
      have h2 := (hQ.2.2 k).1 (haQ2 ▸ hf)
      have hQmul : Q.pi k * Q.p2 k < τ2 * Q.pi k := by nlinarith [hQpos k]
      have hPmul : P.pi k * P.p2 k ≤ τ2 * P.pi k := by nlinarith [hP.1 k]
      nlinarith
    · intro ht
      refine (lt_div_iff₀ (hpi_pos k)).mpr ?_
      change τ2 * ((1 - t) * P.pi k + t * Q.pi k) < (1 - t) * (P.pi k * P.p2 k) + t * (Q.pi k * Q.p2 k)
      have h1 := (hP.2.2.2.2.2.2.2 k).2 ht
      have h2 := (hQ.2.2 k).2 (haQ2 ▸ ht)
      have hQmul : τ2 * Q.pi k < Q.pi k * Q.p2 k := by nlinarith [hQpos k]
      have hPmul : τ2 * P.pi k ≤ P.pi k * P.p2 k := by nlinarith [hP.1 k]
      nlinarith
  have hvalid : (mixCorrPred2D t P Q).ValidClosed τ1 τ2 θbar := by
    refine ⟨fun k => le_of_lt (hpi_pos k), ?_, ?_, ?_, ?_, ?_,
      fun k => ⟨fun h => le_of_lt ((hstrict1 k).1 h), fun h => le_of_lt ((hstrict1 k).2 h)⟩,
      fun k => ⟨fun h => le_of_lt ((hstrict2 k).1 h), fun h => le_of_lt ((hstrict2 k).2 h)⟩⟩
    · dsimp [mixCorrPred2D]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP.2.1, hQ.1.2.1]; ring
    · intro k; dsimp [mixCorrPred2D]
      have hpP0 : 0 ≤ P.pi k * P.p1 k := mul_nonneg (hP.1 k) (hP.2.2.1 k).1
      have hpP1 : P.pi k * P.p1 k ≤ P.pi k := by nlinarith [hP.1 k, (hP.2.2.1 k).2]
      have hpQ0 : 0 ≤ Q.pi k * Q.p1 k := mul_nonneg (le_of_lt (hQpos k)) (hQ.1.2.2.1 k).1
      have hpQ1 : Q.pi k * Q.p1 k ≤ Q.pi k := by nlinarith [hQpos k, (hQ.1.2.2.1 k).2]
      refine ⟨div_nonneg (by nlinarith) (le_of_lt (hpi_pos k)),
        (div_le_one (hpi_pos k)).mpr (by change _ ≤ (1 - t) * P.pi k + t * Q.pi k; nlinarith)⟩
    · intro k; dsimp [mixCorrPred2D]
      have hpP0 : 0 ≤ P.pi k * P.p2 k := mul_nonneg (hP.1 k) (hP.2.2.2.1 k).1
      have hpP1 : P.pi k * P.p2 k ≤ P.pi k := by nlinarith [hP.1 k, (hP.2.2.2.1 k).2]
      have hpQ0 : 0 ≤ Q.pi k * Q.p2 k := mul_nonneg (le_of_lt (hQpos k)) (hQ.1.2.2.2.1 k).1
      have hpQ1 : Q.pi k * Q.p2 k ≤ Q.pi k := by nlinarith [hQpos k, (hQ.1.2.2.2.1 k).2]
      refine ⟨div_nonneg (by nlinarith) (le_of_lt (hpi_pos k)),
        (div_le_one (hpi_pos k)).mpr (by change _ ≤ (1 - t) * P.pi k + t * Q.pi k; nlinarith)⟩
    · intro k; dsimp [mixCorrPred2D]
      have hpP0 : 0 ≤ P.pi k * P.q k := mul_nonneg (hP.1 k) (hP.2.2.2.2.1 k).1
      have hpP1 : P.pi k * P.q k ≤ P.pi k := by nlinarith [hP.1 k, (hP.2.2.2.2.1 k).2]
      have hpQ0 : 0 ≤ Q.pi k * Q.q k := mul_nonneg (le_of_lt (hQpos k)) (hQ.1.2.2.2.2.1 k).1
      have hpQ1 : Q.pi k * Q.q k ≤ Q.pi k := by nlinarith [hQpos k, (hQ.1.2.2.2.2.1 k).2]
      refine ⟨div_nonneg (by nlinarith) (le_of_lt (hpi_pos k)),
        (div_le_one (hpi_pos k)).mpr (by change _ ≤ (1 - t) * P.pi k + t * Q.pi k; nlinarith)⟩
    · rw [Finset.sum_congr rfl fun k _ => hmul_q k, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hP.2.2.2.2.2.1, hQ.1.2.2.2.2.2.1]; ring
  have hdec : (mixCorrPred2D t P Q).IsDecCalZero := by
    have hlin : ∀ (pred : Fin 4 → Prop) [DecidablePred pred]
        (gM gP gQ : Fin 4 → ℝ),
        (∀ k, (mixCorrPred2D t P Q).pi k * gM k = (1 - t) * (P.pi k * gP k) + t * (Q.pi k * gQ k)) →
        (∑ k : Fin 4, if pred k then P.pi k * (P.q k - gP k) else 0) = 0 →
        (∑ k : Fin 4, if pred k then Q.pi k * (Q.q k - gQ k) else 0) = 0 →
        (∑ k : Fin 4, if pred k then (mixCorrPred2D t P Q).pi k * ((mixCorrPred2D t P Q).q k - gM k) else 0) = 0 := by
      intro pred _ gM gP gQ hg h0P h0Q
      have hrew : ∀ k : Fin 4,
          (if pred k then (mixCorrPred2D t P Q).pi k * ((mixCorrPred2D t P Q).q k - gM k) else 0) =
          (1 - t) * (if pred k then P.pi k * (P.q k - gP k) else 0) +
          t * (if pred k then Q.pi k * (Q.q k - gQ k) else 0) := by
        intro k; split_ifs
        · have h1 := hmul_q k; have h2 := hg k; linarith [mul_sub ((mixCorrPred2D t P Q).pi k) ((mixCorrPred2D t P Q).q k) (gM k),
            mul_sub (P.pi k) (P.q k) (gP k), mul_sub (Q.pi k) (Q.q k) (gQ k)]
        · ring
      rw [Finset.sum_congr rfl fun k _ => hrew k, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, h0P, h0Q]; ring
    refine ⟨fun b => hlin (fun k => P.a1 k = b) _ _ _ hmul_p1 (hPd.1 b) (by simpa [ha1] using hQd.1 b),
      fun b => hlin (fun k => P.a1 k = b) _ _ _ hmul_p2 (hPd.2.1 b) (by simpa [ha1] using hQd.2.1 b),
      fun b => hlin (fun k => P.a2 k = b) _ _ _ hmul_p1 (hPd.2.2.1 b) (by simpa [ha2] using hQd.2.2.1 b),
      fun b => hlin (fun k => P.a2 k = b) _ _ _ hmul_p2 (hPd.2.2.2 b) (by simpa [ha2] using hQd.2.2.2 b)⟩
  have hmass : (mixCorrPred2D t P Q).mass01 = (1 - t) * P.mass01 + t * Q.mass01 := by
    simp only [CorrPred2D.mass01, mixCorrPred2D, ha1, ha2]
    have hrew : ∀ k : Fin 4,
        (if Q.a1 k = false ∧ Q.a2 k = true then (1 - t) * P.pi k + t * Q.pi k else 0) =
        (1 - t) * (if Q.a1 k = false ∧ Q.a2 k = true then P.pi k else 0) +
        t * (if Q.a1 k = false ∧ Q.a2 k = true then Q.pi k else 0) := by
      intro k; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => hrew k, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact ⟨⟨hvalid, hstrict1, hstrict2⟩, hdec, hmass⟩

/-- Complete discharge of **Main Theorem 2(b-ii)** (`N = 2, d = 2` breakdown at `DecCE = 0`). -/
theorem mainTheorem2b_ii_holds (τ1 τ2 θbar : ℝ)
    (hτ1 : 0 < τ1) (h12 : τ1 < τ2) (hτ2 : τ2 < 1) (hθ0 : 0 < θbar) (hθ1 : θbar < 1) :
    (∀ (r : ℕ) (P : CorrPred2D r), P.ValidClosed τ1 τ2 θbar →
      (∀ k, P.p1 k = P.q k ∧ P.p2 k = P.q k) → P.mass01 = 0) ∧
    (∀ (r : ℕ) (P : CorrPred2D r), P.ValidClosed τ1 τ2 θbar → P.IsDecCalZero →
      P.mass01 * ((1 - τ1) * (τ1 + τ2)) ≤ τ1 * (1 - θbar) ∧
      P.mass01 * (τ2 * (2 - τ1 - τ2)) ≤ (1 - τ2) * θbar) ∧
    let piStar := min (τ1 * (1 - θbar) / ((1 - τ1) * (τ1 + τ2)))
      ((1 - τ2) * θbar / (τ2 * (2 - τ1 - τ2)))
    0 < piStar ∧
    (∃ P : CorrPred2D 4, P.ValidClosed τ1 τ2 θbar ∧ P.IsDecCalZero ∧ P.mass01 = piStar) ∧
    (∀ (r : ℕ) (P : CorrPred2D r), P.ValidClosed τ1 τ2 θbar → P.IsDecCalZero →
      (∀ k1 k2 : Fin r, 0 < P.pi k1 → 0 < P.pi k2 →
        P.p1 k1 = P.p1 k2 → P.p2 k1 = P.p2 k2 → P.a1 k1 = P.a1 k2 ∧ P.a2 k1 = P.a2 k2) →
      P.mass01 < piStar) ∧
    (∀ δ : ℝ, 0 < δ → ∃ P : CorrPred2D 4,
      P.ValidStrict τ1 τ2 θbar ∧ P.IsDecCalZero ∧ piStar - δ < P.mass01 ∧ 0 < P.mass01) := by
  have hcl := corrPred2D_closed_primal hτ1 h12 hτ2 hθ0 hθ1
  obtain ⟨P, hPV, hPd, hPm, hPa1, hPa2⟩ := hcl.2
  refine ⟨fun _ P' hV hcal => corrPred2D_perfect_cal_zero h12 P' hV hcal,
    fun _ P' hV hd => let h := corrPred2D_dual_bounds hτ1 h12 hτ2 P' hV hd; ⟨h.1, h.2.1⟩,
    hcl.1, ⟨P, hPV, hPd, hPm⟩, fun _ P' hV hd hunmed => ?_, fun δ hδ => ?_⟩
  · by_cases hpos : 0 < P'.mass01
    · have hst := (corrPred2D_dual_bounds hτ1 h12 hτ2 P' hV hd).2.2 hunmed hpos
      have hden1 : 0 < (1 - τ1) * (τ1 + τ2) := mul_pos (by linarith) (by linarith)
      have hden2 : 0 < τ2 * (2 - τ1 - τ2) := mul_pos (by linarith) (by linarith)
      exact lt_min ((lt_div_iff₀ hden1).mpr hst.1) ((lt_div_iff₀ hden2).mpr hst.2)
    · exact lt_of_le_of_lt (not_lt.mp hpos) hcl.1
  set piStar := min (τ1 * (1 - θbar) / ((1 - τ1) * (τ1 + τ2)))
    ((1 - τ2) * θbar / (τ2 * (2 - τ1 - τ2)))
  obtain ⟨Q, hQV, hQd, hQpos, hQa1, hQa2⟩ := corrPred2D_strict_interior hτ1 h12 hτ2 hθ0 hθ1
  let t : ℝ := min (1 / 2) (δ / (2 * (piStar + 1)))
  have hpiStar_pos : 0 < piStar := hcl.1
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hmix := mixCorrPred2D_strict ht0 ht1 hPV hQV hPd hQd hQpos
    (hPa1.trans hQa1.symm) (hPa2.trans hQa2.symm)
  have hQ01_nn : 0 ≤ Q.mass01 := Finset.sum_nonneg fun k _ => by
    split_ifs <;> [exact le_of_lt (hQpos k); exact le_rfl]
  have ht_le : t ≤ δ / (2 * (piStar + 1)) := min_le_right _ _
  have ht_mul : t * (2 * (piStar + 1)) ≤ δ := (le_div_iff₀ (by linarith)).mp ht_le
  refine ⟨mixCorrPred2D t P Q, hmix.1, hmix.2.1, ?_, ?_⟩
  · rw [hmix.2.2, hPm]; nlinarith
  · rw [hmix.2.2, hPm]; nlinarith

/-- Complete discharge of **Main Theorem 2** (`MainTheorem2_Prop`). -/
theorem mainTheorem2_holds : MainTheorem2_Prop :=
  ⟨mainTheorem2a_i_holds, mainTheorem2a_ii_holds, mainTheorem2b_i_holds, mainTheorem2b_ii_holds⟩

/-- Constructive rational witness `NV2` (`m = 64` 4-way gap + exact `1/4` closed & `1/16` strict). -/
theorem nv2_holds :
    dStar 64 = 10 ∧ manipGain (decLadderDist 32 55) = 16 / 55 ∧
    (∃ P : CorrPred2D 4, P.ValidClosed (1 / 3) (2 / 3) (1 / 2) ∧ P.IsDecCalZero ∧ P.mass01 = 1 / 4) ∧
    (∃ P : CorrPred2D 4, P.ValidStrict (1 / 3) (2 / 3) (1 / 2) ∧ P.IsDecCalZero ∧ P.mass01 = 1 / 16) := by
  have hgain : manipGain (decLadderDist 32 55) = 16 / 55 := by
    have h := (decLadderDist_core (h := 32) (L := 55) (by omega) (by omega) (by omega)).2.2.2
    norm_num at h; exact h
  have hclosed : ∃ P : CorrPred2D 4,
      P.ValidClosed (1 / 3) (2 / 3) (1 / 2) ∧ P.IsDecCalZero ∧ P.mass01 = 1 / 4 := by
    have h := (corrPred2D_closed_primal (τ1 := 1 / 3) (τ2 := 2 / 3) (θbar := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    rcases h with ⟨P, hV, hd, hm, _, _⟩
    have hval : min ((1 / 3 : ℝ) * (1 - 1 / 2) / ((1 - 1 / 3) * (1 / 3 + 2 / 3)))
        ((1 - 2 / 3) * (1 / 2) / ((2 / 3) * (2 - 1 / 3 - 2 / 3))) = 1 / 4 := by norm_num
    rw [hval] at hm
    exact ⟨P, hV, hd, hm⟩
  have hstrict : ∃ P : CorrPred2D 4,
      P.ValidStrict (1 / 3) (2 / 3) (1 / 2) ∧ P.IsDecCalZero ∧ P.mass01 = 1 / 16 := by
    let P := mkCellPred2D (13 / 32) (1 / 16) (1 / 8) (13 / 32)
      (1 / 32) (1 / 32) (1 / 16) (12 / 32) (-1 / 64) (1 / 64)
    have hcore := mkCellPred2D_core
      (π00 := 13 / 32) (π01 := 1 / 16) (π10 := 1 / 8) (π11 := 13 / 32)
      (Q00 := 1 / 32) (Q01 := 1 / 32) (Q10 := 1 / 16) (Q11 := 12 / 32)
      (c1 := -1 / 64) (c2 := 1 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨P, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, hcore.1, hcore.2.1⟩
    · intro k; fin_cases k <;> simp [P, mkCellPred2D] <;> norm_num
    · rw [hcore.2.2.1]; norm_num
    · intro k; fin_cases k <;> simp [P, mkCellPred2D] <;> norm_num
    · intro k; fin_cases k <;> simp [P, mkCellPred2D] <;> norm_num
    · intro k; fin_cases k <;> simp [P, mkCellPred2D] <;> norm_num
    · rw [hcore.2.2.2]; norm_num
    · intro k; fin_cases k <;> simp [P, mkCellPred2D] <;> norm_num
    · intro k; fin_cases k <;> simp [P, mkCellPred2D] <;> norm_num
    · intro k; fin_cases k <;> simp [P, mkCellPred2D] <;> norm_num
    · intro k; fin_cases k <;> simp [P, mkCellPred2D] <;> norm_num
  exact ⟨dStar_8_and_64.2, hgain, hclosed, hstrict⟩

end

end PersuasiveCal
