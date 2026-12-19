module

public import PersuasiveCal.Foundation
/-!
# Audited Persuasive Calibration
## Module 2: Soft-Binning Foundations (`F3`), Discrete Hinge-Sum Identity & `DistCal` Sharpening (`PersuasiveCal/HingeIntegral.lean`)

Completes `FoundationSpec_Prop` (`(F3)` verbatim `A2` soft-binning theorems &
assembled `foundationSpec_holds`) and proves **Main Theorem 1(a) and 1(c)**
from `PersuasiveCal/Statement.lean`:
1. **(F3)** Exact `softWeight` moments, `SCFDL_{m,m} = 0`, linear hat subdivision
   doubling monotonicity `SCDL_m(D) ≤ SCDL_{2m}(D)` (`A2 Lem. 3.2`),
   `SCDL_m(D) ≤ VCDL(D) ≤ CDL(D)` and `SCDL(D) ≤ CDL(D)` (`A2 Lem. 3.4`),
   and soft-rounded actionability `m CDL(D_m) ≤ 2 m SCDL_m(D) + 2` (`A2 Thm. 4.2`).
2. **Main Theorem 1(a):** Exact finite discrete `SCDL_m` hinge-sum identity,
   pointwise quadratic sandwich for `φ_m(j, q)`, `((m ECE_1(D_m) - 1)_+)^2 ≤ 2 m^2 SCDL_m(D)`,
   2-step finite-coupling bound `DistCal(D) ≤ 1/(2m) + ECE_1(D_m)`, and explicit-constant
   tightening of `A2 Thm. 6.1`: `DistCal(D) ≤ √(2 SCDL(D)) + (3/2) SCDL(D)`.
3. **Main Theorem 1(c):** Quantitative `√(1 - ρ)` structural inversion of `A1 Thm. 3.1(1)`
   across `VCDL`, `CDL`, and `SCDL_m`.
-/

namespace PersuasiveCal

@[expose] public section

open Finset
open scoped Classical

/-! ### 1. Exact `softWeight` Moments, `softBinnedDist`, and `A2 Lem. 3.2` Doubling Monotonicity -/

theorem softWeight_nonneg (m : ℕ) (p : ℝ) (j : Fin (m + 1)) : 0 ≤ softWeight m p j :=
  le_max_left _ _

theorem max_zero_add_le (a b : ℝ) : max 0 (a + b) ≤ max 0 a + max 0 b := by
  have h1 := le_max_left (0 : ℝ) a; have h2 := le_max_right (0 : ℝ) a
  have h3 := le_max_left (0 : ℝ) b; have h4 := le_max_right (0 : ℝ) b
  exact max_le (by linarith) (by linarith)

theorem max_zero_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    max 0 (∑ i ∈ S, f i) ≤ ∑ i ∈ S, max 0 (f i) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact le_trans (max_zero_add_le _ _) (add_le_add le_rfl ih)

theorem max_zero_mul_of_nonneg {c x : ℝ} (hc : 0 ≤ c) :
    max 0 (c * x) = c * max 0 x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_right hx, max_eq_right (mul_nonneg hc hx)]
  · rw [max_eq_left (le_of_lt hx), mul_zero,
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc (le_of_lt hx))]

/-- Exact normalization, unbiasedness, and `≤ 1 / (2m)` rounding distance of `softWeight`. -/
theorem softWeight_moments {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ j : Fin (m + 1), softWeight m p j = 1) ∧
    (∑ j : Fin (m + 1), softWeight m p j * (j.val : ℝ) = (m : ℝ) * p) ∧
    (∑ j : Fin (m + 1), softWeight m p j * |(m : ℝ) * p - (j.val : ℝ)| ≤ 1 / 2) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hp_top : p = 1
  · subst hp_top
    have hzero : ∀ j : Fin (m + 1), j ≠ ⟨m, Nat.lt_succ_self m⟩ → softWeight m 1 j = 0 := by
      intro j hj
      have hlt : j.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))
      have hge : (1 : ℝ) ≤ |(m : ℝ) * 1 - (j.val : ℝ)| := by
        rw [mul_one, abs_of_nonneg (by
          have : (j.val : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_of_lt hlt); linarith)]
        have : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlt
        push_cast at this; linarith
      exact max_eq_left (by linarith)
    have htop : softWeight m 1 ⟨m, Nat.lt_succ_self m⟩ = 1 := by simp [softWeight]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩ (fun j _ hj => hzero j hj) (by simp), htop]
    · rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩
        (fun j _ hj => by rw [hzero j hj, zero_mul]) (by simp), htop]; simp
    · rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩
        (fun j _ hj => by rw [hzero j hj, zero_mul]) (by simp), htop]; norm_num
  · have hp_lt : p < 1 := lt_of_le_of_ne hp1 hp_top
    let j0 : ℕ := Nat.floor ((m : ℝ) * p)
    have hmp_nn : 0 ≤ (m : ℝ) * p := mul_nonneg (le_of_lt hmR) hp0
    have hmp_lt : (m : ℝ) * p < (m : ℝ) := by nlinarith
    have hj0_lt : j0 < m := (Nat.floor_lt hmp_nn).mpr hmp_lt
    let α : ℝ := (m : ℝ) * p - (j0 : ℝ)
    have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le hmp_nn)
    have hα1 : α < 1 := by
      have := Nat.lt_floor_add_one ((m : ℝ) * p)
      dsimp [α, j0]; linarith
    let idx0 : Fin (m + 1) := ⟨j0, by omega⟩
    let idx1 : Fin (m + 1) := ⟨j0 + 1, by omega⟩
    have hne01 : idx0 ≠ idx1 := fun h => by
      have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
    have hw0 : softWeight m p idx0 = 1 - α := by
      unfold softWeight; dsimp [idx0]
      rw [show (m : ℝ) * p - (j0 : ℝ) = α from rfl, abs_of_nonneg hα0]
      exact max_eq_right (by linarith)
    have hw1 : softWeight m p idx1 = α := by
      unfold softWeight; dsimp [idx1]; push_cast
      have hsub : (m : ℝ) * p - ((j0 : ℝ) + 1) = -(1 - α) := by dsimp [α]; ring
      rw [hsub, abs_neg, abs_of_nonneg (by linarith)]
      have : 1 - (1 - α) = α := by ring
      rw [this]; exact max_eq_right hα0
    have hw_other : ∀ j : Fin (m + 1), j ≠ idx0 → j ≠ idx1 → softWeight m p j = 0 := by
      intro j h0 h1
      have hne0 : j.val ≠ j0 := fun h => h0 (Fin.ext h)
      have hne1 : j.val ≠ j0 + 1 := fun h => h1 (Fin.ext h)
      unfold softWeight
      have hge1 : 1 ≤ |(m : ℝ) * p - (j.val : ℝ)| := by
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (j0 : ℝ) := Nat.cast_le.mpr hlt
          push_cast at hle
          rw [abs_of_nonneg (by dsimp [α] at hα0; linarith)]
          dsimp [α] at hα0; linarith
        · have hge2 : ((j0 + 2 : ℕ) : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at hge2
          rw [abs_of_nonpos (by dsimp [α] at hα1; linarith)]
          dsimp [α] at hα1; linarith
      exact max_eq_left (by linarith)
    have hsum_pair : ∀ f : Fin (m + 1) → ℝ, (∀ j, j ≠ idx0 → j ≠ idx1 → f j = 0) →
        ∑ j : Fin (m + 1), f j = f idx0 + f idx1 := by
      intro f hf
      rw [← Finset.sum_subset (show ({idx0, idx1} : Finset (Fin (m + 1))) ⊆ Finset.univ from
        Finset.subset_univ _)]
      · rw [Finset.sum_pair hne01]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hf j hj.1 hj.2
    refine ⟨?_, ?_, ?_⟩
    · rw [hsum_pair _ hw_other, hw0, hw1]; ring
    · rw [hsum_pair _ (fun j h0 h1 => by rw [hw_other j h0 h1, zero_mul]), hw0, hw1]
      dsimp [idx0, idx1]; push_cast; dsimp [α]; ring
    · rw [hsum_pair _ (fun j h0 h1 => by rw [hw_other j h0 h1, zero_mul]), hw0, hw1]
      dsimp [idx0, idx1]; push_cast
      have h1 : |(m : ℝ) * p - (j0 : ℝ)| = α := abs_of_nonneg hα0
      have h2 : |(m : ℝ) * p - ((j0 : ℝ) + 1)| = 1 - α := by
        rw [show (m : ℝ) * p - ((j0 : ℝ) + 1) = -(1 - α) by dsimp [α]; ring,
          abs_neg, abs_of_nonneg (by linarith)]
      rw [h1, h2]
      nlinarith [sq_nonneg (2 * α - 1)]

theorem binMass_nonneg {r : ℕ} {D : CalDist r} (hD : D.Valid) (m : ℕ) (j : Fin (m + 1)) :
    0 ≤ binMass D m j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hD.1 k) (softWeight_nonneg m (D.p k) j)

theorem binMass_sum_one {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m) :
    ∑ j : Fin (m + 1), binMass D m j = 1 := by
  unfold binMass
  rw [Finset.sum_comm]
  have h1 : ∀ k : Fin r, ∑ j : Fin (m + 1), D.pi k * softWeight m (D.p k) j = D.pi k := by
    intro k
    rw [← Finset.mul_sum, (softWeight_moments hm (hD.2.2.1 k).1 (hD.2.2.1 k).2).1, mul_one]
  rw [Finset.sum_congr rfl fun k _ => h1 k, hD.2.1]

theorem binOutcomeMass_bounds {r : ℕ} {D : CalDist r} (hD : D.Valid) (m : ℕ) (j : Fin (m + 1)) :
    0 ≤ binOutcomeMass D m j ∧ binOutcomeMass D m j ≤ binMass D m j := by
  constructor
  · exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hD.1 k) (softWeight_nonneg m (D.p k) j)) (hD.2.2.2.1 k).1
  · unfold binOutcomeMass binMass
    refine Finset.sum_le_sum fun k _ => ?_
    have hnn := mul_nonneg (hD.1 k) (softWeight_nonneg m (D.p k) j)
    nlinarith [(hD.2.2.2.1 k).2]

theorem softBinnedDist_valid {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m) :
    (softBinnedDist D m).Valid := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨binMass_nonneg hD m, binMass_sum_one hD hm, ?_, ?_, ?_⟩
  · intro j
    dsimp [softBinnedDist]
    exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hmR),
      (div_le_one hmR).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt))⟩
  · intro j
    dsimp [softBinnedDist]
    split_ifs with hz
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < binMass D m j := lt_of_le_of_ne (binMass_nonneg hD m j) (Ne.symm hz)
      have hb := binOutcomeMass_bounds hD m j
      exact ⟨div_nonneg hb.1 (le_of_lt hpos), (div_le_one hpos).mpr hb.2⟩
  · intro j1 j2 hij
    dsimp [softBinnedDist] at hij
    have hmul : (j1.val : ℝ) = (j2.val : ℝ) := (div_left_inj₀ (ne_of_gt hmR)).mp hij
    exact Fin.ext (Nat.cast_injective hmul)

theorem scfdl_nonneg {r m : ℕ} (D : CalDist r) (i : Fin (m + 1)) : 0 ≤ scfdl D m i := by
  unfold scfdl
  refine mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg m)) (Finset.sum_nonneg fun j _ => ?_)
  split_ifs <;> exact le_max_left _ _

theorem scfdl_le_scdl_m {r m : ℕ} (D : CalDist r) (i : Fin (m + 1)) :
    scfdl D m i ≤ scdl_m D m :=
  Finset.le_sup' (f := fun i => scfdl D m i) (Finset.mem_univ i)

theorem scdl_m_nonneg {r m : ℕ} (D : CalDist r) : 0 ≤ scdl_m D m :=
  le_trans (scfdl_nonneg D ⟨0, Nat.zero_lt_succ m⟩) (scfdl_le_scdl_m D _)

theorem scdl_m_le_iff {r m : ℕ} (D : CalDist r) {B : ℝ} :
    scdl_m D m ≤ B ↔ ∀ i : Fin (m + 1), scfdl D m i ≤ B :=
  ⟨fun h i => le_trans (scfdl_le_scdl_m D i) h,
   fun h => Finset.sup'_le _ _ fun i _ => h i⟩

theorem scfdl_top_eq_zero {r m : ℕ} {D : CalDist r} (hD : D.Valid) :
    scfdl D m ⟨m, Nat.lt_succ_self m⟩ = 0 := by
  unfold scfdl
  have hzero : ∀ j : Fin (m + 1),
      (if j.val ≤ m then
        max 0 ((m : ℝ) * binOutcomeMass D m j - ((m + 1 : ℕ) : ℝ) * binMass D m j)
      else
        max 0 ((m : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j)) = 0 := by
    intro j
    have hle : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
    simp only [hle, ite_true]
    have hb := binOutcomeMass_bounds hD m j
    have hbm := binMass_nonneg hD m j
    push_cast
    exact max_eq_left (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  rw [Finset.sum_congr rfl fun j _ => hzero j, Finset.sum_const_zero, mul_zero]

/-- Exact linear hat subdivision identity (`A2 Lem. 3.2`): `t(u) = ½t(2u+1) + t(2u) + ½t(2u-1)`. -/
theorem hat_subdivision (u : ℝ) :
    max 0 (1 - |u|) =
      (1 / 2) * max 0 (1 - |2 * u + 1|) + max 0 (1 - |2 * u|) +
      (1 / 2) * max 0 (1 - |2 * u - 1|) := by
  by_cases h1 : u ≤ -1
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · by_cases h2 : u ≤ -1 / 2
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · by_cases h3 : u ≤ 0
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · by_cases h4 : u ≤ 1 / 2
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
            abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
            max_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · by_cases h5 : u ≤ 1
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
              max_eq_left (by linarith), max_eq_right (by linarith)]; ring
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
              max_eq_left (by linarith), max_eq_left (by linarith)]; ring

/-- Exact `softWeight` doubling decomposition for `p ∈ [0, 1]`. -/
theorem softWeight_double (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin (m + 1)) :
    softWeight m p j =
      (if h : 0 < j.val then (1 / 2) * softWeight (2 * m) p ⟨2 * j.val - 1, by omega⟩ else 0) +
      softWeight (2 * m) p ⟨2 * j.val, by omega⟩ +
      (if h : j.val < m then (1 / 2) * softWeight (2 * m) p ⟨2 * j.val + 1, by omega⟩ else 0) := by
  have hs := hat_subdivision ((m : ℝ) * p - (j.val : ℝ))
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmid : max 0 (1 - |2 * ((m : ℝ) * p - (j.val : ℝ))|) =
      softWeight (2 * m) p ⟨2 * j.val, by omega⟩ := by
    unfold softWeight; push_cast; congr 3; ring
  have hleft : (1 / 2) * max 0 (1 - |2 * ((m : ℝ) * p - (j.val : ℝ)) + 1|) =
      if h : 0 < j.val then (1 / 2) * softWeight (2 * m) p ⟨2 * j.val - 1, by omega⟩ else 0 := by
    by_cases h : 0 < j.val
    · simp only [h, dite_true, softWeight]
      have hcast : ((2 * j.val - 1 : ℕ) : ℝ) = 2 * (j.val : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]; push_cast; congr 4; ring
    · simp only [h, dite_false]
      have hj0 : j.val = 0 := by omega
      rw [hj0]; simp only [Nat.cast_zero, sub_zero]
      rw [abs_of_nonneg (by nlinarith), max_eq_left (by nlinarith), mul_zero]
  have hright : (1 / 2) * max 0 (1 - |2 * ((m : ℝ) * p - (j.val : ℝ)) - 1|) =
      if h : j.val < m then (1 / 2) * softWeight (2 * m) p ⟨2 * j.val + 1, by omega⟩ else 0 := by
    by_cases h : j.val < m
    · simp only [h, dite_true, softWeight]; push_cast; congr 4; ring
    · simp only [h, dite_false]
      have hjm : j.val = m := by omega
      rw [hjm]
      rw [abs_of_nonpos (by nlinarith), max_eq_left (by nlinarith), mul_zero]
  rw [← hleft, ← hmid, ← hright]
  exact hs

/-- Exact `A2 Lem. 3.2` doubling monotonicity: `SCDL_m(D) ≤ SCDL_{2m}(D)`. -/
theorem scdl_m_le_double {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m) :
    scdl_m D m ≤ scdl_m D (2 * m) := by
  rw [scdl_m_le_iff]
  intro i
  by_cases hi_top : i.val = m
  · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi_top
    rw [this, scfdl_top_eq_zero hD]; exact scdl_m_nonneg D
  have hi : i.val < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let a2 : Fin (2 * m + 1) → ℝ := fun l =>
    (2 * (m : ℝ)) * binOutcomeMass D (2 * m) l - ((2 * i.val + 2 : ℕ) : ℝ) * binMass D (2 * m) l
  let b2 : Fin (2 * m + 1) → ℝ := fun l =>
    ((2 * i.val : ℕ) : ℝ) * binMass D (2 * m) l - (2 * (m : ℝ)) * binOutcomeMass D (2 * m) l
  have hlin_decomp : ∀ (c : ℝ) (j : Fin (m + 1)),
      (m : ℝ) * binOutcomeMass D m j - c * binMass D m j =
      (if h : 0 < j.val then (1 / 2) * ((m : ℝ) * binOutcomeMass D (2 * m) ⟨2 * j.val - 1, by omega⟩ -
        c * binMass D (2 * m) ⟨2 * j.val - 1, by omega⟩) else 0) +
      ((m : ℝ) * binOutcomeMass D (2 * m) ⟨2 * j.val, by omega⟩ -
        c * binMass D (2 * m) ⟨2 * j.val, by omega⟩) +
      (if h : j.val < m then (1 / 2) * ((m : ℝ) * binOutcomeMass D (2 * m) ⟨2 * j.val + 1, by omega⟩ -
        c * binMass D (2 * m) ⟨2 * j.val + 1, by omega⟩) else 0) := by
    intro c j
    have hM : binMass D m j =
        (if h : 0 < j.val then (1 / 2) * binMass D (2 * m) ⟨2 * j.val - 1, by omega⟩ else 0) +
        binMass D (2 * m) ⟨2 * j.val, by omega⟩ +
        (if h : j.val < m then (1 / 2) * binMass D (2 * m) ⟨2 * j.val + 1, by omega⟩ else 0) := by
      unfold binMass
      have hterm : ∀ k : Fin r, D.pi k * softWeight m (D.p k) j =
          (if h : 0 < j.val then (1 / 2) * (D.pi k * softWeight (2 * m) (D.p k) ⟨2 * j.val - 1, by omega⟩) else 0) +
          D.pi k * softWeight (2 * m) (D.p k) ⟨2 * j.val, by omega⟩ +
          (if h : j.val < m then (1 / 2) * (D.pi k * softWeight (2 * m) (D.p k) ⟨2 * j.val + 1, by omega⟩) else 0) := by
        intro k
        rw [softWeight_double m (hD.2.2.1 k).1 (hD.2.2.1 k).2 j]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1; · congr 1; split_ifs <;> simp [Finset.mul_sum]
      · split_ifs <;> simp [Finset.mul_sum]
    have hQ : binOutcomeMass D m j =
        (if h : 0 < j.val then (1 / 2) * binOutcomeMass D (2 * m) ⟨2 * j.val - 1, by omega⟩ else 0) +
        binOutcomeMass D (2 * m) ⟨2 * j.val, by omega⟩ +
        (if h : j.val < m then (1 / 2) * binOutcomeMass D (2 * m) ⟨2 * j.val + 1, by omega⟩ else 0) := by
      unfold binOutcomeMass
      have hterm : ∀ k : Fin r, D.pi k * softWeight m (D.p k) j * D.q k =
          (if h : 0 < j.val then (1 / 2) * (D.pi k * softWeight (2 * m) (D.p k) ⟨2 * j.val - 1, by omega⟩ * D.q k) else 0) +
          (D.pi k * softWeight (2 * m) (D.p k) ⟨2 * j.val, by omega⟩ * D.q k) +
          (if h : j.val < m then (1 / 2) * (D.pi k * softWeight (2 * m) (D.p k) ⟨2 * j.val + 1, by omega⟩ * D.q k) else 0) := by
        intro k
        rw [softWeight_double m (hD.2.2.1 k).1 (hD.2.2.1 k).2 j]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1; · congr 1; split_ifs <;> simp [Finset.mul_sum]
      · split_ifs <;> simp [Finset.mul_sum]
    rw [hM, hQ]; split_ifs <;> ring
  let F : Fin (2 * m + 1) → ℝ := fun l =>
    if l.val ≤ 2 * i.val then max 0 (a2 l)
    else if l.val = 2 * i.val + 1 then (1 / 2) * max 0 (a2 l) + (1 / 2) * max 0 (b2 l)
    else max 0 (b2 l)
  have hsum_le : (∑ j : Fin (m + 1),
      if j.val ≤ i.val then
        max 0 ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
      else
        max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j)) ≤
      (1 / 2) * ∑ l : Fin (2 * m + 1), F l := by
    have hstep : ∀ j : Fin (m + 1),
        (if j.val ≤ i.val then
          max 0 ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
        else
          max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j)) ≤
        (if h : 0 < j.val then (1 / 4) * (if j.val ≤ i.val then max 0 (a2 ⟨2 * j.val - 1, by omega⟩)
          else max 0 (b2 ⟨2 * j.val - 1, by omega⟩)) else 0) +
        (1 / 2) * (if j.val ≤ i.val then max 0 (a2 ⟨2 * j.val, by omega⟩)
          else max 0 (b2 ⟨2 * j.val, by omega⟩)) +
        (if h : j.val < m then (1 / 4) * (if j.val ≤ i.val then max 0 (a2 ⟨2 * j.val + 1, by omega⟩)
          else max 0 (b2 ⟨2 * j.val + 1, by omega⟩)) else 0) := by
      intro j
      by_cases hji : j.val ≤ i.val
      · simp only [hji, ite_true]
        rw [hlin_decomp ((i.val + 1 : ℕ) : ℝ) j]
        refine le_trans (max_zero_add_le _ _) ?_
        refine le_trans (add_le_add (max_zero_add_le _ _) le_rfl) ?_
        have hscale : ∀ l : Fin (2 * m + 1),
            (m : ℝ) * binOutcomeMass D (2 * m) l - ((i.val + 1 : ℕ) : ℝ) * binMass D (2 * m) l =
            (1 / 2) * a2 l := fun l => by dsimp [a2]; push_cast; ring
        have hp1 : max 0 (if h : 0 < j.val then (1 / 2) * ((m : ℝ) * binOutcomeMass D (2 * m) ⟨2 * j.val - 1, by omega⟩ -
            ((i.val + 1 : ℕ) : ℝ) * binMass D (2 * m) ⟨2 * j.val - 1, by omega⟩) else 0) =
            if h : 0 < j.val then (1 / 4) * max 0 (a2 ⟨2 * j.val - 1, by omega⟩) else 0 := by
          split_ifs with h
          · rw [hscale, ← mul_assoc, max_zero_mul_of_nonneg (by norm_num)]; ring
          · simp
        have hp2 : max 0 ((m : ℝ) * binOutcomeMass D (2 * m) ⟨2 * j.val, by omega⟩ -
            ((i.val + 1 : ℕ) : ℝ) * binMass D (2 * m) ⟨2 * j.val, by omega⟩) =
            (1 / 2) * max 0 (a2 ⟨2 * j.val, by omega⟩) := by
          rw [hscale, max_zero_mul_of_nonneg (by norm_num)]
        have hp3 : max 0 (if h : j.val < m then (1 / 2) * ((m : ℝ) * binOutcomeMass D (2 * m) ⟨2 * j.val + 1, by omega⟩ -
            ((i.val + 1 : ℕ) : ℝ) * binMass D (2 * m) ⟨2 * j.val + 1, by omega⟩) else 0) =
            if h : j.val < m then (1 / 4) * max 0 (a2 ⟨2 * j.val + 1, by omega⟩) else 0 := by
          split_ifs with h
          · rw [hscale, ← mul_assoc, max_zero_mul_of_nonneg (by norm_num)]; ring
          · simp
        rw [hp1, hp2, hp3]
      · simp only [hji, ite_false]
        have hneg := hlin_decomp (i.val : ℝ) j
        have hrew : (i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j =
            (if h : 0 < j.val then (1 / 2) * ((i.val : ℝ) * binMass D (2 * m) ⟨2 * j.val - 1, by omega⟩ -
              (m : ℝ) * binOutcomeMass D (2 * m) ⟨2 * j.val - 1, by omega⟩) else 0) +
            ((i.val : ℝ) * binMass D (2 * m) ⟨2 * j.val, by omega⟩ -
              (m : ℝ) * binOutcomeMass D (2 * m) ⟨2 * j.val, by omega⟩) +
            (if h : j.val < m then (1 / 2) * ((i.val : ℝ) * binMass D (2 * m) ⟨2 * j.val + 1, by omega⟩ -
              (m : ℝ) * binOutcomeMass D (2 * m) ⟨2 * j.val + 1, by omega⟩) else 0) := by
          split_ifs at hneg ⊢ <;> linarith
        rw [hrew]
        refine le_trans (max_zero_add_le _ _) ?_
        refine le_trans (add_le_add (max_zero_add_le _ _) le_rfl) ?_
        have hscale : ∀ l : Fin (2 * m + 1),
            (i.val : ℝ) * binMass D (2 * m) l - (m : ℝ) * binOutcomeMass D (2 * m) l =
            (1 / 2) * b2 l := fun l => by dsimp [b2]; push_cast; ring
        have hp1 : max 0 (if h : 0 < j.val then (1 / 2) * ((i.val : ℝ) * binMass D (2 * m) ⟨2 * j.val - 1, by omega⟩ -
            (m : ℝ) * binOutcomeMass D (2 * m) ⟨2 * j.val - 1, by omega⟩) else 0) =
            if h : 0 < j.val then (1 / 4) * max 0 (b2 ⟨2 * j.val - 1, by omega⟩) else 0 := by
          split_ifs with h
          · rw [hscale, ← mul_assoc, max_zero_mul_of_nonneg (by norm_num)]; ring
          · simp
        have hp2 : max 0 ((i.val : ℝ) * binMass D (2 * m) ⟨2 * j.val, by omega⟩ -
            (m : ℝ) * binOutcomeMass D (2 * m) ⟨2 * j.val, by omega⟩) =
            (1 / 2) * max 0 (b2 ⟨2 * j.val, by omega⟩) := by
          rw [hscale, max_zero_mul_of_nonneg (by norm_num)]
        have hp3 : max 0 (if h : j.val < m then (1 / 2) * ((i.val : ℝ) * binMass D (2 * m) ⟨2 * j.val + 1, by omega⟩ -
            (m : ℝ) * binOutcomeMass D (2 * m) ⟨2 * j.val + 1, by omega⟩) else 0) =
            if h : j.val < m then (1 / 4) * max 0 (b2 ⟨2 * j.val + 1, by omega⟩) else 0 := by
          split_ifs with h
          · rw [hscale, ← mul_assoc, max_zero_mul_of_nonneg (by norm_num)]; ring
          · simp
        rw [hp1, hp2, hp3]
    refine le_trans (Finset.sum_le_sum fun j _ => hstep j) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hS1 : (∑ j : Fin (m + 1), if h : 0 < j.val then
          (1 / 4) * (if j.val ≤ i.val then max 0 (a2 ⟨2 * j.val - 1, by omega⟩)
            else max 0 (b2 ⟨2 * j.val - 1, by omega⟩)) else 0) =
        ∑ l : Fin (2 * m + 1), if l.val % 2 = 1 then
          (1 / 4) * (if l.val + 1 ≤ 2 * i.val then max 0 (a2 l) else max 0 (b2 l)) else 0 := by
      have hL : (∑ j : Fin (m + 1), if h : 0 < j.val then
            (1 / 4) * (if j.val ≤ i.val then max 0 (a2 ⟨2 * j.val - 1, by omega⟩)
              else max 0 (b2 ⟨2 * j.val - 1, by omega⟩)) else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => 0 < j.val),
            (if h : 0 < j.val then
              (1 / 4) * (if j.val ≤ i.val then max 0 (a2 ⟨2 * j.val - 1, by omega⟩)
                else max 0 (b2 ⟨2 * j.val - 1, by omega⟩)) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by by_cases h : 0 < j.val <;> simp [h]
      rw [hL, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => ⟨2 * j.val - 1, by omega⟩) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · intro j1 h1 j2 h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hlLt := l.isLt
        exact ⟨⟨(l.val + 1) / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [hj, dite_true]
        have hiff : j.val ≤ i.val ↔ 2 * j.val - 1 + 1 ≤ 2 * i.val := by omega
        simp only [hiff]
    have hS2 : (∑ j : Fin (m + 1), (1 / 2) * (if j.val ≤ i.val then max 0 (a2 ⟨2 * j.val, by omega⟩)
          else max 0 (b2 ⟨2 * j.val, by omega⟩))) =
        ∑ l : Fin (2 * m + 1), if l.val % 2 = 0 then
          (1 / 2) * (if l.val ≤ 2 * i.val then max 0 (a2 l) else max 0 (b2 l)) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => ⟨2 * j.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro j1 _ j2 _ heq; have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact ⟨⟨l.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro j _
        have hiff : j.val ≤ i.val ↔ 2 * j.val ≤ 2 * i.val := by omega
        simp only [hiff]
    have hS3 : (∑ j : Fin (m + 1), if h : j.val < m then
          (1 / 4) * (if j.val ≤ i.val then max 0 (a2 ⟨2 * j.val + 1, by omega⟩)
            else max 0 (b2 ⟨2 * j.val + 1, by omega⟩)) else 0) =
        ∑ l : Fin (2 * m + 1), if l.val % 2 = 1 then
          (1 / 4) * (if l.val ≤ 2 * i.val + 1 then max 0 (a2 l) else max 0 (b2 l)) else 0 := by
      have hL : (∑ j : Fin (m + 1), if h : j.val < m then
            (1 / 4) * (if j.val ≤ i.val then max 0 (a2 ⟨2 * j.val + 1, by omega⟩)
              else max 0 (b2 ⟨2 * j.val + 1, by omega⟩)) else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.val < m),
            (if h : j.val < m then
              (1 / 4) * (if j.val ≤ i.val then max 0 (a2 ⟨2 * j.val + 1, by omega⟩)
                else max 0 (b2 ⟨2 * j.val + 1, by omega⟩)) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by by_cases h : j.val < m <;> simp [h]
      rw [hL, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj => ⟨2 * j.val + 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · intro j1 _ j2 _ heq; have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hlLt := l.isLt
        exact ⟨⟨l.val / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [hj, dite_true]
        have hiff : j.val ≤ i.val ↔ 2 * j.val + 1 ≤ 2 * i.val + 1 := by omega
        simp only [hiff]
    rw [hS1, hS2, hS3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun l _ => ?_)
    dsimp [F]
    by_cases hev : l.val % 2 = 0
    · have hne_odd : ¬ (l.val = 2 * i.val + 1) := by omega
      simp only [hev, hne_odd, ite_true, ite_false]
      by_cases hle : l.val ≤ 2 * i.val <;> simp [hle]
    · have h1 : l.val % 2 = 1 := by omega
      have h10 : ¬ (1 = 0) := by omega
      simp only [h1, h10, ite_false, ite_true, add_zero]
      by_cases hle : l.val ≤ 2 * i.val
      · have h1' : l.val + 1 ≤ 2 * i.val := by omega
        have h2' : l.val ≤ 2 * i.val + 1 := by omega
        simp only [hle, h1', h2', ite_true]; ring
      · by_cases heq : l.val = 2 * i.val + 1
        · have h1' : ¬ (l.val + 1 ≤ 2 * i.val) := by omega
          have h2' : l.val ≤ 2 * i.val + 1 := by omega
          simp only [hle, h1', h2', ite_false, ite_true]
          simp only [heq, ite_true]; ring
        · have h1' : ¬ (l.val + 1 ≤ 2 * i.val) := by omega
          have h2' : ¬ (l.val ≤ 2 * i.val + 1) := by omega
          simp only [hle, heq, h1', h2', ite_false]; ring
  let i0 : Fin (2 * m + 1) := ⟨2 * i.val, by omega⟩
  let i1 : Fin (2 * m + 1) := ⟨2 * i.val + 1, by omega⟩
  have hF_le : ∀ l : Fin (2 * m + 1),
      F l ≤ (1 / 2) * ((if l.val ≤ i0.val then
          max 0 (((2 * m : ℕ) : ℝ) * binOutcomeMass D (2 * m) l - ((i0.val + 1 : ℕ) : ℝ) * binMass D (2 * m) l)
        else
          max 0 ((i0.val : ℝ) * binMass D (2 * m) l - ((2 * m : ℕ) : ℝ) * binOutcomeMass D (2 * m) l)) +
        (if l.val ≤ i1.val then
          max 0 (((2 * m : ℕ) : ℝ) * binOutcomeMass D (2 * m) l - ((i1.val + 1 : ℕ) : ℝ) * binMass D (2 * m) l)
        else
          max 0 ((i1.val : ℝ) * binMass D (2 * m) l - ((2 * m : ℕ) : ℝ) * binOutcomeMass D (2 * m) l))) := by
    intro l
    have hbm := binMass_nonneg hD (2 * m) l
    dsimp [F, a2, b2, i0, i1]
    by_cases hle0 : l.val ≤ 2 * i.val
    · have hle1 : l.val ≤ 2 * i.val + 1 := by omega
      simp only [hle0, hle1, ite_true]
      have hcmp : ((2 * m : ℕ) : ℝ) * binOutcomeMass D (2 * m) l - ((2 * i.val + 2 : ℕ) : ℝ) * binMass D (2 * m) l ≤
          ((2 * m : ℕ) : ℝ) * binOutcomeMass D (2 * m) l - ((2 * i.val + 1 : ℕ) : ℝ) * binMass D (2 * m) l := by
        push_cast; nlinarith
      have hmx := max_le_max_left (0 : ℝ) hcmp
      have hcast2 : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
      rw [hcast2]
      have hcast_i2 : ((2 * i.val + 1 + 1 : ℕ) : ℝ) = ((2 * i.val + 2 : ℕ) : ℝ) := by norm_cast
      rw [hcast_i2]; linarith
    · by_cases heq1 : l.val = 2 * i.val + 1
      · have hle1 : l.val ≤ 2 * i.val + 1 := by omega
        simp only [hle0, hle1, ite_false, ite_true]
        simp only [heq1, ite_true]
        have hcast2 : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
        have hcast_i2 : ((2 * i.val + 1 + 1 : ℕ) : ℝ) = ((2 * i.val + 2 : ℕ) : ℝ) := by norm_cast
        rw [hcast2, hcast_i2]; linarith
      · have hnot1 : ¬ (l.val ≤ 2 * i.val + 1) := by omega
        simp only [hle0, heq1, hnot1, ite_false]
        have hcmp : ((2 * i.val : ℕ) : ℝ) * binMass D (2 * m) l - ((2 * m : ℕ) : ℝ) * binOutcomeMass D (2 * m) l ≤
            ((2 * i.val + 1 : ℕ) : ℝ) * binMass D (2 * m) l - ((2 * m : ℕ) : ℝ) * binOutcomeMass D (2 * m) l := by
          push_cast; nlinarith
        have hmx := max_le_max_left (0 : ℝ) hcmp
        have hcast2 : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
        rw [hcast2]; linarith
  have havg : scfdl D m i ≤ (scfdl D (2 * m) i0 + scfdl D (2 * m) i1) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one (le_of_lt hmR))
    have h2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 * m + 1)))) fun l _ => hF_le l)
      (show (0 : ℝ) ≤ 1 / (2 * (m : ℝ)) by positivity)
    have hsimp1 : (1 / (m : ℝ)) * ((1 / 2) * ∑ l : Fin (2 * m + 1), F l) =
        (1 / (2 * (m : ℝ))) * ∑ l : Fin (2 * m + 1), F l := by ring
    have hsimp2 : (1 / (2 * (m : ℝ))) * ∑ l : Fin (2 * m + 1), (1 / 2) *
        ((if l.val ≤ i0.val then
            max 0 (((2 * m : ℕ) : ℝ) * binOutcomeMass D (2 * m) l - ((i0.val + 1 : ℕ) : ℝ) * binMass D (2 * m) l)
          else
            max 0 ((i0.val : ℝ) * binMass D (2 * m) l - ((2 * m : ℕ) : ℝ) * binOutcomeMass D (2 * m) l)) +
          (if l.val ≤ i1.val then
            max 0 (((2 * m : ℕ) : ℝ) * binOutcomeMass D (2 * m) l - ((i1.val + 1 : ℕ) : ℝ) * binMass D (2 * m) l)
          else
            max 0 ((i1.val : ℝ) * binMass D (2 * m) l - ((2 * m : ℕ) : ℝ) * binOutcomeMass D (2 * m) l))) =
        (scfdl D (2 * m) i0 + scfdl D (2 * m) i1) / 2 := by
      unfold scfdl
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hcast2 : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      rw [hcast2]; ring
    have hsc : scfdl D m i = (1 / (m : ℝ)) * ∑ j : Fin (m + 1),
        if j.val ≤ i.val then
          max 0 ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
        else
          max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j) := rfl
    linarith
  have hi0_le := scfdl_le_scdl_m D i0
  have hi1_le := scfdl_le_scdl_m D i1
  linarith

/-! ### 2. `A2 Lem. 3.4` (`SCDL_m ≤ VCDL ≤ CDL`, `SCDL ≤ CDL`), `A2 Thm. 4.2` & `foundationSpec_holds` -/

/-- Exact `softWeight` upper-tail sum over `j > i` on `[0, 1]`. -/
theorem softWeight_upper_sum {m : ℕ} (hm : 1 ≤ m) (i : Fin m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ j : Fin (m + 1), if i.val < j.val then softWeight m p j else 0) =
      if p ≤ (i.val : ℝ) / (m : ℝ) then 0
      else if ((i.val + 1 : ℕ) : ℝ) / (m : ℝ) ≤ p then 1
      else (m : ℝ) * p - (i.val : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hlo : p ≤ (i.val : ℝ) / (m : ℝ)
  · simp only [hlo, ite_true]
    have hmp : (m : ℝ) * p ≤ (i.val : ℝ) := (le_div_iff₀' hmR).mp hlo
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · have hge1 : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
      push_cast at hge1
      unfold softWeight
      rw [abs_of_nonpos (by linarith)]; exact max_eq_left (by linarith)
    · rfl
  · by_cases hhi : ((i.val + 1 : ℕ) : ℝ) / (m : ℝ) ≤ p
    · simp only [hlo, hhi, ite_false, ite_true]
      have hmp : ((i.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) * p := (div_le_iff₀' hmR).mp hhi
      push_cast at hmp
      have hbot : ∀ j : Fin (m + 1), ¬ (i.val < j.val) → softWeight m p j = 0 := by
        intro j hij
        have hle : (j.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr (by omega)
        unfold softWeight
        rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
      calc
        (∑ j : Fin (m + 1), if i.val < j.val then softWeight m p j else 0)
            = ∑ j : Fin (m + 1), softWeight m p j :=
              Finset.sum_congr rfl fun j _ => by
                by_cases h : i.val < j.val
                · simp [h]
                · simp [h, hbot j h]
        _ = 1 := (softWeight_moments hm hp0 hp1).1
    · simp only [hlo, hhi, ite_false]
      have h1 : (i.val : ℝ) < (m : ℝ) * p := (div_lt_iff₀' hmR).mp (not_le.mp hlo)
      have h2 : (m : ℝ) * p < (i.val : ℝ) + 1 := by
        have hlt := (lt_div_iff₀' hmR).mp (not_le.mp hhi)
        push_cast at hlt; linarith
      let idx1 : Fin (m + 1) := ⟨i.val + 1, by omega⟩
      have hother : ∀ j : Fin (m + 1), j ≠ idx1 →
          (if i.val < j.val then softWeight m p j else 0) = 0 := by
        intro j hj
        split_ifs with hij
        · have hge2 : ((i.val + 2 : ℕ) : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr (by
            have hne : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h); omega)
          push_cast at hge2
          unfold softWeight
          rw [abs_of_nonpos (by linarith)]; exact max_eq_left (by linarith)
        · rfl
      rw [Finset.sum_eq_single idx1 (fun j _ hj => hother j hj) (by simp)]
      have hlt_idx : i.val < idx1.val := by dsimp [idx1]; omega
      simp only [hlt_idx, ite_true, softWeight, idx1]; push_cast
      rw [abs_of_nonpos (by linarith)]
      have : 1 - -((m : ℝ) * p - ((i.val : ℝ) + 1)) = (m : ℝ) * p - (i.val : ℝ) := by ring
      rw [this]; exact max_eq_right (by linarith)

/-- Exact `A2 Lem. 3.4`: `SCDL_m(D) ≤ VCDL(D)`. -/
theorem scdl_m_le_vcdl {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m) :
    scdl_m D m ≤ vcdl D := by
  rw [scdl_m_le_iff]
  intro i
  by_cases hi_top : i.val = m
  · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi_top
    rw [this, scfdl_top_eq_zero hD]; exact vcdl_nonneg hD
  have hi : i.val < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℝ := (i.val : ℝ) / (m : ℝ)
  let b : ℝ := ((i.val + 1 : ℕ) : ℝ) / (m : ℝ)
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (le_of_lt hmR)
  have hb1 : b ≤ 1 := (div_le_one hmR).mpr (Nat.cast_le.mpr (by omega))
  have hjensen : scfdl D m i ≤ ∑ k : Fin r, D.pi k *
      ((1 - ∑ j : Fin (m + 1), if i.val < j.val then softWeight m (D.p k) j else 0) *
          max 0 (D.q k - b) +
       (∑ j : Fin (m + 1), if i.val < j.val then softWeight m (D.p k) j else 0) *
          max 0 (a - D.q k)) := by
    have hsplit_j : ∀ j : Fin (m + 1),
        (if j.val ≤ i.val then
          max 0 ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
        else
          max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j)) ≤
        ∑ k : Fin r, (m : ℝ) * (D.pi k * softWeight m (D.p k) j *
          (if j.val ≤ i.val then max 0 (D.q k - b) else max 0 (a - D.q k))) := by
      intro j
      by_cases hji : j.val ≤ i.val
      · simp only [hji, ite_true]
        have hrew : (m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j =
            ∑ k : Fin r, (m : ℝ) * (D.pi k * softWeight m (D.p k) j) * (D.q k - b) := by
          unfold binOutcomeMass binMass
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [b]; field_simp [ne_of_gt hmR]
        rw [hrew]
        refine le_trans (max_zero_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
        have hnn : 0 ≤ (m : ℝ) * (D.pi k * softWeight m (D.p k) j) :=
          mul_nonneg (le_of_lt hmR) (mul_nonneg (hD.1 k) (softWeight_nonneg m (D.p k) j))
        rw [max_zero_mul_of_nonneg hnn]; ring
      · simp only [hji, ite_false]
        have hrew : (i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j =
            ∑ k : Fin r, (m : ℝ) * (D.pi k * softWeight m (D.p k) j) * (a - D.q k) := by
          unfold binOutcomeMass binMass
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [a]; field_simp [ne_of_gt hmR]
        rw [hrew]
        refine le_trans (max_zero_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
        have hnn : 0 ≤ (m : ℝ) * (D.pi k * softWeight m (D.p k) j) :=
          mul_nonneg (le_of_lt hmR) (mul_nonneg (hD.1 k) (softWeight_nonneg m (D.p k) j))
        rw [max_zero_mul_of_nonneg hnn]; ring
    calc
      scfdl D m i
          ≤ (1 / (m : ℝ)) * ∑ j : Fin (m + 1), ∑ k : Fin r,
              (m : ℝ) * (D.pi k * softWeight m (D.p k) j *
                (if j.val ≤ i.val then max 0 (D.q k - b) else max 0 (a - D.q k))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hsplit_j j)
              (div_nonneg zero_le_one (le_of_lt hmR))
      _ = ∑ k : Fin r, D.pi k * ∑ j : Fin (m + 1), softWeight m (D.p k) j *
            (if j.val ≤ i.val then max 0 (D.q k - b) else max 0 (a - D.q k)) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by field_simp [ne_of_gt hmR]
      _ = _ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            have hcomp : (∑ j : Fin (m + 1), if j.val ≤ i.val then softWeight m (D.p k) j else 0) =
                1 - ∑ j : Fin (m + 1), if i.val < j.val then softWeight m (D.p k) j else 0 := by
              have hadd : (∑ j : Fin (m + 1), if j.val ≤ i.val then softWeight m (D.p k) j else 0) +
                  (∑ j : Fin (m + 1), if i.val < j.val then softWeight m (D.p k) j else 0) =
                  ∑ j : Fin (m + 1), softWeight m (D.p k) j := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by
                  by_cases h : j.val ≤ i.val
                  · simp [h, not_lt.mpr h]
                  · simp [h, show i.val < j.val by omega]
              linarith [(softWeight_moments hm (hD.2.2.1 k).1 (hD.2.2.1 k).2).1]
            rw [← hcomp, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by
              by_cases h : j.val ≤ i.val
              · simp [h, not_lt.mpr h]
              · simp [h, show i.val < j.val by omega]
  let S0 : Finset ℝ := insert 0 (insert 1
    (((Finset.univ.image D.p).filter (fun x => a ≤ x ∧ x ≤ b)).image (fun x => (m : ℝ) * (x - a))))
  have hS0_0 : (0 : ℝ) ∈ S0 := Finset.mem_insert_self _ _
  have hS0_1 : (1 : ℝ) ∈ S0 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hS0_sub : ∀ x ∈ S0, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [S0, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hx
    rcases hx with rfl | rfl | ⟨y, ⟨_, hy1, hy2⟩, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · have hba : (m : ℝ) * (b - a) = 1 := by dsimp [a, b]; push_cast; field_simp [ne_of_gt hmR]; ring
      exact ⟨mul_nonneg (le_of_lt hmR) (sub_nonneg.mpr hy1), by nlinarith⟩
  rcases exists_sorted_unit_grid S0 hS0_0 hS0_1 hS0_sub with ⟨T, s, hT, hs, hs0, hsT, hmemS0, _⟩
  let u : Fin (T + 1) → ℝ := fun idx => a + s idx / (m : ℝ)
  have hu_strict : StrictMono u := fun _ _ h => by
    dsimp [u]; linarith [div_lt_div_of_pos_right (hs h) hmR]
  have hu0 : u ⟨0, Nat.zero_lt_succ T⟩ = a := by
    dsimp [u]; rw [show s 0 = 0 from hs0]; simp
  have huT : u ⟨T, Nat.lt_succ_self T⟩ = b := by
    dsimp [u, a, b]; rw [hsT]; push_cast; field_simp [ne_of_gt hmR]
  have hsum_w : ∑ t : Fin T, (s t.succ - s t.castSucc) = 1 := by
    let g : ℕ → ℝ := fun n => if h : n < T + 1 then s ⟨n, h⟩ else 0
    have hbij : ∑ t : Fin T, (s t.succ - s t.castSucc) =
        ∑ n ∈ Finset.range T, (g (n + 1) - g n) := by
      refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_range.mpr t.isLt
      · intro t1 _ t2 _ h; exact Fin.ext h
      · intro n hn; exact ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩
      · intro t _
        have h1 : t.val < T + 1 := Nat.lt_succ_of_lt t.isLt
        have h2 : t.val + 1 < T + 1 := Nat.succ_lt_succ t.isLt
        simp only [g, h1, h2, dite_true]; rfl
    rw [hbij, Finset.sum_range_sub g T]
    simp only [g, Nat.lt_succ_self T, Nat.zero_lt_succ T, dite_true, hsT, hs0]; ring
  have havg_atom : ∀ k : Fin r,
      (1 - ∑ j : Fin (m + 1), if i.val < j.val then softWeight m (D.p k) j else 0) * max 0 (D.q k - b) +
      (∑ j : Fin (m + 1), if i.val < j.val then softWeight m (D.p k) j else 0) * max 0 (a - D.q k) ≤
      ∑ t : Fin T, (s t.succ - s t.castSucc) *
        (if D.p k < (u t.castSucc + u t.succ) / 2 then
          max 0 (D.q k - (u t.castSucc + u t.succ) / 2)
        else
          max 0 ((u t.castSucc + u t.succ) / 2 - D.q k)) := by
    intro k
    have hsw : (∑ j : Fin (m + 1), if i.val < j.val then softWeight m (D.p k) j else 0) =
        if D.p k ≤ a then 0 else if b ≤ D.p k then 1 else (m : ℝ) * D.p k - (i.val : ℝ) :=
      softWeight_upper_sum hm ⟨i.val, hi⟩ (hD.2.2.1 k).1 (hD.2.2.1 k).2
    have hmid_ab : ∀ t : Fin T, a < (u t.castSucc + u t.succ) / 2 ∧
        (u t.castSucc + u t.succ) / 2 < b := fun t => by
      have h1 : a ≤ u t.castSucc := hu0 ▸ hu_strict.monotone (Nat.zero_le _)
      have h2 : u t.castSucc < u t.succ := hu_strict Fin.castSucc_lt_succ
      have h3 : u t.succ ≤ b := huT ▸ hu_strict.monotone (Nat.lt_succ_iff.mp t.succ.isLt)
      exact ⟨by linarith, by linarith⟩
    rw [hsw]
    by_cases hlo : D.p k ≤ a
    · simp only [hlo, ite_true, sub_zero, one_mul, zero_mul, add_zero]
      calc
        max 0 (D.q k - b) = (∑ t : Fin T, (s t.succ - s t.castSucc)) * max 0 (D.q k - b) := by
            rw [hsum_w, one_mul]
        _ = ∑ t : Fin T, (s t.succ - s t.castSucc) * max 0 (D.q k - b) := Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum fun t _ => by
            have hd : 0 ≤ s t.succ - s t.castSucc := sub_nonneg.mpr (le_of_lt (hs Fin.castSucc_lt_succ))
            have hm1 := hmid_ab t
            rw [ite_eq_left_iff.mpr (fun h => absurd (lt_of_le_of_lt hlo hm1.1) h)]
            exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith)) hd
    · by_cases hhi : b ≤ D.p k
      · simp only [hlo, hhi, ite_false, ite_true, sub_self, zero_mul, one_mul, zero_add]
        calc
          max 0 (a - D.q k) = (∑ t : Fin T, (s t.succ - s t.castSucc)) * max 0 (a - D.q k) := by
              rw [hsum_w, one_mul]
          _ = ∑ t : Fin T, (s t.succ - s t.castSucc) * max 0 (a - D.q k) := Finset.sum_mul _ _ _
          _ ≤ _ := Finset.sum_le_sum fun t _ => by
              have hd : 0 ≤ s t.succ - s t.castSucc := sub_nonneg.mpr (le_of_lt (hs Fin.castSucc_lt_succ))
              have hm1 := hmid_ab t
              rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (le_of_lt (lt_of_lt_of_le hm1.2 hhi))))]
              exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith)) hd
      · simp only [hlo, hhi, ite_false]
        have hp_ab : a ≤ D.p k ∧ D.p k ≤ b := ⟨le_of_lt (not_le.mp hlo), le_of_lt (not_le.mp hhi)⟩
        have hmem_p : (m : ℝ) * (D.p k - a) ∈ S0 := by
          refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          exact Finset.mem_image.mpr ⟨D.p k, Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), hp_ab⟩, rfl⟩
        rcases hmemS0 _ hmem_p with ⟨idx, hidx⟩
        have hux : u idx = D.p k := by dsimp [u]; rw [hidx]; field_simp [ne_of_gt hmR]; ring
        have hs_eq : s idx = (m : ℝ) * D.p k - (i.val : ℝ) := by
          rw [hidx]; dsimp [a]; field_simp [ne_of_gt hmR]
        let g : ℕ → ℝ := fun n => if h : n < T + 1 then s ⟨n, h⟩ else 0
        have hpref : (∑ t : Fin T, if t.val < idx.val then s t.succ - s t.castSucc else 0) = s idx := by
          rw [← Finset.sum_filter]
          have hbij : (∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < idx.val), (s t.succ - s t.castSucc)) =
              ∑ n ∈ Finset.range idx.val, (g (n + 1) - g n) := by
            refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; exact Finset.mem_range.mpr ht
            · intro t1 _ t2 _ h; exact Fin.ext h
            · intro n hn
              have hn' := Finset.mem_range.mp hn
              exact ⟨⟨n, lt_of_lt_of_le hn' (Nat.lt_succ_iff.mp idx.isLt)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
            · intro t _
              have h1 : t.val < T + 1 := Nat.lt_succ_of_lt t.isLt
              have h2 : t.val + 1 < T + 1 := Nat.succ_lt_succ t.isLt
              simp only [g, h1, h2, dite_true]; rfl
          rw [hbij, Finset.sum_range_sub g idx.val]
          simp only [g, idx.isLt, Nat.zero_lt_succ T, dite_true, Fin.eta, hs0, sub_zero]
        have hsuff : (∑ t : Fin T, if idx.val ≤ t.val then s t.succ - s t.castSucc else 0) = 1 - s idx := by
          have htot : (∑ t : Fin T, if t.val < idx.val then s t.succ - s t.castSucc else 0) +
              (∑ t : Fin T, if idx.val ≤ t.val then s t.succ - s t.castSucc else 0) = 1 := by
            rw [← Finset.sum_add_distrib, ← hsum_w]
            refine Finset.sum_congr rfl fun t _ => by
              by_cases h : t.val < idx.val
              · simp [h, not_le.mpr h]
              · simp [h, not_lt.mp h]
          linarith
        rw [← hs_eq, ← hsuff, ← hpref, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        have hd : 0 ≤ s t.succ - s t.castSucc := sub_nonneg.mpr (le_of_lt (hs Fin.castSucc_lt_succ))
        have hm1 := hmid_ab t
        by_cases hti : t.val < idx.val
        · have hnot : ¬ (idx.val ≤ t.val) := not_le.mpr hti
          have hlt_u : (u t.castSucc + u t.succ) / 2 < D.p k := by
            rw [← hux]
            have h1 : u t.castSucc < u t.succ := hu_strict Fin.castSucc_lt_succ
            have h2 : u t.succ ≤ u idx := hu_strict.monotone (show t.succ ≤ idx from hti)
            linarith
          simp only [hti, hnot, ite_false, ite_true, zero_mul, zero_add,
            not_lt.mpr (le_of_lt hlt_u)]
          exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith)) hd
        · have hge : idx.val ≤ t.val := not_lt.mp hti
          have hgt_u : D.p k < (u t.castSucc + u t.succ) / 2 := by
            rw [← hux]
            have h1 : u idx ≤ u t.castSucc := hu_strict.monotone (show idx ≤ t.castSucc from hge)
            have h2 : u t.castSucc < u t.succ := hu_strict Fin.castSucc_lt_succ
            linarith
          simp only [hti, hge, ite_false, ite_true, zero_mul, add_zero, hgt_u]
          exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith)) hd
  calc
    scfdl D m i
        ≤ ∑ k : Fin r, D.pi k * ∑ t : Fin T, (s t.succ - s t.castSucc) *
            (if D.p k < (u t.castSucc + u t.succ) / 2 then
              max 0 (D.q k - (u t.castSucc + u t.succ) / 2)
            else
              max 0 ((u t.castSucc + u t.succ) / 2 - D.q k)) :=
          le_trans hjensen (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (havg_atom k) (hD.1 k))
    _ = ∑ t : Fin T, (s t.succ - s t.castSucc) * vcdlAtLeft D ((u t.castSucc + u t.succ) / 2) := by
          have hexp : ∀ k : Fin r, D.pi k * ∑ t : Fin T, (s t.succ - s t.castSucc) *
              (if D.p k < (u t.castSucc + u t.succ) / 2 then
                max 0 (D.q k - (u t.castSucc + u t.succ) / 2)
              else
                max 0 ((u t.castSucc + u t.succ) / 2 - D.q k)) =
              ∑ t : Fin T, (s t.succ - s t.castSucc) * (D.pi k *
                (if D.p k < (u t.castSucc + u t.succ) / 2 then
                  max 0 (D.q k - (u t.castSucc + u t.succ) / 2)
                else
                  max 0 ((u t.castSucc + u t.succ) / 2 - D.q k))) := fun k => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
          rw [Finset.sum_congr rfl fun k _ => hexp k, Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum]; rfl
    _ ≤ ∑ t : Fin T, (s t.succ - s t.castSucc) * vcdl D := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hd : 0 ≤ s t.succ - s t.castSucc := sub_nonneg.mpr (le_of_lt (hs Fin.castSucc_lt_succ))
          have h1 : a ≤ u t.castSucc := hu0 ▸ hu_strict.monotone (Nat.zero_le _)
          have h2 : u t.castSucc < u t.succ := hu_strict Fin.castSucc_lt_succ
          have h3 : u t.succ ≤ b := huT ▸ hu_strict.monotone (Nat.lt_succ_iff.mp t.succ.isLt)
          exact mul_le_mul_of_nonneg_left (vcdlAtLeft_le_vcdl hD (by linarith) (by linarith)) hd
    _ = vcdl D := by rw [← Finset.sum_mul, hsum_w, one_mul]

theorem scdl_nonempty {r : ℕ} (D : CalDist r) :
    { x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = max (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ)) }.Nonempty :=
  ⟨max (scdl_m D (2 ^ 1)) (1 / ((2 ^ 1 : ℕ) : ℝ)), 1, le_rfl, rfl⟩

theorem scdl_bddBelow {r : ℕ} (D : CalDist r) :
    BddBelow { x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = max (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ)) } := by
  refine ⟨0, ?_⟩
  rintro x ⟨k, _, rfl⟩
  exact le_trans (scdl_m_nonneg D) (le_max_left _ _)

theorem scdl_nonneg {r : ℕ} (D : CalDist r) : 0 ≤ scdl D :=
  le_csInf (scdl_nonempty D) fun _ ⟨_, _, hx⟩ => hx ▸ le_trans (scdl_m_nonneg D) (le_max_left _ _)

theorem scdl_le_dyadic {r : ℕ} (D : CalDist r) {k : ℕ} (hk : 1 ≤ k) :
    scdl D ≤ max (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ)) :=
  csInf_le (scdl_bddBelow D) ⟨k, hk, rfl⟩

/-- Exact `A2 Lem. 3.4`: `SCDL(D) ≤ CDL(D)`. -/
theorem scdl_le_cdl {r : ℕ} {D : CalDist r} (hD : D.Valid) :
    scdl D ≤ cdl D := by
  by_contra hgt
  push Not at hgt
  have hcdl0 : 0 ≤ cdl D := cdl_nonneg hD
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  rcases exists_pow_lt_of_lt_one (show (0 : ℝ) < scdl D - cdl D by linarith) hhalf with ⟨k0, hk0⟩
  let k := k0 + 1
  have hk1 : 1 ≤ k := by omega
  have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have h1 : scdl_m D (2 ^ k) ≤ cdl D := le_trans (scdl_m_le_vcdl hD hpow_ge) (vcdl_le_cdl hD)
  have h2 : 1 / ((2 ^ k : ℕ) : ℝ) < scdl D - cdl D := by
    have hpow_eq : (1 / 2 : ℝ) ^ k0 = 1 / ((2 ^ k0 : ℕ) : ℝ) := by rw [one_div_pow]; push_cast; rfl
    have h2pos : (0 : ℝ) < ((2 ^ k0 : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hstep : 1 / ((2 ^ k : ℕ) : ℝ) ≤ 1 / ((2 ^ k0 : ℕ) : ℝ) := by
      have : ((2 ^ k0 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) (by omega))
      exact one_div_le_one_div_of_le h2pos this
    linarith
  have hle := scdl_le_dyadic D hk1
  have hmax_lt : max (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ)) < scdl D :=
    max_lt (by linarith) (by linarith)
  linarith

/-- Exact `A2 Thm. 4.2` VCDL bound: `VCDL(D_m) ≤ SCDL_m(D) + 1 / m`. -/
theorem vcdl_softBinnedDist_le {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m) :
    vcdl (softBinnedDist D m) ≤ scdl_m D m + 1 / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDm := softBinnedDist_valid hD hm
  rw [vcdl_le_iff hDm]
  have hbin_q : ∀ j : Fin (m + 1),
      (softBinnedDist D m).pi j * (softBinnedDist D m).q j = binOutcomeMass D m j := by
    intro j; dsimp [softBinnedDist]
    split_ifs with hz
    · have hb := binOutcomeMass_bounds hD m j; linarith
    · exact mul_div_cancel₀ _ hz
  have hterm_hi : ∀ (j : Fin (m + 1)) (c : ℝ),
      (softBinnedDist D m).pi j * max 0 ((softBinnedDist D m).q j - c) =
      (1 / (m : ℝ)) * max 0 ((m : ℝ) * binOutcomeMass D m j - ((m : ℝ) * c) * binMass D m j) := by
    intro j c
    rw [← max_zero_mul_of_nonneg (hDm.1 j), mul_sub, hbin_q j]
    have h1 : (m : ℝ) * binOutcomeMass D m j - ((m : ℝ) * c) * binMass D m j =
        (m : ℝ) * (binOutcomeMass D m j - (softBinnedDist D m).pi j * c) := by
      dsimp [softBinnedDist]; ring
    rw [h1, max_zero_mul_of_nonneg (le_of_lt hmR)]
    field_simp [ne_of_gt hmR]
  have hterm_lo : ∀ (j : Fin (m + 1)) (c : ℝ),
      (softBinnedDist D m).pi j * max 0 (c - (softBinnedDist D m).q j) =
      (1 / (m : ℝ)) * max 0 (((m : ℝ) * c) * binMass D m j - (m : ℝ) * binOutcomeMass D m j) := by
    intro j c
    rw [← max_zero_mul_of_nonneg (hDm.1 j), mul_sub, hbin_q j]
    have h1 : ((m : ℝ) * c) * binMass D m j - (m : ℝ) * binOutcomeMass D m j =
        (m : ℝ) * ((softBinnedDist D m).pi j * c - binOutcomeMass D m j) := by
      dsimp [softBinnedDist]; ring
    rw [h1, max_zero_mul_of_nonneg (le_of_lt hmR)]
    field_simp [ne_of_gt hmR]
  intro μ hμ0 hμ1
  have hbound_idx : ∀ (i : Fin (m + 1)), (i.val : ℝ) / (m : ℝ) ≤ μ → μ ≤ ((i.val + 1 : ℕ) : ℝ) / (m : ℝ) →
      (∑ j : Fin (m + 1), (softBinnedDist D m).pi j *
        (if j.val ≤ i.val then max 0 ((softBinnedDist D m).q j - μ)
         else max 0 (μ - (softBinnedDist D m).q j))) ≤ scdl_m D m + 1 / (m : ℝ) := by
    intro i h1 h2
    have hle_sum : (∑ j : Fin (m + 1), (softBinnedDist D m).pi j *
        (if j.val ≤ i.val then max 0 ((softBinnedDist D m).q j - μ)
         else max 0 (μ - (softBinnedDist D m).q j))) ≤
        scfdl D m i + (∑ j : Fin (m + 1), (softBinnedDist D m).pi j * (1 / (m : ℝ))) := by
      unfold scfdl
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hbm := binMass_nonneg hD m j
      by_cases hji : j.val ≤ i.val
      · simp only [hji, ite_true]
        rw [hterm_hi j μ]
        have hstep : max 0 ((m : ℝ) * binOutcomeMass D m j - ((m : ℝ) * μ) * binMass D m j) ≤
            max 0 ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j) + binMass D m j := by
          have hμ_ge : (i.val : ℝ) ≤ (m : ℝ) * μ := (div_le_iff₀' hmR).mp h1
          have harg : (m : ℝ) * binOutcomeMass D m j - ((m : ℝ) * μ) * binMass D m j ≤
              ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j) + binMass D m j := by
            push_cast; nlinarith
          exact le_trans (max_le_max_left 0 harg)
            (le_trans (max_zero_add_le _ _) (by rw [max_eq_right hbm]))
        have hmul := mul_le_mul_of_nonneg_left hstep (div_nonneg zero_le_one (le_of_lt hmR))
        dsimp [softBinnedDist]; linarith
      · simp only [hji, ite_false]
        rw [hterm_lo j μ]
        have hstep : max 0 (((m : ℝ) * μ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j) ≤
            max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j) + binMass D m j := by
          have hμ_le : (m : ℝ) * μ ≤ ((i.val + 1 : ℕ) : ℝ) := (le_div_iff₀' hmR).mp h2
          push_cast at hμ_le
          have harg : ((m : ℝ) * μ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j ≤
              ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j) + binMass D m j := by
            nlinarith
          exact le_trans (max_le_max_left 0 harg)
            (le_trans (max_zero_add_le _ _) (by rw [max_eq_right hbm]))
        have hmul := mul_le_mul_of_nonneg_left hstep (div_nonneg zero_le_one (le_of_lt hmR))
        dsimp [softBinnedDist]; linarith
    have hmass1 : ∑ j : Fin (m + 1), (softBinnedDist D m).pi j * (1 / (m : ℝ)) = 1 / (m : ℝ) := by
      rw [← Finset.sum_mul, hDm.2.1, one_mul]
    linarith [scfdl_le_scdl_m D i]
  constructor
  · by_cases hμz : μ = 0
    · subst hμz
      have hzero : vcdlAtLeft (softBinnedDist D m) 0 = 0 := by
        unfold vcdlAtLeft
        refine Finset.sum_eq_zero fun j _ => ?_
        have hp0 : 0 ≤ (softBinnedDist D m).p j := (hDm.2.2.1 j).1
        have hq0 : 0 ≤ (softBinnedDist D m).q j := (hDm.2.2.2.1 j).1
        simp only [not_lt.mpr hp0, ite_false, zero_sub, max_eq_left (neg_nonpos.mpr hq0), mul_zero]
      rw [hzero]; exact add_nonneg (scdl_m_nonneg D) (div_nonneg zero_le_one (le_of_lt hmR))
    · by_cases hgrid_eq : ∃ i : Fin (m + 1), (i.val : ℝ) / (m : ℝ) = μ
      · rcases hgrid_eq with ⟨i, hi_eq⟩
        have hi_pos : 0 < i.val := by
          by_contra h0; have : i.val = 0 := by omega
          rw [this] at hi_eq; simp at hi_eq; exact hμz hi_eq.symm
        let i' : Fin (m + 1) := ⟨i.val - 1, by omega⟩
        have h1 : (i'.val : ℝ) / (m : ℝ) ≤ μ := by
          rw [← hi_eq, div_le_div_iff_of_pos_right hmR]; exact Nat.cast_le.mpr (by dsimp [i']; omega)
        have h2 : μ ≤ ((i'.val + 1 : ℕ) : ℝ) / (m : ℝ) := by
          rw [← hi_eq, div_le_div_iff_of_pos_right hmR]; exact Nat.cast_le.mpr (by dsimp [i']; omega)
        have heq_if : vcdlAtLeft (softBinnedDist D m) μ =
            ∑ j : Fin (m + 1), (softBinnedDist D m).pi j *
              (if j.val ≤ i'.val then max 0 ((softBinnedDist D m).q j - μ)
               else max 0 (μ - (softBinnedDist D m).q j)) := by
          unfold vcdlAtLeft
          refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : (softBinnedDist D m).p j < μ ↔ j.val ≤ i'.val := by
            dsimp [softBinnedDist, i']; rw [← hi_eq, div_lt_div_iff_of_pos_right hmR, Nat.cast_lt]; omega
          simp only [hiff]
        rw [heq_if]; exact hbound_idx i' h1 h2
      · let i0 : ℕ := Nat.floor ((m : ℝ) * μ)
        have hi0_lt : i0 < m := by
          have hlt : μ < 1 := lt_of_le_of_ne hμ1 (fun h => hgrid_eq ⟨⟨m, Nat.lt_succ_self m⟩, by
            simp [div_self (ne_of_gt hmR), h]⟩)
          exact (Nat.floor_lt (mul_nonneg (le_of_lt hmR) hμ0)).mpr (by nlinarith)
        let i : Fin (m + 1) := ⟨i0, by omega⟩
        have h1 : (i.val : ℝ) / (m : ℝ) ≤ μ := (div_le_iff₀' hmR).mpr (Nat.floor_le (by positivity))
        have h2 : μ ≤ ((i.val + 1 : ℕ) : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀' hmR]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
        have h1_lt : (i.val : ℝ) / (m : ℝ) < μ := lt_of_le_of_ne h1 (fun h => hgrid_eq ⟨i, h⟩)
        have h2_lt : μ < ((i.val + 1 : ℕ) : ℝ) / (m : ℝ) := by
          rw [lt_div_iff₀' hmR]; push_cast; exact Nat.lt_floor_add_one _
        have heq_if : vcdlAtLeft (softBinnedDist D m) μ =
            ∑ j : Fin (m + 1), (softBinnedDist D m).pi j *
              (if j.val ≤ i.val then max 0 ((softBinnedDist D m).q j - μ)
               else max 0 (μ - (softBinnedDist D m).q j)) := by
          unfold vcdlAtLeft
          refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : (softBinnedDist D m).p j < μ ↔ j.val ≤ i.val := by
            dsimp [softBinnedDist]
            constructor
            · intro hlt; by_contra hgt
              have hge : ((i.val + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (j.val : ℝ) / (m : ℝ) :=
                (div_le_div_iff_of_pos_right hmR).mpr (Nat.cast_le.mpr (by omega))
              linarith
            · intro hle
              exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right hmR).mpr (Nat.cast_le.mpr hle)) h1_lt
          simp only [hiff]
        rw [heq_if]; exact hbound_idx i h1 h2
  · by_cases hμ_top : μ = 1
    · subst hμ_top
      have hzero : vcdlAtRight (softBinnedDist D m) 1 = 0 := by
        unfold vcdlAtRight
        refine Finset.sum_eq_zero fun j _ => ?_
        have hp1 : (softBinnedDist D m).p j ≤ 1 := (hDm.2.2.1 j).2
        have hq1 : (softBinnedDist D m).q j ≤ 1 := (hDm.2.2.2.1 j).2
        simp only [hp1, ite_true, max_eq_left (sub_nonpos.mpr hq1), mul_zero]
      rw [hzero]; exact add_nonneg (scdl_m_nonneg D) (div_nonneg zero_le_one (le_of_lt hmR))
    · have hμ_lt : μ < 1 := lt_of_le_of_ne hμ1 hμ_top
      let i0 : ℕ := Nat.floor ((m : ℝ) * μ)
      have hi0_lt : i0 < m := (Nat.floor_lt (mul_nonneg (le_of_lt hmR) hμ0)).mpr (by nlinarith)
      let i : Fin (m + 1) := ⟨i0, by omega⟩
      have h1 : (i.val : ℝ) / (m : ℝ) ≤ μ := (div_le_iff₀' hmR).mpr (Nat.floor_le (by positivity))
      have h2_lt : μ < ((i.val + 1 : ℕ) : ℝ) / (m : ℝ) := by
        rw [lt_div_iff₀' hmR]; push_cast; exact Nat.lt_floor_add_one _
      have heq_if : vcdlAtRight (softBinnedDist D m) μ =
          ∑ j : Fin (m + 1), (softBinnedDist D m).pi j *
            (if j.val ≤ i.val then max 0 ((softBinnedDist D m).q j - μ)
             else max 0 (μ - (softBinnedDist D m).q j)) := by
        unfold vcdlAtRight
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : (softBinnedDist D m).p j ≤ μ ↔ j.val ≤ i.val := by
          dsimp [softBinnedDist]
          constructor
          · intro hle; by_contra hgt
            have hge : ((i.val + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (j.val : ℝ) / (m : ℝ) :=
              (div_le_div_iff_of_pos_right hmR).mpr (Nat.cast_le.mpr (by omega))
            linarith
          · intro hle
            exact le_trans ((div_le_div_iff_of_pos_right hmR).mpr (Nat.cast_le.mpr hle)) h1
        simp only [hiff]
      rw [heq_if]; exact hbound_idx i h1 (le_of_lt h2_lt)

/-- Exact recovery of `A2 Def. 3.1, Lem. 3.2, Lem. 3.4, Thm. 4.2` (`FoundationSpec (F3)`). -/
theorem foundation_f3 {r m : ℕ} (D : CalDist r) (hD : D.Valid) (hm : 1 ≤ m) :
    scfdl D m ⟨m, Nat.lt_succ_self m⟩ = 0 ∧
    scdl_m D m ≤ scdl_m D (2 * m) ∧
    scdl_m D m ≤ vcdl D ∧ scdl_m D m ≤ cdl D ∧ scdl D ≤ cdl D ∧
    (softBinnedDist D m).Valid ∧
    (m : ℝ) * cdl (softBinnedDist D m) ≤ 2 * (m : ℝ) * scdl_m D m + 2 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDm := softBinnedDist_valid hD hm
  have hcdl_dm : cdl (softBinnedDist D m) ≤ 2 * scdl_m D m + 2 / (m : ℝ) := by
    have h1 := cdl_le_two_vcdl hDm
    have h2 := vcdl_softBinnedDist_le hD hm
    have h2m : 2 * (1 / (m : ℝ)) = 2 / (m : ℝ) := by ring
    linarith
  have hmul : (m : ℝ) * cdl (softBinnedDist D m) ≤ 2 * (m : ℝ) * scdl_m D m + 2 := by
    have h := mul_le_mul_of_nonneg_left hcdl_dm (le_of_lt hmR)
    have hsimp : (m : ℝ) * (2 * scdl_m D m + 2 / (m : ℝ)) = 2 * (m : ℝ) * scdl_m D m + 2 := by
      field_simp [ne_of_gt hmR]
    linarith
  exact ⟨scfdl_top_eq_zero hD, scdl_m_le_double hD hm, scdl_m_le_vcdl hD hm,
    le_trans (scdl_m_le_vcdl hD hm) (vcdl_le_cdl hD), scdl_le_cdl hD, hDm, hmul⟩

/-- Complete discharge of `FoundationSpec_Prop` from `PersuasiveCal/Statement.lean`. -/
theorem foundationSpec_holds : FoundationSpec_Prop :=
  ⟨fun _ D hD => foundation_f1 D hD,
   fun _ D hD => foundation_f2 D hD,
   fun _ _ D hD hm => foundation_f3 D hD hm,
   fun θbar τ ε hθ hθτ hτ1 hε => foundation_f4 θbar τ ε hθ hθτ hτ1 hε,
   fun _ _ D v br σ ε hD hK hv hbr hε hdec => foundation_f5 D v br σ ε hD hK hv hbr hε hdec⟩

/-! ### 3. Main Theorem 1(a) & 1(c): Discrete Hinge-Sum Identity, Quadratic Sandwich, `DistCal` Sharpening & `√(1 - ρ)` Inversion -/

/-- Exact finite discrete `SCDL_m` hinge-sum identity (`Main Theorem 1a`). -/
theorem scfdl_sum_eq_phiWeighted {r m : ℕ} (D : CalDist r) :
    (1 / (m : ℝ)) * (∑ i : Fin m, scfdl D m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
    ∑ j : Fin (m + 1), phiWeighted m j (binMass D m j) (binOutcomeMass D m j) := by
  unfold scfdl phiWeighted
  calc
    (1 / (m : ℝ)) * ∑ i : Fin m, (1 / (m : ℝ)) * ∑ j : Fin (m + 1),
        (if j.val ≤ i.val then
          max 0 ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
        else
          max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j))
        = (1 / ((m : ℝ) ^ 2)) * ∑ i : Fin m, ∑ j : Fin (m + 1),
            (if j.val ≤ i.val then
              max 0 ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
            else
              max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j)) := by
          rw [← Finset.mul_sum]; ring
    _ = (1 / ((m : ℝ) ^ 2)) * ∑ j : Fin (m + 1), ∑ i : Fin m,
            (if j.val ≤ i.val then
              max 0 ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
            else
              max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j)) := by
          rw [Finset.sum_comm]
    _ = _ := by rw [Finset.mul_sum]

/-- Exact discrete triangular hinge sum sandwich: `((x-1)_+)^2 / 2 ≤ ∑_{k < N} (x - (k+1))_+ ≤ x^2 / 2`. -/
theorem discrete_hinge_sum_sandwich (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxN : x ≤ (N : ℝ)) :
    (max 0 (x - 1)) ^ 2 / 2 ≤ (∑ k ∈ Finset.range N, max 0 (x - ((k + 1 : ℕ) : ℝ))) ∧
    (∑ k ∈ Finset.range N, max 0 (x - ((k + 1 : ℕ) : ℝ))) ≤ x ^ 2 / 2 := by
  let n : ℕ := Nat.floor x
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hnN : n ≤ N := Nat.cast_le.mp (le_trans hn_le_x hxN)
  have hsum_eq : (∑ k ∈ Finset.range N, max 0 (x - ((k + 1 : ℕ) : ℝ))) =
      ∑ k ∈ Finset.range n, (x - ((k + 1 : ℕ) : ℝ)) := by
    rw [← Finset.sum_subset (Finset.range_mono hnN)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hle : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_lt
      exact max_eq_right (by linarith)
    · intro k _ hk_not
      have hge : n ≤ k := not_lt.mp (by simpa [Finset.mem_range] using hk_not)
      have hgeR : (n : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr (Nat.add_le_add_right hge 1)
        push_cast at this ⊢; exact this
      exact max_eq_left (by linarith)
  have hclosed : ∀ t : ℕ, ∑ k ∈ Finset.range t, (x - ((k + 1 : ℕ) : ℝ)) =
      (t : ℝ) * x - (t : ℝ) * ((t : ℝ) + 1) / 2 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [hsum_eq, hclosed n]
  let f : ℝ := x - (n : ℝ)
  have hf0 : 0 ≤ f := by dsimp [f]; linarith
  have hf1 : f < 1 := by dsimp [f]; linarith
  have hid : (n : ℝ) * x - (n : ℝ) * ((n : ℝ) + 1) / 2 =
      (x ^ 2 - x + f * (1 - f)) / 2 := by dsimp [f]; ring
  rw [hid]
  constructor
  · by_cases hn0 : n = 0
    · have hx1 : x < 1 := by rw [hn0] at hx_lt_n1; simp at hx_lt_n1; exact hx_lt_n1
      rw [max_eq_left (by linarith), zero_pow two_ne_zero, zero_div]
      have hnn : 0 ≤ (n : ℝ) * x - (n : ℝ) * ((n : ℝ) + 1) / 2 := by rw [hn0]; simp
      linarith
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hx1 : 1 ≤ x := by linarith
      rw [max_eq_right (by linarith)]
      have hdiff : (x ^ 2 - x + f * (1 - f)) - (x - 1) ^ 2 = ((n : ℝ) - 1) + f * (2 - f) := by
        dsimp [f]; ring
      nlinarith
  · have hdiff : x ^ 2 - (x ^ 2 - x + f * (1 - f)) = (n : ℝ) + f ^ 2 := by dsimp [f]; ring
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [sq_nonneg f]

/-- Pointwise exact quadratic sandwich for the discrete hinge kernel `φ_m(j, q)` (`Main Theorem 1a`). -/
theorem phiM_quadratic_sandwich {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (max 0 (|q - (j.val : ℝ) / (m : ℝ)| - 1 / (m : ℝ))) ^ 2 / 2 ≤ phiM m j q ∧
    phiM m j q ≤ (q - (j.val : ℝ) / (m : ℝ)) ^ 2 / 2 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  by_cases hqj : (j.val : ℝ) / (m : ℝ) ≤ q
  · let x : ℝ := (m : ℝ) * q - (j.val : ℝ)
    have hx0 : 0 ≤ x := by dsimp [x]; linarith [(div_le_iff₀' hmR).mp hqj]
    have hxN : x ≤ ((m - j.val : ℕ) : ℝ) := by
      have hle : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
      rw [Nat.cast_sub hle]; dsimp [x]; nlinarith
    have hphi_eq : (m : ℝ) ^ 2 * phiM m j q =
        ∑ k ∈ Finset.range (m - j.val), max 0 (x - ((k + 1 : ℕ) : ℝ)) := by
      unfold phiM
      have hmul : (m : ℝ) ^ 2 * ((1 / (m : ℝ)) * ∑ i : Fin m,
          if j.val ≤ i.val then max 0 (q - ((i.val + 1 : ℕ) : ℝ) / (m : ℝ))
          else max 0 ((i.val : ℝ) / (m : ℝ) - q)) =
          ∑ i : Fin m, if j.val ≤ i.val then max 0 ((m : ℝ) * q - ((i.val + 1 : ℕ) : ℝ)) else 0 := by
        have hstep : (m : ℝ) ^ 2 * (1 / (m : ℝ)) = (m : ℝ) := by field_simp [ne_of_gt hmR]
        rw [← mul_assoc, hstep, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hji : j.val ≤ i.val
        · simp only [hji, ite_true, ← max_zero_mul_of_nonneg (le_of_lt hmR)]
          congr 1; field_simp [ne_of_gt hmR]
        · simp only [hji, ite_false]
          have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr (by omega)
          have h1 : (i.val : ℝ) / (m : ℝ) < q :=
            lt_of_lt_of_le ((div_lt_div_iff_of_pos_right hmR).mpr hlt) hqj
          rw [max_eq_left (by linarith), mul_zero]
      rw [hmul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i.val - j.val) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i1 h1 i2 h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Fin.ext (by omega)
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨⟨j.val + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by dsimp; omega⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hcast : ((i.val - j.val + 1 : ℕ) : ℝ) = ((i.val + 1 : ℕ) : ℝ) - (j.val : ℝ) := by
          have : i.val - j.val + 1 = i.val + 1 - j.val := by omega
          rw [this, Nat.cast_sub (by omega)]
        rw [hcast]; dsimp [x]; congr 1; ring
    have hs := discrete_hinge_sum_sandwich (m - j.val) hx0 hxN
    rw [← hphi_eq] at hs
    have hdiff_eq : |q - (j.val : ℝ) / (m : ℝ)| = x / (m : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hqj)]; dsimp [x]; field_simp [ne_of_gt hmR]
    have hsub_eq : max 0 (|q - (j.val : ℝ) / (m : ℝ)| - 1 / (m : ℝ)) = max 0 (x - 1) / (m : ℝ) := by
      have h1 : (x - 1) / (m : ℝ) = (m : ℝ)⁻¹ * (x - 1) := by ring
      have h2 : max 0 (x - 1) / (m : ℝ) = (m : ℝ)⁻¹ * max 0 (x - 1) := by ring
      rw [hdiff_eq, ← sub_div, h1, h2, max_zero_mul_of_nonneg (inv_nonneg.mpr (le_of_lt hmR))]
    constructor
    · rw [hsub_eq, div_pow, div_div, div_le_iff₀ (show (0 : ℝ) < (m : ℝ) ^ 2 * 2 by positivity)]
      linarith [hs.1]
    · have hsq_eq : (q - (j.val : ℝ) / (m : ℝ)) ^ 2 = x ^ 2 / (m : ℝ) ^ 2 := by
        dsimp [x]; field_simp [ne_of_gt hmR]
      rw [hsq_eq, div_div, le_div_iff₀ (show (0 : ℝ) < (m : ℝ) ^ 2 * 2 by positivity)]
      linarith [hs.2]
  · have hq_lt : q < (j.val : ℝ) / (m : ℝ) := not_le.mp hqj
    let x : ℝ := (j.val : ℝ) - (m : ℝ) * q
    have hx0 : 0 ≤ x := by dsimp [x]; linarith [(lt_div_iff₀' hmR).mp hq_lt]
    have hxN : x ≤ (j.val : ℝ) := by dsimp [x]; nlinarith
    have hphi_eq : (m : ℝ) ^ 2 * phiM m j q =
        ∑ k ∈ Finset.range j.val, max 0 (x - ((k + 1 : ℕ) : ℝ)) := by
      unfold phiM
      have hmul : (m : ℝ) ^ 2 * ((1 / (m : ℝ)) * ∑ i : Fin m,
          if j.val ≤ i.val then max 0 (q - ((i.val + 1 : ℕ) : ℝ) / (m : ℝ))
          else max 0 ((i.val : ℝ) / (m : ℝ) - q)) =
          ∑ i : Fin m, if i.val < j.val then max 0 ((i.val : ℝ) - (m : ℝ) * q) else 0 := by
        have hstep : (m : ℝ) ^ 2 * (1 / (m : ℝ)) = (m : ℝ) := by field_simp [ne_of_gt hmR]
        rw [← mul_assoc, hstep, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hji : j.val ≤ i.val
        · have hnot : ¬ (i.val < j.val) := not_lt.mpr hji
          simp only [hji, hnot, ite_true, ite_false]
          have hge : (j.val : ℝ) / (m : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) / (m : ℝ) :=
            (div_le_div_iff_of_pos_right hmR).mpr (Nat.cast_le.mpr (by omega))
          rw [max_eq_left (by linarith), mul_zero]
        · have hlt : i.val < j.val := not_le.mp hji
          simp only [hji, hlt, ite_false, ite_true, ← max_zero_mul_of_nonneg (le_of_lt hmR)]
          congr 1; field_simp [ne_of_gt hmR]
      rw [hmul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => j.val - 1 - i.val) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i1 h1 i2 h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Fin.ext (by omega)
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        have hj_le : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
        exact ⟨⟨j.val - 1 - k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by dsimp; omega⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hcast : ((j.val - 1 - i.val + 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) := by
          have : j.val - 1 - i.val + 1 = j.val - i.val := by omega
          rw [this, Nat.cast_sub (le_of_lt hi)]
        rw [hcast]; dsimp [x]; congr 1; ring
    have hs := discrete_hinge_sum_sandwich j.val hx0 hxN
    rw [← hphi_eq] at hs
    have hdiff_eq : |q - (j.val : ℝ) / (m : ℝ)| = x / (m : ℝ) := by
      rw [abs_of_neg (sub_neg.mpr hq_lt)]; dsimp [x]; field_simp [ne_of_gt hmR]; ring
    have hsub_eq : max 0 (|q - (j.val : ℝ) / (m : ℝ)| - 1 / (m : ℝ)) = max 0 (x - 1) / (m : ℝ) := by
      have h1 : (x - 1) / (m : ℝ) = (m : ℝ)⁻¹ * (x - 1) := by ring
      have h2 : max 0 (x - 1) / (m : ℝ) = (m : ℝ)⁻¹ * max 0 (x - 1) := by ring
      rw [hdiff_eq, ← sub_div, h1, h2, max_zero_mul_of_nonneg (inv_nonneg.mpr (le_of_lt hmR))]
    constructor
    · rw [hsub_eq, div_pow, div_div, div_le_iff₀ (show (0 : ℝ) < (m : ℝ) ^ 2 * 2 by positivity)]
      linarith [hs.1]
    · have hsq_eq : (q - (j.val : ℝ) / (m : ℝ)) ^ 2 = x ^ 2 / (m : ℝ) ^ 2 := by
        dsimp [x]; field_simp [ne_of_gt hmR]; ring
      rw [hsq_eq, div_div, le_div_iff₀ (show (0 : ℝ) < (m : ℝ) ^ 2 * 2 by positivity)]
      linarith [hs.2]

theorem phiWeighted_eq_mul_phiM {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m)
    (j : Fin (m + 1)) :
    phiWeighted m j (binMass D m j) (binOutcomeMass D m j) =
    binMass D m j * phiM m j ((softBinnedDist D m).q j) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hz : binMass D m j = 0
  · have hq0 : binOutcomeMass D m j = 0 := by have hb := binOutcomeMass_bounds hD m j; linarith
    simp [phiWeighted, hz, hq0]
  · have hpos : 0 < binMass D m j := lt_of_le_of_ne (binMass_nonneg hD m j) (Ne.symm hz)
    have hq_eq : binOutcomeMass D m j = binMass D m j * (softBinnedDist D m).q j := by
      dsimp [softBinnedDist]; rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]
      exact (mul_div_cancel₀ _ hz).symm
    unfold phiWeighted phiM
    rw [hq_eq, Finset.mul_sum]
    have hrew : ∀ i : Fin m,
        (1 / (m : ℝ) ^ 2) * (if j.val ≤ i.val then
            max 0 ((m : ℝ) * (binMass D m j * (softBinnedDist D m).q j) - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
          else
            max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * (binMass D m j * (softBinnedDist D m).q j))) =
        (1 / (m : ℝ)) * (binMass D m j * (if j.val ≤ i.val then
            max 0 ((softBinnedDist D m).q j - ((i.val + 1 : ℕ) : ℝ) / (m : ℝ))
          else
            max 0 ((i.val : ℝ) / (m : ℝ) - (softBinnedDist D m).q j))) := by
      intro i
      split_ifs
      · have h1 : (m : ℝ) * (binMass D m j * (softBinnedDist D m).q j) - ((i.val + 1 : ℕ) : ℝ) * binMass D m j =
            ((m : ℝ) * binMass D m j) * ((softBinnedDist D m).q j - ((i.val + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          field_simp [ne_of_gt hmR]
        rw [h1, max_zero_mul_of_nonneg (mul_nonneg (le_of_lt hmR) (le_of_lt hpos))]
        field_simp [ne_of_gt hmR]
      · have h1 : (i.val : ℝ) * binMass D m j - (m : ℝ) * (binMass D m j * (softBinnedDist D m).q j) =
            ((m : ℝ) * binMass D m j) * ((i.val : ℝ) / (m : ℝ) - (softBinnedDist D m).q j) := by
          field_simp [ne_of_gt hmR]
        rw [h1, max_zero_mul_of_nonneg (mul_nonneg (le_of_lt hmR) (le_of_lt hpos))]
        field_simp [ne_of_gt hmR]
    calc
      ∑ i : Fin m, (1 / (m : ℝ) ^ 2) * (if j.val ≤ i.val then
          max 0 ((m : ℝ) * (binMass D m j * (softBinnedDist D m).q j) - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
        else
          max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * (binMass D m j * (softBinnedDist D m).q j)))
        = ∑ i : Fin m, (1 / (m : ℝ)) * (binMass D m j * (if j.val ≤ i.val then
            max 0 ((softBinnedDist D m).q j - ((i.val + 1 : ℕ) : ℝ) / (m : ℝ))
          else
            max 0 ((i.val : ℝ) / (m : ℝ) - (softBinnedDist D m).q j))) :=
          Finset.sum_congr rfl fun i _ => hrew i
      _ = (1 / (m : ℝ)) * (binMass D m j * ∑ i : Fin m, (if j.val ≤ i.val then
            max 0 ((softBinnedDist D m).q j - ((i.val + 1 : ℕ) : ℝ) / (m : ℝ))
          else
            max 0 ((i.val : ℝ) / (m : ℝ) - (softBinnedDist D m).q j))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by ring

/-- Calibrated-middle `√(1 - ρ_m)` bound under `SCDL_m` (`Main Theorem 1c` part 3 & `Main Theorem 1a`). -/
theorem binECE1_calMass_scdl_m_bound {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m) :
    (max 0 ((m : ℝ) * binECE1 D m - (1 - binCalMass D m))) ^ 2 ≤
    2 * (m : ℝ) ^ 2 * (1 - binCalMass D m) * scdl_m D m := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDm := softBinnedDist_valid hD hm
  let S : Finset (Fin (m + 1)) :=
    Finset.univ.filter (fun j => (m : ℝ) * binOutcomeMass D m j ≠ (j.val : ℝ) * binMass D m j)
  have hS_mass : ∑ j ∈ S, binMass D m j = 1 - binCalMass D m := by
    have hadd : (∑ j ∈ S, binMass D m j) + binCalMass D m = 1 := by
      unfold binCalMass
      rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← binMass_sum_one hD hm]
      refine Finset.sum_congr rfl fun j _ => by
        by_cases h : (m : ℝ) * binOutcomeMass D m j = (j.val : ℝ) * binMass D m j <;> simp [h]
    linarith
  have hS_mass_nn : 0 ≤ 1 - binCalMass D m :=
    hS_mass ▸ Finset.sum_nonneg fun j _ => binMass_nonneg hD m j
  by_cases hpos_arg : (m : ℝ) * binECE1 D m - (1 - binCalMass D m) ≤ 0
  · rw [max_eq_left hpos_arg, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hS_mass_nn) (scdl_m_nonneg D)
  · push Not at hpos_arg
    rw [max_eq_right (le_of_lt hpos_arg)]
    let d : Fin (m + 1) → ℝ := fun j =>
      max 0 (|(softBinnedDist D m).q j - (j.val : ℝ) / (m : ℝ)| - 1 / (m : ℝ))
    have hlin_le : (m : ℝ) * binECE1 D m - (1 - binCalMass D m) ≤
        (m : ℝ) * ∑ j ∈ S, binMass D m j * d j := by
      have hece_S : (m : ℝ) * binECE1 D m =
          ∑ j ∈ S, |(m : ℝ) * binOutcomeMass D m j - (j.val : ℝ) * binMass D m j| := by
        unfold binECE1
        rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hmR), one_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : (m : ℝ) * binOutcomeMass D m j = (j.val : ℝ) * binMass D m j
        · simp [h]
        · simp [h]
      rw [hece_S, ← hS_mass, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_ne : (m : ℝ) * binOutcomeMass D m j ≠ (j.val : ℝ) * binMass D m j :=
        (Finset.mem_filter.mp hj).2
      have hbm_pos : 0 < binMass D m j := by
        by_contra hle
        have hz : binMass D m j = 0 := le_antisymm (not_lt.mp hle) (binMass_nonneg hD m j)
        have hq0 : binOutcomeMass D m j = 0 := by have hb := binOutcomeMass_bounds hD m j; linarith
        exact hj_ne (by simp [hz, hq0])
      have hq_eq : binOutcomeMass D m j = binMass D m j * (softBinnedDist D m).q j := by
        dsimp [softBinnedDist]; rw [ite_eq_right_iff.mpr (fun h => absurd h (ne_of_gt hbm_pos))]
        exact (mul_div_cancel₀ _ (ne_of_gt hbm_pos)).symm
      have habs_eq : |(m : ℝ) * binOutcomeMass D m j - (j.val : ℝ) * binMass D m j| =
          (m : ℝ) * binMass D m j * |(softBinnedDist D m).q j - (j.val : ℝ) / (m : ℝ)| := by
        have hrew : (m : ℝ) * binOutcomeMass D m j - (j.val : ℝ) * binMass D m j =
            ((m : ℝ) * binMass D m j) * ((softBinnedDist D m).q j - (j.val : ℝ) / (m : ℝ)) := by
          rw [hq_eq]; field_simp [ne_of_gt hmR]
        rw [hrew, abs_mul, abs_of_pos (mul_pos hmR hbm_pos)]
      rw [habs_eq]
      have hd_ge : |(softBinnedDist D m).q j - (j.val : ℝ) / (m : ℝ)| - 1 / (m : ℝ) ≤ d j :=
        le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_left hd_ge (mul_nonneg (le_of_lt hmR) (le_of_lt hbm_pos))
      have hsimp : (m : ℝ) * binMass D m j *
          (|(softBinnedDist D m).q j - (j.val : ℝ) / (m : ℝ)| - 1 / (m : ℝ)) =
          (m : ℝ) * binMass D m j * |(softBinnedDist D m).q j - (j.val : ℝ) / (m : ℝ)| - binMass D m j := by
        field_simp [ne_of_gt hmR]
      linarith
    have hcs := weighted_cauchy_schwarz S (binMass D m) d (fun j _ => binMass_nonneg hD m j)
    rw [hS_mass] at hcs
    have hsq_le : ∑ j ∈ S, binMass D m j * d j ^ 2 ≤ 2 * scdl_m D m := by
      calc
        ∑ j ∈ S, binMass D m j * d j ^ 2
            ≤ ∑ j : Fin (m + 1), binMass D m j * d j ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (binMass_nonneg hD m j) (sq_nonneg _)
        _ ≤ ∑ j : Fin (m + 1), 2 * phiWeighted m j (binMass D m j) (binOutcomeMass D m j) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [phiWeighted_eq_mul_phiM hD hm j]
              have hq := hDm.2.2.2.1 j
              have hsand := (phiM_quadratic_sandwich hm j hq.1 hq.2).1
              have hbm := binMass_nonneg hD m j
              nlinarith
        _ = 2 * ((1 / (m : ℝ)) * ∑ i : Fin m, scfdl D m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
              rw [← Finset.mul_sum, ← scfdl_sum_eq_phiWeighted D]
        _ ≤ 2 * ((1 / (m : ℝ)) * ∑ _i : Fin m, scdl_m D m) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ => scfdl_le_scdl_m D _) (div_nonneg zero_le_one (le_of_lt hmR)))
                (by norm_num)
        _ = 2 * scdl_m D m := by simp [ne_of_gt hmR]
    have hsq_lin : ((m : ℝ) * binECE1 D m - (1 - binCalMass D m)) ^ 2 ≤
        ((m : ℝ) * ∑ j ∈ S, binMass D m j * d j) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hpos_arg) hlin_le 2
    rw [mul_pow] at hsq_lin
    have h1 : (m : ℝ) ^ 2 * (∑ j ∈ S, binMass D m j * d j) ^ 2 ≤
        (m : ℝ) ^ 2 * ((1 - binCalMass D m) * (2 * scdl_m D m)) :=
      mul_le_mul_of_nonneg_left (le_trans hcs (mul_le_mul_of_nonneg_left hsq_le hS_mass_nn)) (sq_nonneg _)
    linarith

theorem binECE1_scdl_m_bound {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m) :
    (max 0 ((m : ℝ) * binECE1 D m - 1)) ^ 2 ≤ 2 * (m : ℝ) ^ 2 * scdl_m D m := by
  have hcm0 : 0 ≤ binCalMass D m := Finset.sum_nonneg fun j _ => by
    split_ifs <;> [exact binMass_nonneg hD m j; exact le_rfl]
  have h1 : max 0 ((m : ℝ) * binECE1 D m - 1) ≤
      max 0 ((m : ℝ) * binECE1 D m - (1 - binCalMass D m)) := max_le_max_left 0 (by linarith)
  have h2 := pow_le_pow_left₀ (le_max_left _ _) h1 2
  have h3 := binECE1_calMass_scdl_m_bound hD hm
  have h4 : 2 * (m : ℝ) ^ 2 * (1 - binCalMass D m) * scdl_m D m ≤ 2 * (m : ℝ) ^ 2 * scdl_m D m := by
    have hnn : 0 ≤ 2 * (m : ℝ) ^ 2 * scdl_m D m :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (scdl_m_nonneg D)
    nlinarith
  linarith

theorem distCal_bddBelow {r : ℕ} (D : CalDist r) :
    BddBelow { c : ℝ | ∃ (s : ℕ) (J1 J0 : Fin r → Fin s → ℝ) (p' : Fin s → ℝ),
      IsCalCoupling D J1 J0 p' ∧
      c = ∑ k : Fin r, ∑ l : Fin s, (J1 k l + J0 k l) * |D.p k - p' l| } := by
  refine ⟨0, ?_⟩
  rintro c ⟨s, J1, J0, p', hC, rfl⟩
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (add_nonneg (hC.1 k l).1 (hC.1 k l).2) (abs_nonneg _)

/-- Explicit 2-step finite-coupling bound: `DistCal(D) ≤ 1 / (2m) + ECE_1(D_m)`. -/
theorem distCal_le_half_inv_add_binECE1 {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m) :
    distCal D ≤ 1 / (2 * (m : ℝ)) + binECE1 D m := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDm := softBinnedDist_valid hD hm
  let J1 : Fin r → Fin (m + 1) → ℝ := fun k j => D.pi k * softWeight m (D.p k) j * D.q k
  let J0 : Fin r → Fin (m + 1) → ℝ := fun k j => D.pi k * softWeight m (D.p k) j * (1 - D.q k)
  let p' : Fin (m + 1) → ℝ := (softBinnedDist D m).q
  have hC : IsCalCoupling D J1 J0 p' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k j
      have hnn := mul_nonneg (hD.1 k) (softWeight_nonneg m (D.p k) j)
      have hq := hD.2.2.2.1 k
      exact ⟨mul_nonneg hnn hq.1, mul_nonneg hnn (by linarith)⟩
    · intro j; exact hDm.2.2.2.1 j
    · intro k
      dsimp [J1]
      have hrew : ∑ j : Fin (m + 1), D.pi k * softWeight m (D.p k) j * D.q k =
          D.pi k * D.q k * ∑ j : Fin (m + 1), softWeight m (D.p k) j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, (softWeight_moments hm (hD.2.2.1 k).1 (hD.2.2.1 k).2).1, mul_one]
    · intro k
      dsimp [J0]
      have hrew : ∑ j : Fin (m + 1), D.pi k * softWeight m (D.p k) j * (1 - D.q k) =
          D.pi k * (1 - D.q k) * ∑ j : Fin (m + 1), softWeight m (D.p k) j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, (softWeight_moments hm (hD.2.2.1 k).1 (hD.2.2.1 k).2).1, mul_one]
    · intro j
      have hsum_tot : ∑ k : Fin r, (J1 k j + J0 k j) = binMass D m j := by
        unfold binMass; refine Finset.sum_congr rfl fun k _ => by dsimp [J1, J0]; ring
      rw [hsum_tot]
      change binOutcomeMass D m j = binMass D m j * p' j
      dsimp [p', softBinnedDist]
      split_ifs with hz
      · have hb := binOutcomeMass_bounds hD m j; linarith
      · exact (mul_div_cancel₀ _ hz).symm
  have hcost_le : ∑ k : Fin r, ∑ j : Fin (m + 1), (J1 k j + J0 k j) * |D.p k - p' j| ≤
      1 / (2 * (m : ℝ)) + binECE1 D m := by
    have htri : ∀ (k : Fin r) (j : Fin (m + 1)),
        (J1 k j + J0 k j) * |D.p k - p' j| ≤
        D.pi k * softWeight m (D.p k) j * |D.p k - (j.val : ℝ) / (m : ℝ)| +
        D.pi k * softWeight m (D.p k) j * |(j.val : ℝ) / (m : ℝ) - p' j| := by
      intro k j
      have hsum1 : J1 k j + J0 k j = D.pi k * softWeight m (D.p k) j := by dsimp [J1, J0]; ring
      rw [hsum1, ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub_le (D.p k) ((j.val : ℝ) / (m : ℝ)) (p' j))
        (mul_nonneg (hD.1 k) (softWeight_nonneg m (D.p k) j))
    calc
      ∑ k : Fin r, ∑ j : Fin (m + 1), (J1 k j + J0 k j) * |D.p k - p' j|
          ≤ ∑ k : Fin r, ∑ j : Fin (m + 1),
              (D.pi k * softWeight m (D.p k) j * |D.p k - (j.val : ℝ) / (m : ℝ)| +
               D.pi k * softWeight m (D.p k) j * |(j.val : ℝ) / (m : ℝ) - p' j|) :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => htri k j
      _ = (∑ k : Fin r, ∑ j : Fin (m + 1), D.pi k * softWeight m (D.p k) j * |D.p k - (j.val : ℝ) / (m : ℝ)|) +
          (∑ k : Fin r, ∑ j : Fin (m + 1), D.pi k * softWeight m (D.p k) j * |(j.val : ℝ) / (m : ℝ) - p' j|) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib
      _ ≤ 1 / (2 * (m : ℝ)) + binECE1 D m := by
            refine add_le_add ?_ (le_of_eq ?_)
            · calc
                ∑ k : Fin r, ∑ j : Fin (m + 1), D.pi k * softWeight m (D.p k) j * |D.p k - (j.val : ℝ) / (m : ℝ)|
                    = ∑ k : Fin r, D.pi k * ((1 / (m : ℝ)) *
                        ∑ j : Fin (m + 1), softWeight m (D.p k) j * |(m : ℝ) * D.p k - (j.val : ℝ)|) := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [Finset.mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ => ?_
                      have habs : |D.p k - (j.val : ℝ) / (m : ℝ)| = (1 / (m : ℝ)) * |(m : ℝ) * D.p k - (j.val : ℝ)| := by
                        have hrew : D.p k - (j.val : ℝ) / (m : ℝ) = (1 / (m : ℝ)) * ((m : ℝ) * D.p k - (j.val : ℝ)) := by
                          field_simp [ne_of_gt hmR]
                        rw [hrew, abs_mul, abs_of_pos (div_pos one_pos hmR)]
                      rw [habs]; ring
                _ ≤ ∑ k : Fin r, D.pi k * ((1 / (m : ℝ)) * (1 / 2)) := by
                      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left (softWeight_moments hm (hD.2.2.1 k).1 (hD.2.2.1 k).2).2.2
                          (div_nonneg zero_le_one (le_of_lt hmR))) (hD.1 k)
                _ = 1 / (2 * (m : ℝ)) := by rw [← Finset.sum_mul, hD.2.1]; ring
            · rw [Finset.sum_comm]
              unfold binECE1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_mul]
              change binMass D m j * |(j.val : ℝ) / (m : ℝ) - p' j| =
                1 / (m : ℝ) * |(m : ℝ) * binOutcomeMass D m j - (j.val : ℝ) * binMass D m j|
              by_cases hz : binMass D m j = 0
              · have hq0 : binOutcomeMass D m j = 0 := by have hb := binOutcomeMass_bounds hD m j; linarith
                simp [hz, hq0]
              · have hpos : 0 < binMass D m j := lt_of_le_of_ne (binMass_nonneg hD m j) (Ne.symm hz)
                have hq_eq : binOutcomeMass D m j = binMass D m j * p' j := by
                  dsimp [p', softBinnedDist]; rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]
                  exact (mul_div_cancel₀ _ hz).symm
                have hrew : (m : ℝ) * binOutcomeMass D m j - (j.val : ℝ) * binMass D m j =
                    -((m : ℝ) * binMass D m j) * ((j.val : ℝ) / (m : ℝ) - p' j) := by
                  rw [hq_eq]; field_simp [ne_of_gt hmR]; ring
                rw [hrew, abs_mul, abs_neg, abs_of_pos (mul_pos hmR hpos)]
                field_simp [ne_of_gt hmR]
  exact le_trans (csInf_le (distCal_bddBelow D) ⟨m + 1, J1, J0, p', hC, rfl⟩) hcost_le

/-- Explicit-constant sharpening of `A2 Thm. 6.1`: `((2m DistCal - 3)_+)^2 ≤ 8 m^2 SCDL_m` and
`DistCal(D) ≤ √(2 SCDL(D)) + (3/2) SCDL(D)` (`Main Theorem 1a`). -/
theorem distCal_scdl_sharpening {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m) :
    (max 0 (2 * (m : ℝ) * distCal D - 3)) ^ 2 ≤ 8 * (m : ℝ) ^ 2 * scdl_m D m ∧
    distCal D ≤ Real.sqrt (2 * scdl D) + (3 / 2) * scdl D := by
  have hstep : ∀ (n : ℕ), 1 ≤ n →
      (max 0 (2 * (n : ℝ) * distCal D - 3)) ^ 2 ≤ 8 * (n : ℝ) ^ 2 * scdl_m D n := by
    intro n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := distCal_le_half_inv_add_binECE1 hD hn
    have hmul : 2 * (n : ℝ) * distCal D - 3 ≤ 2 * ((n : ℝ) * binECE1 D n - 1) := by
      have h2n := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
      have hcancel : 2 * (n : ℝ) * (1 / (2 * (n : ℝ)) + binECE1 D n) = 1 + 2 * (n : ℝ) * binECE1 D n := by
        field_simp [ne_of_gt hnR]
      linarith
    have hmax : max 0 (2 * (n : ℝ) * distCal D - 3) ≤ 2 * max 0 ((n : ℝ) * binECE1 D n - 1) := by
      rw [← max_zero_mul_of_nonneg (by norm_num)]
      exact max_le_max_left 0 hmul
    have hsq := pow_le_pow_left₀ (le_max_left _ _) hmax 2
    rw [mul_pow] at hsq
    linarith [binECE1_scdl_m_bound hD hn]
  refine ⟨hstep m hm, ?_⟩
  -- For every k ≥ 1, DistCal D ≤ √(2 * v_k) + (3/2) * v_k where v_k = max (SCDL_{2^k}) (1 / 2^k)
  have hdyad : ∀ k : ℕ, 1 ≤ k →
      distCal D ≤ Real.sqrt (2 * max (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ))) +
        (3 / 2) * max (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ)) := by
    intro k hk
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hmR : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq := hstep (2 ^ k) hpow
    have hrt : max 0 (2 * ((2 ^ k : ℕ) : ℝ) * distCal D - 3) ≤
        Real.sqrt (8 * ((2 ^ k : ℕ) : ℝ) ^ 2 * scdl_m D (2 ^ k)) :=
      Real.le_sqrt_of_sq_le hsq
    have hrt_eq : Real.sqrt (8 * ((2 ^ k : ℕ) : ℝ) ^ 2 * scdl_m D (2 ^ k)) =
        2 * ((2 ^ k : ℕ) : ℝ) * Real.sqrt (2 * scdl_m D (2 ^ k)) := by
      have hrew : 8 * ((2 ^ k : ℕ) : ℝ) ^ 2 * scdl_m D (2 ^ k) =
          (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 * (2 * scdl_m D (2 ^ k)) := by ring
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hrt_eq] at hrt
    have hle_m : 2 * ((2 ^ k : ℕ) : ℝ) * distCal D ≤
        2 * ((2 ^ k : ℕ) : ℝ) * Real.sqrt (2 * scdl_m D (2 ^ k)) + 3 :=
      by linarith [le_max_right (0 : ℝ) (2 * ((2 ^ k : ℕ) : ℝ) * distCal D - 3)]
    have hdiv : distCal D ≤ Real.sqrt (2 * scdl_m D (2 ^ k)) + 3 / (2 * ((2 ^ k : ℕ) : ℝ)) := by
      have hpos2 : (0 : ℝ) < 2 * ((2 ^ k : ℕ) : ℝ) := by positivity
      have h1 := (le_div_iff₀' hpos2).mpr hle_m
      have h2 : (2 * ((2 ^ k : ℕ) : ℝ) * Real.sqrt (2 * scdl_m D (2 ^ k)) + 3) / (2 * ((2 ^ k : ℕ) : ℝ)) =
          Real.sqrt (2 * scdl_m D (2 ^ k)) + 3 / (2 * ((2 ^ k : ℕ) : ℝ)) := by
        field_simp [ne_of_gt hmR]
      linarith
    have hrt_mono : Real.sqrt (2 * scdl_m D (2 ^ k)) ≤
        Real.sqrt (2 * max (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ))) :=
      Real.sqrt_le_sqrt (by linarith [le_max_left (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ))])
    have hlin_mono : 3 / (2 * ((2 ^ k : ℕ) : ℝ)) ≤
        (3 / 2) * max (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ)) := by
      have hrew : 3 / (2 * ((2 ^ k : ℕ) : ℝ)) = (3 / 2) * (1 / ((2 ^ k : ℕ) : ℝ)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    linarith
  -- Pure-algebra infimum continuity via √(2(x₀ + δ)) ≤ √(2 x₀) + √(2 δ)
  by_contra hgt
  push Not at hgt
  let x0 := scdl D
  have hx0 : 0 ≤ x0 := scdl_nonneg D
  let η := distCal D - (Real.sqrt (2 * x0) + (3 / 2) * x0)
  have hη : 0 < η := by dsimp [η, x0]; linarith
  let δ := min (η / 3) (η ^ 2 / 8)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hlt_inf : ∃ x ∈ { x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = max (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ)) },
      x < x0 + δ := by
    by_contra hno
    push Not at hno
    have hle : x0 + δ ≤ x0 := le_csInf (scdl_nonempty D) hno
    linarith
  rcases hlt_inf with ⟨v, ⟨k, hk, rfl⟩, hv_lt⟩
  have hsubadd : Real.sqrt (2 * (x0 + δ)) ≤ Real.sqrt (2 * x0) + Real.sqrt (2 * δ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * x0 by positivity)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * δ by positivity)
    have h3 : 0 ≤ Real.sqrt (2 * x0) * Real.sqrt (2 * δ) := by positivity
    nlinarith
  have hrt_δ : Real.sqrt (2 * δ) ≤ η / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hle := min_le_right (η / 3) (η ^ 2 / 8)
    dsimp [δ]; linarith
  have hlin_δ : (3 / 2) * δ ≤ η / 2 := by
    have hle := min_le_left (η / 3) (η ^ 2 / 8)
    dsimp [δ]; linarith
  have hv_le := hdyad k hk
  have hrt_v : Real.sqrt (2 * max (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ))) ≤ Real.sqrt (2 * (x0 + δ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hη_eq : η = distCal D - (Real.sqrt (2 * x0) + (3 / 2) * x0) := rfl
  linarith

/-- Complete discharge of **Main Theorem 1(a)**. -/
theorem mainTheorem1a_holds {r m : ℕ} (D : CalDist r) (hD : D.Valid) (hm : 1 ≤ m) :
    (1 / (m : ℝ)) * (∑ i : Fin m, scfdl D m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      ∑ j : Fin (m + 1), phiWeighted m j (binMass D m j) (binOutcomeMass D m j) ∧
    (∀ (j : Fin (m + 1)) (q : ℝ), 0 ≤ q → q ≤ 1 →
      (max 0 (|q - (j.val : ℝ) / (m : ℝ)| - 1 / (m : ℝ))) ^ 2 / 2 ≤ phiM m j q ∧
      phiM m j q ≤ (q - (j.val : ℝ) / (m : ℝ)) ^ 2 / 2) ∧
    (max 0 ((m : ℝ) * binECE1 D m - 1)) ^ 2 ≤ 2 * (m : ℝ) ^ 2 * scdl_m D m ∧
    distCal D ≤ 1 / (2 * (m : ℝ)) + binECE1 D m ∧
    (max 0 (2 * (m : ℝ) * distCal D - 3)) ^ 2 ≤ 8 * (m : ℝ) ^ 2 * scdl_m D m ∧
    distCal D ≤ Real.sqrt (2 * scdl D) + (3 / 2) * scdl D :=
  ⟨scfdl_sum_eq_phiWeighted D,
   fun j _ hq0 hq1 => phiM_quadratic_sandwich hm j hq0 hq1,
   binECE1_scdl_m_bound hD hm,
   distCal_le_half_inv_add_binECE1 hD hm,
   (distCal_scdl_sharpening hD hm).1,
   (distCal_scdl_sharpening hD hm).2⟩

/-- Complete discharge of **Main Theorem 1(c)**: quantitative `√(1 - ρ)` inversion of `A1 Thm. 3.1(1)`. -/
theorem mainTheorem1c_holds {r m : ℕ} (D : CalDist r) (hD : D.Valid) (hm : 1 ≤ m) :
    ece1 D ^ 2 ≤ 2 * (1 - calMass D) * vcdl D ∧
    ece1 D ^ 2 ≤ (1 - calMass D) * cdl D ∧
    (max 0 ((m : ℝ) * binECE1 D m - (1 - binCalMass D m))) ^ 2 ≤
      2 * (m : ℝ) ^ 2 * (1 - binCalMass D m) * scdl_m D m := by
  let S : Finset (Fin r) := Finset.univ.filter (fun k => D.p k ≠ D.q k)
  have hS_mass : ∑ k ∈ S, D.pi k = 1 - calMass D := by
    have hadd : (∑ k ∈ S, D.pi k) + calMass D = 1 := by
      unfold calMass
      rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← hD.2.1]
      refine Finset.sum_congr rfl fun k _ => by by_cases h : D.p k = D.q k <;> simp [h]
    linarith
  have hS_nn : 0 ≤ 1 - calMass D := hS_mass ▸ Finset.sum_nonneg fun k _ => hD.1 k
  have hece1_S : ece1 D = ∑ k ∈ S, D.pi k * |D.p k - D.q k| := by
    unfold ece1; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => by by_cases h : D.p k = D.q k <;> simp [h]
  have hece2_S : ece2Sq D = ∑ k ∈ S, D.pi k * |D.p k - D.q k| ^ 2 := by
    unfold ece2Sq; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => by by_cases h : D.p k = D.q k <;> simp [h, sq_abs]
  have hcs := weighted_cauchy_schwarz S D.pi (fun k => |D.p k - D.q k|) (fun k _ => hD.1 k)
  rw [← hece1_S, ← hece2_S, hS_mass] at hcs
  have hf1 := (foundation_f1 D hD).2.2.2
  have hf2 := ece2Sq_le_cdl hD
  refine ⟨?_, ?_, binECE1_calMass_scdl_m_bound hD hm⟩
  · nlinarith
  · nlinarith

/-- Soft-binning upper tail sum equals `1` above grid point `(t + 1) / m`. -/
theorem softWeight_tail_eq_one {m t : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : ((t + 1 : ℕ) : ℝ) / (m : ℝ) ≤ p) :
    (∑ j : Fin (m + 1), if t < j.val then softWeight m p j else 0) = 1 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmp : ((t + 1 : ℕ) : ℝ) ≤ (m : ℝ) * p := by
    have := (div_le_iff₀ hmpos).mp hp; linarith
  have hzero : ∀ j : Fin (m + 1), j.val ≤ t → softWeight m p j = 0 := fun j hj => by
    unfold softWeight; refine max_eq_left ?_
    have hjR : (j.val : ℝ) ≤ (t : ℝ) := by exact_mod_cast hj
    have hdiff : 1 ≤ (m : ℝ) * p - (j.val : ℝ) := by push_cast at hmp; linarith
    have habs : 1 ≤ |(m : ℝ) * p - (j.val : ℝ)| := le_trans hdiff (le_abs_self _)
    linarith
  rw [← (softWeight_moments hm hp0 hp1).1]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · exact (hzero j (by omega)).symm

/-- Universal randomized upper bounds on active mass at `outcomeMean D = 0` across
`ECE_1`, `VCDL`, `DecCE`, and arbitrary-grid `SCDL_m`. -/
theorem zero_mean_active_mass_bounds {r : ℕ} {D : CalDist r} (hD : D.Valid)
    (hmean : outcomeMean D = 0) :
    (1 / 2 : ℝ) * (∑ k : Fin r, if 1 / 2 ≤ D.p k then D.pi k else 0) ≤ vcdlAtLeft D (1 / 2) ∧
    (∀ ε : ℝ, (ece1 D ≤ ε ∨ vcdl D ≤ ε ∨ HasDecCEBound D (binThreshBR (1 / 2)) ε) →
      (∑ k : Fin r, if 1 / 2 ≤ D.p k then D.pi k else 0) ≤ 2 * ε) ∧
    (∀ (m t : ℕ) (_hm : 1 ≤ m) (_ht : t < m) (ε : ℝ), scdl_m D m ≤ ε →
      ((t : ℝ) / (m : ℝ)) *
        (∑ k : Fin r, if ((t + 1 : ℕ) : ℝ) / (m : ℝ) ≤ D.p k then D.pi k else 0) ≤ ε) := by
  have hq0 : ∀ k : Fin r, D.pi k * D.q k = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hD.1 j) (hD.2.2.2.1 j).1)).mp hmean k
      (Finset.mem_univ k)
  have hvl : (1 / 2 : ℝ) * (∑ k : Fin r, if 1 / 2 ≤ D.p k then D.pi k else 0) ≤
      vcdlAtLeft D (1 / 2) := by
    unfold vcdlAtLeft; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
    by_cases hle : (1 / 2 : ℝ) ≤ D.p k
    · simp only [hle, not_lt.mpr hle, ↓reduceIte]
      have h1 : D.pi k * (1 / 2 - D.q k) ≤ D.pi k * max 0 (1 / 2 - D.q k) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (hD.1 k)
      linarith [hq0 k]
    · simp only [hle, lt_of_not_ge hle, ↓reduceIte, mul_zero]
      exact mul_nonneg (hD.1 k) (le_max_left _ _)
  refine ⟨hvl, fun ε haud => ?_, fun m t hm ht ε hsc => ?_⟩
  · rcases haud with he | hv | hdec
    · have h1 : (1 / 2 : ℝ) * (∑ k : Fin r, if 1 / 2 ≤ D.p k then D.pi k else 0) ≤ ece1 D := by
        unfold ece1; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
        by_cases hle : (1 / 2 : ℝ) ≤ D.p k
        · simp only [hle, ↓reduceIte]
          have h2 : D.pi k * (D.p k - D.q k) ≤ D.pi k * |D.p k - D.q k| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (hD.1 k)
          nlinarith [hD.1 k, hq0 k]
        · simp only [hle, ↓reduceIte, mul_zero]; exact mul_nonneg (hD.1 k) (abs_nonneg _)
      linarith
    · linarith [vcdlAtLeft_le_vcdl hD (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    · have h1 := hdec ⟨1, Nat.lt_succ_self 1⟩
      have h2 : (1 / 2 : ℝ) * (∑ k : Fin r, if 1 / 2 ≤ D.p k then D.pi k else 0) ≤
          -(∑ k : Fin r, if binThreshBR (1 / 2) (D.p k) = ⟨1, Nat.lt_succ_self 1⟩ then
            D.pi k * (D.q k - D.p k) else 0) := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
        by_cases hle : (1 / 2 : ℝ) ≤ D.p k
        · simp only [hle, ↓reduceIte, binThreshBR]; nlinarith [hD.1 k, hq0 k]
        · simp only [hle, ↓reduceIte, binThreshBR, Fin.mk.injEq, zero_ne_one, neg_zero, mul_zero, le_rfl]
      linarith [neg_le_abs (∑ k : Fin r, if binThreshBR (1 / 2) (D.p k) = ⟨1, Nat.lt_succ_self 1⟩ then
        D.pi k * (D.q k - D.p k) else 0)]
  · have hbo : ∀ j : Fin (m + 1), binOutcomeMass D m j = 0 := fun j => by
      unfold binOutcomeMass; refine Finset.sum_eq_zero fun k _ => ?_
      calc D.pi k * softWeight m (D.p k) j * D.q k
          = (D.pi k * D.q k) * softWeight m (D.p k) j := by ring
        _ = 0 := by rw [hq0 k, zero_mul]
    have hsc1 : ((t : ℝ) / (m : ℝ)) *
        (∑ j : Fin (m + 1), if t < j.val then binMass D m j else 0) ≤
        scfdl D m ⟨t, by omega⟩ := by
      unfold scfdl
      rw [show (t : ℝ) / (m : ℝ) = (1 / (m : ℝ)) * (t : ℝ) by ring, mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
      by_cases hj : j.val ≤ t
      · simp only [hj, not_lt.mpr hj, ↓reduceIte, mul_zero, le_max_left]
      · simp only [hj, show t < j.val by omega, ↓reduceIte, hbo j, mul_zero, sub_zero, le_max_right]
    have hswap : (∑ j : Fin (m + 1), if t < j.val then binMass D m j else 0) =
        ∑ k : Fin r, D.pi k * (∑ j : Fin (m + 1), if t < j.val then softWeight m (D.p k) j else 0) := by
      trans ∑ j : Fin (m + 1), ∑ k : Fin r, if t < j.val then D.pi k * softWeight m (D.p k) j else 0
      · refine Finset.sum_congr rfl fun j _ => by split_ifs <;> [rfl; simp]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have htail : (∑ k : Fin r, if ((t + 1 : ℕ) : ℝ) / (m : ℝ) ≤ D.p k then D.pi k else 0) ≤
        ∑ j : Fin (m + 1), if t < j.val then binMass D m j else 0 := by
      rw [hswap]; refine Finset.sum_le_sum fun k _ => ?_
      by_cases hp : ((t + 1 : ℕ) : ℝ) / (m : ℝ) ≤ D.p k
      · simp only [hp, ↓reduceIte]
        rw [softWeight_tail_eq_one hm (hD.2.2.1 k).1 (hD.2.2.1 k).2 hp, mul_one]
      · simp only [hp, ↓reduceIte]
        exact mul_nonneg (hD.1 k)
          (Finset.sum_nonneg fun j _ => by split_ifs; exact softWeight_nonneg _ _ _; exact le_rfl)
    calc ((t : ℝ) / (m : ℝ)) *
          (∑ k : Fin r, if ((t + 1 : ℕ) : ℝ) / (m : ℝ) ≤ D.p k then D.pi k else 0)
        ≤ ((t : ℝ) / (m : ℝ)) * (∑ j : Fin (m + 1), if t < j.val then binMass D m j else 0) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ scfdl D m ⟨t, by omega⟩ := hsc1
      _ ≤ scdl_m D m := scfdl_le_scdl_m D ⟨t, by omega⟩
      _ ≤ ε := hsc

end

end PersuasiveCal
