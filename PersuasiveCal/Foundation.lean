module

public import PersuasiveCal.Statement
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-!
# Audited Persuasive Calibration
## Module 1: Calibration Foundations & `A1`/`A2`/`A3` Core Recovery (`PersuasiveCal/Foundation.lean`)

Discharges components `(F1)`, `(F2)`, `(F4)`, and `(F5)` of `FoundationSpec_Prop`
from `PersuasiveCal/Statement.lean` (with `(F3)` soft-binning recovery and
the assembled `foundationSpec_holds` completed in Module 2 `PersuasiveCal/HingeIntegral.lean`),
and exports reusable lemmas for Modules 2–7:
1. **(F1)** Schervish (1989) exact piecewise-linear `VCDL` integral identity and
   `ECE_1^2 ≤ ECE_2^2 ≤ 2 VCDL`.
2. **(F2)** `A2 Lem. 2.1–2.2`: `VCDL ≤ CDL ≤ 2 VCDL`, `ECE_1^2 ≤ ECE_2^2 ≤ CDL ≤ 2 ECE_1`,
   and exact factor-2 `VCDL(1/2)` realization inside `CDL`.
3. **(F4)** Kamenica–Gentzkow (2011) & `A1 Ex. 3.2` exact binary-action `ECE_1` value.
4. **(F5)** `A3 Thm. 2.1` exact `2 |A| ε` swap-regret upper bound under `DecCE ≤ ε`.
-/

namespace PersuasiveCal

@[expose] public section

open Finset
open scoped Classical

/-! ### 1. Basic Validity, Weighted Cauchy–Schwarz & `VCDL` Bounds -/

/-- Weighted discrete Cauchy–Schwarz over any finite set `S` with nonnegative weights `w`. -/
theorem weighted_cauchy_schwarz {ι : Type*} (S : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * f i) ^ 2 ≤ (∑ i ∈ S, w i) * (∑ i ∈ S, w i * f i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => by
      have := hw i hi; have := hw j hj; positivity
  have hexp : ∑ i ∈ S, ∑ j ∈ S, w i * w j * (f i - f j) ^ 2 =
      2 * ((∑ i ∈ S, w i) * (∑ i ∈ S, w i * f i ^ 2) - (∑ i ∈ S, w i * f i) ^ 2) := by
    have h1 : ∀ i ∈ S, ∑ j ∈ S, w i * w j * (f i - f j) ^ 2 =
        w i * f i ^ 2 * (∑ j ∈ S, w j) - 2 * (w i * f i) * (∑ j ∈ S, w j * f j) +
        w i * (∑ j ∈ S, w j * f j ^ 2) := by
      intro i _
      calc
        ∑ j ∈ S, w i * w j * (f i - f j) ^ 2
            = ∑ j ∈ S, (w i * f i ^ 2 * w j - 2 * (w i * f i) * (w j * f j) +
                w i * (w j * f j ^ 2)) := by
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j ∈ S, w i * f i ^ 2 * w j) - (∑ j ∈ S, 2 * (w i * f i) * (w j * f j)) +
              (∑ j ∈ S, w i * (w j * f j ^ 2)) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = w i * f i ^ 2 * (∑ j ∈ S, w j) - 2 * (w i * f i) * (∑ j ∈ S, w j * f j) +
              w i * (∑ j ∈ S, w j * f j ^ 2) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 : ∑ i ∈ S, 2 * (w i * f i) = 2 * ∑ i ∈ S, w i * f i := by rw [Finset.mul_sum]
    rw [h2]
    ring
  linarith

theorem calDist_pos_card {r : ℕ} {D : CalDist r} (hD : D.Valid) : 0 < r := by
  by_contra hr
  have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
  subst hr0
  have hsum := hD.2.1
  simp at hsum

theorem outcomeMean_bounds {r : ℕ} {D : CalDist r} (hD : D.Valid) :
    0 ≤ outcomeMean D ∧ outcomeMean D ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (hD.1 k) (hD.2.2.2.1 k).1
  · calc
      outcomeMean D = ∑ k : Fin r, D.pi k * D.q k := rfl
      _ ≤ ∑ k : Fin r, D.pi k * 1 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hD.2.2.2.1 k).2 (hD.1 k)
      _ = 1 := by simpa using hD.2.1

theorem ece1_nonneg {r : ℕ} {D : CalDist r} (hD : D.Valid) : 0 ≤ ece1 D :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hD.1 k) (abs_nonneg _)

theorem ece2Sq_nonneg {r : ℕ} {D : CalDist r} (hD : D.Valid) : 0 ≤ ece2Sq D :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hD.1 k) (sq_nonneg _)

theorem ece1_sq_le_ece2Sq {r : ℕ} {D : CalDist r} (hD : D.Valid) :
    ece1 D ^ 2 ≤ ece2Sq D := by
  have hcs := weighted_cauchy_schwarz Finset.univ D.pi (fun k => |D.p k - D.q k|)
    (fun k _ => hD.1 k)
  rw [hD.2.1, one_mul] at hcs
  have hsq : ∑ k : Fin r, D.pi k * |D.p k - D.q k| ^ 2 = ece2Sq D := by
    refine Finset.sum_congr rfl fun k _ => by rw [sq_abs]
  rw [hsq] at hcs
  exact hcs

theorem vcdlAtLeft_bounds {r : ℕ} {D : CalDist r} (hD : D.Valid) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    0 ≤ vcdlAtLeft D μ ∧ vcdlAtLeft D μ ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (hD.1 k) (by split_ifs <;> exact le_max_left _ _)
  · calc
      vcdlAtLeft D μ ≤ ∑ k : Fin r, D.pi k * 1 := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hD.1 k)
        have hq := hD.2.2.2.1 k
        split_ifs <;> exact max_le (by linarith) (by linarith)
      _ = 1 := by simpa using hD.2.1

theorem vcdlAtRight_bounds {r : ℕ} {D : CalDist r} (hD : D.Valid) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    0 ≤ vcdlAtRight D μ ∧ vcdlAtRight D μ ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (hD.1 k) (by split_ifs <;> exact le_max_left _ _)
  · calc
      vcdlAtRight D μ ≤ ∑ k : Fin r, D.pi k * 1 := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hD.1 k)
        have hq := hD.2.2.2.1 k
        split_ifs <;> exact max_le (by linarith) (by linarith)
      _ = 1 := by simpa using hD.2.1

theorem vcdl_bddAbove {r : ℕ} {D : CalDist r} (hD : D.Valid) :
    BddAbove { x : ℝ | ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ (x = vcdlAtLeft D μ ∨ x = vcdlAtRight D μ) } := by
  refine ⟨1, ?_⟩
  rintro x ⟨μ, h0, h1, rfl | rfl⟩
  · exact (vcdlAtLeft_bounds hD h0 h1).2
  · exact (vcdlAtRight_bounds hD h0 h1).2

theorem vcdl_nonempty {r : ℕ} (D : CalDist r) :
    { x : ℝ | ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ (x = vcdlAtLeft D μ ∨ x = vcdlAtRight D μ) }.Nonempty :=
  ⟨vcdlAtLeft D 0, 0, le_rfl, zero_le_one, Or.inl rfl⟩

theorem vcdlAtLeft_le_vcdl {r : ℕ} {D : CalDist r} (hD : D.Valid) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    vcdlAtLeft D μ ≤ vcdl D :=
  le_csSup (vcdl_bddAbove hD) ⟨μ, hμ0, hμ1, Or.inl rfl⟩

theorem vcdlAtRight_le_vcdl {r : ℕ} {D : CalDist r} (hD : D.Valid) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    vcdlAtRight D μ ≤ vcdl D :=
  le_csSup (vcdl_bddAbove hD) ⟨μ, hμ0, hμ1, Or.inr rfl⟩

theorem vcdl_nonneg {r : ℕ} {D : CalDist r} (hD : D.Valid) : 0 ≤ vcdl D :=
  le_trans (vcdlAtLeft_bounds hD le_rfl zero_le_one).1 (vcdlAtLeft_le_vcdl hD le_rfl zero_le_one)

theorem vcdl_le_iff {r : ℕ} {D : CalDist r} (hD : D.Valid) {B : ℝ} :
    vcdl D ≤ B ↔ ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → vcdlAtLeft D μ ≤ B ∧ vcdlAtRight D μ ≤ B := by
  constructor
  · intro h μ h0 h1
    exact ⟨le_trans (vcdlAtLeft_le_vcdl hD h0 h1) h, le_trans (vcdlAtRight_le_vcdl hD h0 h1) h⟩
  · intro h
    refine csSup_le (vcdl_nonempty D) ?_
    rintro x ⟨μ, h0, h1, rfl | rfl⟩
    · exact (h μ h0 h1).1
    · exact (h μ h0 h1).2

/-! ### 2. (F1) Schervish (1989) Exact Piecewise-Linear `VCDL` Integral Identity -/

/-- Exact telescoping integral for a single atom `(p, q)` on any refining sorted grid `t`. -/
theorem atom_vcdl_grid_integral {L : ℕ} (t : Fin (L + 1) → ℝ)
    (ht : StrictMono t) {p q : ℝ} (hp : ∃ a, t a = p) (hq : ∃ b, t b = q) :
    (∑ i : Fin L, (t i.succ - t i.castSucc) *
      (if p < (t i.castSucc + t i.succ) / 2 then
        max 0 (q - (t i.castSucc + t i.succ) / 2)
      else
        max 0 ((t i.castSucc + t i.succ) / 2 - q))) =
    (p - q) ^ 2 / 2 := by
  rcases hp with ⟨a, rfl⟩
  rcases hq with ⟨b, rfl⟩
  have hmid_gt : ∀ i : Fin L, t i.castSucc < (t i.castSucc + t i.succ) / 2 := fun i => by
    have : t i.castSucc < t i.succ := ht (Fin.castSucc_lt_succ)
    linarith
  have hmid_lt : ∀ i : Fin L, (t i.castSucc + t i.succ) / 2 < t i.succ := fun i => by
    have : t i.castSucc < t i.succ := ht (Fin.castSucc_lt_succ)
    linarith
  rcases lt_trichotomy a.val b.val with hab | hab | hba
  · -- Case a < b: nonzero strictly on a.val ≤ i.val < b.val
    have hterm : ∀ i : Fin L,
        (t i.succ - t i.castSucc) *
          (if t a < (t i.castSucc + t i.succ) / 2 then
            max 0 (t b - (t i.castSucc + t i.succ) / 2)
          else
            max 0 ((t i.castSucc + t i.succ) / 2 - t b)) =
        if a.val ≤ i.val ∧ i.val < b.val then
          ((t b - t i.castSucc) ^ 2 - (t b - t i.succ) ^ 2) / 2
        else 0 := by
      intro i
      by_cases hi : a.val ≤ i.val ∧ i.val < b.val
      · have h1 : t a ≤ t i.castSucc := ht.monotone (show a ≤ i.castSucc from hi.1)
        have h2 : t i.succ ≤ t b := ht.monotone (show i.succ ≤ b from hi.2)
        have hlt1 : t a < (t i.castSucc + t i.succ) / 2 := lt_of_le_of_lt h1 (hmid_gt i)
        have hlt2 : (t i.castSucc + t i.succ) / 2 < t b := lt_of_lt_of_le (hmid_lt i) h2
        rw [ite_eq_left_iff.mpr (fun h => absurd hi h), ite_eq_left_iff.mpr (fun h => absurd hlt1 h),
          max_eq_right (by linarith)]
        ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
        by_cases hia : i.val < a.val
        · have h1 : t i.succ ≤ t a := ht.monotone (show i.succ ≤ a from hia)
          have h2 : t a < t b := ht (show a < b from hab)
          have hm : (t i.castSucc + t i.succ) / 2 < t a := lt_of_lt_of_le (hmid_lt i) h1
          rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (le_of_lt hm))),
            max_eq_left (by linarith), mul_zero]
        · have hib : b.val ≤ i.val := by omega
          have h1 : t b ≤ t i.castSucc := ht.monotone (show b ≤ i.castSucc from hib)
          have h2 : t a < t b := ht (show a < b from hab)
          have hm : t b < (t i.castSucc + t i.succ) / 2 := lt_of_le_of_lt h1 (hmid_gt i)
          rw [ite_eq_left_iff.mpr (fun h => absurd (lt_trans h2 hm) h),
            max_eq_left (by linarith), mul_zero]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    let g : ℕ → ℝ := fun n => if h : n < L + 1 then (t b - t ⟨n, h⟩) ^ 2 / 2 else 0
    have hbij : (∑ i : Fin L, if a.val ≤ i.val ∧ i.val < b.val then
          ((t b - t i.castSucc) ^ 2 - (t b - t i.succ) ^ 2) / 2 else 0) =
        ∑ k ∈ Finset.Ico a.val b.val, (g k - g (k + 1)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr hi
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hkL : k < L := lt_of_lt_of_le hk.2 (Nat.lt_succ_iff.mp b.isLt)
        exact ⟨⟨k, hkL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have h1 : i.val < L + 1 := Nat.lt_succ_of_lt i.isLt
        have h2 : i.val + 1 < L + 1 := Nat.succ_lt_succ i.isLt
        simp only [g, h1, h2, dite_true]
        have heq1 : (⟨i.val, h1⟩ : Fin (L + 1)) = i.castSucc := rfl
        have heq2 : (⟨i.val + 1, h2⟩ : Fin (L + 1)) = i.succ := rfl
        rw [heq1, heq2]; ring
    rw [hbij]
    have htele : ∀ m n : ℕ, m ≤ n → ∑ k ∈ Finset.Ico m n, (g k - g (k + 1)) = g m - g n := by
      intro m n hmn
      induction n with
      | zero =>
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
        subst hm0; simp
      | succ n ih =>
        by_cases hle : m ≤ n
        · rw [Finset.sum_Ico_succ_top hle, ih hle]; ring
        · have hmn' : m = n + 1 := by omega
          subst hmn'; simp
    rw [htele a.val b.val (le_of_lt hab)]
    simp only [g, a.isLt, b.isLt, dite_true, Fin.eta]
    ring
  · -- Case a = b: every term is 0
    have hab' : a = b := Fin.ext hab
    subst hab'
    have hzero : ∀ i : Fin L,
        (t i.succ - t i.castSucc) *
          (if t a < (t i.castSucc + t i.succ) / 2 then
            max 0 (t a - (t i.castSucc + t i.succ) / 2)
          else
            max 0 ((t i.castSucc + t i.succ) / 2 - t a)) = 0 := by
      intro i
      split_ifs with h
      · rw [max_eq_left (by linarith), mul_zero]
      · rw [max_eq_left (by linarith), mul_zero]
    rw [Finset.sum_congr rfl fun i _ => hzero i, Finset.sum_const_zero]
    ring
  · -- Case b < a: nonzero strictly on b.val ≤ i.val < a.val
    have hterm : ∀ i : Fin L,
        (t i.succ - t i.castSucc) *
          (if t a < (t i.castSucc + t i.succ) / 2 then
            max 0 (t b - (t i.castSucc + t i.succ) / 2)
          else
            max 0 ((t i.castSucc + t i.succ) / 2 - t b)) =
        if b.val ≤ i.val ∧ i.val < a.val then
          ((t i.succ - t b) ^ 2 - (t i.castSucc - t b) ^ 2) / 2
        else 0 := by
      intro i
      by_cases hi : b.val ≤ i.val ∧ i.val < a.val
      · have h1 : t b ≤ t i.castSucc := ht.monotone (show b ≤ i.castSucc from hi.1)
        have h2 : t i.succ ≤ t a := ht.monotone (show i.succ ≤ a from hi.2)
        have hlt1 : t b < (t i.castSucc + t i.succ) / 2 := lt_of_le_of_lt h1 (hmid_gt i)
        have hlt2 : (t i.castSucc + t i.succ) / 2 < t a := lt_of_lt_of_le (hmid_lt i) h2
        rw [ite_eq_left_iff.mpr (fun h => absurd hi h),
          ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (le_of_lt hlt2))),
          max_eq_right (by linarith)]
        ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
        by_cases hib : i.val < b.val
        · have h1 : t i.succ ≤ t b := ht.monotone (show i.succ ≤ b from hib)
          have h2 : t b < t a := ht (show b < a from hba)
          have hm : (t i.castSucc + t i.succ) / 2 < t b := lt_of_lt_of_le (hmid_lt i) h1
          rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (le_of_lt (lt_trans hm h2)))),
            max_eq_left (by linarith), mul_zero]
        · have hia : a.val ≤ i.val := by omega
          have h1 : t a ≤ t i.castSucc := ht.monotone (show a ≤ i.castSucc from hia)
          have h2 : t b < t a := ht (show b < a from hba)
          have hm : t a < (t i.castSucc + t i.succ) / 2 := lt_of_le_of_lt h1 (hmid_gt i)
          rw [ite_eq_left_iff.mpr (fun h => absurd hm h),
            max_eq_left (by linarith), mul_zero]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    let g : ℕ → ℝ := fun n => if h : n < L + 1 then (t ⟨n, h⟩ - t b) ^ 2 / 2 else 0
    have hbij : (∑ i : Fin L, if b.val ≤ i.val ∧ i.val < a.val then
          ((t i.succ - t b) ^ 2 - (t i.castSucc - t b) ^ 2) / 2 else 0) =
        ∑ k ∈ Finset.Ico b.val a.val, (g (k + 1) - g k) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr hi
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hkL : k < L := lt_of_lt_of_le hk.2 (Nat.lt_succ_iff.mp a.isLt)
        exact ⟨⟨k, hkL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have h1 : i.val < L + 1 := Nat.lt_succ_of_lt i.isLt
        have h2 : i.val + 1 < L + 1 := Nat.succ_lt_succ i.isLt
        simp only [g, h1, h2, dite_true]
        have heq1 : (⟨i.val, h1⟩ : Fin (L + 1)) = i.castSucc := rfl
        have heq2 : (⟨i.val + 1, h2⟩ : Fin (L + 1)) = i.succ := rfl
        rw [heq1, heq2]; ring
    rw [hbij]
    have htele : ∀ m n : ℕ, m ≤ n → ∑ k ∈ Finset.Ico m n, (g (k + 1) - g k) = g n - g m := by
      intro m n hmn
      induction n with
      | zero =>
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
        subst hm0; simp
      | succ n ih =>
        by_cases hle : m ≤ n
        · rw [Finset.sum_Ico_succ_top hle, ih hle]; ring
        · have hmn' : m = n + 1 := by omega
          subst hmn'; simp
    rw [htele b.val a.val (le_of_lt hba)]
    simp only [g, a.isLt, b.isLt, dite_true, Fin.eta]
    ring

/-- Schervish (1989) exact piecewise-linear `VCDL` integral identity on any refining grid `t`. -/
theorem vcdl_grid_integral_eq_half_ece2Sq {r L : ℕ} (D : CalDist r)
    (t : Fin (L + 1) → ℝ) (ht : StrictMono t)
    (hgrid : ∀ k : Fin r, (∃ i, t i = D.p k) ∧ (∃ i, t i = D.q k)) :
    (∑ i : Fin L, (t i.succ - t i.castSucc) * vcdlAtLeft D ((t i.castSucc + t i.succ) / 2)) =
    ece2Sq D / 2 := by
  calc
    ∑ i : Fin L, (t i.succ - t i.castSucc) * vcdlAtLeft D ((t i.castSucc + t i.succ) / 2)
        = ∑ i : Fin L, ∑ k : Fin r, D.pi k *
            ((t i.succ - t i.castSucc) *
              (if D.p k < (t i.castSucc + t i.succ) / 2 then
                max 0 (D.q k - (t i.castSucc + t i.succ) / 2)
              else
                max 0 ((t i.castSucc + t i.succ) / 2 - D.q k))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold vcdlAtLeft
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin r, D.pi k *
          (∑ i : Fin L, (t i.succ - t i.castSucc) *
            (if D.p k < (t i.castSucc + t i.succ) / 2 then
              max 0 (D.q k - (t i.castSucc + t i.succ) / 2)
            else
              max 0 ((t i.castSucc + t i.succ) / 2 - D.q k))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
    _ = ∑ k : Fin r, D.pi k * ((D.p k - D.q k) ^ 2 / 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [atom_vcdl_grid_integral t ht (hgrid k).1 (hgrid k).2]
    _ = ece2Sq D / 2 := by
          unfold ece2Sq
          calc
            ∑ k : Fin r, D.pi k * ((D.p k - D.q k) ^ 2 / 2)
                = ∑ k : Fin r, (D.pi k * (D.p k - D.q k) ^ 2) * (1 / 2) :=
                  Finset.sum_congr rfl fun k _ => by ring
            _ = (∑ k : Fin r, D.pi k * (D.p k - D.q k) ^ 2) * (1 / 2) := by rw [← Finset.sum_mul]
            _ = (∑ k : Fin r, D.pi k * (D.p k - D.q k) ^ 2) / 2 := by ring

/-- Helper: every finite subset of `[0, 1]` containing `0` and `1` sorts into a strict grid. -/
theorem exists_sorted_unit_grid (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hsub : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) :
    ∃ (L : ℕ) (t : Fin (L + 1) → ℝ),
      0 < L ∧ StrictMono t ∧
      t ⟨0, Nat.zero_lt_succ L⟩ = 0 ∧ t ⟨L, Nat.lt_succ_self L⟩ = 1 ∧
      (∀ x ∈ S, ∃ i : Fin (L + 1), t i = x) ∧
      (∀ i : Fin (L + 1), t i ∈ S) := by
  let l : List ℝ := S.sort (· ≤ ·)
  have hmem : ∀ x, x ∈ l ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  have hnodup : l.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hpw_le : l.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hpw_lt : l.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpw_le ⊢
    intro i j hi hj hij
    have hle := hpw_le i j hi hj hij
    have hne : l[i] ≠ l[j] := by
      intro heq
      have hfin := List.nodup_iff_injective_getElem.mp hnodup (show l[(⟨i, hi⟩ : Fin l.length).val] =
        l[(⟨j, hj⟩ : Fin l.length).val] from heq)
      have : i = j := congrArg Fin.val hfin
      omega
    exact lt_of_le_of_ne hle hne
  have hcard : 2 ≤ l.length := by
    have h2 : ({0, 1} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hlen : l.length = S.card := Finset.length_sort (· ≤ ·)
    have hcard01 : ({0, 1} : Finset ℝ).card = 2 := by norm_num
    rw [hlen]
    exact hcard01 ▸ Finset.card_le_card h2
  let L := l.length - 1
  have hL : 0 < L := by omega
  have hlen_eq : L + 1 = l.length := by omega
  let t : Fin (L + 1) → ℝ := fun i => l[i.val]'(by omega)
  have hstrict : StrictMono t := by
    intro i j hij
    exact (List.pairwise_iff_getElem.mp hpw_lt) i.val j.val (by omega) (by omega) hij
  have ht_mem : ∀ i : Fin (L + 1), t i ∈ S := fun i =>
    (hmem _).mp (List.getElem_mem _)
  have hmem_t : ∀ x ∈ S, ∃ i : Fin (L + 1), t i = x := by
    intro x hx
    rcases List.getElem_of_mem ((hmem x).mpr hx) with ⟨k, hk, hkx⟩
    exact ⟨⟨k, by omega⟩, hkx⟩
  have ht0 : t ⟨0, Nat.zero_lt_succ L⟩ = 0 := by
    rcases hmem_t 0 h0 with ⟨i, hi⟩
    have hge : 0 ≤ t ⟨0, Nat.zero_lt_succ L⟩ := (hsub _ (ht_mem _)).1
    have hle : t ⟨0, Nat.zero_lt_succ L⟩ ≤ t i := hstrict.monotone (Nat.zero_le _)
    linarith
  have htL : t ⟨L, Nat.lt_succ_self L⟩ = 1 := by
    rcases hmem_t 1 h1 with ⟨i, hi⟩
    have hle : t ⟨L, Nat.lt_succ_self L⟩ ≤ 1 := (hsub _ (ht_mem _)).2
    have hge : t i ≤ t ⟨L, Nat.lt_succ_self L⟩ := hstrict.monotone (Nat.lt_succ_iff.mp i.isLt)
    linarith
  exact ⟨L, t, hL, hstrict, ht0, htL, hmem_t, ht_mem⟩

/-- Existence of the refining grid and `ECE_2^2 ≤ 2 VCDL` (`FoundationSpec (F1)`). -/
theorem foundation_f1 {r : ℕ} (D : CalDist r) (hD : D.Valid) :
    (∃ (L : ℕ) (t : Fin (L + 1) → ℝ),
      0 < L ∧ StrictMono t ∧ t ⟨0, Nat.zero_lt_succ L⟩ = 0 ∧ t ⟨L, Nat.lt_succ_self L⟩ = 1 ∧
      (∀ k : Fin r, (∃ i, t i = D.p k) ∧ (∃ i, t i = D.q k)) ∧
      (∑ i : Fin L, (t i.succ - t i.castSucc) * vcdlAtLeft D ((t i.castSucc + t i.succ) / 2)) =
        ece2Sq D / 2) ∧
    (∀ (L : ℕ) (t : Fin (L + 1) → ℝ),
      0 < L → StrictMono t → t ⟨0, Nat.zero_lt_succ L⟩ = 0 → t ⟨L, Nat.lt_succ_self L⟩ = 1 →
      (∀ k : Fin r, (∃ i, t i = D.p k) ∧ (∃ i, t i = D.q k)) →
      (∑ i : Fin L, (t i.succ - t i.castSucc) * vcdlAtLeft D ((t i.castSucc + t i.succ) / 2)) =
        ece2Sq D / 2) ∧
    ece1 D ^ 2 ≤ ece2Sq D ∧ ece2Sq D ≤ 2 * vcdl D := by
  let S : Finset ℝ := insert 0 (insert 1 (Finset.univ.image D.p ∪ Finset.univ.image D.q))
  have hS0 : (0 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have hS1 : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hSsub : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hD.2.2.1 k
    · exact hD.2.2.2.1 k
  rcases exists_sorted_unit_grid S hS0 hS1 hSsub with ⟨L, t, hL, ht, ht0, htL, hmem, _⟩
  have hgrid : ∀ k : Fin r, (∃ i, t i = D.p k) ∧ (∃ i, t i = D.q k) := fun k =>
    ⟨hmem (D.p k) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))),
     hmem (D.q k) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))))⟩
  have hid := vcdl_grid_integral_eq_half_ece2Sq D t ht hgrid
  have hsum_len : ∑ i : Fin L, (t i.succ - t i.castSucc) = 1 := by
    let g : ℕ → ℝ := fun n => if h : n < L + 1 then t ⟨n, h⟩ else 0
    have htele : ∀ n : ℕ, n ≤ L →
        ∑ i ∈ Finset.range n, (g (i + 1) - g i) = g n - g 0 := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn)]; ring
    have hbij : ∑ i : Fin L, (t i.succ - t i.castSucc) =
        ∑ i ∈ Finset.range L, (g (i + 1) - g i) := by
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_range.mpr i.isLt
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro i _
        have h1 : i.val < L + 1 := Nat.lt_succ_of_lt i.isLt
        have h2 : i.val + 1 < L + 1 := Nat.succ_lt_succ i.isLt
        simp only [g, h1, h2, dite_true]; rfl
    rw [hbij, htele L le_rfl]
    simp only [g, Nat.lt_succ_self L, Nat.zero_lt_succ L, dite_true, htL, ht0]
    ring
  have hle_vcdl : ece2Sq D / 2 ≤ vcdl D := by
    rw [← hid]
    calc
      ∑ i : Fin L, (t i.succ - t i.castSucc) * vcdlAtLeft D ((t i.castSucc + t i.succ) / 2)
          ≤ ∑ i : Fin L, (t i.succ - t i.castSucc) * vcdl D := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hdiff : 0 ≤ t i.succ - t i.castSucc :=
              sub_nonneg.mpr (le_of_lt (ht Fin.castSucc_lt_succ))
            have h0 : 0 ≤ t i.castSucc := ht0 ▸ ht.monotone (Nat.zero_le _)
            have h1 : t i.succ ≤ 1 := htL ▸ ht.monotone (Nat.lt_succ_iff.mp i.succ.isLt)
            exact mul_le_mul_of_nonneg_left
              (vcdlAtLeft_le_vcdl hD (by linarith) (by linarith)) hdiff
      _ = (∑ i : Fin L, (t i.succ - t i.castSucc)) * vcdl D := by rw [← Finset.sum_mul]
      _ = vcdl D := by rw [hsum_len, one_mul]
  refine ⟨⟨L, t, hL, ht, ht0, htL, hgrid, hid⟩, ?_, ece1_sq_le_ece2Sq hD, by linarith⟩
  intro L' t' _ ht' _ _ hgrid'
  exact vcdl_grid_integral_eq_half_ece2Sq D t' ht' hgrid'

/-! ### 3. (F4) Kamenica–Gentzkow (2011) & `A1 Ex. 3.2`, and (F5) `A3 Thm. 2.1` -/

/-- Exact recovery of Kamenica–Gentzkow (2011) (`ε = 0`) & `A1 Ex. 3.2` (`ε ≥ 0`). -/
theorem foundation_f4 (θbar τ ε : ℝ) (hθ : 0 < θbar) (hθτ : θbar < τ) (hτ1 : τ < 1) (hε : 0 ≤ ε) :
    (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → ece1 D ≤ ε →
      τ * (∑ k : Fin r, if τ ≤ D.p k then D.pi k else 0) ≤ min τ (θbar + ε)) ∧
    (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = θbar ∧ ece1 D ≤ ε ∧
      τ * (∑ k : Fin 2, if τ ≤ D.p k then D.pi k else 0) = min τ (θbar + ε)) := by
  constructor
  · intro r D hD hmean hece
    refine le_min ?_ ?_
    · have hle1 : (∑ k : Fin r, if τ ≤ D.p k then D.pi k else 0) ≤ 1 := by
        calc
          (∑ k : Fin r, if τ ≤ D.p k then D.pi k else 0)
              ≤ ∑ k : Fin r, D.pi k := Finset.sum_le_sum fun k _ => by split_ifs <;> linarith [hD.1 k]
          _ = 1 := hD.2.1
      nlinarith
    · have h1 : τ * (∑ k : Fin r, if τ ≤ D.p k then D.pi k else 0) ≤
          ∑ k : Fin r, if τ ≤ D.p k then D.pi k * D.p k else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs with hp
        · nlinarith [hD.1 k]
        · simp
      have h2 : (∑ k : Fin r, if τ ≤ D.p k then D.pi k * D.p k else 0) ≤
          outcomeMean D + ece1 D := by
        unfold outcomeMean ece1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hpi := hD.1 k
        have hq := (hD.2.2.2.1 k).1
        split_ifs
        · have habs : D.p k - D.q k ≤ |D.p k - D.q k| := le_abs_self _
          nlinarith
        · have habs : 0 ≤ |D.p k - D.q k| := abs_nonneg _
          nlinarith
      linarith
  · by_cases hcap : θbar + ε ≤ τ
    · -- Interior regime: act mass = (θbar + ε) / τ at p = τ, q = θbar / actMass
      let α : ℝ := (θbar + ε) / τ
      have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
      have hα_le1 : α ≤ 1 := (div_le_one (by linarith)).mpr hcap
      let D : CalDist 2 :=
        { pi := ![1 - α, α]
          p := ![0, τ]
          q := ![0, θbar / α] }
      have hq1_le : θbar / α ≤ τ := by
        rw [div_le_iff₀ hα_pos]
        have : τ * α = θbar + ε := mul_div_cancel₀ _ (by linarith)
        linarith
      have hDvalid : D.Valid := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro k; fin_cases k <;> simp [D] <;> linarith
        · simp [D, Fin.sum_univ_two]
        · intro k; fin_cases k <;> simp [D]
          · constructor <;> linarith
        · intro k; fin_cases k <;> simp [D]
          · constructor
            · exact div_nonneg (le_of_lt hθ) (le_of_lt hα_pos)
            · linarith
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp [D] at hij ⊢ <;> linarith
      have hmean : outcomeMean D = θbar := by
        simp only [outcomeMean, D, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, zero_add]
        exact mul_div_cancel₀ _ (ne_of_gt hα_pos)
      have hece : ece1 D ≤ ε := by
        simp only [ece1, D, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          sub_self, abs_zero, mul_zero, zero_add]
        rw [abs_of_nonneg (sub_nonneg.mpr hq1_le), mul_sub, mul_div_cancel₀ _ (ne_of_gt hα_pos)]
        have : α * τ = θbar + ε := div_mul_cancel₀ _ (by linarith)
        linarith
      refine ⟨D, hDvalid, hmean, hece, ?_⟩
      have hnot0 : ¬ τ ≤ 0 := by linarith
      simp only [D, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hnot0, le_rfl,
        ite_false, ite_true, zero_add]
      rw [min_eq_right hcap]
      exact mul_div_cancel₀ _ (by linarith)
    · -- Capped regime: θbar + ε > τ, put mass 1 at p = τ, q = θbar (plus 0-mass dummy at p = 0)
      push Not at hcap
      let D : CalDist 2 :=
        { pi := ![0, 1]
          p := ![0, τ]
          q := ![0, θbar] }
      have hDvalid : D.Valid := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro k; fin_cases k <;> simp [D]
        · simp [D, Fin.sum_univ_two]
        · intro k; fin_cases k <;> simp [D]
          · constructor <;> linarith
        · intro k; fin_cases k <;> simp [D]
          · constructor <;> linarith
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp [D] at hij ⊢ <;> linarith
      refine ⟨D, hDvalid, ?_, ?_, ?_⟩
      · simp [outcomeMean, D, Fin.sum_univ_two]
      · simp only [ece1, D, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          sub_self, abs_zero, mul_zero, zero_add, one_mul]
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hθτ))]
        linarith
      · have hnot0 : ¬ τ ≤ 0 := by linarith
        simp only [D, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hnot0, le_rfl,
          ite_false, ite_true, zero_add, mul_one]
        exact (min_eq_left (le_of_lt hcap)).symm

/-- Exact recovery of `A3 Thm. 2.1`: `DecCE ≤ ε` implies swap regret `≤ 2 |A| ε`. -/
theorem foundation_f5 {r K : ℕ} (D : CalDist r) (v : Fin K → Bool → ℝ)
    (br : ℝ → Fin K) (σ : Fin K → Fin K) (ε : ℝ)
    (hD : D.Valid) (_hK : 0 < K) (hv : IsBoundedTask v) (hbr : IsBestResp v br)
    (_hε : 0 ≤ ε) (hdec : HasDecCEBound D br ε) :
    taskSwapRegret D v br σ ≤ 2 * (K : ℝ) * ε := by
  have hpart : taskSwapRegret D v br σ =
      ∑ a : Fin K, ∑ k : Fin r,
        if br (D.p k) = a then
          D.pi k * (expUtil v (σ a) (D.q k) - expUtil v a (D.q k))
        else 0 := by
    unfold taskSwapRegret
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (br (D.p k))]
    simp
  rw [hpart]
  calc
    ∑ a : Fin K, ∑ k : Fin r,
        (if br (D.p k) = a then
          D.pi k * (expUtil v (σ a) (D.q k) - expUtil v a (D.q k)) else 0)
        ≤ ∑ _a : Fin K, (2 * ε) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hlin : ∀ k : Fin r,
              expUtil v (σ a) (D.q k) - expUtil v a (D.q k) =
                (expUtil v (σ a) (D.p k) - expUtil v a (D.p k)) +
                ((v (σ a) true - v (σ a) false) - (v a true - v a false)) * (D.q k - D.p k) := by
            intro k; unfold expUtil; ring
          have hbr_le : ∑ k : Fin r,
              (if br (D.p k) = a then
                D.pi k * (expUtil v (σ a) (D.p k) - expUtil v a (D.p k)) else 0) ≤ 0 := by
            refine Finset.sum_nonpos fun k _ => ?_
            split_ifs with hka
            · have hp := hD.2.2.1 k
              have hopt := hbr (D.p k) hp.1 hp.2 (σ a)
              rw [hka] at hopt
              exact mul_nonpos_of_nonneg_of_nonpos (hD.1 k) (sub_nonpos.mpr hopt)
            · exact le_rfl
          have hsplit : (∑ k : Fin r, if br (D.p k) = a then
                D.pi k * (expUtil v (σ a) (D.q k) - expUtil v a (D.q k)) else 0) =
              (∑ k : Fin r, if br (D.p k) = a then
                D.pi k * (expUtil v (σ a) (D.p k) - expUtil v a (D.p k)) else 0) +
              ((v (σ a) true - v (σ a) false) - (v a true - v a false)) *
                (∑ k : Fin r, if br (D.p k) = a then D.pi k * (D.q k - D.p k) else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs
            · rw [hlin k]; ring
            · ring
          rw [hsplit]
          have hslope : |(v (σ a) true - v (σ a) false) - (v a true - v a false)| ≤ 2 := by
            have h1 := hv (σ a) true; have h2 := hv (σ a) false
            have h3 := hv a true; have h4 := hv a false
            rw [abs_le]; constructor <;> linarith
          have hprod : ((v (σ a) true - v (σ a) false) - (v a true - v a false)) *
              (∑ k : Fin r, if br (D.p k) = a then D.pi k * (D.q k - D.p k) else 0) ≤ 2 * ε := by
            calc
              _ ≤ |((v (σ a) true - v (σ a) false) - (v a true - v a false)) *
                    (∑ k : Fin r, if br (D.p k) = a then D.pi k * (D.q k - D.p k) else 0)| :=
                le_abs_self _
              _ = |(v (σ a) true - v (σ a) false) - (v a true - v a false)| *
                    |∑ k : Fin r, if br (D.p k) = a then D.pi k * (D.q k - D.p k) else 0| :=
                abs_mul _ _
              _ ≤ 2 * ε := mul_le_mul hslope (hdec a) (abs_nonneg _) (by norm_num)
          linarith
    _ = 2 * (K : ℝ) * ε := by simp; ring

/-! ### 4. (F2) `A2 Lem. 2.1–2.2`: `VCDL ≤ CDL ≤ 2 VCDL`, `ECE_2^2 ≤ CDL ≤ 2 ECE_1`, Factor-2 at `1/2` -/

theorem expUtil_bounds {K : ℕ} {v : Fin K → Bool → ℝ} (hv : IsBoundedTask v)
    (a : Fin K) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ expUtil v a p ∧ expUtil v a p ≤ 1 := by
  unfold expUtil
  have h0 := hv a false
  have h1 := hv a true
  constructor <;> nlinarith

theorem cdl_nonempty {r : ℕ} (D : CalDist r) :
    { x : ℝ | ∃ (K : ℕ) (v : Fin K → Bool → ℝ) (br : ℝ → Fin K) (σ : Fin K → Fin K),
      0 < K ∧ IsBoundedTask v ∧ IsBestResp v br ∧ x = taskSwapRegret D v br σ }.Nonempty := by
  refine ⟨0, 1, fun _ _ => 0, fun _ => ⟨0, Nat.zero_lt_one⟩, id, Nat.zero_lt_one, ?_, ?_, ?_⟩
  · intro _ _; exact ⟨le_rfl, zero_le_one⟩
  · intro _ _ _ _; simp [expUtil]
  · simp [taskSwapRegret, expUtil]

theorem taskSwapRegret_le_two_ece1 {r K : ℕ} {D : CalDist r} (hD : D.Valid)
    {v : Fin K → Bool → ℝ} {br : ℝ → Fin K} (hv : IsBoundedTask v) (hbr : IsBestResp v br)
    (σ : Fin K → Fin K) :
    taskSwapRegret D v br σ ≤ 2 * ece1 D := by
  unfold taskSwapRegret ece1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hp := hD.2.2.1 k
  have hopt := hbr (D.p k) hp.1 hp.2 (σ (br (D.p k)))
  have h1 := hv (σ (br (D.p k))) true; have h2 := hv (σ (br (D.p k))) false
  have h3 := hv (br (D.p k)) true; have h4 := hv (br (D.p k)) false
  have hdiff : expUtil v (σ (br (D.p k))) (D.q k) - expUtil v (br (D.p k)) (D.q k) =
      (expUtil v (σ (br (D.p k))) (D.p k) - expUtil v (br (D.p k)) (D.p k)) +
      ((v (σ (br (D.p k))) true - v (σ (br (D.p k))) false) -
        (v (br (D.p k)) true - v (br (D.p k)) false)) * (D.q k - D.p k) := by
    unfold expUtil; ring
  have hslope : |(v (σ (br (D.p k))) true - v (σ (br (D.p k))) false) -
      (v (br (D.p k)) true - v (br (D.p k)) false)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hprod : ((v (σ (br (D.p k))) true - v (σ (br (D.p k))) false) -
      (v (br (D.p k)) true - v (br (D.p k)) false)) * (D.q k - D.p k) ≤ 2 * |D.p k - D.q k| := by
    calc
      _ ≤ |_| := le_abs_self _
      _ = |(v (σ (br (D.p k))) true - v (σ (br (D.p k))) false) -
            (v (br (D.p k)) true - v (br (D.p k)) false)| * |D.q k - D.p k| := abs_mul _ _
      _ = |(v (σ (br (D.p k))) true - v (σ (br (D.p k))) false) -
            (v (br (D.p k)) true - v (br (D.p k)) false)| * |D.p k - D.q k| := by
            rw [abs_sub_comm (D.q k) (D.p k)]
      _ ≤ 2 * |D.p k - D.q k| := mul_le_mul_of_nonneg_right hslope (abs_nonneg _)
  have hstep : expUtil v (σ (br (D.p k))) (D.q k) - expUtil v (br (D.p k)) (D.q k) ≤
      2 * |D.p k - D.q k| := by linarith
  have hpi := hD.1 k
  nlinarith

theorem cdl_bddAbove {r : ℕ} {D : CalDist r} (hD : D.Valid) :
    BddAbove { x : ℝ | ∃ (K : ℕ) (v : Fin K → Bool → ℝ) (br : ℝ → Fin K) (σ : Fin K → Fin K),
      0 < K ∧ IsBoundedTask v ∧ IsBestResp v br ∧ x = taskSwapRegret D v br σ } := by
  refine ⟨2 * ece1 D, ?_⟩
  rintro x ⟨K, v, br, σ, _, hv, hbr, rfl⟩
  exact taskSwapRegret_le_two_ece1 hD hv hbr σ

theorem taskSwapRegret_le_cdl {r K : ℕ} {D : CalDist r} (hD : D.Valid)
    {v : Fin K → Bool → ℝ} {br : ℝ → Fin K} (hK : 0 < K)
    (hv : IsBoundedTask v) (hbr : IsBestResp v br) (σ : Fin K → Fin K) :
    taskSwapRegret D v br σ ≤ cdl D :=
  le_csSup (cdl_bddAbove hD) ⟨K, v, br, σ, hK, hv, hbr, rfl⟩

theorem cdl_le_two_ece1 {r : ℕ} {D : CalDist r} (hD : D.Valid) :
    cdl D ≤ 2 * ece1 D := by
  refine csSup_le (cdl_nonempty D) ?_
  rintro x ⟨K, v, br, σ, _, hv, hbr, rfl⟩
  exact taskSwapRegret_le_two_ece1 hD hv hbr σ

theorem cdl_nonneg {r : ℕ} {D : CalDist r} (hD : D.Valid) : 0 ≤ cdl D := by
  have h := taskSwapRegret_le_cdl hD (v := fun (_ : Fin 1) _ => (0 : ℝ))
    (br := fun _ => ⟨0, Nat.zero_lt_one⟩) Nat.zero_lt_one
    (fun _ _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ _ _ => by simp [expUtil]) id
  simpa [taskSwapRegret, expUtil] using h

/-- Exact `A2 Lem. 2.1` Brier-score witness: `ECE_2(D)^2 ≤ CDL(D)`. -/
theorem ece2Sq_le_cdl {r : ℕ} {D : CalDist r} (hD : D.Valid) :
    ece2Sq D ≤ cdl D := by
  have hr : 0 < r := calDist_pos_card hD
  have h2r : 0 < 2 * r := by omega
  let aVal : Fin (2 * r) → ℝ := fun idx =>
    if h : idx.val < r then D.p ⟨idx.val, h⟩ else D.q ⟨idx.val - r, by omega⟩
  have haVal_bounds : ∀ idx : Fin (2 * r), 0 ≤ aVal idx ∧ aVal idx ≤ 1 := by
    intro idx
    dsimp [aVal]
    split_ifs with h
    · exact hD.2.2.1 ⟨idx.val, h⟩
    · exact hD.2.2.2.1 ⟨idx.val - r, by omega⟩
  let v : Fin (2 * r) → Bool → ℝ := fun idx b => 1 - (aVal idx - if b then 1 else 0) ^ 2
  have hv : IsBoundedTask v := by
    intro idx b
    have ha := haVal_bounds idx
    cases b <;> simp only [v, Bool.false_eq_true, ↓reduceIte, sub_zero]
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  have hexp : ∀ (idx : Fin (2 * r)) (x : ℝ),
      expUtil v idx x = 1 - x + x ^ 2 - (aVal idx - x) ^ 2 := by
    intro idx x; simp only [expUtil, v, Bool.false_eq_true, ↓reduceIte]; ring
  have hne : (Finset.univ : Finset (Fin (2 * r))).Nonempty := ⟨⟨0, h2r⟩, Finset.mem_univ _⟩
  let br : ℝ → Fin (2 * r) := fun x =>
    if h : ∃ k : Fin r, D.p k = x then
      ⟨(Classical.choose h).val, by omega⟩
    else
      Classical.choose (Finset.exists_max_image Finset.univ (fun a => expUtil v a x) hne)
  have hbr : IsBestResp v br := by
    intro x _ _ a'
    dsimp [br]
    split_ifs with h
    · have hk : D.p (Classical.choose h) = x := Classical.choose_spec h
      rw [hexp, hexp]
      have ha : aVal ⟨(Classical.choose h).val, by omega⟩ = x := by
        simp [aVal, (Classical.choose h).isLt, hk]
      rw [ha, sub_self]
      nlinarith [sq_nonneg (aVal a' - x)]
    · exact (Classical.choose_spec
        (Finset.exists_max_image Finset.univ (fun a => expUtil v a x) hne)).2 a' (Finset.mem_univ a')
  have hbr_at : ∀ k : Fin r, br (D.p k) = ⟨k.val, by omega⟩ := by
    intro k
    dsimp [br]
    split_ifs with h
    · have hEq : Classical.choose h = k := hD.2.2.2.2 (Classical.choose_spec h)
      exact Fin.ext (by simp [hEq])
    · exact absurd ⟨k, rfl⟩ h
  let σ : Fin (2 * r) → Fin (2 * r) := fun idx =>
    if h : idx.val < r then ⟨r + idx.val, by omega⟩ else idx
  have hreg : taskSwapRegret D v br σ = ece2Sq D := by
    unfold taskSwapRegret ece2Sq
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hbr_at k]
    have hsig : σ ⟨k.val, by omega⟩ = ⟨r + k.val, by omega⟩ := by
      simp [σ, k.isLt]
    rw [hsig, hexp, hexp]
    have ha1 : aVal ⟨k.val, by omega⟩ = D.p k := by simp [aVal, k.isLt]
    have ha2 : aVal ⟨r + k.val, by omega⟩ = D.q k := by
      have hnot : ¬ (r + k.val < r) := by omega
      simp [aVal, hnot]
    rw [ha1, ha2]; ring
  rw [← hreg]
  exact taskSwapRegret_le_cdl hD h2r hv hbr σ

/-- Unified `δ`-Brier tie-breaker lower bound: any `[0,1]` binary contrast `c(y - μ)` yields
`c · VCDL(D, μ) ≤ CDL(D)` (gives both `VCDL ≤ CDL` and `2 · VCDL(1/2) ≤ CDL`). -/
theorem scaled_hinge_le_cdl {r : ℕ} {D : CalDist r} (hD : D.Valid)
    (c μ : ℝ) (hc : 0 < c) (_hμ0 : 0 ≤ μ) (_hμ1 : μ ≤ 1)
    (uLo uHi : Bool → ℝ)
    (hLo : ∀ b, 0 ≤ uLo b ∧ uLo b ≤ 1) (hHi : ∀ b, 0 ≤ uHi b ∧ uHi b ≤ 1)
    (hdiff : ∀ y : ℝ, ((1 - y) * uHi false + y * uHi true) -
      ((1 - y) * uLo false + y * uLo true) = c * (y - μ))
    (isLeft : ℝ → Prop)
    (hL_le : ∀ x, isLeft x → x ≤ μ) (hR_ge : ∀ x, ¬ isLeft x → μ ≤ x) :
    c * (∑ k : Fin r, D.pi k *
      (if isLeft (D.p k) then max 0 (D.q k - μ) else max 0 (μ - D.q k))) ≤ cdl D := by
  let V : ℝ := ∑ k : Fin r, D.pi k *
    (if isLeft (D.p k) then max 0 (D.q k - μ) else max 0 (μ - D.q k))
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun k _ =>
    mul_nonneg (hD.1 k) (by split_ifs <;> exact le_max_left _ _)
  have hstep : ∀ δ : ℝ, 0 < δ → δ < 1 → (1 - δ) * (c * V) - δ ≤ cdl D := by
    intro δ hδ0 hδ1
    let K := r + 2
    have hK : 0 < K := by omega
    let v : Fin K → Bool → ℝ := fun idx b =>
      if h : idx.val < r then
        (1 - δ) * (if isLeft (D.p ⟨idx.val, h⟩) then uLo b else uHi b) +
        δ * (1 - (D.p ⟨idx.val, h⟩ - if b then 1 else 0) ^ 2)
      else if idx.val = r then (1 - δ) * uLo b
      else (1 - δ) * uHi b
    have hv : IsBoundedTask v := by
      intro idx b
      dsimp [v]
      by_cases h : idx.val < r
      · simp only [h, dite_true]
        have hp := hD.2.2.1 ⟨idx.val, h⟩
        have hq_b : 0 ≤ 1 - (D.p ⟨idx.val, h⟩ - if b then 1 else 0) ^ 2 ∧
            1 - (D.p ⟨idx.val, h⟩ - if b then 1 else 0) ^ 2 ≤ 1 := by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] <;> constructor <;> nlinarith
        by_cases hL : isLeft (D.p ⟨idx.val, h⟩)
        · simp only [hL, ite_true]
          have hb := hLo b; constructor <;> nlinarith
        · simp only [hL, ite_false]
          have hb := hHi b; constructor <;> nlinarith
      · simp only [h, dite_false]
        by_cases hEq : idx.val = r
        · simp only [hEq, ite_true]
          have hb := hLo b; constructor <;> nlinarith
        · simp only [hEq, ite_false]
          have hb := hHi b; constructor <;> nlinarith
    have hexp_k : ∀ (k : Fin r) (x : ℝ),
        expUtil v ⟨k.val, by omega⟩ x =
        (1 - δ) * ((1 - x) * (if isLeft (D.p k) then uLo false else uHi false) +
          x * (if isLeft (D.p k) then uLo true else uHi true)) +
        δ * (1 - x + x ^ 2 - (D.p k - x) ^ 2) := by
      intro k x
      have hk : k.val < r := k.isLt
      simp only [expUtil, v, hk, dite_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> ring
    have hexp_lo : ∀ x : ℝ, expUtil v ⟨r, by omega⟩ x =
        (1 - δ) * ((1 - x) * uLo false + x * uLo true) := by
      intro x
      have hnr : ¬ (r < r) := Nat.lt_irrefl r
      simp only [expUtil, v, hnr, dite_false, ite_true]; ring
    have hexp_hi : ∀ x : ℝ, expUtil v ⟨r + 1, by omega⟩ x =
        (1 - δ) * ((1 - x) * uHi false + x * uHi true) := by
      intro x
      have hnr : ¬ (r + 1 < r) := by omega
      have hne : r + 1 ≠ r := by omega
      simp only [expUtil, v, hnr, hne, dite_false, ite_false]; ring
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    let br : ℝ → Fin K := fun x =>
      if h : ∃ k : Fin r, D.p k = x then ⟨(Classical.choose h).val, by omega⟩
      else Classical.choose (Finset.exists_max_image Finset.univ (fun a => expUtil v a x) hne)
    have hbr : IsBestResp v br := by
      intro x hx0 hx1 a'
      dsimp [br]
      split_ifs with h
      · set k := Classical.choose h
        have hkx : D.p k = x := Classical.choose_spec h
        rw [hexp_k k x, hkx, sub_self]
        have hquad : 0 ≤ 1 - x + x ^ 2 := by nlinarith
        have hzero_sq : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [hzero_sq, sub_zero]
        by_cases ha : a'.val < r
        · set k' : Fin r := ⟨a'.val, ha⟩
          have ha_eq : a' = ⟨k'.val, by omega⟩ := Fin.ext rfl
          rw [ha_eq, hexp_k k' x]
          have hsq : 0 ≤ (D.p k' - x) ^ 2 := sq_nonneg _
          by_cases hLx : isLeft x <;> by_cases hLk' : isLeft (D.p k')
          · simp only [hLx, hLk', ite_true]; nlinarith
          · simp only [hLx, hLk', ite_true, ite_false]
            have hle := hL_le x hLx
            have hd := hdiff x
            have hcm : c * (x - μ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) (sub_nonpos.mpr hle)
            nlinarith
          · simp only [hLx, hLk', ite_true, ite_false]
            have hge := hR_ge x hLx
            have hd := hdiff x
            have hcm : 0 ≤ c * (x - μ) := mul_nonneg (le_of_lt hc) (sub_nonneg.mpr hge)
            nlinarith
          · simp only [hLx, hLk', ite_false]; nlinarith
        · by_cases ha_r : a'.val = r
          · have ha_eq : a' = ⟨r, by omega⟩ := Fin.ext ha_r
            rw [ha_eq, hexp_lo x]
            by_cases hLx : isLeft x
            · simp only [hLx, ite_true]; nlinarith
            · simp only [hLx, ite_false]
              have hge := hR_ge x hLx
              have hd := hdiff x
              have hcm : 0 ≤ c * (x - μ) := mul_nonneg (le_of_lt hc) (sub_nonneg.mpr hge)
              nlinarith
          · have ha_r1 : a'.val = r + 1 := by omega
            have ha_eq : a' = ⟨r + 1, by omega⟩ := Fin.ext ha_r1
            rw [ha_eq, hexp_hi x]
            by_cases hLx : isLeft x
            · simp only [hLx, ite_true]
              have hle := hL_le x hLx
              have hd := hdiff x
              have hcm : c * (x - μ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) (sub_nonpos.mpr hle)
              nlinarith
            · simp only [hLx, ite_false]; nlinarith
      · exact (Classical.choose_spec
          (Finset.exists_max_image Finset.univ (fun a => expUtil v a x) hne)).2 a' (Finset.mem_univ a')
    have hbr_at : ∀ k : Fin r, br (D.p k) = ⟨k.val, by omega⟩ := by
      intro k
      dsimp [br]
      split_ifs with h
      · have hEq : Classical.choose h = k := hD.2.2.2.2 (Classical.choose_spec h)
        exact Fin.ext (by simp [hEq])
      · exact absurd ⟨k, rfl⟩ h
    let σ : Fin K → Fin K := fun idx =>
      if h : idx.val < r then
        let k : Fin r := ⟨idx.val, h⟩
        if isLeft (D.p k) then
          if μ < D.q k then ⟨r + 1, by omega⟩ else idx
        else
          if D.q k < μ then ⟨r, by omega⟩ else idx
      else idx
    have hreg : (1 - δ) * (c * V) - δ ≤ taskSwapRegret D v br σ := by
      have hterm : ∀ k : Fin r,
          D.pi k * ((1 - δ) * (c * (if isLeft (D.p k) then max 0 (D.q k - μ) else max 0 (μ - D.q k))) - δ) ≤
          D.pi k * (expUtil v (σ (br (D.p k))) (D.q k) - expUtil v (br (D.p k)) (D.q k)) := by
        intro k
        refine mul_le_mul_of_nonneg_left ?_ (hD.1 k)
        rw [hbr_at k]
        have hq := hD.2.2.2.1 k
        have hp := hD.2.2.1 k
        have hquad_le1 : 1 - D.q k + D.q k ^ 2 - (D.p k - D.q k) ^ 2 ≤ 1 := by nlinarith
        by_cases hLk : isLeft (D.p k)
        · by_cases hqμ : μ < D.q k
          · have hsig : σ ⟨k.val, by omega⟩ = ⟨r + 1, by omega⟩ := by
              simp [σ, k.isLt, hLk, hqμ]
            rw [hsig, hexp_hi (D.q k), hexp_k k (D.q k)]
            simp only [hLk, ite_true, max_eq_right (le_of_lt (sub_pos.mpr hqμ))]
            have hd := hdiff (D.q k)
            nlinarith
          · have hsig : σ ⟨k.val, by omega⟩ = ⟨k.val, by omega⟩ := by
              simp [σ, k.isLt, hLk, hqμ]
            rw [hsig, sub_self]
            simp only [hLk, ite_true, max_eq_left (sub_nonpos.mpr (not_lt.mp hqμ))]
            nlinarith
        · by_cases hqμ : D.q k < μ
          · have hsig : σ ⟨k.val, by omega⟩ = ⟨r, by omega⟩ := by
              simp [σ, k.isLt, hLk, hqμ]
            rw [hsig, hexp_lo (D.q k), hexp_k k (D.q k)]
            simp only [hLk, ite_false, max_eq_right (le_of_lt (sub_pos.mpr hqμ))]
            have hd := hdiff (D.q k)
            nlinarith
          · have hsig : σ ⟨k.val, by omega⟩ = ⟨k.val, by omega⟩ := by
              simp [σ, k.isLt, hLk, hqμ]
            rw [hsig, sub_self]
            simp only [hLk, ite_false, max_eq_left (sub_nonpos.mpr (not_lt.mp hqμ))]
            nlinarith
      calc
        (1 - δ) * (c * V) - δ
            = ∑ k : Fin r, D.pi k *
                ((1 - δ) * (c * (if isLeft (D.p k) then max 0 (D.q k - μ) else max 0 (μ - D.q k))) - δ) := by
              have h1 : ∑ k : Fin r, D.pi k *
                  ((1 - δ) * (c * (if isLeft (D.p k) then max 0 (D.q k - μ) else max 0 (μ - D.q k))) - δ) =
                  (1 - δ) * (c * V) - (∑ k : Fin r, D.pi k) * δ := by
                simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, V, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun k _ => by ring
              rw [h1, hD.2.1, one_mul]
        _ ≤ taskSwapRegret D v br σ := Finset.sum_le_sum fun k _ => hterm k
    exact le_trans hreg (taskSwapRegret_le_cdl hD hK hv hbr σ)
  by_contra hlt
  push Not at hlt
  let gap := c * V - cdl D
  have hgap : 0 < gap := by linarith
  let δ := min (1 / 2) (gap / (2 * (c * V + 1)))
  have hden : 0 < 2 * (c * V + 1) := by positivity
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hgap hden)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le : δ ≤ gap / (2 * (c * V + 1)) := min_le_right _ _
  have hprod : δ * (c * V + 1) ≤ gap / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hδ_le (show (0 : ℝ) ≤ c * V + 1 by positivity)
    have hsimp : gap / (2 * (c * V + 1)) * (c * V + 1) = gap / 2 := by field_simp
    linarith
  have hbound := hstep δ hδ0 hδ1
  linarith

theorem vcdl_le_cdl {r : ℕ} {D : CalDist r} (hD : D.Valid) :
    vcdl D ≤ cdl D := by
  rw [vcdl_le_iff hD]
  intro μ hμ0 hμ1
  let uLo : Bool → ℝ := fun b => if b then 0 else μ
  let uHi : Bool → ℝ := fun b => if b then 1 - μ else 0
  have hLo : ∀ b, 0 ≤ uLo b ∧ uLo b ≤ 1 := fun b => by
    cases b <;> simp only [uLo, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by linarith, by linarith⟩
  have hHi : ∀ b, 0 ≤ uHi b ∧ uHi b ≤ 1 := fun b => by
    cases b <;> simp only [uHi, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by linarith, by linarith⟩
  have hdiff : ∀ y : ℝ, ((1 - y) * uHi false + y * uHi true) -
      ((1 - y) * uLo false + y * uLo true) = 1 * (y - μ) := fun y => by simp [uLo, uHi]; ring
  constructor
  · simpa [vcdlAtLeft] using scaled_hinge_le_cdl hD 1 μ one_pos hμ0 hμ1 uLo uHi hLo hHi hdiff
      (fun x => x < μ) (fun _ h => le_of_lt h) (fun _ h => not_lt.mp h)
  · simpa [vcdlAtRight] using scaled_hinge_le_cdl hD 1 μ one_pos hμ0 hμ1 uLo uHi hLo hHi hdiff
      (fun x => x ≤ μ) (fun _ h => h) (fun _ h => le_of_lt (not_le.mp h))

theorem two_vcdl_half_le_cdl {r : ℕ} {D : CalDist r} (hD : D.Valid) :
    2 * vcdlAtLeft D (1 / 2) ≤ cdl D ∧ 2 * vcdlAtRight D (1 / 2) ≤ cdl D := by
  let uLo : Bool → ℝ := fun b => if b then 0 else 1
  let uHi : Bool → ℝ := fun b => if b then 1 else 0
  have hLo : ∀ b, 0 ≤ uLo b ∧ uLo b ≤ 1 := fun b => by cases b <;> norm_num [uLo]
  have hHi : ∀ b, 0 ≤ uHi b ∧ uHi b ≤ 1 := fun b => by cases b <;> norm_num [uHi]
  have hdiff : ∀ y : ℝ, ((1 - y) * uHi false + y * uHi true) -
      ((1 - y) * uLo false + y * uLo true) = 2 * (y - 1 / 2) := fun y => by simp [uLo, uHi]; ring
  constructor
  · exact scaled_hinge_le_cdl hD 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      uLo uHi hLo hHi hdiff (fun x => x < 1 / 2) (fun _ h => le_of_lt h) (fun _ h => not_lt.mp h)
  · exact scaled_hinge_le_cdl hD 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      uLo uHi hLo hHi hdiff (fun x => x ≤ 1 / 2) (fun _ h => h) (fun _ h => le_of_lt (not_le.mp h))

/-- Exact `A2 Lem. 2.2` upper bound: `CDL(D) ≤ 2 · VCDL(D)` via piecewise-linear convex envelope
with sentinel slopes `-1` at `0` and `1` at `1`. -/
theorem cdl_le_two_vcdl {r : ℕ} {D : CalDist r} (hD : D.Valid) :
    cdl D ≤ 2 * vcdl D := by
  refine csSup_le (cdl_nonempty D) ?_
  rintro x ⟨K, v, br, σ, hK, hv, hbr, rfl⟩
  let s : Fin K → ℝ := fun a => v a true - v a false
  have hs_bounds : ∀ a : Fin K, -1 ≤ s a ∧ s a ≤ 1 := fun a => by
    have h1 := hv a true; have h2 := hv a false; constructor <;> linarith [s]
  have hexp_lin : ∀ (a : Fin K) (u w : ℝ), expUtil v a w = expUtil v a u + s a * (w - u) := by
    intro a u w; simp only [expUtil, s]; ring
  have hKne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let f : ℝ → ℝ := fun u => Finset.univ.sup' hKne (fun a => expUtil v a u)
  have hf_ge : ∀ (a : Fin K) (u : ℝ), expUtil v a u ≤ f u := fun a u =>
    Finset.le_sup' (f := fun a => expUtil v a u) (Finset.mem_univ a)
  have hf_br : ∀ (u : ℝ), 0 ≤ u → u ≤ 1 → f u = expUtil v (br u) u := fun u hu0 hu1 =>
    le_antisymm (Finset.sup'_le _ _ fun a _ => hbr u hu0 hu1 a) (hf_ge (br u) u)
  -- Collect all pairwise line-crossing points in [0, 1] together with endpoints 0, 1
  let rawCross : Finset ℝ :=
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)).filter (fun ab => s ab.1 ≠ s ab.2)).image
      (fun ab => (v ab.2 false - v ab.1 false) / (s ab.1 - s ab.2))
  let S : Finset ℝ := insert 0 (insert 1 (rawCross.filter (fun u => 0 ≤ u ∧ u ≤ 1)))
  have hS0 : (0 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have hS1 : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hSsub : ∀ u ∈ S, 0 ≤ u ∧ u ≤ 1 := by
    intro u hu
    simp only [S, Finset.mem_insert, Finset.mem_filter] at hu
    rcases hu with rfl | rfl | ⟨_, h⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact h
  rcases exists_sorted_unit_grid S hS0 hS1 hSsub with ⟨M, t, hM, ht, ht0, htM, hmemS, htS⟩
  -- Pick a maximizing action aInt j at the midpoint of each subinterval [t_j, t_{j+1}]
  let mid : Fin M → ℝ := fun j => (t j.castSucc + t j.succ) / 2
  have haInt_ex : ∀ j : Fin M, ∃ a : Fin K, f (mid j) = expUtil v a (mid j) := by
    intro j
    rcases Finset.exists_max_image Finset.univ (fun a => expUtil v a (mid j)) hKne with ⟨a, _, hmax⟩
    exact ⟨a, le_antisymm (Finset.sup'_le _ _ fun b _ => hmax b (Finset.mem_univ b)) (hf_ge a _)⟩
  let aInt : Fin M → Fin K := fun j => Classical.choose (haInt_ex j)
  have haInt_mid : ∀ j : Fin M, f (mid j) = expUtil v (aInt j) (mid j) :=
    fun j => Classical.choose_spec (haInt_ex j)
  -- On every closed subinterval [t_j, t_{j+1}], f coincides with expUtil v (aInt j)
  have hf_on_int : ∀ (j : Fin M) (u : ℝ), t j.castSucc ≤ u → u ≤ t j.succ →
      f u = expUtil v (aInt j) u := by
    intro j u hu1 hu2
    refine le_antisymm ?_ (hf_ge (aInt j) u)
    refine Finset.sup'_le _ _ fun b _ => ?_
    by_contra hgt
    push Not at hgt
    have hmid_le : expUtil v b (mid j) ≤ expUtil v (aInt j) (mid j) :=
      haInt_mid j ▸ hf_ge b (mid j)
    have hsb_ne : s b ≠ s (aInt j) := by
      intro heq
      have h1 := hexp_lin b (mid j) u
      have h2 := hexp_lin (aInt j) (mid j) u
      rw [heq] at h1; linarith
    let uStar : ℝ := (v (aInt j) false - v b false) / (s b - s (aInt j))
    have huStar_eq : expUtil v b uStar = expUtil v (aInt j) uStar := by
      have hne : (v b true - v b false) - (v (aInt j) true - v (aInt j) false) ≠ 0 :=
        sub_ne_zero.mpr hsb_ne
      simp only [expUtil, uStar, s]
      field_simp [hne]; ring
    have h1 := hexp_lin b uStar (mid j)
    have h2 := hexp_lin (aInt j) uStar (mid j)
    have h3 := hexp_lin b uStar u
    have h4 := hexp_lin (aInt j) uStar u
    have hlt_int : t j.castSucc < t j.succ := ht Fin.castSucc_lt_succ
    have hmid_gt : t j.castSucc < mid j := by dsimp [mid]; linarith
    have hmid_lt : mid j < t j.succ := by dsimp [mid]; linarith
    have huStar_open : t j.castSucc < uStar ∧ uStar < t j.succ := by
      have hdiff_mid : (s b - s (aInt j)) * (mid j - uStar) ≤ 0 := by linarith
      have hdiff_u : 0 < (s b - s (aInt j)) * (u - uStar) := by linarith
      rcases lt_or_gt_of_ne hsb_ne with hlt_s | hgt_s
      · have hm_ge : uStar ≤ mid j := by nlinarith
        have hu_lt : u < uStar := by nlinarith
        exact ⟨lt_of_le_of_lt hu1 hu_lt, lt_of_le_of_lt hm_ge hmid_lt⟩
      · have hm_le : mid j ≤ uStar := by nlinarith
        have hu_gt : uStar < u := by nlinarith
        exact ⟨lt_of_lt_of_le hmid_gt hm_le, lt_of_lt_of_le hu_gt hu2⟩
    have huStar_in_raw : uStar ∈ rawCross := by
      simp only [rawCross, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]
      exact ⟨(b, aInt j), hsb_ne, rfl⟩
    have ht0_le : 0 ≤ t j.castSucc := ht0 ▸ ht.monotone (Nat.zero_le _)
    have htM_le : t j.succ ≤ 1 := htM ▸ ht.monotone (Nat.lt_succ_iff.mp j.succ.isLt)
    have huStar_in_S : uStar ∈ S := by
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      exact Finset.mem_filter.mpr ⟨huStar_in_raw, by linarith, by linarith⟩
    rcases hmemS uStar huStar_in_S with ⟨idx, hidx⟩
    have hidx_gt : j.castSucc < idx := by
      by_contra hle; push Not at hle
      have := ht.monotone hle; linarith
    have hidx_lt : idx < j.succ := by
      by_contra hge; push Not at hge
      have := ht.monotone hge; linarith
    have : j.val < idx.val ∧ idx.val < j.val + 1 := ⟨hidx_gt, hidx_lt⟩
    omega
  -- Slopes sInt on the M subintervals are nondecreasing and bounded in [-1, 1]
  let sInt : Fin M → ℝ := fun j => s (aInt j)
  have hsInt_mono : ∀ (j : Fin M) (hj : j.val + 1 < M), sInt j ≤ sInt ⟨j.val + 1, hj⟩ := by
    intro j hj
    let j1 : Fin M := ⟨j.val + 1, hj⟩
    have hstep1 : f (t j.castSucc) = f (t j.succ) - sInt j * (t j.succ - t j.castSucc) := by
      rw [hf_on_int j (t j.castSucc) le_rfl (le_of_lt (ht Fin.castSucc_lt_succ)),
        hf_on_int j (t j.succ) (le_of_lt (ht Fin.castSucc_lt_succ)) le_rfl,
        hexp_lin (aInt j) (t j.castSucc) (t j.succ)]
      ring
    have hstep2 : expUtil v (aInt j1) (t j.castSucc) =
        f (t j.succ) - sInt j1 * (t j.succ - t j.castSucc) := by
      have heq_end : t j1.castSucc = t j.succ := rfl
      rw [← heq_end, hf_on_int j1 (t j1.castSucc) le_rfl (le_of_lt (ht Fin.castSucc_lt_succ)),
        hexp_lin (aInt j1) (t j.castSucc) (t j1.castSucc)]
      dsimp [sInt]; rw [heq_end]; ring
    have hge : expUtil v (aInt j1) (t j.castSucc) ≤ f (t j.castSucc) := hf_ge _ _
    have hpos : 0 < t j.succ - t j.castSucc := sub_pos.mpr (ht Fin.castSucc_lt_succ)
    nlinarith
  -- Extended sentinel slope sequence: sl(-1) = -1, sl(j) = sInt(j) for 0 ≤ j < M, sl(M) = 1
  let sl : ℕ → ℝ := fun n =>
    if n = 0 then -1
    else if h : n - 1 < M then sInt ⟨n - 1, h⟩
    else 1
  have hsl_mono : ∀ n : ℕ, n < M + 1 → sl n ≤ sl (n + 1) := by
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0
      simp only [sl, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
        hM, dite_true]
      exact (hs_bounds (aInt ⟨0, hM⟩)).1
    · by_cases hnM : n < M
      · have h1 : n - 1 < M := by omega
        have h3 : n + 1 ≠ 0 := by omega
        have h4 : n + 1 - 1 = n := by omega
        have hL : sl n = sInt ⟨n - 1, h1⟩ := by simp [sl, hn0, h1]
        have hR : sl (n + 1) = sInt ⟨n, hnM⟩ := by simp [sl, h4, hnM]
        rw [hL, hR]
        have hmo := hsInt_mono ⟨n - 1, h1⟩ (by dsimp; omega)
        have hidx : (⟨(⟨n - 1, h1⟩ : Fin M).val + 1, by dsimp; omega⟩ : Fin M) = ⟨n, hnM⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hmo
        exact hmo
      · have hEq : n = M := by omega
        have h1 : M - 1 < M := by omega
        have hL : sl n = sInt ⟨M - 1, h1⟩ := by rw [hEq]; simp [sl, Nat.ne_of_gt hM, h1]
        have hR : sl (n + 1) = 1 := by
          rw [hEq]
          simp [sl]
        rw [hL, hR]
        exact (hs_bounds (aInt ⟨M - 1, h1⟩)).2
  let Δs : Fin (M + 1) → ℝ := fun i => sl (i.val + 1) - sl i.val
  have hΔs_nn : ∀ i : Fin (M + 1), 0 ≤ Δs i := fun i => sub_nonneg.mpr (hsl_mono i.val i.isLt)
  have hΔ_pref_lt : ∀ m : ℕ, m ≤ M + 1 →
      (∑ i : Fin (M + 1), if i.val < m then Δs i else 0) = sl m - sl 0 := by
    intro m hm
    rw [← Finset.sum_filter]
    have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) => i.val < m), Δs i) =
        ∑ k ∈ Finset.range m, (sl (k + 1) - sl k) := by
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro k hk
        exact ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_range_sub sl m]
  have hΔs_sum : ∑ i : Fin (M + 1), Δs i = 2 := by
    have h := hΔ_pref_lt (M + 1) le_rfl
    have hall : (∑ i : Fin (M + 1), if i.val < M + 1 then Δs i else 0) = ∑ i : Fin (M + 1), Δs i :=
      Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [hall] at h
    rw [h]
    have h1 : sl (M + 1) = 1 := by simp [sl]
    have h0 : sl 0 = -1 := by simp [sl]
    rw [h1, h0]; norm_num
  -- Exact hinge formula for f on [0, 1] using all M + 1 knots t_0..t_M (note (y - t_M)_+ = 0 on [0,1])
  have hf_hinge : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      f y = f 0 - y + ∑ i : Fin (M + 1), Δs i * max 0 (y - t i) := by
    intro y hy0 hy1
    -- Locate the interval j : Fin M with t j.castSucc ≤ y ≤ t j.succ
    have hex_j : ∃ j : Fin M, t j.castSucc ≤ y ∧ y ≤ t j.succ := by
      have hne_idx : (Finset.univ.filter (fun i : Fin (M + 1) => t i ≤ y)).Nonempty :=
        ⟨⟨0, Nat.zero_lt_succ M⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0 ▸ hy0⟩⟩
      let iMax := (Finset.univ.filter (fun i : Fin (M + 1) => t i ≤ y)).max' hne_idx
      have hiMax_le : t iMax ≤ y := (Finset.mem_filter.mp (Finset.max'_mem _ hne_idx)).2
      by_cases htop : iMax.val = M
      · have hy_eq : y = 1 := le_antisymm hy1 (by
          have : iMax = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext htop
          rw [this, htM] at hiMax_le; exact hiMax_le)
        let jTop : Fin M := ⟨M - 1, by omega⟩
        refine ⟨jTop, ?_, ?_⟩
        · have hle : t jTop.castSucc ≤ t ⟨M, Nat.lt_succ_self M⟩ :=
            ht.monotone (show jTop.castSucc.val ≤ M by dsimp [jTop]; omega)
          rw [htM] at hle; linarith
        · have hEq : jTop.succ = ⟨M, Nat.lt_succ_self M⟩ :=
            Fin.ext (by simp only [Fin.val_succ, jTop]; omega)
          rw [hEq, htM, hy_eq]
      · refine ⟨⟨iMax.val, by omega⟩, hiMax_le, ?_⟩
        by_contra hgt; push Not at hgt
        have hmem : (⟨iMax.val + 1, by omega⟩ : Fin (M + 1)) ∈
            Finset.univ.filter (fun i : Fin (M + 1) => t i ≤ y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩
        have hle := Finset.le_max' _ _ hmem
        have : iMax.val + 1 ≤ iMax.val := hle
        omega
    rcases hex_j with ⟨j, hj1, hj2⟩
    -- Prove by induction on n ≤ M that f (t n) = f 0 - t n + ∑ i, Δs i * max 0 (t n - t i)
    have hf_at_knot : ∀ n : ℕ, (hn : n < M + 1) →
        f (t ⟨n, hn⟩) = f 0 - t ⟨n, hn⟩ + ∑ i : Fin (M + 1), Δs i * max 0 (t ⟨n, hn⟩ - t i) := by
      intro n hn
      induction n with
      | zero =>
        have hzero : ∀ i : Fin (M + 1), Δs i * max 0 (t ⟨0, hn⟩ - t i) = 0 := fun i => by
          have : t ⟨0, hn⟩ ≤ t i := ht.monotone (Nat.zero_le _)
          rw [max_eq_left (by linarith), mul_zero]
        rw [Finset.sum_congr rfl fun i _ => hzero i, Finset.sum_const_zero, ht0]; ring
      | succ n ih =>
        have hnM : n < M := Nat.lt_of_succ_lt_succ hn
        let jn : Fin M := ⟨n, hnM⟩
        have hstep_f : f (t ⟨n + 1, hn⟩) - f (t ⟨n, Nat.lt_succ_of_lt hnM⟩) =
            sInt jn * (t ⟨n + 1, hn⟩ - t ⟨n, Nat.lt_succ_of_lt hnM⟩) := by
          have hc1 : jn.castSucc = ⟨n, Nat.lt_succ_of_lt hnM⟩ := rfl
          have hc2 : jn.succ = ⟨n + 1, hn⟩ := rfl
          rw [← hc1, ← hc2, hf_on_int jn (t jn.succ) (le_of_lt (ht Fin.castSucc_lt_succ)) le_rfl,
            hf_on_int jn (t jn.castSucc) le_rfl (le_of_lt (ht Fin.castSucc_lt_succ)),
            hexp_lin (aInt jn) (t jn.castSucc) (t jn.succ)]
          ring
        have hsum_diff : (∑ i : Fin (M + 1), Δs i * max 0 (t ⟨n + 1, hn⟩ - t i)) -
            (∑ i : Fin (M + 1), Δs i * max 0 (t ⟨n, Nat.lt_succ_of_lt hnM⟩ - t i)) =
            (∑ i : Fin (M + 1), if i.val ≤ n then Δs i else 0) *
              (t ⟨n + 1, hn⟩ - t ⟨n, Nat.lt_succ_of_lt hnM⟩) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hin : i.val ≤ n
          · have h1 : t i ≤ t ⟨n, Nat.lt_succ_of_lt hnM⟩ := ht.monotone hin
            have h2 : t i ≤ t ⟨n + 1, hn⟩ := ht.monotone (Nat.le_succ_of_le hin)
            simp only [hin, ite_true, max_eq_right (sub_nonneg.mpr h1),
              max_eq_right (sub_nonneg.mpr h2)]
            ring
          · have h1 : t ⟨n + 1, hn⟩ ≤ t i := ht.monotone (show n + 1 ≤ i.val by omega)
            have h2 : t ⟨n, Nat.lt_succ_of_lt hnM⟩ ≤ t i := ht.monotone (show n ≤ i.val by omega)
            simp only [hin, ite_false, max_eq_left (sub_nonpos.mpr h1),
              max_eq_left (sub_nonpos.mpr h2), mul_zero, zero_mul, sub_self]
        have hΔ_pref : (∑ i : Fin (M + 1), if i.val ≤ n then Δs i else 0) = sl (n + 1) - sl 0 := by
          have heq_if : (∑ i : Fin (M + 1), if i.val ≤ n then Δs i else 0) =
              ∑ i : Fin (M + 1), if i.val < n + 1 then Δs i else 0 :=
            Finset.sum_congr rfl fun i _ => by simp only [Nat.lt_succ_iff]
          rw [heq_if, hΔ_pref_lt (n + 1) (by omega)]
        have hsl_n : sl (n + 1) = sInt jn := by simp [sl, hnM, jn]
        have hsl_0 : sl 0 = -1 := by simp [sl]
        have ih_val := ih (Nat.lt_succ_of_lt hnM)
        rw [hΔ_pref, hsl_n, hsl_0] at hsum_diff
        linarith
    -- Now interpolate linearly from t j.castSucc to y ∈ [t j.castSucc, t j.succ]
    have hstep_y : f y - f (t j.castSucc) = sInt j * (y - t j.castSucc) := by
      rw [hf_on_int j y hj1 hj2,
        hf_on_int j (t j.castSucc) le_rfl (le_of_lt (ht Fin.castSucc_lt_succ)),
        hexp_lin (aInt j) (t j.castSucc) y]
      ring
    have hsum_y : (∑ i : Fin (M + 1), Δs i * max 0 (y - t i)) -
        (∑ i : Fin (M + 1), Δs i * max 0 (t j.castSucc - t i)) =
        (∑ i : Fin (M + 1), if i.val ≤ j.val then Δs i else 0) * (y - t j.castSucc) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i.val ≤ j.val
      · have h1 : t i ≤ t j.castSucc := ht.monotone hij
        have h2 : t i ≤ y := le_trans h1 hj1
        simp only [hij, ite_true, max_eq_right (sub_nonneg.mpr h1),
          max_eq_right (sub_nonneg.mpr h2)]
        ring
      · have h1 : t j.succ ≤ t i := ht.monotone (show j.succ.val ≤ i.val by simp only [Fin.val_succ]; omega)
        have h2 : y ≤ t i := le_trans hj2 h1
        have h3 : t j.castSucc ≤ t i := le_trans hj1 h2
        simp only [hij, ite_false, max_eq_left (sub_nonpos.mpr h2),
          max_eq_left (sub_nonpos.mpr h3), mul_zero, zero_mul, sub_self]
    have hΔ_pref : (∑ i : Fin (M + 1), if i.val ≤ j.val then Δs i else 0) = sl (j.val + 1) - sl 0 := by
      have heq_if : (∑ i : Fin (M + 1), if i.val ≤ j.val then Δs i else 0) =
          ∑ i : Fin (M + 1), if i.val < j.val + 1 then Δs i else 0 :=
        Finset.sum_congr rfl fun i _ => by simp only [Nat.lt_succ_iff]
      rw [heq_if, hΔ_pref_lt (j.val + 1) (by omega)]
    have hsl_j : sl (j.val + 1) = sInt j := by simp [sl, j.isLt]
    have hsl_0 : sl 0 = -1 := by simp [sl]
    have hknot : f (t j.castSucc) = f 0 - t j.castSucc +
        ∑ i : Fin (M + 1), Δs i * max 0 (t j.castSucc - t i) :=
      hf_at_knot j.val (Nat.lt_succ_of_lt j.isLt)
    rw [hΔ_pref, hsl_j, hsl_0] at hsum_y
    linarith
  -- At each knot t_i, define the tie-break slope weight α_i ∈ [0, 1] depending ONLY on br (t_i)
  let α : Fin (M + 1) → ℝ := fun i =>
    if Δs i = 0 then 0 else (s (br (t i)) - sl i.val) / Δs i
  have hs_br_bounds : ∀ i : Fin (M + 1), sl i.val ≤ s (br (t i)) ∧ s (br (t i)) ≤ sl (i.val + 1) := by
    intro i
    have hti := hSsub (t i) (htS i)
    constructor
    · by_cases hi0 : i.val = 0
      · simp only [sl, hi0, ↓reduceIte]; exact (hs_bounds _).1
      · let jm : Fin M := ⟨i.val - 1, by omega⟩
        have heq_s : sl i.val = sInt jm := by
          have h1 : i.val - 1 < M := by omega
          simp [sl, hi0, h1, jm]
        rw [heq_s]
        have heq_t : jm.succ = i := Fin.ext (by simp only [Fin.val_succ, jm]; omega)
        have h1 : expUtil v (br (t i)) (t jm.castSucc) ≤ f (t jm.castSucc) := hf_ge _ _
        have h2 : f (t jm.castSucc) = f (t i) - sInt jm * (t i - t jm.castSucc) := by
          rw [← heq_t, hf_on_int jm (t jm.castSucc) le_rfl (le_of_lt (ht Fin.castSucc_lt_succ)),
            hf_on_int jm (t jm.succ) (le_of_lt (ht Fin.castSucc_lt_succ)) le_rfl,
            hexp_lin (aInt jm) (t jm.castSucc) (t jm.succ)]; ring
        have h3 : expUtil v (br (t i)) (t jm.castSucc) =
            f (t i) - s (br (t i)) * (t i - t jm.castSucc) := by
          rw [hf_br (t i) hti.1 hti.2, hexp_lin (br (t i)) (t i) (t jm.castSucc)]; ring
        have hpos : 0 < t i - t jm.castSucc := sub_pos.mpr (by rw [← heq_t]; exact ht Fin.castSucc_lt_succ)
        nlinarith
    · by_cases hiM : i.val = M
      · have hnot : ¬ (M + 1 - 1 < M) := by omega
        simp only [sl, hiM, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hnot, dite_false]
        exact (hs_bounds _).2
      · let jp : Fin M := ⟨i.val, by omega⟩
        have heq_s : sl (i.val + 1) = sInt jp := by simp [sl, jp.isLt, jp]
        rw [heq_s]
        have heq_t : jp.castSucc = i := Fin.ext rfl
        have h1 : expUtil v (br (t i)) (t jp.succ) ≤ f (t jp.succ) := hf_ge _ _
        have h2 : f (t jp.succ) = f (t i) + sInt jp * (t jp.succ - t i) := by
          rw [← heq_t, hf_on_int jp (t jp.succ) (le_of_lt (ht Fin.castSucc_lt_succ)) le_rfl,
            hf_on_int jp (t jp.castSucc) le_rfl (le_of_lt (ht Fin.castSucc_lt_succ)),
            hexp_lin (aInt jp) (t jp.castSucc) (t jp.succ)]
        have h3 : expUtil v (br (t i)) (t jp.succ) =
            f (t i) + s (br (t i)) * (t jp.succ - t i) := by
          rw [hf_br (t i) hti.1 hti.2, hexp_lin (br (t i)) (t i) (t jp.succ)]
        have hpos : 0 < t jp.succ - t i := sub_pos.mpr (by rw [← heq_t]; exact ht Fin.castSucc_lt_succ)
        nlinarith
  have hα_bounds : ∀ i : Fin (M + 1), 0 ≤ α i ∧ α i ≤ 1 := by
    intro i
    dsimp [α]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < Δs i := lt_of_le_of_ne (hΔs_nn i) (Ne.symm h0)
      have hb := hs_br_bounds i
      exact ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by dsimp [Δs]; linarith)⟩
  -- For EVERY p ∈ [0, 1], s (br p) = -1 + ∑ i, Δs i * β(i, p)
  have hs_decomp : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      s (br p) = -1 + ∑ i : Fin (M + 1),
        Δs i * (if t i < p then 1 else if t i = p then α i else 0) := by
    intro p hp0 hp1
    by_cases hknot : ∃ i0 : Fin (M + 1), t i0 = p
    · rcases hknot with ⟨i0, rfl⟩
      have hterm : ∀ i : Fin (M + 1),
          Δs i * (if t i < t i0 then 1 else if t i = t i0 then α i else 0) =
          if i.val < i0.val then Δs i else if i = i0 then s (br (t i0)) - sl i0.val else 0 := by
        intro i
        by_cases hlt : i.val < i0.val
        · have h1 : t i < t i0 := ht hlt
          simp only [hlt, h1, ite_true, mul_one]
        · by_cases heq : i = i0
          · subst heq
            have h1 : ¬ (t i < t i) := lt_irrefl _
            have h2 : ¬ (i.val < i.val) := lt_irrefl _
            simp only [h1, h2, ite_false, ite_true]
            dsimp [α]
            split_ifs with h0
            · have hb := hs_br_bounds i
              have : sl (i.val + 1) = sl i.val := by dsimp [Δs] at h0; linarith
              linarith
            · exact mul_div_cancel₀ _ h0
          · have hgt : i0.val < i.val := by
              have hne : i.val ≠ i0.val := fun h => heq (Fin.ext h)
              omega
            have h1 : ¬ (t i < t i0) := not_lt.mpr (le_of_lt (ht hgt))
            have h2 : t i ≠ t i0 := ne_of_gt (ht hgt)
            simp only [hlt, heq, h1, h2, ite_false, mul_zero]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      have hsplit : (∑ i : Fin (M + 1),
            if i.val < i0.val then Δs i else if i = i0 then s (br (t i0)) - sl i0.val else 0) =
          (∑ i : Fin (M + 1), if i.val < i0.val then Δs i else 0) + (s (br (t i0)) - sl i0.val) := by
        have hadd : ∀ i : Fin (M + 1),
            (if i.val < i0.val then Δs i else if i = i0 then s (br (t i0)) - sl i0.val else 0) =
            (if i.val < i0.val then Δs i else 0) + (if i = i0 then s (br (t i0)) - sl i0.val else 0) := by
          intro i
          by_cases hlt : i.val < i0.val
          · have hne : i ≠ i0 := fun h => by subst h; exact lt_irrefl _ hlt
            simp [hlt, hne]
          · simp [hlt]
        rw [Finset.sum_congr rfl fun i _ => hadd i, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hsplit, hΔ_pref_lt i0.val (le_of_lt i0.isLt)]
      have hsl0 : sl 0 = -1 := by simp [sl]
      linarith
    · -- p is strictly inside some interval (t_j, t_{j+1}), forcing s (br p) = sInt j
      have hex_j : ∃ j : Fin M, t j.castSucc < p ∧ p < t j.succ := by
        have hne_idx : (Finset.univ.filter (fun i : Fin (M + 1) => t i ≤ p)).Nonempty :=
          ⟨⟨0, Nat.zero_lt_succ M⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0 ▸ hp0⟩⟩
        let iMax := (Finset.univ.filter (fun i : Fin (M + 1) => t i ≤ p)).max' hne_idx
        have hiMax_le : t iMax ≤ p := (Finset.mem_filter.mp (Finset.max'_mem _ hne_idx)).2
        have hiMax_lt : t iMax < p := lt_of_le_of_ne hiMax_le (fun h => hknot ⟨iMax, h⟩)
        have hneM : iMax.val ≠ M := by
          intro hEq
          have : iMax = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hEq
          rw [this, htM] at hiMax_lt; linarith
        refine ⟨⟨iMax.val, by omega⟩, hiMax_lt, ?_⟩
        by_contra hge; push Not at hge
        have hmem : (⟨iMax.val + 1, by omega⟩ : Fin (M + 1)) ∈
            Finset.univ.filter (fun i : Fin (M + 1) => t i ≤ p) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        have hle := Finset.le_max' _ _ hmem
        have : iMax.val + 1 ≤ iMax.val := hle
        omega
      rcases hex_j with ⟨j, hj1, hj2⟩
      have hs_eq : s (br p) = sInt j := by
        have hle1 : expUtil v (br p) (t j.castSucc) ≤ f (t j.castSucc) := hf_ge _ _
        have hle2 : expUtil v (br p) (t j.succ) ≤ f (t j.succ) := hf_ge _ _
        have hf1 : f (t j.castSucc) = f p - sInt j * (p - t j.castSucc) := by
          rw [hf_on_int j p (le_of_lt hj1) (le_of_lt hj2),
            hf_on_int j (t j.castSucc) le_rfl (le_of_lt (ht Fin.castSucc_lt_succ)),
            hexp_lin (aInt j) (t j.castSucc) p]; ring
        have hf2 : f (t j.succ) = f p + sInt j * (t j.succ - p) := by
          rw [hf_on_int j p (le_of_lt hj1) (le_of_lt hj2),
            hf_on_int j (t j.succ) (le_of_lt (ht Fin.castSucc_lt_succ)) le_rfl,
            hexp_lin (aInt j) p (t j.succ)]
        have hb1 : expUtil v (br p) (t j.castSucc) = f p - s (br p) * (p - t j.castSucc) := by
          rw [hf_br p hp0 hp1, hexp_lin (br p) p (t j.castSucc)]; ring
        have hb2 : expUtil v (br p) (t j.succ) = f p + s (br p) * (t j.succ - p) := by
          rw [hf_br p hp0 hp1, hexp_lin (br p) p (t j.succ)]
        have hpos1 : 0 < p - t j.castSucc := sub_pos.mpr hj1
        have hpos2 : 0 < t j.succ - p := sub_pos.mpr hj2
        have hge_s : sInt j ≤ s (br p) := by nlinarith
        have hle_s : s (br p) ≤ sInt j := by nlinarith
        linarith
      have hterm : ∀ i : Fin (M + 1),
          Δs i * (if t i < p then 1 else if t i = p then α i else 0) =
          if i.val ≤ j.val then Δs i else 0 := by
        intro i
        by_cases hij : i.val ≤ j.val
        · have h1 : t i < p := lt_of_le_of_lt (ht.monotone hij) hj1
          simp only [hij, h1, ite_true, mul_one]
        · have h1 : p < t i := lt_of_lt_of_le hj2
            (ht.monotone (show j.succ.val ≤ i.val by simp only [Fin.val_succ]; omega))
          simp only [hij, not_lt.mpr (le_of_lt h1), ne_of_gt h1, ite_false, mul_zero]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      have hpref : (∑ i : Fin (M + 1), if i.val ≤ j.val then Δs i else 0) = sl (j.val + 1) - sl 0 := by
        have heq_if : (∑ i : Fin (M + 1), if i.val ≤ j.val then Δs i else 0) =
            ∑ i : Fin (M + 1), if i.val < j.val + 1 then Δs i else 0 :=
          Finset.sum_congr rfl fun i _ => by simp only [Nat.lt_succ_iff]
        rw [heq_if, hΔ_pref_lt (j.val + 1) (by omega)]
      rw [hpref, hs_eq]
      have hsl_j : sl (j.val + 1) = sInt j := by simp [sl, j.isLt]
      have hsl_0 : sl 0 = -1 := by simp [sl]
      linarith
  -- Pointwise hinge identity: f q - expUtil v (br p) q = ∑_i Δs_i · [(1-α_i) right + α_i left]
  have hpoint : ∀ k : Fin r,
      expUtil v (σ (br (D.p k))) (D.q k) - expUtil v (br (D.p k)) (D.q k) ≤
      ∑ i : Fin (M + 1), Δs i *
        ((1 - α i) * (if D.p k ≤ t i then max 0 (D.q k - t i) else max 0 (t i - D.q k)) +
         α i * (if D.p k < t i then max 0 (D.q k - t i) else max 0 (t i - D.q k))) := by
    intro k
    have hp := hD.2.2.1 k; have hq := hD.2.2.2.1 k
    have hle_f : expUtil v (σ (br (D.p k))) (D.q k) - expUtil v (br (D.p k)) (D.q k) ≤
        f (D.q k) - expUtil v (br (D.p k)) (D.q k) := sub_le_sub_right (hf_ge _ _) _
    have hexact : f (D.q k) - expUtil v (br (D.p k)) (D.q k) =
        ∑ i : Fin (M + 1), Δs i *
          ((1 - α i) * (if D.p k ≤ t i then max 0 (D.q k - t i) else max 0 (t i - D.q k)) +
           α i * (if D.p k < t i then max 0 (D.q k - t i) else max 0 (t i - D.q k))) := by
      have hbr_lin : expUtil v (br (D.p k)) (D.q k) =
          f (D.p k) + s (br (D.p k)) * (D.q k - D.p k) := by
        rw [hexp_lin (br (D.p k)) (D.p k) (D.q k), hf_br (D.p k) hp.1 hp.2]
      rw [hbr_lin, hf_hinge (D.q k) hq.1 hq.2, hf_hinge (D.p k) hp.1 hp.2, hs_decomp (D.p k) hp.1 hp.2]
      have hrew : (f 0 - D.q k + ∑ i : Fin (M + 1), Δs i * max 0 (D.q k - t i)) -
          ((f 0 - D.p k + ∑ i : Fin (M + 1), Δs i * max 0 (D.p k - t i)) +
           (-1 + ∑ i : Fin (M + 1), Δs i * (if t i < D.p k then 1 else if t i = D.p k then α i else 0)) *
             (D.q k - D.p k)) =
          ∑ i : Fin (M + 1), Δs i *
            (max 0 (D.q k - t i) - max 0 (D.p k - t i) -
              (if t i < D.p k then 1 else if t i = D.p k then α i else 0) * (D.q k - D.p k)) := by
        rw [add_mul, Finset.sum_mul]
        have hzero : (f 0 - D.q k) - ((f 0 - D.p k) + -1 * (D.q k - D.p k)) = 0 := by ring
        calc
          (f 0 - D.q k + ∑ i : Fin (M + 1), Δs i * max 0 (D.q k - t i)) -
              ((f 0 - D.p k + ∑ i : Fin (M + 1), Δs i * max 0 (D.p k - t i)) +
               (-1 * (D.q k - D.p k) +
                 ∑ i : Fin (M + 1), (Δs i * (if t i < D.p k then 1 else if t i = D.p k then α i else 0)) * (D.q k - D.p k)))
              = ((f 0 - D.q k) - ((f 0 - D.p k) + -1 * (D.q k - D.p k))) +
                ((∑ i : Fin (M + 1), Δs i * max 0 (D.q k - t i)) -
                 (∑ i : Fin (M + 1), Δs i * max 0 (D.p k - t i)) -
                 (∑ i : Fin (M + 1), (Δs i * (if t i < D.p k then 1 else if t i = D.p k then α i else 0)) * (D.q k - D.p k))) := by ring
          _ = ∑ i : Fin (M + 1),
                (Δs i * max 0 (D.q k - t i) - Δs i * max 0 (D.p k - t i) -
                 (Δs i * (if t i < D.p k then 1 else if t i = D.p k then α i else 0)) * (D.q k - D.p k)) := by
                rw [hzero, zero_add, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          _ = _ := Finset.sum_congr rfl fun i _ => by ring
      rw [hrew]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rcases lt_trichotomy (D.p k) (t i) with hlt | heq | hgt
      · have h1 : ¬ (t i < D.p k) := not_lt.mpr (le_of_lt hlt)
        have h2 : t i ≠ D.p k := ne_of_gt hlt
        simp only [h1, h2, hlt, le_of_lt hlt, ite_false, ite_true, zero_mul, sub_zero,
          max_eq_left (sub_nonpos.mpr (le_of_lt hlt))]
        ring
      · rw [← heq]
        simp only [lt_irrefl, le_rfl, ite_false, ite_true, sub_self, max_self, sub_zero]
        by_cases hqt : D.p k ≤ D.q k
        · rw [max_eq_right (sub_nonneg.mpr hqt), max_eq_left (sub_nonpos.mpr hqt)]; ring
        · rw [max_eq_left (sub_nonpos.mpr (le_of_lt (not_le.mp hqt))),
            max_eq_right (sub_nonneg.mpr (le_of_lt (not_le.mp hqt)))]; ring
      · have h1 : ¬ (D.p k ≤ t i) := not_le.mpr hgt
        have h2 : ¬ (D.p k < t i) := not_lt.mpr (le_of_lt hgt)
        simp only [hgt, h1, h2, ite_true, ite_false, one_mul,
          max_eq_right (sub_nonneg.mpr (le_of_lt hgt))]
        by_cases hqt : t i ≤ D.q k
        · rw [max_eq_right (sub_nonneg.mpr hqt), max_eq_left (sub_nonpos.mpr hqt)]; ring
        · rw [max_eq_left (sub_nonpos.mpr (le_of_lt (not_le.mp hqt))),
            max_eq_right (sub_nonneg.mpr (le_of_lt (not_le.mp hqt)))]; ring
    linarith
  -- Sum over k, swap sums, bound each knot by vcdl D, and use ∑ Δs = 2
  calc
    taskSwapRegret D v br σ
        ≤ ∑ k : Fin r, D.pi k * ∑ i : Fin (M + 1), Δs i *
            ((1 - α i) * (if D.p k ≤ t i then max 0 (D.q k - t i) else max 0 (t i - D.q k)) +
             α i * (if D.p k < t i then max 0 (D.q k - t i) else max 0 (t i - D.q k))) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpoint k) (hD.1 k)
    _ = ∑ i : Fin (M + 1), Δs i *
          ((1 - α i) * vcdlAtRight D (t i) + α i * vcdlAtLeft D (t i)) := by
          have hexp : ∀ k : Fin r,
              D.pi k * ∑ i : Fin (M + 1), Δs i *
                ((1 - α i) * (if D.p k ≤ t i then max 0 (D.q k - t i) else max 0 (t i - D.q k)) +
                 α i * (if D.p k < t i then max 0 (D.q k - t i) else max 0 (t i - D.q k))) =
              ∑ i : Fin (M + 1), Δs i *
                ((1 - α i) * (D.pi k * (if D.p k ≤ t i then max 0 (D.q k - t i) else max 0 (t i - D.q k))) +
                 α i * (D.pi k * (if D.p k < t i then max 0 (D.q k - t i) else max 0 (t i - D.q k)))) := by
            intro k; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [Finset.sum_congr rfl fun k _ => hexp k, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold vcdlAtRight vcdlAtLeft
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i : Fin (M + 1), Δs i * vcdl D := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hΔs_nn i)
          have hti := hSsub (t i) (htS i)
          have hα := hα_bounds i
          have hR := vcdlAtRight_le_vcdl hD hti.1 hti.2
          have hL := vcdlAtLeft_le_vcdl hD hti.1 hti.2
          nlinarith
    _ = (∑ i : Fin (M + 1), Δs i) * vcdl D := by rw [← Finset.sum_mul]
    _ = 2 * vcdl D := by rw [hΔs_sum]

/-- Exact recovery of `A2 Lem. 2.1–2.2` (`FoundationSpec (F2)`). -/
theorem foundation_f2 {r : ℕ} (D : CalDist r) (hD : D.Valid) :
    vcdl D ≤ cdl D ∧ cdl D ≤ 2 * vcdl D ∧
    ece2Sq D ≤ cdl D ∧ ece1 D ^ 2 ≤ cdl D ∧ cdl D ≤ 2 * ece1 D ∧
    2 * vcdlAtLeft D (1 / 2) ≤ cdl D ∧ 2 * vcdlAtRight D (1 / 2) ≤ cdl D :=
  ⟨vcdl_le_cdl hD, cdl_le_two_vcdl hD, ece2Sq_le_cdl hD,
   le_trans (ece1_sq_le_ece2Sq hD) (ece2Sq_le_cdl hD), cdl_le_two_ece1 hD,
   (two_vcdl_half_le_cdl hD).1, (two_vcdl_half_le_cdl hD).2⟩

end

end PersuasiveCal
