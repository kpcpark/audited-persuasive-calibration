module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
/-!
# Palomar Challenge: Audited Persuasive Calibration

Mathlib-only specification of nine standalone original theorems over finite-support calibration
distributions and exact real arithmetic `ℝ` (parameters `ε ≥ 0`, `m ≥ 1`, `γ ∈ [0, 1]`):
(1) discrete `SCDL_m` hinge-sum identity, quadratic sandwich, explicit-constant `DistCal` bound,
and `√(1 - ρ)` / post-binning `√(1 - ρ_m)` inversion; (2) sharp `(N, d)` dichotomy at `DecCE = 0`
(`d = 1` equivalence vs. exact `N = 2, d = 2` breakdown `π_01⋆ > 0`); (3) 3-regime `(ε, γ)` phase
diagram for binary-action `γ`-skeptical receivers blending face-value trust `p` with worst-case
compatible mean `max(0, p - ε/π)`, inflation paradox, welfare impact (`R_strat < R_0` for `γ ∈ (1 - τ, 1)`
with `ε > 0`; `R_strat = R_0` at `ε = 0` or `γ = 1`), and blackout cliff; (4) exact dyadic `SCDL`
collapse (`0 < ε ≤ 1/2`) and exact grid-restricted `LP-SCDL` equivalence & strong duality over `ℝ`
(nonnegative multipliers `α_i ≥ 0, 0 ≤ β_{i,j} ≤ α_i`; bit-complexity LP solving lies outside `ℝ`).
Outside `comparator.json`, `PersuasiveCal/` also contains baseline recovery (`FoundationSpec`),
remaining extensions, and concrete witnesses `NV1`–`NV5`.
-/

namespace PersuasiveCal

@[expose] public section

open Finset
open scoped Classical

set_option genInjectivity false
set_option genSizeOfSpec false

/-! ### 1. Calibration Distributions, Audit Metrics & `DistCal` -/

/-- Finite-support calibration distribution `{(π_k, p_k, q_k)}_{k < r}` over `[0, 1]^2`. -/
structure CalDist (r : ℕ) where
  pi : Fin r → ℝ
  p : Fin r → ℝ
  q : Fin r → ℝ
/-- Validity of `CalDist`: simplex weights `π`, `[0, 1]`-bounded `p, q`, injective `p`. -/
def CalDist.Valid {r : ℕ} (D : CalDist r) : Prop :=
  (∀ k : Fin r, 0 ≤ D.pi k) ∧ (∑ k : Fin r, D.pi k = 1) ∧
  (∀ k : Fin r, 0 ≤ D.p k ∧ D.p k ≤ 1) ∧ (∀ k : Fin r, 0 ≤ D.q k ∧ D.q k ≤ 1) ∧
  Function.Injective D.p
/-- Prior outcome mean `E[y] = ∑ π_k q_k`. -/
def outcomeMean {r : ℕ} (D : CalDist r) : ℝ := ∑ k : Fin r, D.pi k * D.q k
/-- Perfectly calibrated probability mass `ρ(D) = ∑_{p_k = q_k} π_k`. -/
noncomputable def calMass {r : ℕ} (D : CalDist r) : ℝ := ∑ k : Fin r, if D.p k = D.q k then D.pi k else 0
/-- Expected Calibration Error `ECE_1(D) = ∑ π_k |p_k - q_k|`. -/
def ece1 {r : ℕ} (D : CalDist r) : ℝ := ∑ k : Fin r, D.pi k * |D.p k - D.q k|
/-- Elementary V-shaped hinge loss `VCDL^-(D, μ)` (`p < μ` vs. `p ≥ μ`). -/
noncomputable def vcdlAtLeft {r : ℕ} (D : CalDist r) (μ : ℝ) : ℝ :=
  ∑ k : Fin r, D.pi k * (if D.p k < μ then max 0 (D.q k - μ) else max 0 (μ - D.q k))
/-- Elementary V-shaped hinge loss `VCDL^+(D, μ)` (`p ≤ μ` vs. `p > μ`). -/
noncomputable def vcdlAtRight {r : ℕ} (D : CalDist r) (μ : ℝ) : ℝ :=
  ∑ k : Fin r, D.pi k * (if D.p k ≤ μ then max 0 (D.q k - μ) else max 0 (μ - D.q k))
/-- V-shaped Calibration Decision Loss `VCDL(D) = sup_{μ ∈ [0,1]} max(VCDL^-, VCDL^+)`. -/
noncomputable def vcdl {r : ℕ} (D : CalDist r) : ℝ :=
  sSup { x : ℝ | ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ (x = vcdlAtLeft D μ ∨ x = vcdlAtRight D μ) }
/-- Expected utility `(1 - p) v(a, false) + p v(a, true)` for binary-outcome action `a`. -/
def expUtil {K : ℕ} (v : Fin K → Bool → ℝ) (a : Fin K) (p : ℝ) : ℝ := (1 - p) * v a false + p * v a true
/-- Payoff boundedness `v(a, y) ∈ [0, 1]` of a finite-action binary-outcome task. -/
def IsBoundedTask {K : ℕ} (v : Fin K → Bool → ℝ) : Prop := ∀ (a : Fin K) (b : Bool), 0 ≤ v a b ∧ v a b ≤ 1
/-- Face-value best-response rule `br : [0, 1] → Fin K` for task `v`. -/
def IsBestResp {K : ℕ} (v : Fin K → Bool → ℝ) (br : ℝ → Fin K) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ a' : Fin K, expUtil v a' p ≤ expUtil v (br p) p
/-- Swap regret of best-response rule `br` under action swap `σ : Fin K → Fin K`. -/
def taskSwapRegret {r K : ℕ} (D : CalDist r) (v : Fin K → Bool → ℝ) (br : ℝ → Fin K) (σ : Fin K → Fin K) : ℝ :=
  ∑ k : Fin r, D.pi k * (expUtil v (σ (br (D.p k))) (D.q k) - expUtil v (br (D.p k)) (D.q k))
/-- Calibration Decision Loss `CDL(D)` over all finite `[0,1]`-bounded binary-outcome tasks. -/
noncomputable def cdl {r : ℕ} (D : CalDist r) : ℝ :=
  sSup { x : ℝ | ∃ (K : ℕ) (v : Fin K → Bool → ℝ) (br : ℝ → Fin K) (σ : Fin K → Fin K),
    0 < K ∧ IsBoundedTask v ∧ IsBestResp v br ∧ x = taskSwapRegret D v br σ }
/-- Exact 1D decision calibration error bound `DecCE(D, br) ≤ ε` (division-free). -/
def HasDecCEBound {r K : ℕ} (D : CalDist r) (br : ℝ → Fin K) (ε : ℝ) : Prop :=
  ∀ a : Fin K, |∑ k : Fin r, if br (D.p k) = a then D.pi k * (D.q k - D.p k) else 0| ≤ ε
/-- Linear-hat soft-binning weight `(1 - |m p - j|)_+` on grid `G_m = {0, 1/m, ..., 1}`. -/
def softWeight (m : ℕ) (p : ℝ) (j : Fin (m + 1)) : ℝ := max 0 (1 - |(m : ℝ) * p - (j.val : ℝ)|)
/-- Soft-binned grid mass `π_j = E[(1 - |m p - j|)_+]`. -/
def binMass {r : ℕ} (D : CalDist r) (m : ℕ) (j : Fin (m + 1)) : ℝ := ∑ k : Fin r, D.pi k * softWeight m (D.p k) j
/-- Soft-binned outcome mass `Q_j = E[(1 - |m p - j|)_+ · y]`. -/
def binOutcomeMass {r : ℕ} (D : CalDist r) (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  ∑ k : Fin r, D.pi k * softWeight m (D.p k) j * D.q k
/-- Soft-binned `ECE_1(D_m) = (1/m) ∑_j |m Q_j - j π_j|` without zero-mass division. -/
noncomputable def binECE1 {r : ℕ} (D : CalDist r) (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin (m + 1), |(m : ℝ) * binOutcomeMass D m j - (j.val : ℝ) * binMass D m j|
/-- Soft-binned calibrated mass `ρ_m = ∑_{m Q_j = j π_j} π_j` (division-free). -/
noncomputable def binCalMass {r : ℕ} (D : CalDist r) (m : ℕ) : ℝ :=
  ∑ j : Fin (m + 1), if (m : ℝ) * binOutcomeMass D m j = (j.val : ℝ) * binMass D m j then binMass D m j else 0
/-- Soft-binned threshold loss `SCFDL_{m, i}(D)` (zero-mass division-free). -/
noncomputable def scfdl {r : ℕ} (D : CalDist r) (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin (m + 1),
    if j.val ≤ i.val then max 0 ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
    else max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j)
/-- Grid-`m` Soft-Binned Calibration Decision Loss `SCDL_m(D) = max_{i ≤ m} SCFDL_{m, i}(D)`. -/
noncomputable def scdl_m {r : ℕ} (D : CalDist r) (m : ℕ) : ℝ :=
  (Finset.univ : Finset (Fin (m + 1))).sup' ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _⟩ (fun i => scfdl D m i)
/-- Self-balancing dyadic `SCDL(D) = inf_{k ≥ 1} max(SCDL_{2^k}(D), 2^{-k})`. -/
noncomputable def scdl {r : ℕ} (D : CalDist r) : ℝ :=
  sInf { x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = max (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ)) }
/-- Discrete hinge-sum kernel `φ_m(j, q)` averaging `SCFDL_{m, i}` across `i < m`. -/
noncomputable def phiM (m : ℕ) (j : Fin (m + 1)) (q : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m,
    if j.val ≤ i.val then max 0 (q - ((i.val + 1 : ℕ) : ℝ) / (m : ℝ))
    else max 0 ((i.val : ℝ) / (m : ℝ) - q)
/-- Mass-weighted discrete hinge-sum kernel `π_j · φ_m(j, q_j)` without zero-mass division. -/
noncomputable def phiWeighted (m : ℕ) (j : Fin (m + 1)) (piVal qMass : ℝ) : ℝ :=
  (1 / ((m : ℝ) ^ 2)) * ∑ i : Fin m,
    if j.val ≤ i.val then max 0 ((m : ℝ) * qMass - ((i.val + 1 : ℕ) : ℝ) * piVal)
    else max 0 ((i.val : ℝ) * piVal - (m : ℝ) * qMass)
/-- Finite-support calibrated binary-outcome coupling for lower distance to calibration `DistCal`. -/
def IsCalCoupling {r s : ℕ} (D : CalDist r) (J1 J0 : Fin r → Fin s → ℝ) (p' : Fin s → ℝ) : Prop :=
  (∀ k l, 0 ≤ J1 k l ∧ 0 ≤ J0 k l) ∧ (∀ l, 0 ≤ p' l ∧ p' l ≤ 1) ∧
  (∀ k, ∑ l : Fin s, J1 k l = D.pi k * D.q k) ∧ (∀ k, ∑ l : Fin s, J0 k l = D.pi k * (1 - D.q k)) ∧
  (∀ l, ∑ k : Fin r, J1 k l = (∑ k : Fin r, (J1 k l + J0 k l)) * p' l)
/-- Exact finite-coupling lower distance to calibration `DistCal(D)`. -/
noncomputable def distCal {r : ℕ} (D : CalDist r) : ℝ :=
  sInf { c : ℝ | ∃ (s : ℕ) (J1 J0 : Fin r → Fin s → ℝ) (p' : Fin s → ℝ),
    IsCalCoupling D J1 J0 p' ∧ c = ∑ k : Fin r, ∑ l : Fin s, (J1 k l + J0 k l) * |D.p k - p' l| }

/-! ### 2. Multi-Receiver `DecCE = 0`, `γ`-Skeptical Receivers & `LP-SCDL` Definitions -/

/-- Convex-interval fiber property of a 1D receiver action rule. -/
def HasConvexFibers {K : ℕ} (act : ℝ → Fin K) : Prop :=
  ∀ (a : Fin K) (x y z : ℝ), x ≤ y → y ≤ z → act x = a → act z = a → act y = a
/-- Finite-support 2D correlated predictor on `(1 - θ̄)δ_{(0,0)} + θ̄ δ_{(1,1)}` (`y_1 ≡ y_2`). -/
structure CorrPred2D (r : ℕ) where
  pi : Fin r → ℝ
  p1 : Fin r → ℝ
  p2 : Fin r → ℝ
  q : Fin r → ℝ
  a1 : Fin r → Bool
  a2 : Fin r → Bool
/-- Closed-cell (mediated/correlated boundary tie-breaking) validity for 2D thresholds `(τ_1, τ_2)`. -/
def CorrPred2D.ValidClosed {r : ℕ} (P : CorrPred2D r) (τ1 τ2 θbar : ℝ) : Prop :=
  (∀ k, 0 ≤ P.pi k) ∧ (∑ k : Fin r, P.pi k = 1) ∧ (∀ k, 0 ≤ P.p1 k ∧ P.p1 k ≤ 1) ∧
  (∀ k, 0 ≤ P.p2 k ∧ P.p2 k ≤ 1) ∧ (∀ k, 0 ≤ P.q k ∧ P.q k ≤ 1) ∧ (∑ k : Fin r, P.pi k * P.q k = θbar) ∧
  (∀ k, (P.a1 k = false → P.p1 k ≤ τ1) ∧ (P.a1 k = true → τ1 ≤ P.p1 k)) ∧
  (∀ k, (P.a2 k = false → P.p2 k ≤ τ2) ∧ (P.a2 k = true → τ2 ≤ P.p2 k))
/-- Strict-interior (zero-tie-breaking) validity for 2D thresholds `(τ_1, τ_2)`. -/
def CorrPred2D.ValidStrict {r : ℕ} (P : CorrPred2D r) (τ1 τ2 θbar : ℝ) : Prop :=
  P.ValidClosed τ1 τ2 θbar ∧
  (∀ k, (P.a1 k = false → P.p1 k < τ1) ∧ (P.a1 k = true → τ1 < P.p1 k)) ∧
  (∀ k, (P.a2 k = false → P.p2 k < τ2) ∧ (P.a2 k = true → τ2 < P.p2 k))
/-- Exact `DecCE = 0` for both binary-action receivers in `d = 2`. -/
def CorrPred2D.IsDecCalZero {r : ℕ} (P : CorrPred2D r) : Prop :=
  (∀ b : Bool, (∑ k : Fin r, if P.a1 k = b then P.pi k * (P.q k - P.p1 k) else 0) = 0) ∧
  (∀ b : Bool, (∑ k : Fin r, if P.a1 k = b then P.pi k * (P.q k - P.p2 k) else 0) = 0) ∧
  (∀ b : Bool, (∑ k : Fin r, if P.a2 k = b then P.pi k * (P.q k - P.p1 k) else 0) = 0) ∧
  (∀ b : Bool, (∑ k : Fin r, if P.a2 k = b then P.pi k * (P.q k - P.p2 k) else 0) = 0)
/-- Sender utility `π_{01} = Pr[a_1 = 0, a_2 = 1]` in the 2-receiver correlated game. -/
def CorrPred2D.mass01 {r : ℕ} (P : CorrPred2D r) : ℝ :=
  ∑ k : Fin r, if P.a1 k = false ∧ P.a2 k = true then P.pi k else 0
/-- Division-free `γ`-skeptical activation blending face-value `p` and worst-case mean `max(0, p - ε/π)`. -/
def IsSkepticalActive (τ ε γ p piVal : ℝ) : Prop :=
  0 < piVal ∧ τ * piVal ≤ (1 - γ) * p * piVal + γ * max 0 (p * piVal - ε)
/-- Active probability mass of a `γ`-skeptical receiver facing predictor `D`. -/
noncomputable def skepticalActMass {r : ℕ} (D : CalDist r) (τ ε γ : ℝ) : ℝ :=
  ∑ k : Fin r, if IsSkepticalActive τ ε γ (D.p k) (D.pi k) then D.pi k else 0
/-- Receiver welfare relative to prior action `a = 0`: `R(D) - R_0 = ∑_{Act} π_k (q_k - τ)`. -/
noncomputable def skepticalRelWelfare {r : ℕ} (D : CalDist r) (τ ε γ : ℝ) : ℝ :=
  ∑ k : Fin r, if IsSkepticalActive τ ε γ (D.p k) (D.pi k) then D.pi k * (D.q k - τ) else 0
/-- Primal feasibility of the `O(m^2 + n m)`-size perspective LP `LP-SCDL` over `ℝ`. -/
def LPSCDLFeasible {n m : ℕ} (lam theta : Fin n → ℝ) (ε : ℝ)
    (x : Fin n → Fin (m + 1) → ℝ) (s : Fin m → Fin (m + 1) → ℝ) : Prop :=
  (∀ e j, 0 ≤ x e j) ∧ (∀ i j, 0 ≤ s i j) ∧ (∀ e, ∑ j : Fin (m + 1), x e j = lam e) ∧
  (∀ (i : Fin m) (j : Fin (m + 1)),
    (if j.val ≤ i.val then ∑ e : Fin n, x e j * ((m : ℝ) * theta e - ((i.val + 1 : ℕ) : ℝ))
     else ∑ e : Fin n, x e j * ((i.val : ℝ) - (m : ℝ) * theta e)) ≤ (m : ℝ) * s i j) ∧
  (∀ i : Fin m, ∑ j : Fin (m + 1), s i j ≤ ε)
/-- Primal objective `∑_{e, j} u_j x_{e, j}` of `LP-SCDL`. -/
def lpSCDLObj {n m : ℕ} (u : Fin (m + 1) → ℝ) (x : Fin n → Fin (m + 1) → ℝ) : ℝ :=
  ∑ e : Fin n, ∑ j : Fin (m + 1), u j * x e j
/-- Dual feasibility of `LP-SCDL` over `ℝ` (`ψ_e`, `α_i ≥ 0`, `0 ≤ β_{i,j} ≤ α_i`). -/
def LPSCDLDualFeasible {n m : ℕ} (theta : Fin n → ℝ) (u : Fin (m + 1) → ℝ)
    (ψ : Fin n → ℝ) (α : Fin m → ℝ) (β : Fin m → Fin (m + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ α i) ∧ (∀ i j, 0 ≤ β i j ∧ β i j ≤ α i) ∧
  (∀ (e : Fin n) (j : Fin (m + 1)), (m : ℝ) * u j ≤ (m : ℝ) * ψ e + ∑ i : Fin m,
    β i j * (if j.val ≤ i.val then (m : ℝ) * theta e - ((i.val + 1 : ℕ) : ℝ) else (i.val : ℝ) - (m : ℝ) * theta e))
/-- Dual objective `∑_e λ_e ψ_e + ε ∑_i α_i` of `LP-SCDL`. -/
def lpSCDLDualObj {n m : ℕ} (lam : Fin n → ℝ) (ε : ℝ) (ψ : Fin n → ℝ) (α : Fin m → ℝ) : ℝ :=
  (∑ e : Fin n, lam e * ψ e) + ε * (∑ i : Fin m, α i)
/-- Grid-channel induced distribution `D_x` on `G_m` (zero-mass bins safely totalized to `0`). -/
noncomputable def gridChannelDist {n m : ℕ} (theta : Fin n → ℝ)
    (x : Fin n → Fin (m + 1) → ℝ) : CalDist (m + 1) where
  pi := fun j => ∑ e : Fin n, x e j
  p := fun j => (j.val : ℝ) / (m : ℝ)
  q := fun j => if (∑ e : Fin n, x e j) = 0 then 0 else (∑ e : Fin n, x e j * theta e) / (∑ e : Fin n, x e j)
/-- Specification of the complete 3-regime `(ε, γ)` phase diagram for `γ`-skeptical receivers. -/
def MainTheorem3_Prop : Prop :=
  ∀ (θbar τ ε γ : ℝ), 0 < θbar → θbar < τ → τ < 1 → 0 ≤ ε → 0 ≤ γ → γ ≤ 1 →
    (γ ≤ 1 - τ →
      (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → vcdl D ≤ ε → τ * skepticalActMass D τ ε γ ≤ min τ (θbar + (1 - γ) * ε)) ∧
      (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = θbar ∧ ece1 D ≤ ε ∧ ece1 D = vcdl D ∧ τ * skepticalActMass D τ ε γ = min τ (θbar + (1 - γ) * ε)) ∧
      (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → (∀ k, D.p k = D.q k) → τ * skepticalActMass D τ ε γ ≤ if ε ≤ θbar then θbar - γ * ε else (1 - γ) * θbar) ∧
      (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = θbar ∧ (∀ k, D.p k = D.q k) ∧ τ * skepticalActMass D τ ε γ = if ε ≤ θbar then θbar - γ * ε else (1 - γ) * θbar)) ∧
    (1 - τ < γ → γ * ε ≤ 1 - τ → (γ + τ - 1) * ε ≤ (1 - τ) * θbar →
      (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → vcdl D ≤ ε → τ * skepticalActMass D τ ε γ ≤ min τ (θbar + (1 - γ) * ε)) ∧
      (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = θbar ∧ ece1 D ≤ ε ∧ ece1 D = vcdl D ∧
        τ * skepticalActMass D τ ε γ = min τ (θbar + (1 - γ) * ε) ∧ θbar ≤ τ * skepticalActMass D τ ε γ ∧
        skepticalRelWelfare D τ ε γ = -min (τ - θbar) ((1 - γ) * ε)) ∧
      (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → vcdl D ≤ ε →
        τ * skepticalActMass D τ ε γ = min τ (θbar + (1 - γ) * ε) → skepticalRelWelfare D τ ε γ ≤ -min (τ - θbar) ((1 - γ) * ε)) ∧
      (γ * ε ≤ (1 - τ) * θbar →
        (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → (∀ k, D.p k = D.q k) → τ * skepticalActMass D τ ε γ ≤ θbar - γ * ε) ∧
        (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = θbar ∧ (∀ k, D.p k = D.q k) ∧ τ * skepticalActMass D τ ε γ = θbar - γ * ε ∧ skepticalRelWelfare D τ ε γ = γ * ε)) ∧
      ((1 - τ) * θbar < γ * ε → ∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → (∀ k, D.p k = D.q k) → skepticalActMass D τ ε γ = 0)) ∧
    (1 - τ < γ → (1 - τ < γ * ε ∨ (1 - τ) * θbar < (γ + τ - 1) * ε) →
      ∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → vcdl D ≤ ε → skepticalActMass D τ ε γ = 0) ∧
    (1 - τ < γ →
      let epsHon := (1 - τ) * θbar / γ
      let epsStrat := min ((1 - τ) / γ) ((1 - τ) * θbar / (γ + τ - 1))
      epsHon < epsStrat ∧ (γ = 1 → τ * epsStrat = epsHon) ∧ θbar / τ ≤ min 1 (γ * θbar / (γ + τ - 1)) ∧
      min τ (θbar + (1 - γ) * epsStrat) = τ * min 1 (γ * θbar / (γ + τ - 1)))

/-! ### 3. Nine Curated Standalone Original Target Theorems -/

/-- Exact finite discrete `SCDL_m` hinge-sum identity. -/
theorem scfdl_sum_eq_phiWeighted {r m : ℕ} (D : CalDist r) :
    (1 / (m : ℝ)) * (∑ i : Fin m, scfdl D m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
    ∑ j : Fin (m + 1), phiWeighted m j (binMass D m j) (binOutcomeMass D m j) := by sorry

/-- Pointwise exact quadratic sandwich for the discrete hinge kernel `φ_m(j, q)`. -/
theorem phiM_quadratic_sandwich {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (max 0 (|q - (j.val : ℝ) / (m : ℝ)| - 1 / (m : ℝ))) ^ 2 / 2 ≤ phiM m j q ∧
    phiM m j q ≤ (q - (j.val : ℝ) / (m : ℝ)) ^ 2 / 2 := by sorry

/-- Explicit-constant `DistCal` bound: `DistCal(D) ≤ √(2 SCDL(D)) + (3/2) SCDL(D)`. -/
theorem distCal_scdl_sharpening {r m : ℕ} {D : CalDist r} (hD : D.Valid) (hm : 1 ≤ m) :
    (max 0 (2 * (m : ℝ) * distCal D - 3)) ^ 2 ≤ 8 * (m : ℝ) ^ 2 * scdl_m D m ∧
    distCal D ≤ Real.sqrt (2 * scdl D) + (3 / 2) * scdl D := by sorry

/-- Quantitative `√(1 - ρ)` structural inversion across `VCDL`, `CDL`, and `SCDL_m`. -/
theorem mainTheorem1c_holds {r m : ℕ} (D : CalDist r) (hD : D.Valid) (hm : 1 ≤ m) :
    ece1 D ^ 2 ≤ 2 * (1 - calMass D) * vcdl D ∧ ece1 D ^ 2 ≤ (1 - calMass D) * cdl D ∧
    (max 0 ((m : ℝ) * binECE1 D m - (1 - binCalMass D m))) ^ 2 ≤
      2 * (m : ℝ) ^ 2 * (1 - binCalMass D m) * scdl_m D m := by sorry

/-- Universal `d = 1`, `∀ N ≥ 1` convex-fiber `DecCE = 0` equivalence to perfect calibration. -/
theorem mainTheorem2b_i_holds (r N : ℕ) (K : Fin N → ℕ) (act : ∀ i : Fin N, ℝ → Fin (K i))
    (D : CalDist r) (hD : D.Valid) (hN : 1 ≤ N)
    (hconv : ∀ i, HasConvexFibers (act i)) (hdec : ∀ i, HasDecCEBound D (act i) 0) :
    (∀ α : (∀ i : Fin N, Fin (K i)),
      (∑ k : Fin r, if (∀ i, act i (D.p k) = α i) then D.pi k * (D.q k - D.p k) else 0) = 0) ∧
    ∃ (r' : ℕ) (D' : CalDist r'), D'.Valid ∧ ece1 D' = 0 ∧ outcomeMean D' = outcomeMean D ∧
      ∀ α : (∀ i : Fin N, Fin (K i)),
        (∑ k' : Fin r', if (∀ i, act i (D'.p k') = α i) then D'.pi k' else 0) =
        (∑ k : Fin r, if (∀ i, act i (D.p k) = α i) then D.pi k else 0) := by sorry

/-- Sharp `N = 2, d = 2` breakdown at `DecCE = 0`: closed-form `π_01⋆ > 0`, closed-cell attainment,
strict unmediated unattainability `< π_01⋆`, and strict-interior `δ`-approximation. -/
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
      P.ValidStrict τ1 τ2 θbar ∧ P.IsDecCalZero ∧ piStar - δ < P.mass01 ∧ 0 < P.mass01) := by sorry

/-- Complete 3-regime `(ε, γ)` phase diagram, inflation paradox, and blackout cliff. -/
theorem mainTheorem3 : MainTheorem3_Prop := by sorry

/-- Unconditional `SCDL ≤ 1/2` and exact dyadic collapse `SCDL(D) ≤ ε ↔ SCDL_{2^k}(D) ≤ ε`. -/
theorem mainTheorem4a_holds (r : ℕ) (D : CalDist r) (hD : D.Valid) :
    scdl D ≤ 1 / 2 ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ (2 ^ k : ℝ) * ε ∧
        (∀ j : ℕ, 1 ≤ j → j < k → (2 ^ j : ℝ) * ε < 1) ∧
        (scdl D ≤ ε ↔ scdl_m D (2 ^ k) ≤ ε) := by sorry

/-- Exact perspective `LP-SCDL` feasibility equivalence, weak duality, and strong duality over `ℝ`. -/
theorem mainTheorem4c_holds (n m : ℕ) (lam theta : Fin n → ℝ) (u : Fin (m + 1) → ℝ) (ε : ℝ)
    (_hn : 1 ≤ n) (hm : 1 ≤ m) (hlam0 : ∀ e, 0 ≤ lam e) (hlam1 : ∑ e, lam e = 1)
    (hθ : ∀ e, 0 ≤ theta e ∧ theta e ≤ 1) (hε : 0 ≤ ε) :
    (∀ (x : Fin n → Fin (m + 1) → ℝ), (∀ e j, 0 ≤ x e j) → (∀ e, ∑ j, x e j = lam e) →
      (gridChannelDist theta x).Valid ∧
      ((∃ s, LPSCDLFeasible lam theta ε x s) ↔ scdl_m (gridChannelDist theta x) m ≤ ε)) ∧
    (∀ x s ψ α β, LPSCDLFeasible lam theta ε x s → LPSCDLDualFeasible theta u ψ α β →
      lpSCDLObj u x ≤ lpSCDLDualObj lam ε ψ α) ∧
    (∃ x s ψ α β, LPSCDLFeasible lam theta ε x s ∧ LPSCDLDualFeasible theta u ψ α β ∧
      lpSCDLObj u x = lpSCDLDualObj lam ε ψ α) := by sorry

end

end PersuasiveCal
