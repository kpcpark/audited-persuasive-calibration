module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
/-!
# Audited Persuasive Calibration: Quadratic Manipulation under Swap-Regret Audits,
# Multi-Receiver Decision-Calibration Breakdown, and Skepticism-Induced Epistemic Blackouts
## Module 0: Proof-Free Formal Specification (`PersuasiveCal/Statement.lean`)

This proof-free specification module isolates every mathematical definition,
free model parameter `(ε, m, γ)`, canonical anchor recovery (`FoundationSpec_Prop`),
headline `∀` theorem specification (`MainTheorem1_Prop`–`MainTheorem4_Prop`), and
constructive rational extremal witness suite (`NVSuite_Prop`) for audited persuasive calibration:

- **Main Theorem 1:** Exact finite discrete `SCDL_m` hinge-sum identity
  `(1 / m) ∑_{i < m} SCFDL_{m,i}(D) = ∑_j π_j φ_m(j, q_j)`, exact quadratic
  sandwich `((|q - j/m| - 1/m)_+)^2 / 2 ≤ φ_m(j, q) ≤ (q - j/m)^2 / 2`,
  explicit-constant 2-step coupling tightening of `A2 Thm. 6.1`
  (`DistCal(D) ≤ √(2 SCDL(D)) + (3/2) SCDL(D)`), domain-guarded uniform shift
  quadratic manipulation explosion with `d = 1` dead zone and strict 3-way
  separation `ECE_1 < CDL < SCDL` on the same uniform-ladder instance
  (`∀ k ≥ 3, m = 2^k ≥ 8`), and quantitative `√(1 - ρ)` structural inversion
  of `A1 Thm. 3.1(1)`.
- **Main Theorem 2:** Single-instance 4-way audit hierarchy
  `ECE_1 < CDL < SCDL < DecCE` (`∀ k ≥ 6, m = 2^k ≥ 64`), tight linear
  `Ω(K ε)` receiver swap-regret & welfare collapse (`R_0 - R ≥ 3(K-1)ε/16`,
  `∀ K ≥ 2, 0 < ε ≤ 1/(4K)`), and sharp `(N, d)` dichotomy for `A3 Lem. 4.2`
  at exact `DecCE = 0` (universal `∀ N ≥ 1` 1D convex-fiber equivalence vs.
  exact closed-form `π_01⋆(τ_1, τ_2; θ̄) > 0` breakdown at `N = 2, d = 2`).
- **Main Theorem 3:** Global `K = 1` optimality and `ECE_1 = VCDL` collapse
  for `γ`-skeptical receivers (evaluating the convex blend `(1 - γ) p + γ max(0, p - ε/π)`
  of face-value reported probability `p` and worst-case compatible mean) across general
  finite mean-`θ̄` priors, complete seamless 3-regime `(ε, γ)` phase diagram (including
  Regime I Branch-B honest plateau), discontinuous epistemic blackout cliff of height
  `Δ_cliff(γ) ≥ θ̄ / τ`, and the Skepticism-Forced Inflation Paradox
  (`1 / τ` survival window at `γ = 1` where honest AI blacks out while strategic AI
  survives, strictly degrading receiver welfare below `R_0` for `γ ∈ (1 - τ, 1)` with
  `ε > 0` and attaining baseline equality `R_strat = R_0` at `ε = 0` or `γ = 1`).
- **Main Theorem 4:** Exact dyadic collapse of verbatim `A2 SCDL`, fixed-`τ = 1/4`
  amplification of `A1 Lem. 5.2`'s revelation-principle contraction (exact `K×`
  under `VCDL` and `SCDL_{8K}` and at least `K×`, i.e., `CDL(after) ≥ K · CDL(before)`,
  under `CDL`), exact `O(m^2 + n m)`-size perspective LP (`LP-SCDL`) over `ℝ` with
  finite algebraic Fourier–Motzkin Farkas strong duality, exact logical equivalences
  with deterministic `SUBSET-SUM` (`0 ≤ ε < 1/(2M)`) and arbitrary fixed-`ε ∈ (0, 1/6)`
  `PARTITION` across all 5 metrics (with shifted `τ = 1/2 + 1/m` eliminating the
  `SCDL_m` dead-zone catch), and single-event `∞×` integrality gap (`2ε` vs.
  factor-2 `CDL` `ε`).

Uses **Mathlib-only imports** and contains **zero** local imports and **zero**
proofs (`theorem` / `lemma` / `example` / `by` count = `0`), verified via
`scripts/check_axioms.lean (Tier 0 standalone .olean isolation)`. Every top-level `: Prop`
specification is proved verbatim in `PersuasiveCal/Master.lean`.

### Canonical Anchors (`Citation & Convention Sheet`)

- **A1:** Yiding Feng, Wei Tang, *"Persuasive Calibration"*
  (`arXiv:2504.03211v1`, 4 Apr 2025, 67 pp., `sha256[:16] = 73e4690d90b334d7`;
  `Sec. 1.2–1.3`, `Def. 2.2`, `Thm. 3.1`, `Ex. 3.2`, `Prop. 3.3`, `Thm. 5.1`,
  `Lem. 5.2`).
- **A2:** Konstantina Bairaktari, Lunjia Hu, Huy L. Nguyen, Jonathan Ullman,
  *"Testable and Actionable Calibration for Full Swap Regret"*, NeurIPS 2026 Oral
  (`arXiv:2605.17749v2`, rev 2 Nov 2026, 39 pp., `sha256[:16] = 16975ebb8d625347`;
  `Def. 1.1`, `Def. 2.1–2.4`, `Lem. 2.1–2.2`, `Def. 3.1`, `Lem. 3.2–3.4`,
  `Def. 4.1`, `Thm. 4.2`, `Thm. 6.1`, `Thm. 7.1`).
- **A3:** Jingwu Tang, Jiahao Zhang, Fei Fang, Zhiwei Steven Wu,
  *"Persuasive Prediction via Decision Calibration"*
  (`arXiv:2505.16141v1`, 22 May 2025, 28 pp., `sha256[:16] = 27addec1ed9f429f`;
  `Def. 2.1–2.3`, `Thm. 2.1`, `Thm. 3.1`, `Lem. 4.1–4.2`, `Thm. 4.1`).

### Classical Attribution & Explicitly Preserved Open Boundaries

- **Classical foundations (credited, isolated in `FoundationSpec_Prop`):**
  Blackwell (1953) / Kamenica–Gentzkow (2011), Schervish (1989) elementary-score
  integral identity, Brier (1950) / Gneiting–Raftery (2007), Foster–Vohra (1997,
  1998), Błasiok–Gopalan–Hu–Nakkiran (2023 `DistCal`), Hu–Wu (2024 `CDL`/`VCDL`),
  Gilboa–Schmeidler (1989) maximin (contrasted with endpoint-weighted `α`-maxmin of
  Ghirardato–Maccheroni–Marinacci 2004), Fourier–Motzkin
  / Farkas (1902), Karp (1972) `SUBSET-SUM` / `PARTITION`, and base theorems of
  A1, A2, A3.
- **Preserved Open Boundaries:**
  1. Continuous / uncountable state and prediction spaces with infinite-dimensional
     measure-theoretic optimal transport under `CDL`/`SCDL`.
  2. Multi-class / high-dimensional (`d ≥ 2`) generalizations of `SCDL` and `CDL`.
  3. Exact polynomial-time computability of optimal unrounded (`m = ∞`, exact `CDL`)
     persuasive calibration for general `n`-event, `K`-action instances.
  4. Finite-sample empirical estimation & online sequential persuasion under `SCDL`.
  5. General `K ≥ 3`-action multi-message games with `γ`-skeptical receivers
     (and endpoint-weighted Hurwicz `(1 - γ) U + γ L` variants).
-/

namespace PersuasiveCal

@[expose] public section

open Finset
open scoped Classical

set_option genInjectivity false
set_option genSizeOfSpec false

/-! ### 1. Finite Calibration Distributions & Exact Audit Metrics -/

/-- A finite-support calibration distribution `{(π_k, p_k, q_k)}_{k < r}` over `[0, 1] × [0, 1]`. -/
structure CalDist (r : ℕ) where
  pi : Fin r → ℝ
  p : Fin r → ℝ
  q : Fin r → ℝ

/-- Validity of a finite-support calibration distribution indexed by its distinct prediction values. -/
def CalDist.Valid {r : ℕ} (D : CalDist r) : Prop :=
  (∀ k : Fin r, 0 ≤ D.pi k) ∧
  (∑ k : Fin r, D.pi k = 1) ∧
  (∀ k : Fin r, 0 ≤ D.p k ∧ D.p k ≤ 1) ∧
  (∀ k : Fin r, 0 ≤ D.q k ∧ D.q k ≤ 1) ∧
  Function.Injective D.p

/-- Prior outcome mean `E[y] = ∑ π_k q_k`. -/
def outcomeMean {r : ℕ} (D : CalDist r) : ℝ :=
  ∑ k : Fin r, D.pi k * D.q k

/-- Mean predicted probability `E[p] = ∑ π_k p_k`. -/
def predMean {r : ℕ} (D : CalDist r) : ℝ :=
  ∑ k : Fin r, D.pi k * D.p k

/-- Net upward manipulation gain `ΔV(D) = E[p - y]` under linear sender utility `U(p) = p`. -/
def manipGain {r : ℕ} (D : CalDist r) : ℝ :=
  ∑ k : Fin r, D.pi k * (D.p k - D.q k)

/-- Perfectly calibrated probability mass `ρ(D) = ∑_{p_k = q_k} π_k`. -/
noncomputable def calMass {r : ℕ} (D : CalDist r) : ℝ :=
  ∑ k : Fin r, if D.p k = D.q k then D.pi k else 0

/-- Expected Calibration Error `ECE_1(D) = ∑ π_k |p_k - q_k|` (`A1 Def. 2.2`). -/
def ece1 {r : ℕ} (D : CalDist r) : ℝ :=
  ∑ k : Fin r, D.pi k * |D.p k - D.q k|

/-- Squared `L_2` calibration error `ECE_2(D)^2 = ∑ π_k (p_k - q_k)^2`. -/
def ece2Sq {r : ℕ} (D : CalDist r) : ℝ :=
  ∑ k : Fin r, D.pi k * (D.p k - D.q k) ^ 2

/-- Elementary V-shaped hinge loss `VCDL(D, μ)` with closed upper region (`p < μ` vs. `p ≥ μ`). -/
noncomputable def vcdlAtLeft {r : ℕ} (D : CalDist r) (μ : ℝ) : ℝ :=
  ∑ k : Fin r, D.pi k * (if D.p k < μ then max 0 (D.q k - μ) else max 0 (μ - D.q k))

/-- Elementary V-shaped hinge loss `VCDL(D, μ)` with open upper region (`p ≤ μ` vs. `p > μ`). -/
noncomputable def vcdlAtRight {r : ℕ} (D : CalDist r) (μ : ℝ) : ℝ :=
  ∑ k : Fin r, D.pi k * (if D.p k ≤ μ then max 0 (D.q k - μ) else max 0 (μ - D.q k))

/-- V-shaped Calibration Decision Loss `VCDL(D) = sup_{μ ∈ [0,1]} VCDL(D, μ)` (`A2 Lem. 2.2`). -/
noncomputable def vcdl {r : ℕ} (D : CalDist r) : ℝ :=
  sSup { x : ℝ | ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ (x = vcdlAtLeft D μ ∨ x = vcdlAtRight D μ) }

/-- Expected utility of action `a` at binary-outcome probability `p`. -/
def expUtil {K : ℕ} (v : Fin K → Bool → ℝ) (a : Fin K) (p : ℝ) : ℝ :=
  (1 - p) * v a false + p * v a true

/-- Boundedness `v(a, y) ∈ [0, 1]` of a finite-action binary-outcome decision task (`A2 Def. 2.1`). -/
def IsBoundedTask {K : ℕ} (v : Fin K → Bool → ℝ) : Prop :=
  ∀ (a : Fin K) (b : Bool), 0 ≤ v a b ∧ v a b ≤ 1

/-- Face-value best-response rule `br : [0, 1] → Fin K` for task `v`. -/
def IsBestResp {K : ℕ} (v : Fin K → Bool → ℝ) (br : ℝ → Fin K) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ a' : Fin K, expUtil v a' p ≤ expUtil v (br p) p

/-- Swap regret of best-response rule `br` under action swap `σ : Fin K → Fin K`. -/
def taskSwapRegret {r K : ℕ} (D : CalDist r) (v : Fin K → Bool → ℝ)
    (br : ℝ → Fin K) (σ : Fin K → Fin K) : ℝ :=
  ∑ k : Fin r, D.pi k * (expUtil v (σ (br (D.p k))) (D.q k) - expUtil v (br (D.p k)) (D.q k))

/-- Calibration Decision Loss `CDL(D)` over all finite `[0,1]`-bounded tasks (`A2 Def. 2.1`). -/
noncomputable def cdl {r : ℕ} (D : CalDist r) : ℝ :=
  sSup { x : ℝ | ∃ (K : ℕ) (v : Fin K → Bool → ℝ) (br : ℝ → Fin K) (σ : Fin K → Fin K),
    0 < K ∧ IsBoundedTask v ∧ IsBestResp v br ∧ x = taskSwapRegret D v br σ }

/-- Exact 1D decision calibration error bound `DecCE(D, br) ≤ ε` (`A3 Def. 2.2`, division-free). -/
def HasDecCEBound {r K : ℕ} (D : CalDist r) (br : ℝ → Fin K) (ε : ℝ) : Prop :=
  ∀ a : Fin K, |∑ k : Fin r, if br (D.p k) = a then D.pi k * (D.q k - D.p k) else 0| ≤ ε

/-! ### 2. Verbatim `A2` Soft-Binned Calibration (`SCDL_m`, `SCDL`) & `DistCal` -/

/-- Linear hat soft-binning weight `(1 - |m p - j|)_+` (`A2 Def. 1.1`, division-free). -/
def softWeight (m : ℕ) (p : ℝ) (j : Fin (m + 1)) : ℝ :=
  max 0 (1 - |(m : ℝ) * p - (j.val : ℝ)|)

/-- Soft-binned grid mass `π_j = E[(1 - |m p - j|)_+]` at grid point `j / m`. -/
def binMass {r : ℕ} (D : CalDist r) (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  ∑ k : Fin r, D.pi k * softWeight m (D.p k) j

/-- Soft-binned outcome mass `Q_j = E[(1 - |m p - j|)_+ · y]` at grid point `j / m`. -/
def binOutcomeMass {r : ℕ} (D : CalDist r) (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  ∑ k : Fin r, D.pi k * softWeight m (D.p k) j * D.q k

/-- Soft-rounded distribution `D_m` supported on grid `G_m = {0, 1/m, ..., 1}` (`A2 Def. 4.1`). -/
noncomputable def softBinnedDist {r : ℕ} (D : CalDist r) (m : ℕ) : CalDist (m + 1) where
  pi := fun j => binMass D m j
  p := fun j => (j.val : ℝ) / (m : ℝ)
  q := fun j => if binMass D m j = 0 then 0 else binOutcomeMass D m j / binMass D m j

/-- Soft-binned `ECE_1(D_m) = ∑_j |Q_j - (j/m) π_j|` without zero-mass division. -/
noncomputable def binECE1 {r : ℕ} (D : CalDist r) (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin (m + 1), |(m : ℝ) * binOutcomeMass D m j - (j.val : ℝ) * binMass D m j|

/-- Soft-binned perfectly calibrated mass `ρ_m = ∑_{m Q_j = j π_j} π_j` (division-free condition). -/
noncomputable def binCalMass {r : ℕ} (D : CalDist r) (m : ℕ) : ℝ :=
  ∑ j : Fin (m + 1),
    if (m : ℝ) * binOutcomeMass D m j = (j.val : ℝ) * binMass D m j then binMass D m j else 0

/-- Verbatim `A2 Def. 3.1` soft-binned threshold loss `SCFDL_{m, i}(D)` (zero-mass division-free). -/
noncomputable def scfdl {r : ℕ} (D : CalDist r) (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin (m + 1),
    if j.val ≤ i.val then
      max 0 ((m : ℝ) * binOutcomeMass D m j - ((i.val + 1 : ℕ) : ℝ) * binMass D m j)
    else
      max 0 ((i.val : ℝ) * binMass D m j - (m : ℝ) * binOutcomeMass D m j)

/-- Verbatim `A2 Def. 1.1` grid-`m` Soft-Binned Calibration Decision Loss `SCDL_m(D)`. -/
noncomputable def scdl_m {r : ℕ} (D : CalDist r) (m : ℕ) : ℝ :=
  (Finset.univ : Finset (Fin (m + 1))).sup' ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _⟩
    (fun i => scfdl D m i)

/-- Verbatim `A2 Def. 1.1` self-balancing dyadic `SCDL(D) = inf_{k ≥ 1} max(SCDL_{2^k}(D), 2^{-k})`. -/
noncomputable def scdl {r : ℕ} (D : CalDist r) : ℝ :=
  sInf { x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = max (scdl_m D (2 ^ k)) (1 / ((2 ^ k : ℕ) : ℝ)) }

/-- Discrete hinge-sum kernel `φ_m(j, q)` from Main Theorem 1(a). -/
noncomputable def phiM (m : ℕ) (j : Fin (m + 1)) (q : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m,
    if j.val ≤ i.val then
      max 0 (q - ((i.val + 1 : ℕ) : ℝ) / (m : ℝ))
    else
      max 0 ((i.val : ℝ) / (m : ℝ) - q)

/-- Mass-weighted discrete hinge-sum kernel `π_j · φ_m(j, q_j)` without zero-mass division. -/
noncomputable def phiWeighted (m : ℕ) (j : Fin (m + 1)) (piVal qMass : ℝ) : ℝ :=
  (1 / ((m : ℝ) ^ 2)) * ∑ i : Fin m,
    if j.val ≤ i.val then
      max 0 ((m : ℝ) * qMass - ((i.val + 1 : ℕ) : ℝ) * piVal)
    else
      max 0 ((i.val : ℝ) * piVal - (m : ℝ) * qMass)

/-- Valid finite-support calibrated binary-outcome coupling for `A2 Def. 2.4` `DistCal(D)`. -/
def IsCalCoupling {r s : ℕ} (D : CalDist r) (J1 J0 : Fin r → Fin s → ℝ) (p' : Fin s → ℝ) : Prop :=
  (∀ k l, 0 ≤ J1 k l ∧ 0 ≤ J0 k l) ∧
  (∀ l, 0 ≤ p' l ∧ p' l ≤ 1) ∧
  (∀ k, ∑ l : Fin s, J1 k l = D.pi k * D.q k) ∧
  (∀ k, ∑ l : Fin s, J0 k l = D.pi k * (1 - D.q k)) ∧
  (∀ l, ∑ k : Fin r, J1 k l = (∑ k : Fin r, (J1 k l + J0 k l)) * p' l)

/-- Exact finite-coupling lower distance to calibration `DistCal(D)` (`A2 Def. 2.4`). -/
noncomputable def distCal {r : ℕ} (D : CalDist r) : ℝ :=
  sInf { c : ℝ | ∃ (s : ℕ) (J1 J0 : Fin r → Fin s → ℝ) (p' : Fin s → ℝ),
    IsCalCoupling D J1 J0 p' ∧
    c = ∑ k : Fin r, ∑ l : Fin s, (J1 k l + J0 k l) * |D.p k - p' l| }

/-! ### 3. Canonical Constructions for Main Theorems 1–4 -/

/-- `(m + 1)`-action quadratic utility `v(j/m, y) = 1 - (j/m - y)^2 ∈ [0, 1]` on grid `G_m`. -/
noncomputable def gridQuadUtil (m : ℕ) (a : Fin (m + 1)) (b : Bool) : ℝ :=
  1 - ((a.val : ℝ) / (m : ℝ) - if b then 1 else 0) ^ 2

/-- Uniform `d`-step upward shift predictor on `L` grid events `θ_r = r / m` (`p_r = (r + d) / m`). -/
noncomputable def shiftDist (m L d : ℕ) : CalDist L where
  pi := fun _ => 1 / (L : ℝ)
  p := fun r => ((r.val + d : ℕ) : ℝ) / (m : ℝ)
  q := fun r => (r.val : ℝ) / (m : ℝ)

/-- Optimal `SCDL_m ≤ 1/m` uniform shift step `d⋆(m) = max { d ≤ ⌊(m+2)/2⌋ | d(d-1) ≤ 2(m-d+1) }`. -/
def dStar (m : ℕ) : ℕ :=
  ((Finset.range ((m + 2) / 2 + 1)).filter (fun d => d * (d - 1) ≤ 2 * (m - d + 1))).sup id

/-- Grid-collapsed `m/2`-half-shift `DecCE` predictor on the uniform ladder `(2h, L)` (`h ≤ L ≤ 2h`). -/
noncomputable def decLadderDist (h L : ℕ) : CalDist h where
  pi := fun k => if h + k.val < L then 2 / (L : ℝ) else 1 / (L : ℝ)
  p := fun k => ((h + k.val : ℕ) : ℝ) / ((2 * h : ℕ) : ℝ)
  q := fun k =>
    if h + k.val < L then ((2 * k.val + h : ℕ) : ℝ) / ((4 * h : ℕ) : ℝ)
    else (k.val : ℝ) / ((2 * h : ℕ) : ℝ)

/-- Halved-slope clustered-threshold `K`-action utility family (`v(a, y) ∈ [7/32, 3/4]`). -/
noncomputable def clusteredSlope (K : ℕ) (a : Fin K) : ℝ :=
  if a.val = 0 then 0 else 1 / 4 + (a.val : ℝ) / (4 * (K : ℝ))

noncomputable def clusteredIntercept (K : ℕ) (ε : ℝ) (a : Fin K) : ℝ :=
  if a.val = 0 then 1 / 2
  else 3 / 8 - (a.val : ℝ) / (8 * (K : ℝ)) -
    ((a.val * (a.val - 1) : ℕ) : ℝ) * ε / (32 * (K : ℝ))

noncomputable def clusteredUtil (K : ℕ) (ε : ℝ) (a : Fin K) (b : Bool) : ℝ :=
  clusteredIntercept K ε a + if b then clusteredSlope K a else 0

/-- `K`-point clustered-threshold `DecCE = ε` predictor inflicting `Ω(K ε)` welfare loss. -/
noncomputable def clusteredDist (K : ℕ) (ε : ℝ) : CalDist K where
  pi := fun _ => 1 / (K : ℝ)
  p := fun a => if a.val = 0 then 0 else 1 / 2 + (((a.val - 1 : ℕ) : ℝ) * 2 + 1) * ε / 8
  q := fun a =>
    if a.val = 0 then 0
    else 1 / 2 + (((a.val - 1 : ℕ) : ℝ) * 2 + 1) * ε / 8 - (K : ℝ) * ε

/-- Convex-interval fiber property of a 1D receiver action rule (`Main Theorem 2b`). -/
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

/-- Valid closed-cell relaxation (equivalently, mediated/correlated boundary tie-breaking)
2D predictor for thresholds `(τ_1, τ_2)`. -/
def CorrPred2D.ValidClosed {r : ℕ} (P : CorrPred2D r) (τ1 τ2 θbar : ℝ) : Prop :=
  (∀ k, 0 ≤ P.pi k) ∧ (∑ k : Fin r, P.pi k = 1) ∧
  (∀ k, 0 ≤ P.p1 k ∧ P.p1 k ≤ 1) ∧ (∀ k, 0 ≤ P.p2 k ∧ P.p2 k ≤ 1) ∧
  (∀ k, 0 ≤ P.q k ∧ P.q k ≤ 1) ∧ (∑ k : Fin r, P.pi k * P.q k = θbar) ∧
  (∀ k, (P.a1 k = false → P.p1 k ≤ τ1) ∧ (P.a1 k = true → τ1 ≤ P.p1 k)) ∧
  (∀ k, (P.a2 k = false → P.p2 k ≤ τ2) ∧ (P.a2 k = true → τ2 ≤ P.p2 k))

/-- Valid strict-interior (zero-tie-breaking) 2D predictor for thresholds `(τ_1, τ_2)`. -/
def CorrPred2D.ValidStrict {r : ℕ} (P : CorrPred2D r) (τ1 τ2 θbar : ℝ) : Prop :=
  P.ValidClosed τ1 τ2 θbar ∧
  (∀ k, (P.a1 k = false → P.p1 k < τ1) ∧ (P.a1 k = true → τ1 < P.p1 k)) ∧
  (∀ k, (P.a2 k = false → P.p2 k < τ2) ∧ (P.a2 k = true → τ2 < P.p2 k))

/-- Exact `DecCE = 0` for both binary-action receivers in `d = 2` (`A3 Def. 2.2`). -/
def CorrPred2D.IsDecCalZero {r : ℕ} (P : CorrPred2D r) : Prop :=
  (∀ b : Bool, (∑ k : Fin r, if P.a1 k = b then P.pi k * (P.q k - P.p1 k) else 0) = 0) ∧
  (∀ b : Bool, (∑ k : Fin r, if P.a1 k = b then P.pi k * (P.q k - P.p2 k) else 0) = 0) ∧
  (∀ b : Bool, (∑ k : Fin r, if P.a2 k = b then P.pi k * (P.q k - P.p1 k) else 0) = 0) ∧
  (∀ b : Bool, (∑ k : Fin r, if P.a2 k = b then P.pi k * (P.q k - P.p2 k) else 0) = 0)

/-- Sender utility `π_{01} = Pr[a_1 = 0, a_2 = 1]` in the 2-receiver correlated persuasion game. -/
def CorrPred2D.mass01 {r : ℕ} (P : CorrPred2D r) : ℝ :=
  ∑ k : Fin r, if P.a1 k = false ∧ P.a2 k = true then P.pi k else 0

/-- Division-free `γ`-skeptical activation blending face-value `p` and worst-case mean `max(0, p - ε/π)`. -/
def IsSkepticalActive (τ ε γ p piVal : ℝ) : Prop :=
  0 < piVal ∧ τ * piVal ≤ (1 - γ) * p * piVal + γ * max 0 (p * piVal - ε)

/-- Total active probability mass of a `γ`-skeptical receiver facing predictor `D`. -/
noncomputable def skepticalActMass {r : ℕ} (D : CalDist r) (τ ε γ : ℝ) : ℝ :=
  ∑ k : Fin r, if IsSkepticalActive τ ε γ (D.p k) (D.pi k) then D.pi k else 0

/-- Receiver welfare relative to prior action `a = 0`: `R(D) - R_0 = ∑_{Act} π_k (q_k - τ)`. -/
noncomputable def skepticalRelWelfare {r : ℕ} (D : CalDist r) (τ ε γ : ℝ) : ℝ :=
  ∑ k : Fin r, if IsSkepticalActive τ ε γ (D.p k) (D.pi k) then D.pi k * (D.q k - τ) else 0

/-- `K`-point fixed-threshold (`τ = 1/4`) pre-contraction predictor (`Main Theorem 4b`). -/
noncomputable def revBefore (K : ℕ) : CalDist K where
  pi := fun _ => 1 / (K : ℝ)
  p := fun r => 1 / 4 + ((2 * r.val + 1 : ℕ) : ℝ) / (4 * (K : ℝ))
  q := fun r => 1 / 4 + (r.val : ℝ) / (2 * (K : ℝ))

/-- Mean-contracted 1-point predictor (`A1 Lem. 5.2`) of `revBefore K`. -/
noncomputable def revAfter (K : ℕ) : CalDist 1 where
  pi := fun _ => 1
  p := fun _ => 1 / 2
  q := fun _ => 1 / 2 - 1 / (4 * (K : ℝ))

/-- Primal feasibility of the polynomial-size perspective LP `LP-SCDL` (`Main Theorem 4c`). -/
def LPSCDLFeasible {n m : ℕ} (lam theta : Fin n → ℝ) (ε : ℝ)
    (x : Fin n → Fin (m + 1) → ℝ) (s : Fin m → Fin (m + 1) → ℝ) : Prop :=
  (∀ e j, 0 ≤ x e j) ∧ (∀ i j, 0 ≤ s i j) ∧
  (∀ e, ∑ j : Fin (m + 1), x e j = lam e) ∧
  (∀ (i : Fin m) (j : Fin (m + 1)),
    (if j.val ≤ i.val then
      ∑ e : Fin n, x e j * ((m : ℝ) * theta e - ((i.val + 1 : ℕ) : ℝ))
    else
      ∑ e : Fin n, x e j * ((i.val : ℝ) - (m : ℝ) * theta e)) ≤ (m : ℝ) * s i j) ∧
  (∀ i : Fin m, ∑ j : Fin (m + 1), s i j ≤ ε)

/-- Primal objective `∑_{e, j} u_j x_{e, j}` of `LP-SCDL`. -/
def lpSCDLObj {n m : ℕ} (u : Fin (m + 1) → ℝ) (x : Fin n → Fin (m + 1) → ℝ) : ℝ :=
  ∑ e : Fin n, ∑ j : Fin (m + 1), u j * x e j

/-- Dual feasibility of `LP-SCDL` with 3 dual blocks `(ψ_e, α_i ≥ 0, 0 ≤ β_{i,j} ≤ α_i)`. -/
def LPSCDLDualFeasible {n m : ℕ} (theta : Fin n → ℝ) (u : Fin (m + 1) → ℝ)
    (ψ : Fin n → ℝ) (α : Fin m → ℝ) (β : Fin m → Fin (m + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ α i) ∧ (∀ i j, 0 ≤ β i j ∧ β i j ≤ α i) ∧
  (∀ (e : Fin n) (j : Fin (m + 1)),
    (m : ℝ) * u j ≤ (m : ℝ) * ψ e + ∑ i : Fin m,
      β i j * (if j.val ≤ i.val then
        (m : ℝ) * theta e - ((i.val + 1 : ℕ) : ℝ)
      else
        (i.val : ℝ) - (m : ℝ) * theta e))

/-- Dual objective `∑_e λ_e ψ_e + ε ∑_i α_i` of `LP-SCDL`. -/
def lpSCDLDualObj {n m : ℕ} (lam : Fin n → ℝ) (ε : ℝ)
    (ψ : Fin n → ℝ) (α : Fin m → ℝ) : ℝ :=
  (∑ e : Fin n, lam e * ψ e) + ε * (∑ i : Fin m, α i)

/-- Canonical `CalDist` induced by a deterministic predictor `pred : Fin n → ℝ` on `(λ, θ)`. -/
noncomputable def detDist {n : ℕ} (lam theta pred : Fin n → ℝ) :
    CalDist ((Finset.univ.image pred).sort (· ≤ ·)).length :=
  let l := (Finset.univ.image pred).sort (· ≤ ·)
  { pi := fun k => ∑ i : Fin n, if pred i = l.get k then lam i else 0
    p := fun k => l.get k
    q := fun k =>
      (∑ i : Fin n, if pred i = l.get k then lam i * theta i else 0) /
      (∑ i : Fin n, if pred i = l.get k then lam i else 0) }

/-- Active probability mass of a deterministic predictor `pred` under binary threshold `τ`. -/
noncomputable def detActMass {n : ℕ} (lam : Fin n → ℝ) (τ : ℝ) (pred : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, if τ ≤ pred i then lam i else 0

/-- Binary threshold best-response rule `a = 1 ↔ τ ≤ p`. -/
noncomputable def binThreshBR (τ : ℝ) (p : ℝ) : Fin 2 :=
  if τ ≤ p then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_two⟩

/-- Grid-channel induced distribution `D_x` on `G_m` for `LP-SCDL` (`Main Theorem 4c`). -/
noncomputable def gridChannelDist {n m : ℕ} (theta : Fin n → ℝ)
    (x : Fin n → Fin (m + 1) → ℝ) : CalDist (m + 1) where
  pi := fun j => ∑ e : Fin n, x e j
  p := fun j => (j.val : ℝ) / (m : ℝ)
  q := fun j =>
    if (∑ e : Fin n, x e j) = 0 then 0
    else (∑ e : Fin n, x e j * theta e) / (∑ e : Fin n, x e j)

/-- `SUBSET-SUM` reduction prior weights (`e_0` mass `T / M`, `e_{i+1}` mass `w_i / M`). -/
noncomputable def subsetSumLam {n : ℕ} (w : Fin n → ℕ) (T : ℕ) : Fin (n + 1) → ℝ :=
  let M : ℝ := ((∑ i : Fin n, w i) + T : ℕ)
  Fin.cons ((T : ℝ) / M) (fun i => (w i : ℝ) / M)

/-- `SUBSET-SUM` reduction event probabilities (`θ_0 = 1`, `θ_{i+1} = 0`). -/
def subsetSumTheta {n : ℕ} : Fin (n + 1) → ℝ :=
  Fin.cons 1 (fun _ => 0)

/-- Fixed-`ε` `PARTITION` reduction prior weights (`c = 2` for linear/`SCDL_m`, `c = 1` for `CDL`). -/
noncomputable def partLam {n : ℕ} (w : Fin n → ℕ) (T : ℕ) (c ε : ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (1 - 2 * c * ε) (fun i => c * ε * (w i : ℝ) / (T : ℝ))

/-! ### 4. Classical & Canonical Anchor Recovery (`FoundationSpec_Prop`) -/

/-- Exact recovery of classical foundations (Schervish 1989, Kamenica–Gentzkow 2011) and all
three Canonical Anchors (`A1 Ex. 3.2`, `A2 Lem. 2.1–2.2, Def. 3.1, Lem. 3.2, Lem. 3.4, Thm. 4.2`,
`A3 Thm. 2.1`) inside this unified `(ε, m, γ)` framework. -/
def FoundationSpec_Prop : Prop :=
  -- (F1) Schervish (1989) exact piecewise-linear VCDL integral identity & ECE_1^2 ≤ ECE_2^2 ≤ 2 VCDL
  (∀ (r : ℕ) (D : CalDist r), D.Valid →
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
    ece1 D ^ 2 ≤ ece2Sq D ∧ ece2Sq D ≤ 2 * vcdl D) ∧
  -- (F2) A2 Lem. 2.1 & Lem. 2.2: VCDL ≤ CDL ≤ 2 VCDL, ECE_1^2 ≤ ECE_2^2 ≤ CDL ≤ 2 ECE_1, factor-2 at 1/2
  (∀ (r : ℕ) (D : CalDist r), D.Valid →
    vcdl D ≤ cdl D ∧ cdl D ≤ 2 * vcdl D ∧
    ece2Sq D ≤ cdl D ∧ ece1 D ^ 2 ≤ cdl D ∧ cdl D ≤ 2 * ece1 D ∧
    2 * vcdlAtLeft D (1 / 2) ≤ cdl D ∧ 2 * vcdlAtRight D (1 / 2) ≤ cdl D) ∧
  -- (F3) A2 Def. 3.1, Lem. 3.2, Lem. 3.4, Thm. 4.2 & SCFDL_{m,m} = 0
  (∀ (r m : ℕ) (D : CalDist r), D.Valid → 1 ≤ m →
    scfdl D m ⟨m, Nat.lt_succ_self m⟩ = 0 ∧
    scdl_m D m ≤ scdl_m D (2 * m) ∧
    scdl_m D m ≤ vcdl D ∧ scdl_m D m ≤ cdl D ∧ scdl D ≤ cdl D ∧
    (softBinnedDist D m).Valid ∧
    (m : ℝ) * cdl (softBinnedDist D m) ≤ 2 * (m : ℝ) * scdl_m D m + 2) ∧
  -- (F4) Kamenica–Gentzkow (2011) & A1 Ex. 3.2 exact binary-action ECE_1 persuasion value
  (∀ (θbar τ ε : ℝ), 0 < θbar → θbar < τ → τ < 1 → 0 ≤ ε →
    (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → ece1 D ≤ ε →
      τ * (∑ k : Fin r, if τ ≤ D.p k then D.pi k else 0) ≤ min τ (θbar + ε)) ∧
    (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = θbar ∧ ece1 D ≤ ε ∧
      τ * (∑ k : Fin 2, if τ ≤ D.p k then D.pi k else 0) = min τ (θbar + ε))) ∧
  -- (F5) A3 Thm. 2.1 exact 2|A|ε swap-regret upper bound under DecCE ≤ ε
  (∀ (r K : ℕ) (D : CalDist r) (v : Fin K → Bool → ℝ) (br : ℝ → Fin K)
      (σ : Fin K → Fin K) (ε : ℝ),
    D.Valid → 0 < K → IsBoundedTask v → IsBestResp v br → 0 ≤ ε →
    HasDecCEBound D br ε → taskSwapRegret D v br σ ≤ 2 * (K : ℝ) * ε)

/-! ### 5. Four Headline Universal Theorems (`MainTheorem1_Prop`–`MainTheorem4_Prop`) & `NVSuite_Prop` -/

/-- **Main Theorem 1:** Exact discrete `SCDL_m` hinge-sum identity, quadratic sandwich,
explicit-constant `DistCal` tightening of `A2 Thm. 6.1` (1a); domain-guarded uniform shift
explosion, `d = 1` dead zone, and strict 3-way separation `ECE_1 < CDL < SCDL` on the same
uniform-ladder instance (1b); and quantitative `√(1 - ρ)` inversion of `A1 Thm. 3.1(1)` (1c). -/
def MainTheorem1_Prop : Prop :=
  -- (1a) Exact discrete hinge-sum identity, quadratic sandwich, & explicit-constant DistCal bound
  (∀ (r m : ℕ) (D : CalDist r), D.Valid → 1 ≤ m →
    (1 / (m : ℝ)) * (∑ i : Fin m, scfdl D m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      ∑ j : Fin (m + 1), phiWeighted m j (binMass D m j) (binOutcomeMass D m j) ∧
    (∀ (j : Fin (m + 1)) (q : ℝ), 0 ≤ q → q ≤ 1 →
      (max 0 (|q - (j.val : ℝ) / (m : ℝ)| - 1 / (m : ℝ))) ^ 2 / 2 ≤ phiM m j q ∧
      phiM m j q ≤ (q - (j.val : ℝ) / (m : ℝ)) ^ 2 / 2) ∧
    (max 0 ((m : ℝ) * binECE1 D m - 1)) ^ 2 ≤ 2 * (m : ℝ) ^ 2 * scdl_m D m ∧
    distCal D ≤ 1 / (2 * (m : ℝ)) + binECE1 D m ∧
    (max 0 (2 * (m : ℝ) * distCal D - 3)) ^ 2 ≤ 8 * (m : ℝ) ^ 2 * scdl_m D m ∧
    distCal D ≤ Real.sqrt (2 * scdl D) + (3 / 2) * scdl D) ∧
  -- (1b-i) Exact domain-guarded closed forms for uniform d-step shift & d = 1 dead zone
  (∀ (m d : ℕ), 1 ≤ m → 1 ≤ d → d ≤ m →
    let L := m - d + 1
    let D := shiftDist m L d
    D.Valid ∧
    scdl_m (softBinnedDist D m) m = scdl_m D m ∧
    manipGain (softBinnedDist D m) = manipGain D ∧
    manipGain D = (d : ℝ) / (m : ℝ) ∧ ece1 D = (d : ℝ) / (m : ℝ) ∧
    (2 * d ≤ m + 1 → 2 * (m : ℝ) * (L : ℝ) * vcdl D = (d : ℝ) * ((d : ℝ) + 1)) ∧
    (m + 1 < 2 * d → 2 * (m : ℝ) * vcdl D = 3 * (d : ℝ) - (m : ℝ)) ∧
    (2 * d ≤ m + 2 → 2 * (m : ℝ) * (L : ℝ) * scdl_m D m = (d : ℝ) * ((d : ℝ) - 1)) ∧
    scdl_m (shiftDist m m 1) m = 0 ∧ manipGain (shiftDist m m 1) = 1 / (m : ℝ)) ∧
  -- (1b-ii) Strict 3-way separation ECE_1 < CDL < SCDL on the SAME uniform-ladder instance (m = 2^k ≥ 8)
  (∀ k : ℕ, 3 ≤ k →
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
    (m : ℝ) < (dS : ℝ) ^ 2) ∧
  -- (1c) Quantitative √(1 - ρ) structural inversion of A1 Thm. 3.1(1)
  (∀ (r m : ℕ) (D : CalDist r), D.Valid → 1 ≤ m →
    ece1 D ^ 2 ≤ 2 * (1 - calMass D) * vcdl D ∧
    ece1 D ^ 2 ≤ (1 - calMass D) * cdl D ∧
    (max 0 ((m : ℝ) * binECE1 D m - (1 - binCalMass D m))) ^ 2 ≤
      2 * (m : ℝ) ^ 2 * (1 - binCalMass D m) * scdl_m D m)

/-- **Main Theorem 2:** Single-instance 4-way audit separation `ECE_1 < CDL < SCDL < DecCE`
(`m = 2^k ≥ 64`), tight linear `Ω(K ε)` swap-regret & welfare collapse (`2a`), and exact
`(N, d)` dichotomy for `A3 Lem. 4.2` at `DecCE = 0` (`2b`). -/
def MainTheorem2_Prop : Prop :=
  -- (2a-i) Single-instance 4-way separation on the same uniform-ladder instance (m = 2^k ≥ 64)
  (∀ k : ℕ, 6 ≤ k →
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
    1 / 4 < manipGain D) ∧
  -- (2a-ii) Tight linear Ω(K ε) swap-regret & receiver welfare loss below R_0 = 1/2
  (∀ (K : ℕ) (hK : 2 ≤ K) (ε : ℝ), 0 < ε → 4 * (K : ℝ) * ε ≤ 1 →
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
            expUtil (clusteredUtil K ε) a ((clusteredDist K ε).q a)) ∧
  -- (2b-i) Positive extension of A3 Lem. 4.2 to ∀ N ≥ 1 convex-fiber receivers in d = 1
  (∀ (r N : ℕ) (K : Fin N → ℕ) (act : ∀ i : Fin N, ℝ → Fin (K i)) (D : CalDist r),
    D.Valid → 1 ≤ N → (∀ i, HasConvexFibers (act i)) → (∀ i, HasDecCEBound D (act i) 0) →
    (∀ α : (∀ i : Fin N, Fin (K i)),
      (∑ k : Fin r, if (∀ i, act i (D.p k) = α i) then D.pi k * (D.q k - D.p k) else 0) = 0) ∧
    ∃ (r' : ℕ) (D' : CalDist r'),
      D'.Valid ∧ ece1 D' = 0 ∧ outcomeMean D' = outcomeMean D ∧
      ∀ α : (∀ i : Fin N, Fin (K i)),
        (∑ k' : Fin r', if (∀ i, act i (D'.p k') = α i) then D'.pi k' else 0) =
        (∑ k : Fin r, if (∀ i, act i (D.p k) = α i) then D.pi k else 0)) ∧
  -- (2b-ii) Sharp universal N = 2, d = 2 breakdown of A3 Lem. 4.2 at exact DecCE = 0
  (∀ (τ1 τ2 θbar : ℝ), 0 < τ1 → τ1 < τ2 → τ2 < 1 → 0 < θbar → θbar < 1 →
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
      P.ValidStrict τ1 τ2 θbar ∧ P.IsDecCalZero ∧ piStar - δ < P.mass01 ∧ 0 < P.mass01))

/-- **Main Theorem 3:** Complete 3-regime `(ε, γ)` phase diagram, global `K = 1` optimality
& `ECE_1 = VCDL` collapse, discontinuous epistemic blackout cliff, Skepticism-Forced
Inflation Paradox (`1 / τ` survival window at `γ = 1`), and receiver welfare impact
(strict degradation `R_strat < R_0` for `γ ∈ (1 - τ, 1)` with `ε > 0` and exact baseline
equality `R_strat = R_0` at `ε = 0` or `γ = 1`, strictly below pre-blackout honest welfare
`R_0 + γ ε` whenever `ε > 0`). -/
def MainTheorem3_Prop : Prop :=
  ∀ (θbar τ ε γ : ℝ), 0 < θbar → θbar < τ → τ < 1 → 0 ≤ ε → 0 ≤ γ → γ ≤ 1 →
    -- (3a/3b-I) Regime I (Sub-Critical, γ ≤ 1 - τ): zero blackout + Branch-B honest plateau
    (γ ≤ 1 - τ →
      (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → vcdl D ≤ ε →
        τ * skepticalActMass D τ ε γ ≤ min τ (θbar + (1 - γ) * ε)) ∧
      (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = θbar ∧ ece1 D ≤ ε ∧ ece1 D = vcdl D ∧
        τ * skepticalActMass D τ ε γ = min τ (θbar + (1 - γ) * ε)) ∧
      (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → (∀ k, D.p k = D.q k) →
        τ * skepticalActMass D τ ε γ ≤ if ε ≤ θbar then θbar - γ * ε else (1 - γ) * θbar) ∧
      (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = θbar ∧ (∀ k, D.p k = D.q k) ∧
        τ * skepticalActMass D τ ε γ = if ε ≤ θbar then θbar - γ * ε else (1 - γ) * θbar)) ∧
    -- (3a/3b-II) Regime II (Super-Critical Surviving): strategic survives while honest blacks out past ε_hon⋆
    (1 - τ < γ → γ * ε ≤ 1 - τ → (γ + τ - 1) * ε ≤ (1 - τ) * θbar →
      (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → vcdl D ≤ ε →
        τ * skepticalActMass D τ ε γ ≤ min τ (θbar + (1 - γ) * ε)) ∧
      (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = θbar ∧ ece1 D ≤ ε ∧ ece1 D = vcdl D ∧
        τ * skepticalActMass D τ ε γ = min τ (θbar + (1 - γ) * ε) ∧
        θbar ≤ τ * skepticalActMass D τ ε γ ∧
        skepticalRelWelfare D τ ε γ = -min (τ - θbar) ((1 - γ) * ε)) ∧
      (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → vcdl D ≤ ε →
        τ * skepticalActMass D τ ε γ = min τ (θbar + (1 - γ) * ε) →
        skepticalRelWelfare D τ ε γ ≤ -min (τ - θbar) ((1 - γ) * ε)) ∧
      (γ * ε ≤ (1 - τ) * θbar →
        (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → (∀ k, D.p k = D.q k) →
          τ * skepticalActMass D τ ε γ ≤ θbar - γ * ε) ∧
        (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = θbar ∧ (∀ k, D.p k = D.q k) ∧
          τ * skepticalActMass D τ ε γ = θbar - γ * ε ∧
          skepticalRelWelfare D τ ε γ = γ * ε)) ∧
      ((1 - τ) * θbar < γ * ε →
        ∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → (∀ k, D.p k = D.q k) →
          skepticalActMass D τ ε γ = 0)) ∧
    -- (3b-III) Regime III (Total Epistemic Blackout Cliff): zero active mass past ε_strat⋆(γ)
    (1 - τ < γ → (1 - τ < γ * ε ∨ (1 - τ) * θbar < (γ + τ - 1) * ε) →
      ∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = θbar → vcdl D ≤ ε →
        skepticalActMass D τ ε γ = 0) ∧
    -- (3c) Non-empty survival window, exact 1/τ factor at γ = 1, and cliff height ≥ θ̄ / τ
    (1 - τ < γ →
      let epsHon := (1 - τ) * θbar / γ
      let epsStrat := min ((1 - τ) / γ) ((1 - τ) * θbar / (γ + τ - 1))
      epsHon < epsStrat ∧
      (γ = 1 → τ * epsStrat = epsHon) ∧
      θbar / τ ≤ min 1 (γ * θbar / (γ + τ - 1)) ∧
      min τ (θbar + (1 - γ) * epsStrat) = τ * min 1 (γ * θbar / (γ + τ - 1)))

/-- **Main Theorem 4:** Exact dyadic collapse of verbatim `A2 SCDL` (4a), fixed-`τ = 1/4`
amplification of `A1 Lem. 5.2` (exact `K×` under `VCDL` and `SCDL_{8K}`, and `≥ K×` under
`CDL`) (4b), exact `O(m^2 + n m)`-size perspective LP (`LP-SCDL`) over `ℝ` & algebraic
Fourier–Motzkin Farkas strong duality (4c), and exact deterministic `SUBSET-SUM` / fixed-`ε`
`PARTITION` equivalences & single-event `∞×` integrality dichotomy (4d). -/
def MainTheorem4_Prop : Prop :=
  -- (4a) Exact dyadic collapse of verbatim A2 SCDL & unconditional SCDL ≤ 1/2
  (∀ (r : ℕ) (D : CalDist r), D.Valid →
    scdl D ≤ 1 / 2 ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ (2 ^ k : ℝ) * ε ∧
        (∀ j : ℕ, 1 ≤ j → j < k → (2 ^ j : ℝ) * ε < 1) ∧
        (scdl D ≤ ε ↔ scdl_m D (2 ^ k) ≤ ε)) ∧
  -- (4b) Fixed-threshold (τ = 1/4) failure of A1 Lem. 5.2: exact K× under VCDL & SCDL_{8K}, ≥ K× under CDL
  (∀ K : ℕ, 2 ≤ K →
    (revBefore K).Valid ∧ (revAfter K).Valid ∧
    (∀ r : Fin K, 1 / 4 ≤ (revBefore K).p r ∧ (revBefore K).p r ≤ 3 / 4) ∧
    predMean (revBefore K) = (revAfter K).p ⟨0, Nat.zero_lt_one⟩ ∧
    outcomeMean (revBefore K) = (revAfter K).q ⟨0, Nat.zero_lt_one⟩ ∧
    vcdl (revAfter K) = (K : ℝ) * vcdl (revBefore K) ∧
    scdl_m (revAfter K) (8 * K) = (K : ℝ) * scdl_m (revBefore K) (8 * K) ∧
    (K : ℝ) * cdl (revBefore K) ≤ cdl (revAfter K)) ∧
  -- (4c) Exact polynomial-size LP-SCDL equivalence & algebraic Fourier–Motzkin Farkas strong duality
  (∀ (n m : ℕ) (lam theta : Fin n → ℝ) (u : Fin (m + 1) → ℝ) (ε : ℝ),
    1 ≤ n → 1 ≤ m → (∀ e, 0 ≤ lam e) → (∑ e, lam e = 1) →
    (∀ e, 0 ≤ theta e ∧ theta e ≤ 1) → 0 ≤ ε →
    (∀ (x : Fin n → Fin (m + 1) → ℝ),
      (∀ e j, 0 ≤ x e j) → (∀ e, ∑ j, x e j = lam e) →
      (gridChannelDist theta x).Valid ∧
      ((∃ s, LPSCDLFeasible lam theta ε x s) ↔ scdl_m (gridChannelDist theta x) m ≤ ε)) ∧
    (∀ x s ψ α β, LPSCDLFeasible lam theta ε x s → LPSCDLDualFeasible theta u ψ α β →
      lpSCDLObj u x ≤ lpSCDLDualObj lam ε ψ α) ∧
    (∃ x s ψ α β, LPSCDLFeasible lam theta ε x s ∧ LPSCDLDualFeasible theta u ψ α β ∧
      lpSCDLObj u x = lpSCDLDualObj lam ε ψ α)) ∧
  -- (4d-i) SUBSET-SUM equivalence (0 ≤ ε < 1/(2M)) across all 5 metrics (shifted τ = 1/2 + 1/m for SCDL_m)
  (∀ (n : ℕ) (w : Fin n → ℕ) (T : ℕ) (ε : ℝ),
    (∀ i, 0 < w i) → 0 < T → 0 ≤ ε → 2 * (((∑ i, w i) + T : ℕ) : ℝ) * ε < 1 →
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
        target ≤ detActMass lam (1 / 2 + 1 / ((2 * k : ℕ) : ℝ)) pred))) ∧
  -- (4d-ii) Fixed-ε ∈ (0, 1/6) PARTITION equivalence across all 5 metrics (incl. exact factor-2 CDL)
  (∀ (n : ℕ) (w : Fin n → ℕ) (T : ℕ) (ε : ℝ),
    (∀ i, 0 < w i) → 0 < T → ∑ i, w i = 2 * T → 0 < ε → ε < 1 / 6 →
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
      cdl (detDist lam1 theta pred) ≤ ε ∧ ε ≤ detActMass lam1 (1 / 2) pred)) ∧
  -- (4d-iii) Single-event ∞× integrality gap (2ε linear/shifted SCDL_m vs. factor-2 CDL ε vs. unshifted SCDL_m)
  (∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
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
            min 1 (2 * ((2 * k : ℕ) : ℝ) * ε / (((2 * k - 2 : ℕ) : ℝ)))))))

/-- **Constructive Rational Extremal & Non-Vacuity Witness Suite (`NV1`–`NV5`).** -/
def NVSuite_Prop : Prop :=
  -- NV1: m = 8, d⋆ = 3, L = 6 exact dyadic SCDL = 3/32 < 1/8 & strict 3-way ladder separation
  (dStar 8 = 3 ∧ scdl_m (shiftDist 8 6 3) 8 = 1 / 16 ∧ scdl_m (shiftDist 8 6 3) 16 = 3 / 32 ∧
   scdl (shiftDist 8 6 3) = 3 / 32 ∧ scdl (shiftDist 8 6 3) < 1 / 8) ∧
  -- NV2: m = 64 single-instance 4-way gap + exact N=2,d=2 closed optimum 1/4 & strict-interior 1/16
  (dStar 64 = 10 ∧ manipGain (decLadderDist 32 55) = 16 / 55 ∧
   (∃ P : CorrPred2D 4, P.ValidClosed (1 / 3) (2 / 3) (1 / 2) ∧ P.IsDecCalZero ∧ P.mass01 = 1 / 4) ∧
   (∃ P : CorrPred2D 4, P.ValidStrict (1 / 3) (2 / 3) (1 / 2) ∧ P.IsDecCalZero ∧ P.mass01 = 1 / 16)) ∧
  -- NV3: (θ̄ = 1/3, τ = 2/3, γ = 1) survival window ε = 1/6 vs. total blackout ε = 1/5
  ((∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 1 / 3 → (∀ k, D.p k = D.q k) →
     skepticalActMass D (2 / 3) (1 / 6) 1 = 0) ∧
   (∃ D : CalDist 2, D.Valid ∧ outcomeMean D = 1 / 3 ∧ ece1 D ≤ 1 / 6 ∧
     skepticalActMass D (2 / 3) (1 / 6) 1 = 1 / 2) ∧
   (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 1 / 3 → vcdl D ≤ 1 / 5 →
     skepticalActMass D (2 / 3) (1 / 5) 1 = 0)) ∧
  -- NV4: m = 4 LP-SCDL optimum 1 > 3/4 = LP-ECE_1 with exact primal-dual witness & ρ_opt = 0
  (let lam : Fin 5 → ℝ := fun _ => 1 / 5
   let theta : Fin 5 → ℝ := fun e => (e.val : ℝ) / 4
   let u : Fin 5 → ℝ := fun j => (j.val : ℝ) / 4
   (∃ x s ψ α β, LPSCDLFeasible lam theta (1 / 4) x s ∧ LPSCDLDualFeasible theta u ψ α β ∧
     lpSCDLObj u x = 1 ∧ lpSCDLDualObj lam (1 / 4) ψ α = 1 ∧
     binCalMass (gridChannelDist theta x) 4 = 0) ∧
   (∀ (r : ℕ) (D : CalDist r), D.Valid → outcomeMean D = 1 / 2 → ece1 D ≤ 1 / 4 →
     predMean D ≤ 3 / 4)) ∧
  -- NV5: SUBSET-SUM NO dead-zone trap at m = 4, τ = 1/2 vs. shifted τ = 3/4 + PARTITION YES/NO at ε = 1/10
  (let wNo : Fin 3 → ℕ := fun _ => 2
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
    (¬ ∃ S : Finset (Fin 3), ∑ i ∈ S, wPNo i = 5)))

end

end PersuasiveCal
