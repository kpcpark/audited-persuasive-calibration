# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, side condition, boundary case, and headline theorem
of the accompanying self-contained standalone manuscript (`paper/Main.tex`)—unifying and extending
three canonical anchors under three free parameters $`(\varepsilon, m, \gamma)`$:

> - **Canonical Anchor A1:** Yiding Feng and Wei Tang, *Persuasive Calibration* ([`arXiv:2504.03211v1`](https://arxiv.org/abs/2504.03211), 4 Apr 2025, 67 pp.; `Secs. 1.2–1.3`, `Def. 2.2`, `Thm. 3.1`, `Ex. 3.2`, `Prop. 3.3`, `Thm. 5.1`, `Lem. 5.2`).
> - **Canonical Anchor A2:** Konstantina Bairaktari, Lunjia Hu, Huy L. Nguyen, and Jonathan Ullman, *Testable and Actionable Calibration for Full Swap Regret*, NeurIPS 2026 Oral ([`arXiv:2605.17749v2`](https://arxiv.org/abs/2605.17749), rev 2 Nov 2026, 39 pp.; `Defs. 1.1, 2.1–2.4, 3.1, 4.1`, `Lems. 2.1–2.2, 3.2–3.4`, `Thms. 4.2, 6.1, 7.1`).
> - **Canonical Anchor A3:** Jingwu Tang, Jiahao Zhang, Fei Fang, and Zhiwei Steven Wu, *Persuasive Prediction via Decision Calibration* ([`arXiv:2505.16141v1`](https://arxiv.org/abs/2505.16141), 22 May 2025, 28 pp.; `Defs. 2.1–2.3`, `Thm. 2.1`, `Thm. 3.1`, `Lems. 4.1–4.2`, `Thm. 4.1`).

one-to-one onto the **single proof-free Lean 4.36.0 `module` specification file**
[`PersuasiveCal/Statement.lean`](PersuasiveCal/Statement.lean):

- **File:** `PersuasiveCal/Statement.lean`
- **Size:** archival `v1.0.0` `main`: `803` lines, `48,933` bytes · `palomar` docstring-only sync: `807` lines, `49,251` bytes (`≤ 1,000` lines / `≤ 100 KiB` cap)
- **Full SHA-256 (archival `v1.0.0` `main`):** `14d2a80bf2c1060831274495fa86941a1140f55751828ca99a8576016c1dafa4`
- **Full SHA-256 (`palomar` docstring-only sync):** `7a084da581149a6e29b6e2c3344f0a43c3be60ba23aeceef2f51e4f409f18e51`
- **Imports & Purity:** `6` explicit `public import Mathlib.*` lines (`L3–L8`; `8` direct header imports including Lean 4's `2` implicit `Init` modules), `0` local imports, `0` user theorems/proofs (`16` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`, `91` non-internal / `113` total kernel declarations).
- **Public Repository:** [`kpcpark/audited-persuasive-calibration`](https://github.com/kpcpark/audited-persuasive-calibration)
- **Palomar Slim Curation (`palomar` branch):** [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) / [`comparator.json`](comparator.json) isolate nine pure standalone original theorems across Main Theorems 1–4 (`scfdl_sum_eq_phiWeighted`, `phiM_quadratic_sandwich`, `distCal_scdl_sharpening`, `mainTheorem1c_holds`, `mainTheorem2b_i_holds`, `mainTheorem2b_ii_holds`, `mainTheorem3`, `mainTheorem4a_holds`, `mainTheorem4c_holds`). Outside `comparator.json`, `PersuasiveCal/` retains `FoundationSpec`, the remaining extensions, and witnesses `NV1`–`NV5` with zero Lean declaration/type/proof changes (archival `v1.0.0` `main` `Statement.lean` SHA-256 `14d2a80bf2c1060831274495fa86941a1140f55751828ca99a8576016c1dafa4`, `palomar` docstring-only SHA-256 `7a084da581149a6e29b6e2c3344f0a43c3be60ba23aeceef2f51e4f409f18e51`) and archival `v1.0.0` `paper/Main.pdf` unchanged.

A human referee does **not** need to read the `9,182` lines of downstream proofs across Modules 1–7 to trust logical validity: once the definitions and `: Prop` statements in `PersuasiveCal/Statement.lean` are accepted as faithful to A1/A2/A3 and standard calibration, game-theoretic, and linear-programming semantics, the Lean 4.36.0 kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential `lake env leanchecker -v` replay establish every theorem from the standard Lean axioms `{propext, Classical.choice, Quot.sound}` alone (no custom axioms).

---

## 1. Quick-Reference Audit Commands

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache (no Mathlib source compilation)
lake exe cache get

# 2. Build all 8 acyclic Lean 4.36 module-header declaration modules + thin root barrel
lake build

# 3. Fail-closed Tier 0 (Statement .olean isolation), Tier 1a/1b (33 computable defs +
#    31 noncomputable spec defs under standard three axioms), Tier 2 (77 principal
#    theorems across 7 proof modules), Tier 3 (10 non-exempt .lean files clean of
#    compiler overrides and extended meta/IO/partial tokens)
lake env lean scripts/check_axioms.lean

# 4. Machine-checked specification sanity & edge-case checks (zero IO.)
lake env lean scripts/specification_checks.lean

# 5. Independent sequential kernel replay (all 8 declaration modules; thin barrel excluded)
for mod in Statement Foundation HingeIntegral ShiftExplosion \
           MultiReceiverDecCal SkepticalBlackout SCDLLPDuality Master; do
  lake env leanchecker -v "PersuasiveCal.$mod"
done

# 6. Pure-stdlib Zero-Float exact Python verification suite (max_abs_error = "0")
PYTHONDONTWRITEBYTECODE=1 pytest verify/test_verify.py -v
```

---

## 2. Compact Notation Table (Aligned with `paper/Main.tex`)

| Symbol | Lean Identifier (`PersuasiveCal/Statement.lean`) | Meaning & Domain |
| :--- | :--- | :--- |
| $`\mathcal{D} = \{(\pi_k, p_k, q_k)\},\; \Delta V,\; \rho`$ | `CalDist`, `CalDist.Valid`, `outcomeMean`, `predMean`, `manipGain`, `calMass` (`L105–L132`) | Finite-support calibration distribution on $`[0, 1]^2`$ with injective predictions, prior mean $`\bar{\theta}`$, upward manipulation gain $`\mathbb{E}[p - y]`$, and perfectly calibrated mass $`\rho`$ |
| $`\mathrm{ECE}_1, \mathrm{ECE}_2^2, \mathrm{VCDL}, \mathrm{CDL}, \mathrm{DecCE}`$ | `ece1`, `ece2Sq`, `vcdlAtLeft`, `vcdlAtRight`, `vcdl`, `expUtil`, `IsBoundedTask`, `IsBestResp`, `taskSwapRegret`, `cdl`, `HasDecCEBound` (`L135–L178`) | Exact $`L_1`/`L_2`$ calibration errors, elementary V-shaped calibration loss (`A2 Lem. 2.2`), full swap-regret Calibration Decision Loss (`A2 Def. 2.1`), and 1D Decision Calibration Error (`A3 Def. 2.2`) |
| $`w_j(p), \mathcal{D}_m, \mathrm{SCFDL}_{m,i}, \mathrm{SCDL}_m, \mathrm{SCDL}`$ | `softWeight`, `binMass`, `binOutcomeMass`, `softBinnedDist`, `binECE1`, `binCalMass`, `scfdl`, `scdl_m`, `scdl` (`L183–L225`) | Linear-hat soft-binning weights $`(1 - \lvert mp - j\rvert)_+`$, soft-rounded distribution $`\mathcal{D}_m`$, verbatim `A2 Def. 3.1` / `Def. 1.1` grid-$`m`$ and self-balancing dyadic `SCDL` |
| $`\phi_m(j, q),\; \mathrm{DistCal}(\mathcal{D})`$ | `phiM`, `phiWeighted`, `IsCalCoupling`, `distCal` (`L227–L255`) | Discrete hinge-sum kernel (`Main Thm 1a`) and exact finite-support binary-outcome coupling distance to calibration (`A2 Def. 2.4`) |
| $`v_{\mathrm{quad}}, \tilde{f}^{\mathrm{shift}}_{m,d}, d^\star(m), \mathcal{D}_{\mathrm{dec}}, v_{\mathrm{clus}}`$ | `gridQuadUtil`, `shiftDist`, `dStar`, `decLadderDist`, `clusteredSlope`, `clusteredIntercept`, `clusteredUtil`, `clusteredDist` (`L259–L298`) | Uniform-ladder quadratic-utility receiver, $`d`$-step upward shift, optimal `SCDL_m`-feasible step $`d^\star(m)`$, half-shifted `DecCE` ladder, and halved-slope clustered-threshold $`K`$-action family |
| $`\mathrm{ConvexFibers},\; P \in \mathrm{CorrPred2D},\; \pi_{01}`$ | `HasConvexFibers`, `CorrPred2D`, `ValidClosed`, `ValidStrict`, `IsDecCalZero`, `mass01` (`L301–L337`) | 1D convex-interval best-response fibers (`Main Thm 2b-i`) and $`(N = 2, d = 2)`$ correlated predictors under closed-cell/mediated vs. strict-interior tie-breaking (`Main Thm 2b-ii`) |
| $`\hat{q}_\gamma(p, \pi) \ge \tau,\; V, R - R_0`$ | `IsSkepticalActive`, `skepticalActMass`, `skepticalRelWelfare` (`L340–L350`) | Division-free $`\gamma`$-skeptical activation blending face-value $`p`$ and worst-case compatible mean $`\max(0, p - \varepsilon/\pi)`$, active probability mass, and receiver welfare relative to prior baseline $`R_0`$ (`Main Thm 3`) |
| $`\mathrm{revBefore}, \mathrm{LP\text{-}SCDL}, \mathcal{D}_{\mathrm{det}}, \lambda_{\mathrm{SS}}, \lambda_{\mathrm{PART}}`$ | `revBefore`, `revAfter`, `LPSCDLFeasible`, `lpSCDLObj`, `LPSCDLDualFeasible`, `lpSCDLDualObj`, `detDist`, `detActMass`, `binThreshBR`, `gridChannelDist`, `subsetSumLam`, `subsetSumTheta`, `partLam` (`L352–L434`) | Fixed-$`\tau = 1/4`$ revelation-contraction family (`4b`), primal/dual `LP-SCDL` (`4c`), deterministic predictors, and `SUBSET-SUM` / `PARTITION` reductions (`4d`) |

---

## 3. Three-Column Boundary Sheet (Canonical Anchors & Manuscript ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Source Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| **FoundationSpec** (`F1`–`F5`: Schervish, KG11, `A1 Ex. 3.2`, `A2 Lems. 2.1–2.2/3.2/3.4/Thm. 4.2`, `A3 Thm. 2.1`) | `FoundationSpec_Prop` / `foundationSpec` (`Statement.lean:440–476`; `Foundation.lean:434,508,609,1591`; `HingeIntegral.lean:1101,1123`) | Piecewise-linear VCDL integral $`= \frac{1}{2}\mathrm{ECE}_2^2`$; $`\mathrm{VCDL} \le \mathrm{CDL} \le 2\mathrm{VCDL}`$; $`2\mathrm{VCDL}^{\pm}(1/2) \le \mathrm{CDL}`$; $`\mathrm{SCFDL}_{m,m} = 0`$, $`\mathrm{SCDL}_m \le \mathrm{SCDL}_{2m}`$, $`\mathrm{SCDL}_m \le \mathrm{VCDL} \le \mathrm{CDL}`$, $`m\,\mathrm{CDL}(\mathcal{D}_m) \le 2m\,\mathrm{SCDL}_m + 2`$; KG11/$`A1`$ exact $`\min(\tau, \bar{\theta} + \varepsilon)`$; $`A3`$ $`2K\varepsilon`$ swap regret |
| **Main Thm 1(a)** (Discrete `SCDL_m` hinge-sum identity, quadratic sandwich & explicit-constant `DistCal` bound) | `MainTheorem1_Prop` cl. 1 (`Statement.lean:486–496`; `HingeIntegral.lean:1133,1209,1471,1495,1593,1685`) | $`\forall m \ge 1`$: $`\frac{1}{m}\sum_{i<m}\mathrm{SCFDL}_{m,i} = \sum_j \pi_j\phi_m(j, q_j)`$; $`\frac{1}{2}(\lvert q - j/m\rvert - 1/m)_+^2 \le \phi_m(j, q) \le \frac{1}{2}(q - j/m)^2`$; $`\mathrm{DistCal}(\mathcal{D}) \le \frac{1}{2m} + \mathrm{ECE}_1(\mathcal{D}_m)`$; $`\mathrm{DistCal}(\mathcal{D}) \le \sqrt{2\,\mathrm{SCDL}(\mathcal{D})} + \frac{3}{2}\,\mathrm{SCDL}(\mathcal{D})`$ |
| **Main Thm 1(b)** (Uniform shift closed forms, $`d=1`$ dead zone & same-instance 3-way ladder separation) | `MainTheorem1_Prop` cl. 2–3 (`Statement.lean:497–529`; `ShiftExplosion.lean:635,704,904`) | $`1 \le d \le m, L = m - d + 1`$: $`\mathrm{VCDL} = \frac{d(d+1)}{2mL}`$ ($`2d \le m+1`$) or $`\frac{3d-m}{2m}`$ ($`2d > m+1`$); $`\mathrm{SCDL}_m = \frac{d(d-1)}{2mL}`$ ($`2d \le m+2`$); $`\mathrm{SCDL}_m(\mathrm{shiftDist}\,m\,m\,1) = 0, \Delta V = 1/m`$; $`\forall k \ge 3, m = 2^k`$: $`1/m < 2/m \le \Delta V_{\mathrm{CDL}} \le 1/\sqrt{m} < d^\star/m \le \Delta V_{\mathrm{SCDL}} \le \sqrt{2/m} + 1/m`$ |
| **Main Thm 1(c)** (Quantitative $`\sqrt{1-\rho}`$ structural inversion of `A1 Thm. 3.1(1)`) | `MainTheorem1_Prop` cl. 4 (`Statement.lean:530–535`; `HingeIntegral.lean:1381,1703`) | $`\mathrm{ECE}_1^2 \le 2(1 - \rho)\mathrm{VCDL}`$, $`\mathrm{ECE}_1^2 \le (1 - \rho)\mathrm{CDL}`$, $`(m\,\mathrm{ECE}_1(\mathcal{D}_m) - (1 - \rho_m))_+^2 \le 2m^2(1 - \rho_m)\mathrm{SCDL}_m`$ |
| **Main Thm 2(a)** (Single-instance 4-way hierarchy & tight $`\Omega(K\varepsilon)`$ welfare collapse) | `MainTheorem2_Prop` cl. 1–2 (`Statement.lean:540–572`; `MultiReceiverDecCal.lean:131,274`) | $`\forall k \ge 6, m = 2^k \ge 64`$: same ladder `decLadderDist (m/2) L` has $`\mathrm{DecCE} \le \frac{1}{2L} < \frac{1}{m}`$, $`\Delta V = \frac{m}{4L} > \frac{1}{4} > \sqrt{2/m} + 1/m`$. $`\forall K \ge 2, 0 < \varepsilon \le \frac{1}{4K}`$: `clusteredUtil` $`\in [7/32, 3/4]`$, $`\bar{\theta} < 1/2`$, both swap regret and $`R_0 - R \ge \frac{3(K-1)}{16}\varepsilon`$ |
| **Main Thm 2(b)** (Sharp $`(N, d)`$ dichotomy for `A3 Lem. 4.2` at exact $`\mathrm{DecCE} = 0`$) | `MainTheorem2_Prop` cl. 3–4 (`Statement.lean:573–599`; `MultiReceiverDecCal.lean:596,1089,1332,1551,1822`) | $`d = 1, \forall N \ge 1`$ convex fibers: atomic pooling gives $`\mathrm{ECE}_1 = 0`$ preserving joint-action masses. $`N = 2, d = 2, 0 < \tau_1 < \tau_2 < 1, \bar{\theta} \in (0, 1)`$: perfect cal gives $`\pi_{01} = 0`$; 7-term duals bound $`\pi_{01} \le \pi_{01}^\star > 0`$; attained in `ValidClosed`; strictly $`< \pi_{01}^\star`$ under any unmediated deterministic best-response rule; $`\delta`$-approached in `ValidStrict` |
| **Main Thm 3** (3-regime $`(\varepsilon, \gamma)`$ phase diagram, blackout cliff & inflation paradox) | `MainTheorem3_Prop` / `mainTheorem3` (`Statement.lean:605–648`; `SkepticalBlackout.lean:115,247,409`) | $`0 < \bar{\theta} < \tau < 1, \varepsilon \ge 0, \gamma \in [0, 1]`$: Regime I ($`\gamma \le 1 - \tau`$) zero blackout + honest Branch-B plateau $`\frac{(1-\gamma)\bar{\theta}}{\tau}`$; Regime II ($`1 - \tau < \gamma, \varepsilon \le \varepsilon_{\mathrm{strat}}^\star`$) strategic survives with $`R_{\mathrm{strat}} - R_0 = -\min(\tau - \bar{\theta}, (1-\gamma)\varepsilon)`$ ($`< 0`$ for $`\gamma < 1, \varepsilon > 0`$, $`= 0`$ for the exhibited optimum at $`\varepsilon = 0`$ or $`\gamma = 1`$) while honest blacks out past $`\varepsilon_{\mathrm{hon}}^\star`$ ($`1/\tau\times`$ factor at $`\gamma = 1`$); Regime III total blackout cliff $`\Delta_{\mathrm{cliff}} \ge \bar{\theta}/\tau`$ |
| **Main Thm 4(a)–(b)** (Dyadic `SCDL` collapse & fixed-$`\tau = 1/4`$ failure of `A1 Lem. 5.2`) | `MainTheorem4_Prop` cl. 1–2 (`Statement.lean:656–671`; `SCDLLPDuality.lean:77,237`) | $`\mathrm{SCDL} \le 1/2`$; $`\forall \varepsilon \in (0, 1/2]`$, $`\mathrm{SCDL} \le \varepsilon \iff \mathrm{SCDL}_{2^k} \le \varepsilon`$ at minimal $`k \ge 1`$ with $`2^k \varepsilon \ge 1`$. $`\forall K \ge 2`$, contracting `revBefore K` to `revAfter K` inside $`[1/4, 3/4]`$ gives **exact $`K\times`$** for `VCDL` and `SCDL_{8K}` (`=`) and **at least $`K\times`$** for `CDL` (`≥ K · CDL`) |
| **Main Thm 4(c)** (`LP-SCDL` exact equivalence & algebraic Fourier–Motzkin Farkas strong duality) | `MainTheorem4_Prop` cl. 3 (`Statement.lean:672–683`; `SCDLLPDuality.lean:463,595,747,826`) | $`\forall n, m \ge 1`$, PMF $`\lambda`$, $`\theta \in [0, 1]^n, \varepsilon \ge 0`$: `LPSCDLFeasible` $`\iff \mathrm{SCDL}_m(\mathcal{D}_x) \le \varepsilon`$, weak duality $`\le`$, and exact strong duality attainment $`\mathrm{lpSCDLObj} = \mathrm{lpSCDLDualObj}`$ via purely algebraic Fourier–Motzkin Farkas (`0` topology) |
| **Main Thm 4(d)** (`SUBSET-SUM`, fixed-$`\varepsilon`$ `PARTITION` & single-event $`\infty\times`$ integrality dichotomy) | `MainTheorem4_Prop` cl. 4–6 (`Statement.lean:684–760`; `SCDLLPDuality.lean:1295,1509,1708`) | `SUBSET-SUM` ($`0 \le \varepsilon < \frac{1}{2M}`$) & fixed-$`\varepsilon \in (0, 1/6)`$ `PARTITION` exact logical equivalences across `ECE_1`, `VCDL`, `CDL` (factor-2), `DecCE` ($`\tau = 1/2`$) and `SCDL_{2k}` ($`k \ge 2`$, shifted $`\tau = \frac{1}{2} + \frac{1}{2k}`$); single-event $`\theta = 0`$: $`V_{\mathrm{det}} = 0`$ vs. $`V_{\mathrm{rand}} = 2\varepsilon`$ (linear/shifted `SCDL`), $`\varepsilon`$ (`CDL`), $`\min(1, \frac{2m\varepsilon}{m-2})`$ (unshifted `SCDL`) |
| **Constructive Witnesses (`NV1`–`NV5`)** | `NVSuite_Prop` / `nvSuite` (`Statement.lean:763–799`; `ShiftExplosion.lean:997`; `MultiReceiverDecCal.lean:1872`; `SkepticalBlackout.lean:557`; `SCDLLPDuality.lean:1893,1932`) | `NV1` ($`m=8, d^\star=3, \mathrm{SCDL} = 3/32 < 1/8`$); `NV2` ($`m=64, 16/55 > 1/4`$, $`\pi_{01}^\star = 1/4`$, strict $`1/16`$); `NV3` ($`\varepsilon = 1/6`$ survival vs. $`1/5`$ cliff); `NV4` (`LP-SCDL = 1 > 3/4 = LP-ECE_1`, $`\rho_{\mathrm{opt}} = 0`$); `NV5` (`[2,2,2], T=3` $`m=4, \tau=1/2`$ trap $`7/9`$ vs. $`\tau=3/4`$ exactness + `PARTITION` `[2,3,5]`/`[1,3,6]`) |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every check below is machine-checked in `PersuasiveCal/Master.lean` (`nvSuite`) or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (executed in CI, zero `IO.`).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Negative traps formally refuted (`scripts/specification_checks.lean` §1):** $`d = 1`$ dead zone where $`\mathrm{SCDL}_m = 0`$ yet $`\Delta V = 1/m > 0`$ (`trap_dead_zone_d1_scdl_zero_positive_gain`); strict unattainability $`\pi_{01} < 1/4`$ under any unmediated deterministic best-response rule at $`(\tau_1, \tau_2; \bar{\theta}) = (1/3, 2/3; 1/2)`$ (`trap_unmediated_2d_strictly_below_quarter`); honest AI total blackout at $`\varepsilon = 1/6`$ and total epistemic blackout cliff at $`\varepsilon = 1/5`$ (`trap_honest_blackout_and_cliff_nv3`); and the $`m = 4, \tau = 1/2`$ `SUBSET-SUM` NO dead-zone trap (`scdl_4 = 0`, active mass $`\ge 7/9`$) contrasted with exact rejection at shifted $`\tau = 3/4`$ (`trap_subset_sum_no_dead_zone_vs_shifted`).
- **Positive & worked-example checks (`scripts/specification_checks.lean` §2):** `NV1` exact dyadic separation $`3/32 < 1/8`$ (`positive_nv1_three_way_dyadic_separation`), `NV2` 4-way ladder and 2D closed/strict witnesses (`positive_nv2_four_way_and_2d_witnesses`), `3b-II` boundary equality `skepticalRelWelfare = 0` at $`\gamma = 1`$ (`positive_3b_gamma_one_boundary_welfare_equality`), `4b` $`K = 2`$ revelation amplification (`positive_4b_revelation_amplification_k2`), and `NV4` `LP-SCDL = 1 > 3/4 = LP-ECE_1` with $`\rho_{\mathrm{opt}} = 0`$ (`positive_nv4_lp_scdl_beats_ece1`).

### 4.2 Dual-Definition & Derived Equivalences
- Exact finite discrete `SCDL_m` hinge-sum identity: `scfdl_sum_eq_phiWeighted` (`HingeIntegral.lean:1133`) and `phiM_quadratic_sandwich` (`HingeIntegral.lean:1209`).
- Exact dyadic `SCDL` collapse: `mainTheorem4a_holds` (`SCDLLPDuality.lean:77`, $`\mathrm{SCDL} \le \varepsilon \iff \mathrm{SCDL}_{2^k} \le \varepsilon`$).
- Exact perspective LP equivalence and purely algebraic Fourier–Motzkin Farkas strong duality: `gridChannelDist_equiv`, `algebraic_farkas_strong`, `std_lp_strong_duality`, `mainTheorem4c_holds` (`SCDLLPDuality.lean:463,595,747,826`).
- Exact 1D multi-receiver atomic pooling equivalence: `mainTheorem2b_i_holds` (`MultiReceiverDecCal.lean:596`).

### 4.3 Primary-Source Baseline Reproductions (`A1`, `A2`, `A3`)
- **Feng–Tang `A1 Ex. 3.2` & Kamenica–Gentzkow (2011):** `foundation_f4` (`Foundation.lean:508`) recovers exact binary-action persuasion value $`\min(\tau, \bar{\theta} + \varepsilon)`$ verbatim.
- **Bairaktari–Hu–Nguyen–Ullman `A2 Lems. 2.1–2.2, Def. 3.1, Lems. 3.2, 3.4, Thm. 4.2`:** `foundation_f2` (`Foundation.lean:1591`) and `foundation_f3` (`HingeIntegral.lean:1101`) recover all A2 audit inequalities, doubling monotonicity, `SCFDL_{m,m} = 0`, and soft-rounded actionability verbatim.
- **Tang–Zhang–Fang–Wu `A3 Thm. 2.1`:** `foundation_f5` (`Foundation.lean:609`) reproduces the exact $`2K\varepsilon`$ swap-regret upper bound under `HasDecCEBound D br ε`.

### 4.4 Condition Mutation Audit Table

| Dropped / Weakened Hypothesis | What Breaks (Concrete Counterexample / Failure) |
| :--- | :--- |
| Drop `τ = 1/2 + 1/m` shift in `MainTheorem4_Prop` `(4d-i)` | At $`m = 4, \tau = 1/2`$, NO instance `w = [2, 2, 2], T = 3` admits deterministic `pred = [1/2, 1/2, 1/2, 0]` with `scdl_4 = 0` and active mass $`7/9 \ge 2/3`$ (`NV5`), breaking equivalence |
| Drop `γ > 1 - τ` in `MainTheorem3_Prop` `(3b-III)` | For $`\gamma \le 1 - \tau`$ (Regime I), zero blackout occurs for all $`\varepsilon \ge 0`$ and honest predictors retain positive plateau $`\frac{(1-\gamma)\bar{\theta}}{\tau} > 0`$ |
| Drop unmediated deterministic best-response in `(2b-ii)` | Under closed-cell / mediated boundary tie-breaking (`ValidClosed`), `NV2` attains exact $`\pi_{01} = \pi_{01}^\star = 1/4`$ at $`(\tau_1, \tau_2; \bar{\theta}) = (1/3, 2/3; 1/2)`$ |
| Drop `HasConvexFibers` in `(2b-i)` or move from $`d = 1`$ to $`d = 2`$ | In $`d = 2`$ ($`N = 2`$), exact `DecCE = 0` admits $`\pi_{01}^\star > 0`$ while every perfectly calibrated predictor has $`\pi_{01} = 0`$ (`Main Thm 2b-ii`) |
| Drop `2 * d ≤ m + 1` in `(1b-i)` `VCDL` low branch | For $`2d > m + 1`$, `VCDL` switches from quadratic $`\frac{d(d+1)}{2mL}`$ to linear $`\frac{3d-m}{2m}`$ (`shiftDist_vcdl_eq_high`) |
| Replace `c = 1` by `c = 2` for `CDL` in `(4d-ii)` `PARTITION` | Exact factor-2 `CDL` satisfies $`2\,\mathrm{VCDL}(1/2) \le \mathrm{CDL}`$, halving the feasible active mass on `theta = 0` from $`2\varepsilon`$ to $`\varepsilon`$ (`(4d-iii)`) |

### 4.5 Implicit Conventions & Edge-Case Notes
1. **Finite discrete domains & zero-based indexing:** Support indices `Fin r`, events `Fin n`, actions `Fin K`, and soft-binning grid points `Fin (m + 1)` ($`j / m`$ for $`j = 0, \dots, m`$) use `0`-based indexing over exact reals `ℝ`, avoiding measure-theoretic overhead while preserving universal finite-support exactness.
2. **Division-free specifications & totalized conditional means:** `IsSkepticalActive`, `scfdl`, `binECE1`, `binCalMass`, `LPSCDLFeasible`, `LPSCDLDualFeasible`, and the 7-term 2D dual inequalities are written in cleared-denominator form. Where `softBinnedDist.q`, `gridChannelDist.q`, or `detDist.q` divide by cell mass, zero-mass atoms are totalized safely (`if mass = 0 then 0 else ...`) and contribute `0` to all mass-weighted sums.
3. **Computable vs. noncomputable split:** `PersuasiveCal/Statement.lean` contains `33` exported computable definitions (Tier 1a, `!isNoncomputable && !isUnsafe`) and `31` `noncomputable def`s (Tier 1b, real supremum/infimum/division/classical `if`, `!isUnsafe`); all `64` definitions and `77` audited principal theorems sit strictly inside standard Lean axioms `{propext, Classical.choice, Quot.sound}` (`0` choice-free defs because all domain types use `ℝ` or `open scoped Classical`).
4. **Lean 4.36 `module` headers & zero compiler warnings:** All `11` `.lean` files (`PersuasiveCal.lean`, 8 modules in `PersuasiveCal/`, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`) carry Lean 4.36 `module` headers (`Statement.lean` uses `@[expose] public section` at `803` lines / `48,933` bytes), and `lake build` completes with **zero** errors and **zero** compiler warnings.

---

## 5. Manuscript-to-Lean Deviations

Every mathematical theorem in `paper/Main.tex` is proved verbatim in Lean 4.36.0 (`PersuasiveCal/Master.lean`) with **zero** unproven hypotheses, **zero** `sorry`s, and **no custom axioms (standard Lean axioms only)**. The following transparent specification, boundary, and scope conventions bridge prose and Lean syntax:

1. **Clause `(4b)` exact vs. lower-bound $`K\times`$ scaling:** In `MainTheorem4_Prop` clause `(4b)` (`Statement.lean:669–671`), contracting `revBefore K` to `revAfter K` multiplies `VCDL` and `SCDL_{8K}` by an **exact** factor of $`K`$ (`=`), whereas for exact `CDL` the formalized bound is the lower inequality `(K : ℝ) * cdl (revBefore K) ≤ cdl (revAfter K)` (`≥ K×`; the Lean formalization establishes the lower inequality without asserting strictness). Prose throughout `paper/Main.tex`, `README.md`, and module docstrings states `= K×` for `VCDL`/`SCDL_{8K}` and `≥ K×` for `CDL`.
2. **Clause `(3b-II)` skeptical rule & receiver welfare at $`\varepsilon = 0`$ and $`\gamma = 1`$:** `IsSkepticalActive` formalizes the convex blend $`\hat{q}_\gamma(p, \pi) = (1 - \gamma)p + \gamma\max(0, p - \varepsilon/\pi)`$ of face-value reported probability $`p`$ and worst-case compatible mean $`L = \max(0, p - \varepsilon/\pi)`$ (interpolating between naive face-value trust at $`\gamma = 0`$ and Gilboa–Schmeidler maximin at $`\gamma = 1`$, contrasted with endpoint-weighted Hurwicz preferences $`(1 - \gamma)U + \gamma L`$). `MainTheorem3_Prop` clause `(3b-II)` proves `skepticalRelWelfare D τ ε γ = -min (τ - θbar) ((1 - γ) * ε)` for the canonical optimal strategic predictor and `≤ -min (τ - θbar) ((1 - γ) * ε)` for every optimal strategic predictor. For all interior super-critical skepticism weights $`\gamma \in (1 - \tau, 1)`$ with **positive** audit tolerance $`\varepsilon > 0`$, $`(1 - \gamma)\varepsilon > 0`$ gives **strict** welfare degradation $`R_{\mathrm{strat}} < R_0`$; at $`\varepsilon = 0`$ or at the maximin boundary $`\gamma = 1`$, $`(1 - \gamma)\varepsilon = 0`$ gives exact baseline equality $`R_{\mathrm{strat}} = R_0`$ for the exhibited canonical optimal strategic predictor (still strictly below the pre-blackout honest welfare $`R_{\mathrm{honest}} = R_0 + \gamma\varepsilon > R_0`$ whenever $`\varepsilon > 0`$).
3. **Zero-mass atoms in the honest-predictor hypothesis (`Main Theorem 3`):** The honest hypothesis `∀ k, D.p k = D.q k` in `MainTheorem3_Prop` applies to all indices `k : Fin r`, including any zero-mass atom (`D.pi k = 0`). Setting `p_k = q_k` on a zero-mass atom is a lossless normalization that leaves outcome mean, audit losses, active mass, and receiver welfare unchanged.
4. **Non-binding extreme dual witness in `NV4` vs. nonnegative dual multiplier bounds in `(4c)`:** `NV4` (`Statement.lean:778–785`, $`m = 4, \varepsilon = 1/4`$) uses the extreme dual witness $`(\psi_e = 1, \alpha = 0, \beta = 0)`$ because the primal objective hits the global ceiling $`\max u = 1`$ where the audit constraint is non-binding. `MainTheorem4_Prop` `(4c)` universally establishes strong duality with **nonnegative** dual multipliers $`\alpha_i \ge 0, 0 \le \beta_{i,j} \le \alpha_i`$ (which can necessarily vanish at optimality on degenerate or non-binding instances such as $`u \equiv 0`$); strictly positive binding interior dual multipliers ($`\alpha_2 = 2, \beta_{2,3} = \beta_{2,4} = 2`$, primal = dual = $`1/4`$) are a property of specific nontrivial instances such as the $`m = 4, \varepsilon = 1/8`$ example explicitly verified in `verify/checks.py`.
5. **Best-response existential `∃ br` in Clause `(2a-ii)`:** In `MainTheorem2_Prop` `(2a-ii)` (`Statement.lean:562–565`), `br (p_a) = a` is uniquely forced by strict inequalities on every support point `p_a`; the existential `∃ br` merely selects arbitrary tie-breaking at off-support threshold boundaries.
6. **Exact real arithmetic vs. computational bit-complexity (`Main Theorem 4c–4d`):** `LP-SCDL` (`(4c)`) is formalized over exact reals `ℝ` as an $`O(m^2 + nm)`$-variable/constraint linear program with exact feasibility equivalence and algebraic strong duality, and `SUBSET-SUM` / `PARTITION` (`(4d)`) are formalized as exact logical equivalences (`↔`) over `ℝ`. Standard polynomial-time solvability (ellipsoid / interior-point LP solving) and NP-hardness (via Karp 1972) are standard complexity-theoretic consequences outside Lean's exact-real model and are clearly separated in `paper/Main.tex`.
7. **Exploratory solver disclosure and five preserved open boundaries:** During preliminary hypothesis discovery (not shipped as proof evidence), exploratory exact rational LP/Farkas scripts were used solely for candidate-parameter search prior to exact verification. All **five** open boundaries—(1) continuous/uncountable optimal transport under `CDL`/`SCDL`, (2) multi-class/$`d \ge 2`$ `SCDL`/`CDL`, (3) polynomial-time exact unrounded ($`m = \infty`$) `CDL` persuasive calibration, (4) finite-sample / online adversarial sequential `SCDL` persuasion, and (5) general $`K \ge 3`$-action or global-prior-ambiguity $`\gamma`$-skeptical games—remain explicitly open and unproved.

---

## 6. Complete 8-Module & Barrel SHA-256 Manifest

| # | File | Lines | Bytes | Src Thms | SHA-256 (first 16 hex; full for `Statement.lean` above) |
| :-: | :--- | --: | --: | --: | :--- |
| — | `PersuasiveCal.lean` *(thin barrel)* | 21 | 822 | 0 | `50e89b5aa10f0d32` |
| 0 | `PersuasiveCal/Statement.lean` | 803 (`palomar`: 807) | 48,933 (`palomar`: 49,251) | 0 | `main`: `14d2a80bf2c1060831274495fa86941a1140f55751828ca99a8576016c1dafa4` · `palomar`: `7a084da581149a6e29b6e2c3344f0a43c3be60ba23aeceef2f51e4f409f18e51` |
| 1 | `PersuasiveCal/Foundation.lean` | 1,601 | 85,681 | 33 | `4c72673375847e79` |
| 2 | `PersuasiveCal/HingeIntegral.lean` | 1,833 | 109,103 | 40 | `cb945ac8f78a6ae6` |
| 3 | `PersuasiveCal/ShiftExplosion.lean` | 1,127 | 60,442 | 24 | `649db4e3069b4952` |
| 4 | `PersuasiveCal/MultiReceiverDecCal.lean` | 1,911 | 110,390 | 20 | `002fb78aad266a49` |
| 5 | `PersuasiveCal/SkepticalBlackout.lean` | 578 (`palomar`: 579) | 32,721 (`palomar`: 32,814) | 8 | `main`: `0ebbf608ddc7fb67` · `palomar`: `397db970b3723f07` |
| 6 | `PersuasiveCal/SCDLLPDuality.lean` | 1,995 | 140,878 | 20 | `d80a593be4a42288` |
| 7 | `PersuasiveCal/Master.lean` | 137 (`palomar`: 138) | 7,897 (`palomar`: 8,007) | 8 | `main`: `2d412160da2ea688` · `palomar`: `50f2b56631c328d6` |
| **Total** | **8 declaration modules + thin barrel** | **10,006** | **596,867** | **153** | *(0 user thms in `Statement.lean`, 153 source thms across Modules 1–7)* |
