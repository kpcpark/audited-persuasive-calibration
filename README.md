# Audited Persuasive Calibration: Quadratic Manipulation under Swap-Regret Audits, Multi-Receiver Decision-Calibration Breakdown, and Skepticism-Induced Epistemic Blackouts

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: Statement.lean (803 lines)](https://img.shields.io/badge/Human%20Audit-Statement.lean%20(803%20lines)-blueviolet)](PersuasiveCal/Statement.lean)
[![Verify CI](https://github.com/kpcpark/audited-persuasive-calibration/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/audited-persuasive-calibration/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25409563.svg)](https://doi.org/10.5281/zenodo.25409563)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`9,985` lines across `8` strictly acyclic Lean 4.36 `module`-header declaration modules plus `21`-line zero-declaration thin root barrel `PersuasiveCal.lean` = `10,006` total lines in independent namespace `PersuasiveCal`; `153` source theorems; `0` `sorry` placeholders, no custom axioms [standard Lean axioms `{propext, Classical.choice, Quot.sound}` only], `0` `native_decide`, `0` `maxHeartbeats` overrides, `0` compiler warnings; fail-closed `scripts/check_axioms.lean` with Tier 0 `.olean` isolation on `PersuasiveCal.Statement`, Tier 1a/1b computability & safety audit across all `64` exported specification definitions [`33` computable + `31` noncomputable real/supremum/division defs strictly under standard three axioms], Tier 2 audit across `77` principal theorems spanning all `7` proof modules, Tier 3 extended source guard across all `10` non-exempt `.lean` files, machine-checked `scripts/specification_checks.lean` with zero `IO.`, and required sequential `lake env leanchecker -v` `.olean` replay) paired with a **proof-free human-auditable specification [`PersuasiveCal/Statement.lean`](PersuasiveCal/Statement.lean) (`803` lines, `48,933` bytes, `6` Mathlib-only public imports; mapped 1:1 to canonical anchors and the manuscript in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a **100% pure Python 3.10+ standard-library Zero-Float** exact verification suite (`verify/verify_persuasive_cal.py`, `verify/primitives.py`, `verify/checks.py`, `verify/test_verify.py`, `max_abs_error = "0"`), a self-contained full-proof standalone original manuscript (`paper/Main.tex`), and structured project metadata (`formalization.yaml` v0.4).

> **Audited Persuasive Calibration: Quadratic Manipulation under Swap-Regret Audits, Multi-Receiver Decision-Calibration Breakdown, and Skepticism-Induced Epistemic Blackouts**
> Yoon-Jong Lee (2026) — Standalone original study conservatively unifying and extending Yiding Feng and Wei Tang ([`arXiv:2504.03211v1`](https://arxiv.org/abs/2504.03211)), Konstantina Bairaktari, Lunjia Hu, Huy L. Nguyen, and Jonathan Ullman (NeurIPS 2026 Oral, [`arXiv:2605.17749v2`](https://arxiv.org/abs/2605.17749)), and Jingwu Tang, Jiahao Zhang, Fei Fang, and Zhiwei Steven Wu ([`arXiv:2505.16141v1`](https://arxiv.org/abs/2505.16141)) via three free parameters $`(\varepsilon, m, \gamma)`$.

- **Zenodo Archive (Concept DOI, all versions):** [`10.5281/zenodo.25409563`](https://doi.org/10.5281/zenodo.25409563)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25409564`](https://doi.org/10.5281/zenodo.25409564)
- **Repository:** [`kpcpark/audited-persuasive-calibration`](https://github.com/kpcpark/audited-persuasive-calibration)
- **Manuscript:** [`paper/Main.pdf`](paper/Main.pdf) ([`paper/Main.tex`](paper/Main.tex); on this `palomar` branch, archival `v1.0.0` `paper/Main.pdf` is preserved unchanged while prose/docstring-only scope clarifications are applied in `paper/Main.tex`, `formalization.yaml`, `README.md`, `REVIEW_GUIDE.md`, `Challenge.lean`, `PersuasiveCal/Statement.lean`, `PersuasiveCal/Master.lean`, and `PersuasiveCal/SkepticalBlackout.lean` with zero Lean declaration, type, or proof edits)
- **Proof-free specification & audit map:** [`PersuasiveCal/Statement.lean`](PersuasiveCal/Statement.lean) · [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)
- **Palomar Challenge/Solution pair (`palomar` branch):** [`Challenge.lean`](Challenge.lean) · [`Solution.lean`](Solution.lean) · [`comparator.json`](comparator.json) *(curates nine pure standalone original theorems across Main Theorems 1–4; outside `comparator.json`, `PersuasiveCal/` also contains `FoundationSpec`, remaining extensions, and witnesses `NV1`–`NV5`)*
- **Formalization metadata:** [`formalization.yaml`](formalization.yaml)

---

## What a Human Must Check

Machine checking guarantees that every derivation obeys Lean 4's kernel rules, but human inspection is essential to confirm that the formal definitions faithfully capture the audit tolerance budget $`\varepsilon \ge 0`$, the soft-binning grid resolution $`m \in \mathbb{N}_{\ge 1}`$, the receiver skepticism weight $`\gamma \in [0, 1]`$ blending face-value trust $`p`$ with worst-case audit-compatible mean $`L = \max(0, p - \varepsilon/\pi)`$, the five audit metrics (`ECE_1`, `VCDL`, `CDL`, `SCDL_m`/`SCDL`, `DecCE`), and `DistCal`. Inspect the single proof-free file **[`PersuasiveCal/Statement.lean`](PersuasiveCal/Statement.lean)** (archival `v1.0.0` `main`: `803` lines, `48,933` bytes, SHA-256 `14d2a80bf2c1060831274495fa86941a1140f55751828ca99a8576016c1dafa4`; `palomar` docstring-only sync: `807` lines, `49,251` bytes, SHA-256 `7a084da581149a6e29b6e2c3344f0a43c3be60ba23aeceef2f51e4f409f18e51`) together with **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)** (notation table, three-column boundary sheet, specification sanity checks, mutation audit table, and Manuscript-to-Lean deviations):

1. **Zero proof code & Mathlib-only isolation (Tier 0 `.olean` check):** `PersuasiveCal/Statement.lean` carries a Lean 4.36 `module` header, declares `6` explicit `public import Mathlib.*` lines (`L3–L8`; `8` direct header imports including Lean 4's `2` implicit `Init` entries), `0` local imports (`0` other `PersuasiveCal.*` modules), `0` user `theorem`/`lemma`/`example`/`by` proofs (`16` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`), and `91` non-internal / `113` total kernel declarations.
2. **Conservative three-parameter model fidelity (`FoundationSpec_Prop`):** Three free parameters $`(\varepsilon, m, \gamma)`$ unify and extend A1/A2/A3 verbatim: $`\varepsilon = 0`$ recovers Kamenica–Gentzkow (2011) and `A3 Lem. 4.2` ($`N = 1`$), $`\varepsilon > 0, \gamma = 0`$ recovers `A1 Ex. 3.2`, `A2 Lems. 2.1–2.2, 3.2, 3.4, Thm. 4.2`, and `A3 Thm. 2.1`, and `FoundationSpec_Prop` also formalizes Schervish (1989)'s piecewise-linear `VCDL` integral identity.
3. **Fail-closed kernel, computability, metadata & extended Tier 3 source audit (`scripts/check_axioms.lean` & `.github/workflows/verify.yml`):**
   - **Compile-time specification locks:** definitional equality between `persuasiveCalMaster` (`PersuasiveCal/Master.lean`) + all `6` top-level specification theorems and the `: Prop` specs in `PersuasiveCal/Statement.lean`.
   - **Tier 0:** standalone `.olean` isolation of `PersuasiveCal.Statement` (`trustLevel := 0, loadExts := false`).
   - **Tier 1a (`33` computable defs) & Tier 1b (`31` noncomputable spec defs):** all `64` exported specification definitions checked `!isUnsafe` (`33` also checked `!isNoncomputable`) strictly inside standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
   - **Tier 2 (`77` principal theorems):** theorems spanning all `7` proof modules strictly inside `[propext, Classical.choice, Quot.sound]` with `!isUnsafe`.
   - **Tier 3 & Lean 4.36 `module` guard:** verifies Lean 4.36 `module` headers, line/byte caps, zero `unsafe`/`implemented_by`/`extern`/`csimp` and zero extended forbidden tokens (`partial`/`initialize`/`run_cmd`/`IO.`/`Lean.Elab`/`opaque`/`macro`/`syntax`) across all `10` non-exempt `.lean` files, pure-stdlib `formalization.yaml` v0.4 cross-check, machine-checked `scripts/specification_checks.lean` (zero `IO.`), and required sequential `lake env leanchecker -v` `.olean` replay across all `8` declaration modules.

---

## 1. Summary of Main Results

| Result | Scope & Exact Statement | Lean Spec Theorem |
| :--- | :--- | :--- |
| **FoundationSpec (`F1`–`F5`: Classical & `A1`/`A2`/`A3` Recovery)** | Piecewise-linear Schervish (1989) VCDL integral identity $`= \frac{1}{2}\mathrm{ECE}_2^2`$; `A2 Lems. 2.1–2.2` ($`\mathrm{VCDL} \le \mathrm{CDL} \le 2\mathrm{VCDL}`$, $`2\mathrm{VCDL}^{\pm}(1/2) \le \mathrm{CDL}`$); `A2 Def. 3.1/Lems. 3.2, 3.4/Thm. 4.2` ($`\mathrm{SCFDL}_{m,m}=0`$, doubling monotonicity, soft-rounded actionability); KG11 / `A1 Ex. 3.2` exact $`\min(\tau, \bar{\theta} + \varepsilon)`$; `A3 Thm. 2.1` $`2K\varepsilon`$ swap regret | `foundationSpec` (`Master.lean` / `Foundation.lean` / `HingeIntegral.lean`) |
| **Main Theorem 1 (Discrete Hinge-Sum Identity, Explicit `DistCal` Constant, Quadratic Manipulation & $`\sqrt{1-\rho}`$ Inversion)** | **(1a)** Exact discrete hinge-sum identity $`\frac{1}{m}\sum_{i<m}\mathrm{SCFDL}_{m,i}(\mathcal{D}) = \sum_j \pi_j \phi_m(j, q_j)`$, quadratic sandwich $`\frac{1}{2}(\lvert q - j/m\rvert - 1/m)_+^2 \le \phi_m(j, q) \le \frac{1}{2}(q - j/m)^2`$, and 2-step finite coupling sharpening `A2 Thm. 6.1` to $`\mathrm{DistCal}(\mathcal{D}) \le \sqrt{2\,\mathrm{SCDL}(\mathcal{D})} + \frac{3}{2}\,\mathrm{SCDL}(\mathcal{D})`$; **(1b)** exact domain-guarded uniform $`d`$-step shift closed forms, $`d = 1`$ dead zone ($`\mathrm{SCDL}_m = 0, \Delta V = 1/m`$), and same-instance strict 3-way separation $`\mathrm{ECE}_1 < \mathrm{CDL} < \mathrm{SCDL}`$ ($`\forall k \ge 3, m = 2^k \ge 8`$); **(1c)** quantitative $`\sqrt{1 - \rho}`$ inversion of `A1 Thm. 3.1(1)` | `mainTheorem1` (`Master.lean` / `HingeIntegral.lean` / `ShiftExplosion.lean`) |
| **Main Theorem 2 (Single-Instance 4-Way Hierarchy, $`\Omega(K\varepsilon)`$ Welfare Loss & Sharp $`(N, d)`$ `DecCE = 0` Dichotomy)** | **(2a)** Single-instance 4-way audit separation $`\mathrm{ECE}_1 < \mathrm{CDL} < \mathrm{SCDL} < \mathrm{DecCE}`$ on the same uniform ladder ($`\forall k \ge 6, m = 2^k \ge 64`$), plus halved-slope clustered-threshold $`K`$-action family ($`v \in [7/32, 3/4]`$) inflicting both swap regret and receiver welfare loss $`R_0 - R \ge \frac{3(K-1)}{16}\varepsilon`$ ($`\forall K \ge 2, 0 < \varepsilon \le \frac{1}{4K}`$); **(2b)** sharp $`(N, d)`$ dichotomy for `A3 Lem. 4.2` at exact $`\mathrm{DecCE} = 0`$: universal $`\forall N \ge 1`$ 1D convex-fiber equivalence vs. exact closed-form $`N = 2, d = 2`$ supremum $`\pi_{01}^\star(\tau_1, \tau_2; \bar{\theta}) > 0`$ proved via two 7-term dual identities (attained in closed-cell/mediated tie-breaking, strictly $`< \pi_{01}^\star`$ under any unmediated deterministic best-response rule, and $`\delta`$-approached in strict interior) | `mainTheorem2` (`Master.lean` / `MultiReceiverDecCal.lean`) |
| **Main Theorem 3 ($`\gamma`$-Skeptical 3-Regime Phase Diagram, Inflation Paradox & Blackout Cliff — `A1 Sec. 1.2`)** | Global $`K = 1`$ optimality and $`\mathrm{ECE}_1 = \mathrm{VCDL}`$ collapse across general finite mean $`\bar{\theta}`$ priors under the face-value/worst-case blend $`(1-\gamma)p + \gamma\max(0, p - \varepsilon/\pi)`$; seamless 3-regime $`(\varepsilon, \gamma)`$ phase diagram: Regime I ($`\gamma \le 1 - \tau`$, zero blackout + Branch-B honest plateau), Regime II ($`1 - \tau < \gamma, \varepsilon \le \varepsilon_{\mathrm{strat}}^\star`$, strategic survives past $`\varepsilon_{\mathrm{hon}}^\star`$ with $`1/\tau\times`$ window at $`\gamma = 1`$ and $`R_{\mathrm{strat}} - R_0 = -\min(\tau - \bar{\theta}, (1-\gamma)\varepsilon)`$, strictly degrading welfare for $`\gamma \in (1 - \tau, 1)`$ with $`\varepsilon > 0`$ and equaling $`R_0`$ for the exhibited optimum at $`\varepsilon = 0`$ or $`\gamma = 1`$), and Regime III total epistemic blackout cliff $`\Delta_{\mathrm{cliff}} \ge \bar{\theta}/\tau`$ | `mainTheorem3` (`Master.lean` / `SkepticalBlackout.lean`) |
| **Main Theorem 4 & `NV1`–`NV5` (Dyadic Collapse, $`K\times`$ Revelation Failure, `LP-SCDL` Duality & Complexity Dichotomy — `A1 Sec. 1.3`)** | **(4a)** Unconditional $`\mathrm{SCDL} \le 1/2`$ and exact dyadic collapse $`\mathrm{SCDL} \le \varepsilon \iff \mathrm{SCDL}_{2^k} \le \varepsilon`$; **(4b)** fixed threshold $`\tau = 1/4`$ failure of `A1 Lem. 5.2` with exact $`K\times`$ amplification under `VCDL` and `SCDL_{8K}` and $`\ge K\times`$ under `CDL`; **(4c)** exact $`O(m^2 + nm)`$-size perspective `LP-SCDL` over $`\mathbb{R}`$ and algebraic Fourier–Motzkin Farkas strong duality; **(4d)** exact logical equivalences with deterministic `SUBSET-SUM` ($`0 \le \varepsilon < \frac{1}{2M}`$) and fixed $`\varepsilon \in (0, 1/6)`$ `PARTITION` across all 5 metrics (shifted $`\tau = \frac{1}{2} + \frac{1}{m}`$ eliminating the `SCDL_m` dead-zone trap) + single-event $`\infty\times`$ integrality gap + five kernel witnesses `NV1`–`NV5` | `mainTheorem4` & `nvSuite` (`Master.lean` / `SCDLLPDuality.lean`) |

---

## 2. Lean-vs-Prose & Transparency Boundaries

Full details are tabulated in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §5 (`Manuscript-to-Lean Deviations`):

- **Clause `(4b)` exact vs. lower-bound $`K\times`$ scaling:** Contracting `revBefore K` to `revAfter K` amplifies `VCDL` and `SCDL_{8K}` by an **exact** factor of $`K`$ (`=`), and exact `CDL` by **at least** $`K`$ (`(K : ℝ) * cdl (revBefore K) ≤ cdl (revAfter K)`).
- **Clause `(3b-II)` skeptical rule & boundary welfare at $`\varepsilon = 0`$ and $`\gamma = 1`$:** `IsSkepticalActive` formalizes the convex blend $`\hat{q}_\gamma(p, \pi) = (1 - \gamma)p + \gamma\max(0, p - \varepsilon/\pi)`$ of face-value reported probability $`p`$ and worst-case audit-compatible mean $`L = \max(0, p - \varepsilon/\pi)`$ (interpolating between face-value trust at $`\gamma = 0`$ and Gilboa–Schmeidler maximin at $`\gamma = 1`$, distinct from endpoint-weighted Hurwicz preferences $`(1 - \gamma)U + \gamma L`$). The exhibited optimal strategic predictor satisfies $`R_{\mathrm{strat}} - R_0 = -\min(\tau - \bar{\theta}, (1 - \gamma)\varepsilon)`$, strictly degrading receiver welfare ($`R_{\mathrm{strat}} < R_0`$) for every $`\gamma \in (1 - \tau, 1)`$ with **positive** audit tolerance $`\varepsilon > 0`$, and attaining exact baseline equality $`R_{\mathrm{strat}} = R_0`$ at $`\varepsilon = 0`$ or at $`\gamma = 1`$ (still strictly below pre-blackout honest welfare $`R_{\mathrm{honest}} = R_0 + \gamma\varepsilon > R_0`$ whenever $`\varepsilon > 0`$).
- **Exact-real LP and logical-equivalence formalization (`4c`–`4d`):** Lean formalizes `LP-SCDL` feasibility/strong duality and `SUBSET-SUM`/`PARTITION` reductions over exact reals `ℝ` (`↔`); standard polynomial-time LP solvability and NP-hardness interpretations are explicitly separated from the formalized statements.

---

## 3. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_persuasive_cal.py`](verify/verify_persuasive_cal.py) (with [`verify/primitives.py`](verify/primitives.py), [`verify/checks.py`](verify/checks.py), and [`verify/test_verify.py`](verify/test_verify.py), `7` pytest tests, `~8s`) uses **100% Python 3.10+ standard library only** under **strict Zero-Float exact arithmetic** (`fractions.Fraction` and arbitrary-precision integers, `0` float literals, `0` numeric true-division `/` operators, `max_abs_error = "0"`; `pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)).

- **Exploratory solver disclosure:** During preliminary hypothesis discovery (not shipped as proof evidence), exploratory exact rational LP and Farkas scripts were used solely for heuristic candidate-parameter search prior to exact verification. Every check in `verify/` is 100% pure-stdlib Zero-Float exact arithmetic, and every theorem in the paper is proved in the Lean 4.36.0 kernel.

---

## 4. Open Boundaries Preserved

The following **five** questions remain **open** and are not claimed:

1. **Continuous or uncountable state and prediction spaces:** Infinite-dimensional measure-theoretic optimal transport formulations of persuasive calibration under `CDL` and `SCDL` remain open.
2. **Multi-class / high-dimensional ($`d \ge 2`$) `SCDL` and `CDL`:** Because Anchor A2 defines `SCDL` strictly for binary outcomes $`y \in \{0, 1\}`$, generalizing `SCDL` and strategic manipulation boundaries to multi-class or vector outcomes remains open.
3. **Exact polynomial-time computability of unrounded ($`m = \infty`$) `CDL` persuasive calibration:** While `LP-SCDL` optimizes **grid-restricted** sender utilities $`u : G_m \to \mathbb{R}`$ under grid-$`m`$ `SCDL_m ≤ ε` via an $`O(m^2 + nm)`$-size LP over $`\mathbb{R}`$, and Main Theorem 4(a) reduces the self-balancing dyadic audit constraint `SCDL ≤ ε` to `SCDL_{2^k} ≤ ε` for $`0 < \varepsilon \le 1/2`$ (yielding exact grid-restricted optimization at that dyadic resolution; off-grid sender objectives require an additional condition ensuring grid projection preserves utility), exact polynomial-time solvability of general unrounded $`n`$-event $`K`$-action `CDL` persuasive calibration remains open.
4. **Finite-sample empirical estimation and online adversarial sequential persuasion:** Combining `A2 Thm. 7.1`'s sample complexity with strategic persuasion and online sequential auditing remains open.
5. **General $`K \ge 3`$-action, endpoint-weighted Hurwicz, or global-prior-ambiguity $`\gamma`$-skeptical games:** Main Theorem 3 completely characterizes the canonical binary-action task under the face-value-vs-worst-case skeptical rule $`(1-\gamma)p + \gamma\max(0, p - \varepsilon/\pi)`$; extending the phase diagram to $`K \ge 3`$ actions, endpoint-weighted Hurwicz preferences $`(1-\gamma)U + \gamma L`$, or global prior-constrained ambiguity sets remains open.

---

## 5. Repository Layout

```text
audited-persuasive-calibration/
├── PersuasiveCal.lean                  # Thin 0-declaration root barrel (21L, module header)
├── PersuasiveCal/
│   ├── Statement.lean                  # Module 0: Proof-free Mathlib-only spec (803L, 0 user thms)
│   ├── Foundation.lean                 # Module 1: Classical Schervish/KG11 & A1/A2/A3 core recovery (1,601L)
│   ├── HingeIntegral.lean              # Module 2: Soft-binning F3, hinge-sum identity, DistCal & sqrt(1-rho) (1,833L)
│   ├── ShiftExplosion.lean             # Module 3: Uniform shift explosion, dead zone, 3-way ladder & NV1 (1,127L)
│   ├── MultiReceiverDecCal.lean        # Module 4: 4-way ladder, Omega(K*eps), sharp (N,d) dichotomy & NV2 (1,911L)
│   ├── SkepticalBlackout.lean          # Module 5: gamma-skeptical 3-regime diagram, cliff, paradox & NV3 (578L)
│   ├── SCDLLPDuality.lean              # Module 6: Dyadic SCDL, Kx revelation, LP-SCDL Farkas, complexity & NV4-NV5 (1,995L)
│   └── Master.lean                     # Module 7: All 6 top-level specs & persuasiveCalMaster (137L)
├── scripts/
│   ├── check_axioms.lean               # Fail-closed Tier 0 / 1a / 1b / 2 / 3 extended audit (module header)
│   └── specification_checks.lean       # Machine-checked SpecSanity checks, zero IO. (module header)
├── verify/
│   ├── primitives.py                   # Pure-stdlib Zero-Float exact rational primitives (489L)
│   ├── checks.py                       # Pure-stdlib Zero-Float theorem & NV1-NV5 suites (440L)
│   ├── verify_persuasive_cal.py        # Standalone CLI exact verifier (max_abs_error = "0")
│   ├── test_verify.py                  # 7 pytest checks incl. Zero-Float AST self-audit
│   └── requirements.txt                # Zero external runtime dependencies
├── paper/
│   ├── Main.tex                        # Self-contained full-proof standalone manuscript
│   └── Main.pdf                        # Compiled manuscript (pdflatex 2-pass, 0 warnings)
├── .github/workflows/verify.yml        # Serial build, module/Tier-3/YAML guards, check_axioms, leanchecker, pytest
├── formalization.yaml                  # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                     # Notation, 3-col boundary sheet, SpecSanity, SHA-256 & Deviations
├── CITATION.cff                        # Machine-readable citation metadata
├── lakefile.toml / lake-manifest.json / lean-toolchain
└── LICENSE                             # MIT License
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, model minimalism and canonical-anchor fidelity, soundness constraints, line-by-line auditing of `PersuasiveCal/Statement.lean` against the rendered PDFs of the canonical anchors (`arXiv:2504.03211v1`, `arXiv:2605.17749v2`, `arXiv:2505.16141v1`), prior-art attribution separating classical foundations, and explicit preservation of Lean-vs-prose and all five open-problem boundaries. All mathematical claims are independently machine-checked by the Lean 4.36.0 kernel against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with zero `sorry`, no custom axioms (standard Lean axioms only), zero compiler overrides, and zero meta/IO escape hatches.

---

## Contact

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
