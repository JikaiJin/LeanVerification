# Changes to the paper from the Lean verification

This note lists the main differences between the paper as it stood before the verification work began and the current draft, and says why each was made.

- **Start:** the paper before 22 October 2026, titled *Optimal Statistical Learning Rates for Conditional Average Treatment Effect*. Its nuisance-error radii were measured in $L_2$ only.
- **Now:** the authors' working draft, *Structure-Agnostic Minimax Rates for CATE Estimation* (65 pages, built 7 December 2026).
- **In this folder:** `draft/` and `lean/` hold the version verified on 25 November 2026, with the new title. The changes of stage 4 below are not yet in `draft/`.

The work had four stages, and the note follows them:

| Stage | Dates | What happened |
|---|---|---|
| 1. Reading of the proofs and first Lean verification | 22–27 October | An informal audit of every proof, with repairs to the paper, followed by a Lean verification of the repaired paper (32 results). |
| 2. Extension to general $L_r$ nuisance control | 9–16 November | The paper was rewritten so that the nuisance errors are measured in $L_r$ for any $r\ge2$, and verified again in Lean (39 results). |
| 3. Restructuring and third verification | 19–25 November | The paper was reorganized into its present sections and verified again in Lean (49 results). |
| 4. Unknown covariate distribution | 28 November – 7 December | New title, rewritten abstract, introduction and conclusion, a new lower bound for an unknown covariate distribution, and three small conditions. Its verification is in progress. |

Result numbers are those of the current draft. They agree with the version verified on 25 November, except that Proposition 2.7 is new. Rewording, notation fixes and typo corrections are not listed.

## Summary

1. The Lean verification found no result false. Each of the three Lean runs ended with the verdict "no error found".
2. The reading of the proofs before the first Lean run did find errors, and one of them changed a rate. The original paper assumed, for the Gaussian kernel, an eigenvalue decay and bounded eigenfunctions that the ordinary Gaussian kernel on the cube does not have. The Gaussian rates were replaced (stage 1). The rates for polynomial spectra were kept.
3. The paper now treats nuisance errors in $L_r$ for every $r\ge2$ instead of $L_2$ only (stage 2). This is new mathematics, not a correction.
4. Many statements rely on conditions and conventions that their proofs use without stating, most of them about measurability, almost-sure equality and degenerate cases. Lean made each one explicit. A few are printed in the current draft; most are recorded with the Lean statements and in the verified version of the paper (stages 1–3).
5. When the covariate distribution is unknown, an error of order $n^{-1/2}$ cannot be avoided even with exact nuisance functions (Proposition 2.7, stage 4).

---

## Stage 1: reading of the proofs and first Lean verification (22–27 October)

### Repairs after reading the proofs (22 October)

These changes were made before any Lean proof existed. The audit was informal and listed 19 findings (2 critical, 2 high, 8 moderate, 7 minor).

- **Minimax risk.** In the original definition the estimator was not given the reference pair of nuisance predictions. The definition now supplies it.
- **Gaussian kernel (rate changed).** The assumed spectrum $\exp(-cj^{2/d})$ with bounded eigenfunctions does not hold for the ordinary Gaussian kernel on the cube. The rates are now stated with the scale $\ell(t)=1+\log(e+t)/\log(e+\log(e+t))$: the sampling term is $n^{-1/2}\ell(nR^2)^{d/2}$, and the nuisance term involves $q\,\ell(R/q)^{d}$ with $q=\varepsilon_g\varepsilon_m$.
- **Concentration for linear classes.** A Bernstein-type lemma with a variance refinement was false. It was replaced by a bound in terms of a tail norm, and the theorem using it dropped the refinement. The main rate was kept.
- **Lower bounds.** An imported bound for mixtures was false and was deleted. It was replaced by an exact cancellation (now Proposition A.3) and a collision bound (now Lemma A.4). The balanced-partition argument was removed: symmetric perturbations of the outcome regressions make the shift of the CATE identical across alternatives. A step using Fano's inequality failed in small dimension and was replaced by a testing lemma on the hypercube (now Lemma D.4) that holds in every positive dimension.
- **Upper bounds.** The bounds for RKHS balls are no longer claimed uniformly in the radius $R$. The probability bound for cross-fitting is proved fold by fold and then combined.
- **Sobolev and Matérn spaces.** Their hypotheses were separated, and a proposition for periodic Sobolev spaces was added.
- **Risk and constants.** The risk is a quantile of the error at a fixed confidence level; no matching bound for the expected squared error is claimed. The margin constant satisfies $0<c<1/4$.
- **Numerical section.** The original numerical section and its claims were withdrawn. The current numerical illustrations were added in stage 2.

### Conditions added by the first Lean verification (22–27 October)

The run covered 32 results: all 32 were proved in Lean, 5 as printed and 27 with conditions made explicit. No main rate formula changed. The main additions:

- **Positive dimension.** "The covariate dimension $d$ is a positive integer" was added throughout (author's decision, 24 October). At $d=0$ the Gaussian and product lower bounds fail.
- **Measurability.** The cross-fitted predictions are jointly measurable in the training sample and the evaluation point. The concentration lemma for localized losses (now Lemma D.2) assumes measurable suprema, independent and identically distributed pairs, and a common almost-sure envelope.
- **Critical radius.** It is defined as the infimum of the positive admissible radii, which covers a zero kernel and a ball of radius zero.
- **Almost-sure and pointwise readings.** The consistency relation $Y=DY(1)+(1-D)Y(0)$ holds almost surely. Bounds on perturbations in the lower-bound constructions hold at every point, not only almost everywhere.
- **Readings settled by the author.** The DR-learner may be any measurable minimizer of the empirical risk. The norm comparison for Sobolev spaces on a domain is read on equivalence classes. The critical radius is used with every sufficiently large fixed constant.

---

## Stage 2: extension to general $L_r$ nuisance control (9–16 November)

### What the rewrite added

Both earlier versions measured the nuisance errors in $L_2$. The new version assumes $L_r$ errors $\varepsilon_g$ and $\varepsilon_m$ for a fixed $r\in[2,\infty]$. With $\bar r=\min\{r,4\}$, $\alpha_r=4/\bar r-1$, $q=\varepsilon_g\varepsilon_m$, $\varepsilon_-=\min\{\varepsilon_g,\varepsilon_m\}$ and $\varepsilon_+=\max\{\varepsilon_g,\varepsilon_m\}$:

- **Theorem 3.4 (RKHS balls).** The minimax risk is of order $\min\{\varepsilon_g,\,S_n+N_r\}$, where $S_n$ is the rate of regression over the ball and

  $$N_{{\rm poly},r}=\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\;R^{\frac{p\alpha_r}{1+p\alpha_r}}q^{\frac{1}{1+p\alpha_r}}\Bigr\},\qquad N_{{\rm gau},r}=\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\;q\,\ell(R/q)^{d\alpha_r}\Bigr\}.$$

- **Theorem 4.2 (linear classes).** The corresponding rate, with a nuisance term defined through the whitened features.
- **Supporting results.** The upper bound for the DR-learner (Theorem 3.5), the lower bound for the nuisance term (Theorem 3.6), the lower bound for the sampling term (Proposition 3.8), and the corollaries for $r=2$, $r\ge4$ and $2<r<4$ in Section 5. Corollary 5.4 shows that $L_4$ is the weakest $L_r$ norm that gives the product rate $\varepsilon_g\varepsilon_m$ over the two kinds of RKHS balls studied.
- **New condition for the lower bounds when $r>2$.** The polynomial-spectrum case uses a family of localized functions with disjoint supports in the unit ball of the RKHS (Assumption B.2), verified for Sobolev, Matérn and periodic Sobolev spaces.
- **Changed.** Bounded eigenfunctions are no longer assumed. They became a sufficient condition for the interpolation inequality between $L_\infty$ and $L_2$ (Assumption 3.2). Clipping of the nuisance estimates is part of the estimator, not an assumption.

### Corrections found by the proof check of 12 November

- An inequality taking a maximum over the two treatment arms was false. Only constants changed.
- The claim that the product rate fails for every $r<4$ was stated for RKHS balls in general. It is now stated for the two kernel families studied.
- A lower bound for the nuisance term of linear classes was missing and was added (Proposition 4.4).

### Second Lean verification (13–16 November)

The run covered 39 results: all 39 were proved in Lean, 3 as printed and 36 with conditions made explicit. Examples of what was made explicit: the empty function class is allowed; $r\ge2$ is part of the definition of the exponents; the local suprema are taken over a countable determining subset. The author rejected one finding that the minimax theorem was misstated: the DR-learner ranges over every measurable minimizer of the empirical risk.

---

## Stage 3: restructuring and third verification (19–25 November)

### Restructuring (19–22 November)

- The section on general $L_r$ results was split into Section 3 (RKHS balls) and Section 4 (linear classes). The lower bounds and the Gaussian material moved to the appendices, and the proofs of the upper bounds were rewritten as Section 6.
- The combined proposition for linear classes was split into Propositions 4.3–4.6. Proposition 3.9 (lower bound for the confidence term) and Corollary 4.7 (order of the nuisance term for linear classes) were added, together with six lemmas in the appendices. The corollary for linear classes at $r=2$ was dropped.
- The number of results went from 39 to 49.

### Conditions made explicit by the third Lean verification (23–25 November)

The run covered 49 results: all 49 were proved in Lean, 14 as printed and 35 with conditions made explicit. The three standard theorems the paper cites and that the proofs depend on (a Bernstein inequality for sub-exponential sums, the concentration theorem of Bartlett, Bousquet and Mendelson, and the spectral identity for an RKHS integral operator of Steinwart and Christmann) were proved inside the Lean code, so no result is taken from the literature on trust.

The verified version of the paper (85 pages) prints each condition as a separate paragraph: 68 remarks on notation, 15 other remarks and 7 additional conditions. The main ones:

| Kind | Condition | Where |
|---|---|---|
| Measurability | For every measurable event $A$ of the sample, $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is measurable on the index set of the mixture. Without this the mixture is not defined. | Lemma A.1, and through it Theorems 3.4, 3.6, 3.10, 4.2, Propositions 3.9, 4.4, Corollaries 5.1–5.4 |
| Measurability | Every supremum that the concentration proof uses is measurable. | Lemma D.2 |
| Almost-sure reading | The mixed-bias identities hold $P_X$-almost surely. | Lemma 2.4 |
| Almost-sure reading | The space defined on the Fourier side is taken modulo almost-everywhere equality. | Lemma B.4 |
| Positivity | $d_\eta\ge1$ (approved by the author, 23 November). With no features the nuisance term is zero for positive radii. | Corollary 4.7 |
| Positivity | $M_Y>0$; $c_o>0$; $d\ge1$. | Theorem 4.2 and Proposition 4.3; Lemma 2.4; Lemma 6.2 |
| Degenerate cases | $K_4=\bar K_r=1$ when $d_\eta=0$. | Theorem 4.2, Proposition 4.5 |
| Degenerate cases | $N_r=0$ when $q=0$; $2^{1/\infty}=1$; the infimum of an empty set is $+\infty$ in Orlicz norms. | Definitions of the rates and norms |
| Readings | Which case hypotheses each corollary inherits from Theorem 3.4. | Corollaries 5.1–5.4, Theorem 3.10 |
| Readings | $\Sigma_\eta^{-1/2}$ is the inverse of the principal square root. | Section 4 |
| Data supplied | An ordered Mercer eigen-system of the kernel is given, not chosen inside the statement. | Propositions 3.8, B.9, Theorem 3.10 |

**Conditions removed again.** Five conditions that the review had attached but that no Lean proof uses were removed from 13 Lean statements on 25 November: the whitening identity, the bounds on the fold-wise nuisance norms, the bound on the pseudo-outcome, the convention for Orlicz norms, and the convention for the quotient space.

### Printed in the current draft, or used in Lean only

Printed in the current draft: $d\ge1$; joint measurability of the cross-fitted predictions; measurable suprema in Lemma D.2; $d_\eta\ge1$ in Corollary 4.7; $N_{{\rm gau},r}=0$ when $q=0$.

Used in Lean but not printed in the current draft: the other conditions in the table above, including the measurability of the mixture in Lemma A.1, $M_Y>0$, the conventions for $d_\eta=0$, and the remarks on notation. The current draft is built from the source before these paragraphs were inserted. I checked the printed ones by searching the draft for their wording, so a differently worded sentence may exist.

---

## Stage 4: unknown covariate distribution (28 November – 7 December)

### Presentation (28 November – 5 December)

- **Title.** *Which Nuisance Norm Does Doubly Robust CATE Learning Need? Minimax Rates under $L_r$ Error* became *Structure-Agnostic Minimax Rates for CATE Estimation*.
- **Abstract, introduction and conclusion** were rewritten. The appendices and Section 6 are unchanged from the verified version, and the list of results is the same 49.
- **Notation.** The global minimax risk is written $\mathfrak M_{n,\gamma}\bigl(\mathcal F^{(r)}_{\mathcal C}(\varepsilon_g,\varepsilon_m)\bigr)$, in the same form as the risk for a fixed reference pair. $\mathcal F^{(r)}_{\mathcal C}$ is the collection of local classes whose reference pairs lie in $\mathcal C$. The separate symbol for linear classes was dropped. The assumptions of Theorem 3.4(i) are stated in separate sentences.

### Proposition 2.7: the role of a known covariate distribution (6–7 December)

The rates of Theorems 3.4 and 4.2 have the form $\min\{\varepsilon_g,\,S_n+N_r\}$. The branch $\varepsilon_g$ is attained by projecting the reference outcome difference onto the target class $\mathcal H$ in $L_2(P_X)$, which uses $P_X$. The setup said that uniform covariates were assumed "for simplicity". It now says that the learner knows $P_X=\mathrm{Uniform}([0,1]^d)$ and uses it for this projection.

**Proposition 2.7 (new).** Fix a reference pair and let the true nuisances equal it. Let $Q_0$ be uniform on the cube, let $Q_1$ have a density between $1/2$ and $3/2$ with respect to $Q_0$, and let the covariate distribution be an unknown mixture $Q_t=(1-t)Q_0+tQ_1$. Write $h_t$ for the $L_2(Q_t)$-projection of the reference outcome difference onto $\mathcal H$ and $\Delta=\|h_1-h_0\|_{Q_0,2}$. If $\Delta>0$, then every $\mathcal H$-valued estimator has worst-case $(1-\gamma)$-quantile error at least

$$\frac{(1-2\gamma)\,\Delta}{4\sqrt{2n}}\qquad\text{for every } n\ge1,\ 0<\gamma<1/2.$$

- The proof is a two-point argument on a grid of mixtures. The alternatives share both nuisance functions and differ only in the covariate distribution, so the bound holds even when the nuisances are known exactly.
- The statement covers both RKHS balls and linear classes.
- The condition $\Delta>0$ is needed. If the reference outcome difference lies in $\mathcal H$, it is its own projection under every covariate distribution, and the error $2\varepsilon_g$ is still attained.
- The restriction to $\mathcal H$-valued estimators is needed. The loss projects both of its arguments, so an estimator allowed to return any function can return the unprojected reference outcome difference.
- For linear classes, the dependence of a misspecified projection on the covariate distribution is known (Buja et al., 2019, now cited). The closest earlier bound we know of is a lower bound for scalar functionals that requires both nuisance radii to be at least of order $n^{-1/2}$; Proposition 2.7 allows both to be zero.

### Three conditions restored or added (7 December)

| Where | Change | Why |
|---|---|---|
| Section 3.1, Sobolev example | The covariate density is bounded above *and away from zero*. The eigenvalue bound is cited for domains with smooth boundary and the interpolation inequality for integer smoothness on a Euclidean ball. | The rewording of early December had left "bounded density" only. For the density $2x$ on $[0,1]$ the interpolation inequality fails. The verified version had the two-sided bound. |
| After equation (3.5) | $N_{{\rm gau},r}=0$ when $q=0$. | The formula contains $R/q$. The verified version had this convention. |
| Corollary 4.7 | $d_\eta\ge1$. | Approved on 23 November and present in the Lean statement, but not printed. |

---

## What Lean has checked

- **27 October 2026.** All 32 results of the repaired original paper, with no unproved step and only Lean's three standard axioms.
- **16 November 2026.** All 39 results of the first general-$L_r$ version.
- **25 November 2026.** All 49 results of the restructured version. The full Lean project built, and the declarations for the 49 statements depend only on the three standard axioms. This is the version in `draft/` and `lean/`, and the one shown at <https://jikaijin.github.io/LeanVerification/papers/cate_lr_nov22/>.
- **6–7 December 2026.** Proposition 2.7 was formalized. Its Lean theorem compiles and depends only on the three standard axioms. A full verification run for the current draft (the 49 earlier results with the changes of stage 4, plus Proposition 2.7) is in progress and had not finished when this note was written.

Not covered by Lean:

- The prose around the results, the numerical illustrations and the figures.
- The exact wording of the current draft where it differs from the version of 25 November, until the run above finishes.
- Citations for background facts that the proofs do not depend on were not all checked at their sources.
- The layout of `lean/` in this folder was assembled for upload on 28 November and has not been built since; the build of 25 November was of the authors' working copy with the same sources.

## Records

Paths are in the authors' working copy, not in this repository.

- Stage 1: `main_submission_gap_audit.md`, `revision_evidence/gap_resolution.md`, `formalization/positive_dimension_decision.md`, `formalization/toolkit/runs/optimal_cate/report.md`
- Stage 2: `CATE_Lr_revised/revision_notes/` (in particular `mathematical_change_record.md`, `general_r_minimax.md`, `reviewer_pass_fixes.md`, `statement_mapping.md`), `formalization/toolkit/runs/cate_lr_revised/report.md`
- Stage 3: `formalization/toolkit/runs/cate_lr_nov22/report.md` and `bundle/` (the verified version of the paper is `bundle/corrected_paper/`)
- Stage 4: `formalization/verification_20261206/review.md` and `paper-changes.diff`; the draft before stage 4's result is in `CATE_Lr_revised/before_astra_2026-12-06/`
