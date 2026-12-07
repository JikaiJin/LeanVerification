# Changes to the paper from the Lean verification

This note lists the main differences between the paper as it stood before the verification work began and the current draft, and says why each was made.

- **Start:** the paper before 22 October 2026 (saved in `reviews/revision_20261022/source_before.tar.gz`).
- **Now:** `submission/` (115 pages, built 6 December 2026).

The work had three stages, and the note follows them:

| Stage | Dates | What happened |
|---|---|---|
| 1. Reading of the proofs | 22–23 October | An informal audit of every proof before formalizing. Gaps were repaired in the paper. |
| 2. Lean verification | 22 October – 4 November | Every statement was formalized and proved in Lean. Conditions that the proofs needed but the paper did not print were added, most of them about measurability, versions of densities, and the sense in which derivatives exist. |
| 3. Matching lower bounds for small radii | 5–6 December | The restriction that both nuisance-error radii be at least of order $N^{-1/2}$ was removed where possible, the example statements were tightened, and their proofs corrected. |

Result numbers are those of the current draft. Rewording, notation fixes and typo corrections are not listed.

## Summary

1. No rate in the paper turned out to be false. Every theorem keeps its rate, and the lower bound for the average treatment effect in Section 3 became stronger (stage 3).
2. Many statements now print conditions that their proofs had used without stating. Stage 1 added the mathematical ones (clipping and sample splitting in the upper bounds, positive density bounds, regularity of the target). Stage 2 added the measure-theoretic ones.
3. The lower bounds now match the upper bounds for arbitrarily small nuisance errors in Section 3 and, under a non-constancy condition, in six of the eight examples.
4. The proofs of the eight examples were rewritten or corrected so that each proves exactly the statement printed in Section 7.

---

## Stage 1: repairs after reading the proofs (22–23 October)

These changes were made before any Lean proof existed. The full list, result by result, is in `reviews/revision_20261022/change_report.md`.

**Upper bounds.**

- Theorem 3.1 (doubly robust ATE estimator) now assumes that the nuisance fits come from an independent sample and that the outcome fit is clipped to $[-G,G]$; the overlap constant is restricted to $(0,1/2)$. The proof had used these.
- Theorem 4.1 (general upper bound) imposes its score regularity after conditioning on $Z$, which covers the quantile indicator, and controls the second moments of the fitted score.

**Risk.** Both minimax risks use the same $\xi$-quantile with $\xi\in(1/2,1)$, in line with the confidence range of the lower-bound theorems.

**Framework of Section 5.**

- The domain $\mathcal H$ of the linear functional and the norm $\|\cdot\|_{\mathcal T}$ on directions were introduced. The norm replaces total variation and controls the density changes and the derivatives that the proofs need.
- The target is written as an integral over conditional slices (equation for the slice-integral representation), which allows known weights and the distribution-shift functional.
- Assumption 5.3 lets the slice maps depend on known covariate weights. Assumption 5.4 adds regularity of the second derivative of the target, which gives uniform remainder bounds. Assumption 5.5 requires the perturbations to have finite $\|\cdot\|_{\mathcal T}$-norm.
- Lemma 5.1 (anchoring to a feasible nuisance pair) has a uniform density-ratio bound and smaller anchor radii.
- Proposition 5.1 proves the invariance of the nuisance only; the curvature of the target is a separate condition, verified in each example.

**Lower bounds and examples.**

- Theorems 6.1 and 6.2: the tolerances shrink, nondegeneracy is uniform, and the confidence levels agree. The rates are unchanged.
- Every example class has explicit positive density bounds and positive derivative budgets.
- Theorem 7.2 (ATT): the target law is stated to be the covariate law of the treated.
- Theorem 7.5 (partially linear model): proved by a direct argument, which also covers radii below $N^{-1/2}$.
- Theorem 7.6 (distribution shift): the two target distributions are required to differ.
- Theorem 7.8 (EQD): the weight vanishes at both endpoints of $x_1$, which removes a boundary term that the integration by parts had dropped; the anchor density has more smoothness.

**Appendix.** The general proofs use integrated derivative weights and an identity for the second derivative of the target over a rectangle. The mixed-derivative identities require a feasible two-parameter path. The partition lemma also balances the integrated target derivatives, and its size depends on the confidence level. The two-point arguments use the correct testing probability and check both nuisance constraints under the candidate law.

---

## Stage 2: conditions added by the Lean verification (22 October – 4 November)

Lean accepted no step that depended on an unstated convention. Each condition below was needed by a Lean proof and approved before being added. The verified version (`old/corrected_paper/`, 154 pages) printed all of them in separate paragraphs; the current draft states them inside the theorems, lemmas and assumptions, as follows.

### Measurability

| Where | Condition added |
|---|---|
| Theorem A.2 (lower bound via fuzzy hypotheses) | The densities $q^{(s)}_\lambda(x)$ of the alternatives are jointly measurable in $(\lambda,x)$. Without this the mixture over $\lambda$ is not defined. |
| Lemma B.1 (bumped perturbations) | The modulating function $\psi:\mathcal Z_1\to\mathbb R$ is measurable. |
| Corollaries B.2 and B.3 | Stated for bounded measurable $\psi$; the proofs approximate $\psi$ uniformly by measurable functions with finitely many values. |
| Proposition 5.1 | The family $(h_z)$ of conditional perturbations in the definition of an interior anchor is jointly measurable. |
| Assumption 7.2 (EQD weight) | The weight $w$ is measurable. |
| Proposition on feasible directions for EQD (Appendix G) | The forward implication assumes that the density and the direction have measurable versions whose slices are smooth with jointly continuous partial derivatives. |
| Section 4, generalized regression | For each law $P$, all conditional expectations of the score given $Z$ are computed from one fixed regular conditional distribution of $W$ given $Z$. |

### Versions of densities and equalities almost everywhere

- **After Assumption 5.3.** The identities defining the nuisances hold between equivalence classes. When nuisances are evaluated pointwise along a path, one version of each density is used for all values of the path parameter and all modulations.
- **Assumption 5.5(1).** The invariance of $\gamma$ and $\alpha$ along the invariant directions is an equality in $L^2(\hat P_Z)$, not at every point.
- **Corollary B.3.** Its conclusion is an equality in $L^2(\mu_Z)$, and its radius uses the pointwise supremum of $\psi$.
- **EQD (Theorem 7.8 and its proof).** The proof fixes a version of the anchor density that satisfies its bounds at every point, and the corollary that constructs the perturbation holds for a suitably chosen version.

### The sense in which derivatives exist

- **Assumption 5.4.** The first and second derivatives of $\gamma$ and $\alpha$ are taken in $L^2(\hat P_Z)$ along directions of finite $\|\cdot\|_{\mathcal T}$-norm; the change of the first derivatives is bounded in supremum norm; the second derivative of the target is defined as a mixed partial derivative along a two-parameter path.
- **Lemma F.1 (effect of bumping).** Feasibility of the bumped perturbation is a hypothesis, and the second-order expansion behind the mixed-derivative identity is written out.
- **Corollary B.2 (new).** The identities that scale the derivatives of the nuisances by $\psi$ were part of Lemma B.1 and were proved by differentiating pointwise. They are now a separate corollary, for directions of finite norm, as equalities in $L^2(\hat P_Z)$, with a proof by approximation.
- **Theorem 7.8 (EQD).** The derivatives of candidate densities are weak derivatives with bounds almost everywhere. The slice class requires the three derivative maps to be jointly continuous. Assumption 7.3 requires the mixed derivatives of the anchor density to be continuous in $(x_1,y)$ for each fixed $x_{-1}$, and the derivative budgets to exceed the essential suprema strictly. Lean classified this theorem as *repaired*; all others as verified once the conventions were fixed.

### Other conditions

- **Theorem 3.2 (ATE lower bound).** Candidates satisfy overlap, $\kappa\le m(X)\le1-\kappa$, with a constant that may depend on the candidate. The lemma placing the alternatives in the class assumes $\epsilon_{n,m},\epsilon_{n,g}\le c$, which holds for large $n$.
- **Theorem A.2.** The integrand $(q-p)^2/p$ is read as $0$ where both densities vanish and as $+\infty$ where only $p$ vanishes.
- **Introduction.** $a_n=\Omega(b_n)$ is defined for all sufficiently large $n$. The informal theorem says that the rates are attained uniformly over the same class of distributions, under the conditions of Theorem 4.1.
- **Section 6.** The sentence saying that sequences of anchors are covered was deleted; the proofs treat a fixed anchor.
- **Theorem 7.1 (ATE example).** The overlap bounds hold for both arms. "The perturbations constructed in the appendix satisfy" became "there exist perturbations satisfying".
- **Theorem 7.5.** The partially linear model holds under each candidate law for some $\theta_0$ and $f_0$, which may vary with the law.
- **Corollary F.1 (partition).** States its nondegeneracy assumption. The lower-bound lemmas handle a zero radius explicitly.

### Used in Lean but not printed in the current draft

The verified version printed a few more conventions, which the current draft leaves to the standard reading: estimators are measurable functions of the sample; the causal conditions behind the identification of the ATE; the conditional quantile is the usual infimum; derivatives at the endpoints of $[0,1]$ are one-sided; the generalized-regression minimizer has finite expected loss. I found these by searching the draft for their wording, so a differently worded sentence may exist.

---

## Stage 3: matching lower bounds for small radii (5–6 December)

### Section 3: the average treatment effect

**Theorem 3.2 is stronger.**

| | Before | Now |
|---|---|---|
| Covariate law | known, uniform on $[0,1]^K$ | unknown, with density between $1/2$ and $2$ |
| Rate | $\epsilon_{n,m}\epsilon_{n,g} + \min\{\epsilon_{n,g}, n^{-1/2}\}$ | $\epsilon_{n,m}\epsilon_{n,g} + n^{-1/2}$ |
| Extra condition | none | $\hat g(1,x)-\hat g(0,x)$ is not almost everywhere constant |

The old rate was correct for the old class, but it did not match the upper bound of Theorem 3.1 when $\epsilon_{n,g} < n^{-1/2}$: with a known covariate law, integrating $\hat g(1,x)-\hat g(0,x)$ gives an estimate with error at most $2\epsilon_{n,g}$. The doubly robust estimator does not use the covariate law, so the class now leaves it unknown. The term $n^{-1/2}$ then comes from two alternatives that share $\hat m$ and $\hat g$ and differ only in the covariate density, so it remains even when both nuisance functions are known exactly. Theorem 3.1 now matches the lower bound for all radii.

- New Remark 3.1 keeps the old statement: if the covariate law is known to be uniform, or the fitted effect is constant, the rate is $\epsilon_{n,m}\epsilon_{n,g} + \min\{\epsilon_{n,g}, n^{-1/2}\}$, and it is attained.
- The remark on a known baseline response requires that $\hat g(1,x)$ is not almost everywhere constant.
- Appendix D has a new paragraph for the $n^{-1/2}$ term (two covariate densities $1 \pm s_n\varphi$) and a separate paragraph for the lower bound of Remark 3.1.

### Sections 5 and 6: the general lower bounds

**New notion: a nuisance-preserving parametric direction.** Assumption 5.5(4) defines the parametric direction as *nuisance-preserving* when $\gamma$ and $\alpha$ are exactly unchanged along its path.

**Theorems 6.1 and 6.2** assumed that both radii are at least $c_{\min}N^{-1/2}$. They now assume that the parametric direction is nuisance-preserving, *or else* that this lower bound on the radii holds. With a nuisance-preserving direction, both theorems hold for all radii tending to zero. Lemma F.5, which gives the $N^{-1/2}$ term, was extended in the same way.

The lower bound on the radii cannot simply be dropped: in the distribution-shift example the target is a known functional of $\gamma$, so its error is at most a constant times $\epsilon_{N,\gamma}$.

### Section 7: the examples

**The lower bound on the radii is an explicit assumption.** New Assumption 7.1 states $\epsilon_{N,\gamma}, \epsilon_{N,\alpha} \ge c_{\min}N^{-1/2}$. The paragraph of standing conventions at the start of the section was deleted, and each theorem states its own reference measure, density bounds and slice class.

**Six examples no longer need Assumption 7.1 under a non-constancy condition.** Reweighting the law of the slicing covariate $Z_1$ leaves both nuisances unchanged and moves the target, which gives a nuisance-preserving direction.

| Theorem | Example | Condition for dropping Assumption 7.1 |
|---|---|---|
| 7.1 | ATE | $g(1,x;\hat P)-g(0,x;\hat P)$ is not a.e. constant |
| 7.2 | ATT | there are no constants $a,b$ with $\pi(x;\hat P)\,g(0,x;\hat P)=a+b\,\pi(x;\hat P)$ a.e. |
| 7.3 | WAD | $x\mapsto\int_0^1 s(u)\omega(u)g(x,u;\hat P)\,du$ is not a.e. constant |
| 7.4 | APE | $x\mapsto E_{\hat P}[g\{X,\tau(D)\}-g(X,D)\mid X=x]$ is not a.e. constant |
| 7.7 | LOD | $\gamma(1,x;\hat P)-\gamma(0,x;\hat P)$ is not a.e. constant |
| 7.8 | EQD | $x_{-1}\mapsto E_{\hat P}[w(X)\,\partial_{x_1}\gamma(X)\mid X_{-1}=x_{-1}]$ is not a.e. constant |

- **Theorem 7.5 (partially linear model)** never needed Assumption 7.1 and says so.
- **Theorem 7.6 (distribution shift)** keeps Assumption 7.1. New Remark 7.2 proves that the part on $\epsilon_{N,\gamma}$ is necessary: the constant estimator $\chi(\hat P)$ has error at most $2C_F\epsilon_{N,\gamma}/b_0$.

**Hypotheses removed because they follow from the others.**

- Theorem 7.2 (ATT): the bound on the covariate density of the target law.
- Theorem 7.4 (APE): "$\tau$ is not the identity".
- Theorem 7.5: the overlap condition.
- Theorem 7.7 (LOD): the overlap condition and the $(K+1)$-nondegeneracy condition.
- Theorem 7.8 (EQD): "$\alpha$ is not zero almost surely"; the proof uses only the positive-measure condition on $\alpha\,\upsilon_\rho$.

**Other changes in the statements.** Each slice class $\mathcal M$ has explicit bounds (half the lower bound and twice the upper bound of the anchor density), and each candidate class requires its laws to be $\mathcal M$-feasible. In WAD, the score $s(u)$ is $0$ where $\omega(u)=0$. The sample size in this section is written $N$.

### Proofs of the examples (Appendix G)

A new subsection "Steps common to the examples" replaces a list of notes. It covers the reduction to the one-sample experiment, the norms and the regularity conditions, the feasibility of directions, and the covariate-reweighting direction that proves the final sentences of Theorems 7.1, 7.3, 7.4, 7.7 and 7.8.

All eight proofs were corrected to match their statements: sample size $N$, the constants of the statements, feasibility checked against the stated slice class, the regularity condition verified on the whole neighbourhood instead of at the anchor only, the parametric direction given before the conclusion, and conclusions that cite Assumption 7.1. One display in the distribution-shift proof had squared denominators that should not be squared; the sign conclusion was unaffected.

---

## What Lean has checked

- **4 November 2026.** All 42 statements of the paper (40 formal results, the informal theorem, and one companion statement on derivatives) and all eight examples were verified, with no unproved step and only Lean's three standard axioms. This was for the version that printed every convention of stage 2 as a separate paragraph (`old/corrected_paper/`).
- **5 December 2026.** The statements of the present, shorter draft were compared with the Lean statements one by one by GPT-6 Astra; after repairs, all 42 were reported as matching.
- **5–6 December 2026.** The results of stage 3 were formalized: the nuisance-preserving direction, the extended Lemma F.5, Theorems 6.1 and 6.2, Theorem 3.2 with unknown covariate law, and the six examples.
- **6 December 2026.** After the last changes to Section 7, the eight example theorems were restated in Lean to match the printed statements, as 15 theorems. The full Lean project builds, and these theorems depend only on the three standard axioms.

Not covered by Lean: the corrected proofs in Appendix G are prose and were checked by readers (GPT-6 Astra), not by Lean. Lean proves each statement by its own route.

## Records

- Stage 1: `reviews/revision_20261022/change_report.md`
- Stage 2: `formalization/FINAL_VERIFICATION.md`; the 61 recorded conditions are in `old/submission_aos_lean_matched/tools/verification_conditions.json`
- Stage 3: `formalization/checks/rootn_fix_20261205/`, `formalization/checks/lean_match_20261206/`, and `formalization/toolkit/runs/general_functional/bundle/LEAN_MATCH_20261206.md`
