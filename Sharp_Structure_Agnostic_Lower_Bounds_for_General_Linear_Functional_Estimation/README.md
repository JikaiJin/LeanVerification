# Sharp Structure-Agnostic Lower Bounds for General Linear Functional Estimation

This folder holds the paper *Sharp Structure-Agnostic Lower Bounds for General Linear Functional
Estimation* by Jikai Jin and Vasilis Syrgkanis together with a Lean 4 verification of its
results.

- `draft/` contains the LaTeX source of the current draft of the paper and the compiled
  `main_arxiv.pdf`.
- `lean/` contains the Lean project.

## Two versions of the paper

The Lean project was written for an earlier version of the paper, called the *verified version*
below. It is kept in the history of this repository:
[`draft/` at commit `15170b7`](https://github.com/JikaiJin/LeanVerification/tree/15170b733cc58aa3ece161bb242e5297049457f0/Sharp_Structure_Agnostic_Lower_Bounds_for_General_Linear_Functional_Estimation/draft).
Every numbered theorem, proposition, corollary and lemma of the verified version, 42 statements
in total, is stated in Lean and proved there. These include its eight examples (Theorems 7.1 to
7.8) and its informal overview, Theorem 2.1.

The current draft in `draft/` is a later rewrite of the whole paper. Its sections, numbering and
notation differ from the verified version, and its theorems, assumptions and proofs are not word
for word those that were checked in Lean. A statement of the current draft that keeps the LaTeX
label of a verified statement is the rewritten form of that statement; the Lean declaration
proves the statement as the verified version prints it. The index at the end of this page gives
both numbers for each statement.

## What the verification establishes

Each of the 42 statements of the verified version has a Lean declaration whose proof is
complete. The code contains no `sorry`, and every one of these declarations depends only on the three standard axioms of Lean
with classical logic, `propext`, `Classical.choice` and `Quot.sound`. The table at the end of
this page gives the Lean declaration for each statement.

A Lean statement spells out conventions that the paper otherwise leaves implicit, such as the
norm in which a nuisance error is measured, the version of a conditional distribution that is
used, or the meaning of a symbol that is used in several sections. The verified version states
these conventions in remarks, so that each of its printed statements says what its Lean
counterpart proves. The current draft does not print all of these remarks.

## How the Lean code is organized

All declarations of the paper live in the namespace `Papers.GeneralFunctional`, under
`lean/Papers/GeneralFunctional/`. The file `GeneralFunctional.lean` imports every file of the
verification, and the index at the end of this page gives the file that contains each
statement. Supporting definitions and lemmas are in the same folder and its subfolder
`Helpers/`.

- `lean/Toolkit/` contains a general-purpose result that is independent of the paper, the
  minimax lower bound via two fuzzy hypotheses (Tsybakov, *Introduction to Nonparametric
  Estimation*, Theorem 2.15).
- `lean/third_party/HamSandwich/` contains the Lean library
  [HamSandwich](https://github.com/akopjan/HamSandwich), which proves the Borsuk–Ulam and ham
  sandwich theorems and is distributed under the Apache 2.0 license. The proof of the ham sandwich theorem (Theorem B.1 of the verified version, Lemma B.1 of the
  current draft) uses it. The
  copy here is adapted to the Lean and Mathlib versions of this project; `UPSTREAM.md` in that
  folder describes the changes, none of which weakens a hypothesis or conclusion of a theorem.

## How to check the proofs

The project uses Lean `v4.33.0` (fixed in `lean/lean-toolchain`) and the build tool Lake. Its
dependencies are Mathlib, two public libraries of statistics, Causalean and StatLean, and the
HamSandwich library above. Each external dependency is at a fixed revision listed in
`lean/lakefile.toml`.

```
cd lean
lake exe cache get   # downloads the compiled Mathlib
lake build           # compiles the dependencies, Toolkit and Papers
```

A successful build means that Lean accepted every proof. To see the axioms behind a single
result, create a file in `lean/` with the two lines below and run `lake env lean` on it.

```lean
import Papers
#print axioms Papers.GeneralFunctional.SemiParamThm
```

## Index of statements

File paths are relative to `lean/Papers/GeneralFunctional/`, and declaration names are relative
to the namespace `Papers.GeneralFunctional`. The first column gives the number of the statement
in the verified version and the second its number in the current draft. A dash in the second
column means that the current draft has no numbered statement with that label. Theorem 2.1 of the
verified version has no LaTeX label, and the current draft has no informal overview theorem.

| Verified version | Current draft | LaTeX label | Lean declaration | File |
|---|---|---|---|---|
| Theorem 2.1 | — | — | `PopulationOverview.PhysicalAttainability.SourceTheorem1PopulationLaw` | `Helpers/SourceOverviewAttainability.lean` |
| Theorem 3.1 | Theorem 2.1 | `thm:ate-upper-bound` | `LateF4CausalRepair.AteUpperBoundObservedIndependentTraining` | `SourceRegistrationCarriers.lean` |
| Theorem 3.2 | Theorem 2.2 | `thm:ate-only` | `OverlapLowerClassRepair.AteOnlyOverlap` | `AlignmentV2NaturalOverviewComponents.lean` |
| Theorem 4.1 | Theorem 3.1 | `thm:upper-bound-general` | `FixedSourceKernelCompatibilityDraft.upper_from_fixed_kernel_source_remainder` | `FixedKernelSourceComponents.lean` |
| Lemma 5.1 | Lemma 4.1 | `lemma:anchoring` | `CurrentAlignmentAuthorContext.anchoring_every_eligible_anchor` | `AlignmentV2AuthorContext.lean` |
| Proposition 5.1 | Proposition F.2 | `prop:main-asmp-suff-cond` | `WeakerAnchorAndReferenceRepairs.MainAsmpSuffCondBoundedMarginal` | `WeakerAnchorInvariantComponents.lean` |
| Theorem 6.1 | Theorem 5.1 | `thm:main-mixed-bias` | `PopulationLawMain.Physical.source_population_mixed_main_law_displayed_forχ` | `Helpers/PopulationLawMain.lean` |
| Theorem 6.2 | Theorem 5.2 | `thm:main` | `PopulationLawMain.Physical.source_population_general_main_law_forχ` | `Helpers/PopulationLawMain.lean` |
| Theorem 7.1 | Theorem 6.2 | `thm:ate` | `SourceLocalModelDraft.SourceAtePinned` | `SourceLocalModelDraft.lean` |
| Theorem 7.2 | Theorem 6.3 | `thm:att` | `LateF4CausalRepair.SourceAttConditionalComplete` | `AlignmentV2NaturalOverviewComponents.lean` |
| Theorem 7.3 | Theorem 6.4 | `thm:wad` | `SourceApplicationBindingsDraft.WadPinnedWithLocalAndGlobalRates` | `SourceApplicationBindingsDraft.lean` |
| Theorem 7.4 | Theorem 6.5 | `thm:ape` | `SourceApplicationBindingsDraft.ApePinnedFromExistentialBounds` | `SourceApplicationBindingsDraft.lean` |
| Theorem 7.5 | Theorem 6.9 | `thm:plm-numerator` | `PlmNumerator` | `T12.lean` |
| Theorem 7.6 | Theorem 6.6 | `thm:ds` | `Ds` | `T13.lean` |
| Theorem 7.7 | Theorem 6.7 | `thm:lod` | `ExampleWitnessComponents.LodFromExistentialOverlap` | `ExampleWitnessComponents.lean` |
| Theorem 7.8 | Theorem 6.8 | `thm:eqd` | `SourceEqdScopeRepair.SourceEqdQuarterWeakApplication` | `Helpers/SourceEqdScope.lean` |
| Theorem A.1 | Theorem A.1 | `thm:semi-param-thm` | `SemiParamThm` | `T16.lean` |
| Theorem A.2 | Theorem A.2 | `fuzzy-thm` | `FuzzyThm` | `T17.lean` |
| Theorem B.1 | Lemma B.1 | `thm:ham-sandwich` | `HamSandwich` | `T18.lean` |
| Corollary B.1 | Corollary B.2 | `cor:ham-sandwich-implication` | `CorHamSandwichImplication` | `T19.lean` |
| Lemma B.1 | — | `lemma:bump-derivative` | `PopulationLawBump.population_unified_bump_complete_law` | `Helpers/PopulationLawBump.lean` |
| Corollary B.2 | — | `lem:cor-fix-2bba4a01` | `PopulationBumpDerivatives.population_bump_reference_derivatives_law` | `Helpers/PopulationLawBumpDerivatives.lean` |
| Corollary B.3 | — | `cor:bump-invariance` | `PopulationLawRadius.Physical.SourceCorBumpInvarianceSelectedRadiusLaw` | `Helpers/PopulationLawRadius.lean` |
| Lemma D.1 | — | `lemma:mixture-dist-equal` | `MixtureDistEqual` | `Helpers/ATEAlgebra.lean` |
| Lemma D.2 | Lemma D.2 | `lemma:inside-uncertainty-set` | `OverlapLowerClassRepair.paired_closed_bounds_and_overlap_if_strict` | `AlignmentV2NaturalOverviewComponents.lean` |
| Lemma D.3 | Lemma D.3 | `lemma:hellinger-bound-ate` | `HellingerBoundAte` | `Helpers/ATEHellinger.lean` |
| Lemma D.4 | — | `lemma:ate-separation` | `OverlapLowerClassRepair.pairedIntrinsicSeparationOfOverlap` | `AlignmentV2NaturalOverviewComponents.lean` |
| Proposition E.1 | — | `prop:compute-2nd-order-differential` | `SourcePopulationLawDifferential.Physical.SourceCompute2ndOrderDifferentialAnchorLawGammaVersions` | `Helpers/SourcePopulationLawDifferential.lean` |
| Lemma F.1 | Lemma G.1 | `lemma:bumped-slice` | `PopulationBumpedSlicePorts.source_bump_with_linked_arities` | `Helpers/LinkedSliceSource.lean` |
| Corollary F.1 | Lemma G.2 | `cor:ham-sandwich` | `ProductReferenceBalanceRepair.CorHamSandwichProductReference` | `AlignmentV2SupportComponents.lean` |
| Lemma F.2 | — | `lemma:case1-bump-perturbations-feasible` | `PopulationCase1Ports.population_case1_feasible_law_forχ` | `Helpers/PopulationCase1Ports.lean` |
| Lemma F.3 | Lemma G.3 | `lemma:case1-hellinger-bound` | `PopulationCase1Ports.population_case1_hellinger_law` | `Helpers/PopulationCase1Ports.lean` |
| Lemma F.4 | — | `lemma:case1-functional-value-gap` | `PopulationCase1Ports.population_case1_gap_law_forχ` | `Helpers/PopulationCase1Ports.lean` |
| Lemma F.5 | Lemma G.4 | `lemma:parametric-rootn` | `PopulationParametric.population_parametric_rootn_law_forχ` | `Helpers/PopulationParametric.lean` |
| Lemma F.6 | Lemma G.5 | `lemma:case1-asymptotic-separation` | `PopulationCaseRates.population_case1_rate_law_forχ` | `Helpers/PopulationCaseRates.lean` |
| Lemma F.7 | — | `lemma:case2-quadratic-gap` | `PopulationQuadraticGap.population_quadratic_gap_law_forχ` | `Helpers/PopulationQuadraticGap.lean` |
| Lemma F.8 | Lemma G.6 | `lemma:case2-asymptotic-separation` | `PopulationCaseRates.population_case2_rate_law_forχ` | `Helpers/PopulationCaseRates.lean` |
| Proposition G.1 | — | `prop:eqd-feasible-perturbation` | `EqdForwardRegularityProposal.EqdFeasiblePerturbationJointBundle` | `EqdForwardRegularitySourceComponents.lean` |
| Lemma G.1 | — | `lem:eqd-gamma-bound` | `EqdGammaBound` | `Helpers/EQDQuantile.lean` |
| Lemma G.2 | Lemma H.5 | `lem:eqd-gamma-x1-derivative` | `EqdGammaX1Derivative` | `Helpers/EQDQuantile.lean` |
| Lemma G.3 | Lemma H.6 | `lem:alpha-invariant-perturbation` | `PositiveQuantileDomainComponents.source_perturbation_arbitrary_quantiles` | `PositiveQuantileDomainComponents.lean` |
| Corollary G.1 | Lemma H.7 | `cor:eqd-alpha-invariant-perturbation` | `PhysicalAffinePathComponents.SourceCorEqdAlphaInvariantPerturbationJoint` | `AlignmentV2SupportComponents.lean` |

The following statements of the current draft carry labels that do not occur in the verified
version, so the index lists no Lean declaration for them:

- Corollary 5.3 (`cor:uncertainty-set`)
- Corollary 5.4 (`cor:minimax-rate`)
- Corollary A.3 (`cor:fuzzy-quantile`)
- Proposition D.1 (`prop:ate-known-baseline`)
- Lemma H.1 (`lem:ex-smooth`)
- Lemma H.2 (`lem:ex-composite`)
- Lemma H.3 (`lem:ex-feasible`)
- Lemma H.4 (`lem:ex-binary`)
- Lemma H.8 (`lemma:plm-alternatives`)
