# Lean formalization — general_functional

A standalone Lake project: `Papers/GeneralFunctional/` is the Lean development of the corrected paper (471 file(s)). It depends on the public libraries listed below and on nothing else; what it uses of the author's own library is copied here.

## Build

Lean toolchain: `leanprover/lean4:v4.33.0` (`lean-toolchain`; `elan` installs it). From this directory:

```
lake exe cache get   # fetches the libraries and Mathlib's compiled files
lake build
lake env lean Check.lean   # the axioms of each result
```

`lake build` builds `Papers` and `Toolkit` (`Papers.GeneralFunctional` is the paper). There is no `lake-manifest.json`: Lake writes it on the first command, from the revisions the lakefile pins.

## Libraries it requires

- `Causalean` (Causal inference and statistics foundations (identification, estimation, semiparametrics, concentration).): `https://github.com/Jiyuan-Tan/CausalSmith` at `a7085d88d2e4b30003db7097ca374f4718da0f01`; it brings in `FoML`, `Optlib`
- `mathlib` (the Lean mathematical library): `https://github.com/leanprover-community/mathlib4` at `db584cd6d46c92f209a44c0f1c829460d327499d`
- `HamSandwich` (Odd sphere-map degree, Borsuk–Ulam and Ham–sandwich theorems (adapted Lean 4.33; canonical endpoint axiom-audited).): no public repository carries the adapted copy this was built with, so it is included in `vendor/HamSandwich/` with its licence (`vendor/HamSandwich/UPSTREAM.md`: where it comes from)
- `StatLean` (Mathematical statistics: estimation, hypothesis testing, asymptotic statistics, nonparametrics, time series (adapted Stat-Lean).): no public repository carries the adapted copy this was built with, so it is included in `vendor/StatLean/` with its licence (`vendor/StatLean/UPSTREAM.md`: where it comes from)

Verified: built against a local copy of Causalean (its commit a7085d88d2e4): 24 file(s) of it are reached, recorded by content hash in `built-against.json`. Each has the content it has at the public revision a7085d88d2e4 this bundle requires (compared in the local repository).

## The paper's results

- Theorem (Informal minimax structure-agnostic rates): `Papers.GeneralFunctional.PopulationOverview.PhysicalAttainability.SourceTheorem1PopulationLaw` (`Papers/GeneralFunctional/Helpers/SourceOverviewAttainability.lean:199`)
- Theorem 3.1: `Papers.GeneralFunctional.LateF4CausalRepair.AteUpperBoundObservedIndependentTraining` (`Papers/GeneralFunctional/SourceRegistrationCarriers.lean:334`)
- Theorem 3.2: `Papers.GeneralFunctional.OverlapLowerClassRepair.AteOnlyOverlap` (`Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3016`)
- Theorem 4.1: `Papers.GeneralFunctional.FixedSourceKernelCompatibilityDraft.upper_from_fixed_kernel_source_remainder` (`Papers/GeneralFunctional/FixedKernelSourceComponents.lean:567`)
- Lemma 5.1: `Papers.GeneralFunctional.CurrentAlignmentAuthorContext.anchoring_every_eligible_anchor` (`Papers/GeneralFunctional/AlignmentV2AuthorContext.lean:12`)
- Proposition 5.1: `Papers.GeneralFunctional.WeakerAnchorAndReferenceRepairs.MainAsmpSuffCondBoundedMarginal` (`Papers/GeneralFunctional/WeakerAnchorInvariantComponents.lean:14`)
- Theorem 6.1: `Papers.GeneralFunctional.PopulationLawMain.Physical.source_population_mixed_main_law_displayed_forχ` (`Papers/GeneralFunctional/Helpers/PopulationLawMain.lean:533`)
- Theorem 6.2: `Papers.GeneralFunctional.PopulationLawMain.Physical.source_population_general_main_law_forχ` (`Papers/GeneralFunctional/Helpers/PopulationLawMain.lean:427`)
- Theorem 7.1: `Papers.GeneralFunctional.SourceLocalModelDraft.SourceAtePinned` (`Papers/GeneralFunctional/SourceLocalModelDraft.lean:121`)
- Theorem 7.2: `Papers.GeneralFunctional.LateF4CausalRepair.SourceAttConditionalComplete` (`Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:4337`)
- Theorem 7.3: `Papers.GeneralFunctional.SourceApplicationBindingsDraft.WadPinnedWithLocalAndGlobalRates` (`Papers/GeneralFunctional/SourceApplicationBindingsDraft.lean:63`)
- Theorem 7.4: `Papers.GeneralFunctional.SourceApplicationBindingsDraft.ApePinnedFromExistentialBounds` (`Papers/GeneralFunctional/SourceApplicationBindingsDraft.lean:27`)
- Theorem 7.5: `Papers.GeneralFunctional.PlmNumerator` (`Papers/GeneralFunctional/T12.lean:51`)
- Theorem 7.6: `Papers.GeneralFunctional.Ds` (`Papers/GeneralFunctional/T13.lean:29`)
- Theorem 7.7: `Papers.GeneralFunctional.ExampleWitnessComponents.LodFromExistentialOverlap` (`Papers/GeneralFunctional/ExampleWitnessComponents.lean:125`)
- Theorem 7.8: `Papers.GeneralFunctional.SourceEqdScopeRepair.SourceEqdQuarterWeakApplication` (`Papers/GeneralFunctional/Helpers/SourceEqdScope.lean:265`)
- Theorem A.1: `Papers.GeneralFunctional.SemiParamThm` (`Papers/GeneralFunctional/T16.lean:30`)
- Theorem A.2: `Papers.GeneralFunctional.FuzzyThm` (`Papers/GeneralFunctional/T17.lean:25`)
- Theorem B.1: `Papers.GeneralFunctional.HamSandwich` (`Papers/GeneralFunctional/T18.lean:22`)
- Corollary B.1: `Papers.GeneralFunctional.CorHamSandwichImplication` (`Papers/GeneralFunctional/T19.lean:20`)
- Lemma B.1: `Papers.GeneralFunctional.PopulationLawBump.population_unified_bump_complete_law` (`Papers/GeneralFunctional/Helpers/PopulationLawBump.lean:20`)
- Corollary B.1.1: `Papers.GeneralFunctional.PopulationBumpDerivatives.population_bump_reference_derivatives_law` (`Papers/GeneralFunctional/Helpers/PopulationLawBumpDerivatives.lean:34`)
- Corollary B.3: `Papers.GeneralFunctional.PopulationLawRadius.Physical.SourceCorBumpInvarianceSelectedRadiusLaw` (`Papers/GeneralFunctional/Helpers/PopulationLawRadius.lean:210`)
- Lemma D.1: `Papers.GeneralFunctional.MixtureDistEqual` (`Papers/GeneralFunctional/Helpers/ATEAlgebra.lean:34`)
- Lemma D.2: `Papers.GeneralFunctional.OverlapLowerClassRepair.paired_closed_bounds_and_overlap_if_strict` (`Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3039`)
- Lemma D.3: `Papers.GeneralFunctional.HellingerBoundAte` (`Papers/GeneralFunctional/Helpers/ATEHellinger.lean:29`)
- Lemma D.4: `Papers.GeneralFunctional.OverlapLowerClassRepair.pairedIntrinsicSeparationOfOverlap` (`Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3155`)
- Proposition E.1: `Papers.GeneralFunctional.SourcePopulationLawDifferential.Physical.SourceCompute2ndOrderDifferentialAnchorLawGammaVersions` (`Papers/GeneralFunctional/Helpers/SourcePopulationLawDifferential.lean:180`)
- Lemma F.1: `Papers.GeneralFunctional.PopulationBumpedSlicePorts.source_bump_with_linked_arities` (`Papers/GeneralFunctional/Helpers/LinkedSliceSource.lean:239`)
- Corollary F.1: `Papers.GeneralFunctional.ProductReferenceBalanceRepair.CorHamSandwichProductReference` (`Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:804`)
- Lemma F.2: `Papers.GeneralFunctional.PopulationCase1Ports.population_case1_feasible_law_forχ` (`Papers/GeneralFunctional/Helpers/PopulationCase1Ports.lean:269`)
- Lemma F.3: `Papers.GeneralFunctional.PopulationCase1Ports.population_case1_hellinger_law` (`Papers/GeneralFunctional/Helpers/PopulationCase1Ports.lean:44`)
- Lemma F.4: `Papers.GeneralFunctional.PopulationCase1Ports.population_case1_gap_law_forχ` (`Papers/GeneralFunctional/Helpers/PopulationCase1Ports.lean:617`)
- Lemma F.5: `Papers.GeneralFunctional.PopulationParametric.population_parametric_rootn_law_forχ` (`Papers/GeneralFunctional/Helpers/PopulationParametric.lean:73`)
- Lemma F.6: `Papers.GeneralFunctional.PopulationCaseRates.population_case1_rate_law_forχ` (`Papers/GeneralFunctional/Helpers/PopulationCaseRates.lean:55`)
- Lemma F.7: `Papers.GeneralFunctional.PopulationQuadraticGap.population_quadratic_gap_law_forχ` (`Papers/GeneralFunctional/Helpers/PopulationQuadraticGap.lean:125`)
- Lemma F.8: `Papers.GeneralFunctional.PopulationCaseRates.population_case2_rate_law_forχ` (`Papers/GeneralFunctional/Helpers/PopulationCaseRates.lean:149`)
- Proposition G.1: `Papers.GeneralFunctional.EqdForwardRegularityProposal.EqdFeasiblePerturbationJointBundle` (`Papers/GeneralFunctional/EqdForwardRegularitySourceComponents.lean:338`)
- Lemma G.1: `Papers.GeneralFunctional.EqdGammaBound` (`Papers/GeneralFunctional/Helpers/EQDQuantile.lean:260`)
- Lemma G.2: `Papers.GeneralFunctional.EqdGammaX1Derivative` (`Papers/GeneralFunctional/Helpers/EQDQuantile.lean:272`)
- Lemma G.3: `Papers.GeneralFunctional.PositiveQuantileDomainComponents.source_perturbation_arbitrary_quantiles` (`Papers/GeneralFunctional/PositiveQuantileDomainComponents.lean:139`)
- Corollary G.1: `Papers.GeneralFunctional.PhysicalAffinePathComponents.SourceCorEqdAlphaInvariantPerturbationJoint` (`Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:35`)

`MATCH.md`, one directory up, sets each statement beside its declaration.

## Checking the axioms

`Check.lean` prints the axioms of each result above (`lake env lean Check.lean`, after the build): none may appear beyond `propext`, `Classical.choice` and `Quot.sound`. The source must contain no `sorry`, `admit` or `axiom`.

## What is in this directory

From the author's own library, copied here (1 module(s)): `Toolkit.Foundations.Statistics.Estimation.TwoFuzzyHypotheses`.

Imported from the required libraries: `Causalean` (7 module(s)), `HamSandwich` (1 module(s)), `Mathlib` (201 module(s)), `StatLean` (1 module(s)).

## Self-containment

Checked when this directory was written: every import of every file resolves to a file here or to a module of a required library, no path in a lakefile leaves this directory, and nothing names the machine it was built on.

