# Structure-Agnostic Minimax Rates for CATE Estimation

This folder holds the paper *Structure-Agnostic Minimax Rates for CATE Estimation* by Jikai Jin
and Vasilis Syrgkanis together with a Lean 4 verification of its results. Every numbered
theorem, proposition, corollary and lemma of the paper, 49 statements in total, is stated in
Lean and proved there.

- `draft/` contains the LaTeX source of the paper and the compiled `main_submission.pdf`.
- `lean/` contains the Lean project.

## What the verification establishes

Each of the 49 statements has a Lean declaration whose proof is complete. The code contains no
`sorry`, and every one of these declarations depends only on the three standard axioms of Lean
with classical logic, `propext`, `Classical.choice` and `Quot.sound`. The table at the end of
this page gives the Lean declaration for each statement.

A Lean statement spells out conventions that the paper uses implicitly, such as reading an
equality between random variables as holding almost surely, or the measurability of a supremum
over a function class. Each such convention is a named definition in the namespace
`Papers.CateLrNov22.Assumptions` and appears as an explicit hypothesis of the statements that
use it.

## How the Lean code is organized

All declarations of the paper live in the namespace `Papers.CateLrNov22`, under
`lean/Papers/CateLrNov22/`.

- `T1.lean` to `T25.lean` contain the theorems, propositions and corollaries, one per file.
- `Helpers/` contains the lemmas of the paper and the definitions and assumptions that the
  statements use. `Basic.lean` contains the definitions shared by all files.
- `Prior/` contains the proofs for an earlier version of the paper. The statements of the
  current version are derived from the theorems proved there.
- `lean/Toolkit/` contains general-purpose lemmas that are independent of the paper, for
  example a Rademacher contraction inequality and a Nikol'skii inequality for polynomials.

## How to check the proofs

The project uses Lean `v4.33.0` (fixed in `lean/lean-toolchain`) and the build tool Lake. Its
dependencies are Mathlib and two public libraries of statistics, Causalean and StatLean, each
at a fixed revision listed in `lean/lakefile.toml`.

```
cd lean
lake exe cache get   # downloads the compiled Mathlib
lake build           # compiles the dependencies, Toolkit and Papers
```

A successful build means that Lean accepted every proof. To see the axioms behind a single
result, create a file in `lean/` with the two lines below and run `lake env lean` on it.

```lean
import Papers
#print axioms Papers.CateLrNov22.Results.lrMinimax
```

## Index of statements

File paths are relative to `lean/Papers/CateLrNov22/`, and declaration names are relative to
the namespace `Papers.CateLrNov22`.

| Statement in the paper | LaTeX label | Lean declaration | File |
|---|---|---|---|
| Lemma 2.4 | `lem:mixed-bias` | `Results.mixedBias` | `Helpers/MixedBias.lean` |
| Theorem 3.4 | `thm:lr-minimax` | `Results.lrMinimax` | `T1.lean` |
| Theorem 3.5 | `thm:lr-rkhs-upper` | `Results.lrRkhsUpper` | `T2.lean` |
| Theorem 3.6 | `thm:lr-rkhs-lower` | `Results.lrRkhsLower` | `T3.lean` |
| Proposition 3.8 | `prop:rkhs-sampling-lb` | `Results.rkhsSamplingLb` | `T4.lean` |
| Proposition 3.9 | `prop:rkhs-confidence-lb` | `Results.rkhsConfidenceLb` | `T5.lean` |
| Theorem 3.10 | `thm:lr-rkhs-matching-lower` | `Results.lrRkhsMatchingLower` | `T6.lean` |
| Theorem 4.2 | `thm:lr-blp-minimax` | `Results.lrBlpMinimax` | `T7.lean` |
| Proposition 4.3 | `prop:lr-blp-upper` | `Results.lrBlpUpper` | `T8.lean` |
| Proposition 4.4 | `prop:lr-blp-nuisance-lb` | `Results.lrBlpNuisanceLb` | `T9.lean` |
| Proposition 4.5 | `prop:lr-blp-sampling-lb` | `Results.lrBlpSamplingLb` | `T10.lean` |
| Proposition 4.6 | `prop:lr-blp-comparison` | `Results.lrBlpComparison` | `T11.lean` |
| Corollary 4.7 | `cor:lr-blp-product` | `Results.lrBlpProduct` | `T12.lean` |
| Corollary 5.1 | `cor:l2-nuisance-lb` | `Results.l2NuisanceLb` | `T13.lean` |
| Corollary 5.2 | `cor:matching-rates-rkhs` | `Results.matchingRatesRkhs` | `T14.lean` |
| Corollary 5.3 | `cor:l4-rates` | `Results.l4Rates` | `T15.lean` |
| Corollary 5.4 | `cor:l4-weakest` | `Results.l4Weakest` | `T16.lean` |
| Lemma 6.1 | `lem:crit-spectral` | `Results.critSpectral` | `Helpers/Complexity/Spectral.lean` |
| Lemma 6.2 | `lem:critical-radii` | `Results.criticalRadii` | `Helpers/Complexity/CriticalRadii.lean` |
| Lemma 6.3 | `lem:master` | `Results.master` | `Helpers/Upper/Master.lean` |
| Lemma A.1 | `fano-method` | `Results.fanoMethod` | `Helpers/Testing/Mixture.lean` |
| Lemma A.2 | `lemma:nuisance-radius-1` | `Results.nuisanceRadius1` | `Helpers/Lower/NuisanceMembership.lean` |
| Lemma A.3 | `prop:lambda-avg-1` | `Results.lambdaAvg1` | `Helpers/Lower/SignAverage.lean` |
| Lemma A.4 | `lemma:ate-case1-hellinger-bound` | `Results.ateCase1HellingerBound` | `Helpers/Lower/Collision.lean` |
| Lemma A.5 | `lem:generic-product-lower` | `Results.genericProductLower` | `Helpers/Lower/Product.lean` |
| Lemma A.6 | `lem:bernoulli-kl` | `Results.bernoulliKl` | `Helpers/Testing/BernoulliKL.lean` |
| Lemma A.7 | `lem:localized-rkhs-packing` | `Results.localizedRkhsPacking` | `Helpers/Testing/FlatPacking.lean` |
| Lemma A.8 | `lem:sampling-families` | `Results.samplingFamilies` | `Helpers/Lower/SamplingFamilies.lean` |
| Lemma A.9 | `lem:confidence-two-point` | `Results.confidenceTwoPoint` | `Helpers/Lower/Confidence.lean` |
| Lemma B.3 | `lem:bounded-eigen-interp` | `Results.boundedEigenInterp` | `Helpers/Complexity/Interpolation.lean` |
| Lemma B.4 | `lem:ti-rkhs-norm` | `Results.tiRkhsNorm` | `Helpers/Fourier/Norm.lean` |
| Proposition B.5 | `prop:TI-packet` | `Results.tiPacket` | `T17.lean` |
| Proposition B.7 | `prop:sobolev-as-propTI` | `Results.sobolevAsPropti` | `T18.lean` |
| Lemma B.8 | `lem:lattice-count` | `Results.latticeCount` | `Helpers/Fourier/Lattice.lean` |
| Proposition B.9 | `prop:sobolev-cube` | `Results.sobolevCube` | `T19.lean` |
| Proposition B.10 | `prop:periodic-sobolev` | `Results.periodicSobolev` | `T20.lean` |
| Proposition B.11 | `prop:tiled-packet` | `Results.tiledPacket` | `T21.lean` |
| Lemma C.1 | `lem:ell-properties` | `Results.ellProperties` | `Helpers/Gaussian/Scale.lean` |
| Lemma C.2 | `lem:gauss-feature-tail` | `Results.gaussFeatureTail` | `Helpers/Gaussian/FeatureTail.lean` |
| Proposition C.3 | `prop:gauss-spectrum` | `Results.gaussSpectrum` | `T22.lean` |
| Lemma C.4 | `lem:weighted-poly` | `Results.weightedPoly` | `Helpers/Gaussian/Polynomial.lean` |
| Proposition C.5 | `prop:gauss-interpolation` | `Results.gaussInterpolation` | `T23.lean` |
| Lemma C.6 | `lem:fejer-kernel` | `Results.fejerKernel` | `Helpers/Gaussian/Fejer.lean` |
| Proposition C.7 | `prop:gaussian-packet` | `Results.gaussianPacket` | `T24.lean` |
| Proposition C.8 | `prop:gauss-flat-family` | `Results.gaussFlatFamily` | `T25.lean` |
| Lemma D.1 | `cor:vector-bernstein-iid` | `Results.vectorBernsteinIid` | `Helpers/Concentration/Vector.lean` |
| Lemma D.2 | `lem:local-loss-process` | `Results.localLossProcess` | `Helpers/Concentration/LocalLoss.lean` |
| Lemma D.3 | `lem:measurability` | `Results.measurability` | `Helpers/Complexity/Measurability.lean` |
| Lemma D.4 | `lem:hypercube-prob` | `Results.hypercubeProb` | `Helpers/Testing/Hypercube.lean` |
