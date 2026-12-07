# Lean formalization — cate_lr_nov22

A standalone Lake project: `Papers/CateLrNov22/` is the Lean development of the corrected paper (358 file(s)). It depends on the public libraries listed below and on nothing else; what it uses of the author's own library is copied here.

## Build

Lean toolchain: `leanprover/lean4:v4.33.0` (`lean-toolchain`; `elan` installs it). From this directory:

```
lake exe cache get   # fetches the libraries and Mathlib's compiled files
lake build
lake env lean Check.lean   # the axioms of each result
```

`lake build` builds `Papers` and `Toolkit` (`Papers.CateLrNov22` is the paper). There is no `lake-manifest.json`: Lake writes it on the first command, from the revisions the lakefile pins.

## Libraries it requires

- `Causalean` (Causal inference and statistics foundations (identification, estimation, semiparametrics, concentration).): `https://github.com/Jiyuan-Tan/CausalSmith` at `a7085d88d2e4b30003db7097ca374f4718da0f01`; it brings in `FoML`, `Optlib`
- `mathlib` (the Lean mathematical library): `https://github.com/leanprover-community/mathlib4` at `db584cd6d46c92f209a44c0f1c829460d327499d`
- `StatLean` (Mathematical statistics: estimation, hypothesis testing, asymptotic statistics, nonparametrics, time series (adapted Stat-Lean).): no public repository carries the adapted copy this was built with, so it is included in `vendor/StatLean/` with its licence (`vendor/StatLean/UPSTREAM.md`: where it comes from)

Verified: built against a local copy of Causalean (its commit a7085d88d2e4): 159 file(s) of it are reached, recorded by content hash in `built-against.json`. Each has the content it has at the public revision a7085d88d2e4 this bundle requires (compared in the local repository).

## The paper's results

- Lemma 2.4: `Papers.CateLrNov22.Results.mixedBias` (`Papers/CateLrNov22/Helpers/MixedBias.lean:39`)
- Theorem 3.4: `Papers.CateLrNov22.Results.lrMinimax` (`Papers/CateLrNov22/T1.lean:34`)
- Theorem 3.5: `Papers.CateLrNov22.Results.lrRkhsUpper` (`Papers/CateLrNov22/T2.lean:35`)
- Theorem 3.6: `Papers.CateLrNov22.Results.lrRkhsLower` (`Papers/CateLrNov22/T3.lean:34`)
- Proposition 3.8: `Papers.CateLrNov22.Results.rkhsSamplingLb` (`Papers/CateLrNov22/T4.lean:36`)
- Proposition 3.9: `Papers.CateLrNov22.Results.rkhsConfidenceLb` (`Papers/CateLrNov22/T5.lean:26`)
- Theorem 3.10: `Papers.CateLrNov22.Results.lrRkhsMatchingLower` (`Papers/CateLrNov22/T6.lean:33`)
- Theorem 4.2: `Papers.CateLrNov22.Results.lrBlpMinimax` (`Papers/CateLrNov22/T7.lean:27`)
- Proposition 4.3: `Papers.CateLrNov22.Results.lrBlpUpper` (`Papers/CateLrNov22/T8.lean:27`)
- Proposition 4.4: `Papers.CateLrNov22.Results.lrBlpNuisanceLb` (`Papers/CateLrNov22/T9.lean:26`)
- Proposition 4.5: `Papers.CateLrNov22.Results.lrBlpSamplingLb` (`Papers/CateLrNov22/T10.lean:26`)
- Proposition 4.6: `Papers.CateLrNov22.Results.lrBlpComparison` (`Papers/CateLrNov22/T11.lean:25`)
- Corollary 4.7: `Papers.CateLrNov22.Results.lrBlpProduct` (`Papers/CateLrNov22/T12.lean:32`)
- Corollary 5.1: `Papers.CateLrNov22.Results.l2NuisanceLb` (`Papers/CateLrNov22/T13.lean:35`)
- Corollary 5.2: `Papers.CateLrNov22.Results.matchingRatesRkhs` (`Papers/CateLrNov22/T14.lean:34`)
- Corollary 5.3: `Papers.CateLrNov22.Results.l4Rates` (`Papers/CateLrNov22/T15.lean:34`)
- Corollary 5.4: `Papers.CateLrNov22.Results.l4Weakest` (`Papers/CateLrNov22/T16.lean:27`)
- Lemma 6.1: `Papers.CateLrNov22.Results.critSpectral` (`Papers/CateLrNov22/Helpers/Complexity/Spectral.lean:61`)
- Lemma 6.2: `Papers.CateLrNov22.Results.criticalRadii` (`Papers/CateLrNov22/Helpers/Complexity/CriticalRadii.lean:26`)
- Lemma 6.3: `Papers.CateLrNov22.Results.master` (`Papers/CateLrNov22/Helpers/Upper/Master.lean:29`)
- Lemma A.1: `Papers.CateLrNov22.Results.fanoMethod` (`Papers/CateLrNov22/Helpers/Testing/Mixture.lean:24`)
- Lemma A.2: `Papers.CateLrNov22.Results.nuisanceRadius1` (`Papers/CateLrNov22/Helpers/Lower/NuisanceMembership.lean:34`)
- Lemma A.3: `Papers.CateLrNov22.Results.lambdaAvg1` (`Papers/CateLrNov22/Helpers/Lower/SignAverage.lean:33`)
- Lemma A.4: `Papers.CateLrNov22.Results.ateCase1HellingerBound` (`Papers/CateLrNov22/Helpers/Lower/Collision.lean:33`)
- Lemma A.5: `Papers.CateLrNov22.Results.genericProductLower` (`Papers/CateLrNov22/Helpers/Lower/Product.lean:40`)
- Lemma A.6: `Papers.CateLrNov22.Results.bernoulliKl` (`Papers/CateLrNov22/Helpers/Testing/BernoulliKL.lean:191`)
- Lemma A.7: `Papers.CateLrNov22.Results.localizedRkhsPacking` (`Papers/CateLrNov22/Helpers/Testing/FlatPacking.lean:26`)
- Lemma A.8: `Papers.CateLrNov22.Results.samplingFamilies` (`Papers/CateLrNov22/Helpers/Lower/SamplingFamilies.lean:45`)
- Lemma A.9: `Papers.CateLrNov22.Results.confidenceTwoPoint` (`Papers/CateLrNov22/Helpers/Lower/Confidence.lean:43`)
- Lemma B.3: `Papers.CateLrNov22.Results.boundedEigenInterp` (`Papers/CateLrNov22/Helpers/Complexity/Interpolation.lean:25`)
- Lemma B.4: `Papers.CateLrNov22.Results.tiRkhsNorm` (`Papers/CateLrNov22/Helpers/Fourier/Norm.lean:42`)
- Proposition B.5: `Papers.CateLrNov22.Results.tiPacket` (`Papers/CateLrNov22/T17.lean:25`)
- Proposition B.7: `Papers.CateLrNov22.Results.sobolevAsPropti` (`Papers/CateLrNov22/T18.lean:25`)
- Lemma B.8: `Papers.CateLrNov22.Results.latticeCount` (`Papers/CateLrNov22/Helpers/Fourier/Lattice.lean:89`)
- Proposition B.9: `Papers.CateLrNov22.Results.sobolevCube` (`Papers/CateLrNov22/T19.lean:27`)
- Proposition B.10: `Papers.CateLrNov22.Results.periodicSobolev` (`Papers/CateLrNov22/T20.lean:26`)
- Proposition B.11: `Papers.CateLrNov22.Results.tiledPacket` (`Papers/CateLrNov22/T21.lean:27`)
- Lemma C.1: `Papers.CateLrNov22.Results.ellProperties` (`Papers/CateLrNov22/Helpers/Gaussian/Scale.lean:144`)
- Lemma C.2: `Papers.CateLrNov22.Results.gaussFeatureTail` (`Papers/CateLrNov22/Helpers/Gaussian/FeatureTail.lean:34`)
- Proposition C.3: `Papers.CateLrNov22.Results.gaussSpectrum` (`Papers/CateLrNov22/T22.lean:25`)
- Lemma C.4: `Papers.CateLrNov22.Results.weightedPoly` (`Papers/CateLrNov22/Helpers/Gaussian/Polynomial.lean:32`)
- Proposition C.5: `Papers.CateLrNov22.Results.gaussInterpolation` (`Papers/CateLrNov22/T23.lean:26`)
- Lemma C.6: `Papers.CateLrNov22.Results.fejerKernel` (`Papers/CateLrNov22/Helpers/Gaussian/Fejer.lean:101`)
- Proposition C.7: `Papers.CateLrNov22.Results.gaussianPacket` (`Papers/CateLrNov22/T24.lean:25`)
- Proposition C.8: `Papers.CateLrNov22.Results.gaussFlatFamily` (`Papers/CateLrNov22/T25.lean:31`)
- Lemma D.1: `Papers.CateLrNov22.Results.vectorBernsteinIid` (`Papers/CateLrNov22/Helpers/Concentration/Vector.lean:23`)
- Lemma D.2: `Papers.CateLrNov22.Results.localLossProcess` (`Papers/CateLrNov22/Helpers/Concentration/LocalLoss.lean:24`)
- Lemma D.3: `Papers.CateLrNov22.Results.measurability` (`Papers/CateLrNov22/Helpers/Complexity/Measurability.lean:88`)
- Lemma D.4: `Papers.CateLrNov22.Results.hypercubeProb` (`Papers/CateLrNov22/Helpers/Testing/Hypercube.lean:24`)

`MATCH.md`, one directory up, sets each statement beside its declaration.

## Checking the axioms

`Check.lean` prints the axioms of each result above (`lake env lean Check.lean`, after the build): none may appear beyond `propext`, `Classical.choice` and `Quot.sound`. The source must contain no `sorry`, `admit` or `axiom`.

## What is in this directory

From the author's own library, copied here (13 module(s)): `Toolkit.Foundations.Probability.Concentration.BousquetInequality`, `Toolkit.Foundations.Probability.Concentration.BousquetThreshold`, `Toolkit.Foundations.Probability.Concentration.CanonicalSuprema`, `Toolkit.Foundations.Probability.Concentration.EmpiricalProcess`, `Toolkit.Foundations.Probability.Concentration.EmpiricalProcessBousquet`, `Toolkit.Foundations.Probability.Concentration.EmpiricalSupremum`, `Toolkit.Foundations.Probability.Concentration.EmpiricalSupremumEntropy`, `Toolkit.Foundations.Probability.Concentration.NormalizedScore`, `Toolkit.Foundations.Probability.Concentration.ProductEntropy`, `Toolkit.Foundations.Probability.Concentration.SharpHerbst`, `Toolkit.Foundations.Probability.Concentration.SupremumSlice`, `Toolkit.Foundations.Probability.Concentration.Symmetrization`, `Toolkit.Foundations.Probability.Independence.ProductLaw`.

Imported from the required libraries: `Batteries` (1 module(s)), `Causalean` (42 module(s)), `FoML` (2 module(s)), `Mathlib` (337 module(s)), `StatLean` (16 module(s)).

## Self-containment

Checked when this directory was written: every import of every file resolves to a file here or to a module of a required library, no path in a lakefile leaves this directory, and nothing names the machine it was built on.

