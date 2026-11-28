module
public import Toolkit.Foundations.Analysis.Normed.Ellipsoid
public import Toolkit.Foundations.Analysis.Normed.HilbertBallImage
public import Toolkit.Foundations.Analysis.Normed.PolynomialNormBounds
public import Toolkit.Foundations.Analysis.SpecialFunctions.Hyperbolic
public import Toolkit.Foundations.LinearAlgebra.Matrix.QuadraticFormBounds
public import Toolkit.Foundations.Probability.Concentration.BousquetInequality
public import Toolkit.Foundations.Probability.Concentration.BousquetThreshold
public import Toolkit.Foundations.Probability.Concentration.CanonicalSuprema
public import Toolkit.Foundations.Probability.Concentration.EmpiricalProcess
public import Toolkit.Foundations.Probability.Concentration.EmpiricalProcessBousquet
public import Toolkit.Foundations.Probability.Concentration.EmpiricalSupremum
public import Toolkit.Foundations.Probability.Concentration.EmpiricalSupremumEntropy
public import Toolkit.Foundations.Probability.Concentration.FiniteBousquet
public import Toolkit.Foundations.Probability.Concentration.HilbertLocalization
public import Toolkit.Foundations.Probability.Concentration.NormalizedScore
public import Toolkit.Foundations.Probability.Concentration.ProductEntropy
public import Toolkit.Foundations.Probability.Concentration.SharpHerbst
public import Toolkit.Foundations.Probability.Concentration.SupremumSlice
public import Toolkit.Foundations.Probability.Concentration.Symmetrization
public import Toolkit.Foundations.Probability.Independence.ProductLaw
public import Toolkit.Foundations.Probability.Moments.Rademacher

/-!
# Toolkit.Foundations

Standard definitions and named results that the base libraries (Mathlib, Causalean, …) do not
provide: textbook theorems and well-known lemmas the owner's papers rely on, organised by
mathematical topic in submodules (`Toolkit.Foundations.<Topic>.*`). Definitions live next to
the results that use them. Admission test: statable in base + toolkit vocabulary, a standard or
named result (or a general fact a textbook would state), absent from the base, axiom-clean.
-/

public section
