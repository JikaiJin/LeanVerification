module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.GeneralFunctional.Basic

/-!
# Nondegeneracy and signed-weight partitions

The null-zero-set condition is stronger than linear independence in an Lp
quotient. The measure and the integrable weights need not be positive or
normalized as probability laws. The signed-integral adaptation of Borsuk–Ulam
is an explicit paper-owned proof obligation.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Papers.GeneralFunctional

-- @env: S4
variable {Z : Type*} [MeasurableSpace Z]
  (μ : Measure Z) -- @realizes \mu(the given measure on the underlying space)

namespace Assumptions

-- @node: ass:nondegenerate-function-family
/-- For a [measure](hyp:μ) and a [family size](hyp:K), [the nondegenerate-family condition](goal) asserts the existence of that many bounded measurable real functions whose every nonzero linear combination has a zero set of measure zero.

`sections/main/structure-agnostic-general.tex:181–189`.
@realizes f_k(existential bounded measurable functions with null zero sets)
@realizes \mathcal Z(the arbitrary underlying measurable type Z) -/
def NondegenerateFunctionFamily (K : ℕ) : Prop :=
  ∃ f : Fin K → Z → ℝ,
    (∀ k, Measurable (f k) ∧ ∃ C : ℝ, ∀ z, |f k z| ≤ C) ∧
    ∀ a : Fin K → ℝ, a ≠ 0 →
      μ {z | ∑ k, a k * f k z = 0} = 0

end Assumptions

namespace Definitions

-- @node: def:nondegenerate
/-- For a [measure](hyp:μ) and an [order](hyp:K), [nondegeneracy of the measure space](goal) packages a bounded measurable family of that size such that every nonzero coefficient combination has a null zero set. The condition imposes no probability normalization on the measure. -/
structure Nondegenerate (K : ℕ) : Prop where
  family : Assumptions.NondegenerateFunctionFamily μ K

end Definitions

namespace Assumptions

-- @node: ass:cond-space-nontrivial
/-- For the [slicing measure](hyp:μ), [the fixed nondegeneracy condition](goal) requires a bounded measurable family of order ten whose every nonzero linear combination has a null zero set. -/
def CondSpaceNontrivial : Prop :=
  Definitions.Nondegenerate μ Definitions.NondegeneracyIndex

-- @node: ass:ham-sandwich-function-family
/-- For a [measure](hyp:μ), a [weight count](hyp:q), and a [family of one more real function](hyp:f), [the function-family condition for signed-weight bisection](goal) requires boundedness and measurability of every function and a null zero set for every nonzero linear combination.

`sections/appendix/sec_technical_lemmas.tex:8–28`.
@realizes f_0(the first given bounded measurable function)
@realizes f_1(the next function when the weight count is positive)
@realizes \lambda(all nonzero real coefficient vectors in the nullity condition) -/
def HamSandwichFunctionFamily (q : ℕ) (f : Fin (q + 1) → Z → ℝ) : Prop :=
  (∀ k, Measurable (f k) ∧ ∃ C : ℝ, ∀ z, |f k z| ≤ C) ∧
  ∀ a : Fin (q + 1) → ℝ, a ≠ 0 →
    μ {z | ∑ k, a k * f k z = 0} = 0

/-- For a [measure](hyp:μ), a [weight count](hyp:q), and a [real function family of size one larger](hyp:f), [the zero-set condition](goal) says that every nonzero coefficient vector gives a linear combination whose zero set has measure zero. Measurability and boundedness are separate conditions on the family. -/
-- @node: ass:pin-99
def NewPin66 (q : ℕ) (f : Fin (q + 1) → Z → ℝ) : Prop :=
  ∀ a : Fin (q + 1) → ℝ, a ≠ 0 → μ {z | ∑ k, a k * f k z = 0} = 0

-- @node: ass:ham-sandwich-integrable-weights
/-- For a [measure](hyp:μ), a [weight count](hyp:q), and a [real weight family](hyp:w), [integrability of the signed weights](goal) requires every weight to be integrable. The weights may have either sign.

Signed weights in `sections/appendix/sec_technical_lemmas.tex:8–28`.
@realizes w_j(the given real integrable weights, with no sign restriction) -/
def HamSandwichIntegrableWeights (q : ℕ) (w : Fin q → Z → ℝ) : Prop :=
  ∀ j, Integrable (w j) μ

-- @node: ass:iterated-partition-integer
/-- For a [natural partition exponent](hyp:m), [the iteration condition](goal) requires the exponent to be strictly positive. -/
def IteratedPartitionInteger (m : ℕ) : Prop := 0 < m

-- @node: ass:ham-sandwich-weight-count
/-- For [training and target reference measures](hyp:μO,μV), a [slicing measure](hyp:μ), [three family sizes](hyp:L,K,J), and [training, target and slicing weight families](hyp:training,target,slicing), [the combined weight-count condition](goal) requires integrability of each family under its corresponding measure and a total of at most nine weights. -/
def HamSandwichWeightCount {O V : Type*} [MeasurableSpace O] [MeasurableSpace V]
    (μO : Measure O) (μV : Measure V) (L K J : ℕ)
    (training : Fin L → O → ℝ) (target : Fin K → V → ℝ)
    (slicing : Fin J → Z → ℝ) : Prop :=
  (∀ i, Integrable (training i) μO) ∧
  (∀ i, Integrable (target i) μV) ∧
  (∀ i, Integrable (slicing i) μ) ∧ L + K + J ≤ 9

end Assumptions

namespace Definitions

-- @node: def:ham-sandwich-cell-count
/-- For a [natural exponent](hyp:r) satisfying [positivity](hyp:_hr), [the partition cell count](goal) is two raised to that exponent.

`sections/appendix/sec_main_proof.tex:289–296`.
@realizes M(the number 2^r of cells)
@realizes r(the positive natural partition exponent) -/
def HamSandwichCellCount (r : ℕ) (_hr : 0 < r) : ℕ := 2 ^ r

end Definitions

/-- The [real function family](hyp:f), [coefficient vector](hyp:a), and [evaluation point](hyp:z) determine [the coefficient combination](goal) by summing each coefficient times its corresponding function value. -/
def coefficientFunction {q : ℕ} (f : Fin (q + 1) → Z → ℝ)
    (a : Fin (q + 1) → ℝ) (z : Z) : ℝ :=
  ∑ k, a k * f k z

/-- For a [measure](hyp:μ), a [real function family](hyp:f), [signed weights](hyp:w), and a [coefficient vector on the unit sphere](hyp:a), [the signed integral vector](goal) has one coordinate per weight. Each coordinate integrates that weight times the real sign of the coefficient combination.

@realizes \Phi(the actual signed-weight integral map on the coefficient sphere) -/
noncomputable def signedIntegralMap {q : ℕ}
    (f : Fin (q + 1) → Z → ℝ) (w : Fin q → Z → ℝ)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun j => ∫ z, Real.sign (coefficientFunction f a.val z) * w j z ∂μ)

end Papers.GeneralFunctional
