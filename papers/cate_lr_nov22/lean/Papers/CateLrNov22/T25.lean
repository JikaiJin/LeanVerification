module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Gaussian.Definitions
public import Papers.CateLrNov22.Helpers.Localization
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.GaussianFlatNative

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

variable (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)

include hd hsigma

-- PRIOR: Papers.CateLrNov22.Prior.gauss_flat_family
-- @node: prop:gauss-flat-family
/-- In positive dimension, with positive Gaussian bandwidth, [there are a separation constant at least two, a sufficiently large order threshold, and positive constants such that every order above the threshold yields a Gaussian RKHS flat family indexed by a tensor grid with floor of order divided by the separation constant points per coordinate, at least the order divided by twice that constant raised to the dimension members, uniform L² comparison and essential-supremum bounds, and positive Hilbert energy whose product with family size is at most the exponential of a constant times the order times log of e plus the order](goal). -/
theorem Results.gaussFlatFamily  :
    ∃ A1 : ℝ, 2 ≤ A1 ∧ ∃ m0 : ℕ, (max 7 (2*A1) ≤ m0) ∧ -- @realizes A_1(fixed separation constant at least two)
    ∃ cR CR Gamma C : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < C ∧
    ∀ m : ℕ, m0 ≤ m →
      let J1 := ⌊(m : ℝ)/A1⌋₊ -- @realizes J_1(floor of degree divided by the fixed separation constant)
      let J := J1^d
      ((m : ℝ)/(2*A1))^d ≤ J ∧
      ∃ psi : Fin J → GaussianH d sigma, ∃ Lambda : ℝ, 0 < Lambda ∧ -- @realizes \psi_{\mathbf k}(actual Gaussian RKHS family indexed by the finite tensor grid) -- @realizes \Lambda_m(positive Hilbert energy bound of the family at that degree)
        Assumptions.pin15 (cubeMeasure d) ⊤ J psi cR CR Gamma Lambda ∧
        (J : ℝ)*Lambda ≤ Real.exp (C*m*Real.log (Real.exp 1+m)) := by
  simpa only [Assumptions.pin15] using
    (Prior.gaussian_flat_family_native d hd sigma hsigma)

end
end Papers.CateLrNov22
