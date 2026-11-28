module
public import Papers.CateLrNov22.Prior.Helpers.GaussianFlatNative

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section
variable (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)
include hd hsigma

/-- In positive dimension, with positive Gaussian bandwidth,
if [Gaussian feature truncations converge in RKHS norm](hyp:hconv), then
[there are a separation constant A at least two, an integer threshold at least
the larger of seven and twice A, and uniform positive comparison constants such
that every integer cutoff m above the threshold admits a flat family of Gaussian
RKHS functions with J equal to the d-th power of the integer part of m/A,
J at least (m/(2A)) to the power d, and a positive squared native norm budget Λ
satisfying JΛ at most exp(C m log(e + m))](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
theorem gauss_flat_family (hconv : assumption_pin_22 d sigma) :
    ∃ A1 : ℝ, 2 ≤ A1 ∧ ∃ m0 : ℕ, (max 7 (2*A1) ≤ m0) ∧
    ∃ cR CR Gamma C : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < C ∧
    ∀ m : ℕ, m0 ≤ m →
      let J1 := ⌊(m : ℝ)/A1⌋₊
      let J := J1^d
      ((m : ℝ)/(2*A1))^d ≤ J ∧
      ∃ psi : Fin J → GaussianH d sigma, ∃ Lambda : ℝ, 0 < Lambda ∧
        flat_family (cubeMeasure d) ⊤ J psi cR CR Gamma Lambda ∧
        (J : ℝ)*Lambda ≤ Real.exp (C*m*Real.log (Real.exp 1+m)) := by
  exact gaussian_flat_family_native d hd sigma hsigma

end
end Papers.CateLrNov22.Prior
