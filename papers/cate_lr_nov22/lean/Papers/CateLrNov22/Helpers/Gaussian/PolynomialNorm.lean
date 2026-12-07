module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Prior.Helpers.GaussianPolynomialCoercivity

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.GaussianPolynomialCoercivity.polynomialMember
-- @node: def:gauss-poly-norm
/-- For [dimension d](hyp:d), [a bandwidth sigma](hyp:sigma) that is positive, and
[a real multivariate polynomial Q](hyp:Q), the [Gaussian polynomial norm bound](goal)
says that the squared RKHS norm of Q times the Gaussian weight is at most the sum
over Q's nonzero monomials of the squared coefficient times sigma to twice the total
degree times the product of the coordinate factorials. -/
def gaussPolyNorm (d : ℕ) (sigma : ℝ) [Fact (0 < sigma)]
    (Q : MvPolynomial (Fin d) ℝ) : Prop := -- @realizes c_\alpha(finite actual monomial coefficients of the polynomial)
  ‖Prior.GaussianPolynomialCoercivity.polynomialMember d sigma Q‖^2 ≤
    ∑ alpha ∈ Q.support, (Q.coeff alpha)^2 * sigma^(2*∑ j, alpha j) *
      ((∏ j, (alpha j).factorial : ℕ) : ℝ)

end
end Papers.CateLrNov22
