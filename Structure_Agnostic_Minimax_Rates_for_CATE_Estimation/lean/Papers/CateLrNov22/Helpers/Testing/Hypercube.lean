module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Testing
public import Papers.CateLrNov22.Prior.Helpers.HypercubeProbability

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.hypercube_prob
-- @node: lem:hypercube-prob
/-- Suppose [every vertex law is a probability law](hyp:hlaws), [b is positive and target distances are at least b times the square root of Hamming distance](hyp:hsep), and [the hypercube has positive dimension, gamma is strictly between zero and one half, and neighboring laws have total variation at most one quarter of one minus twice gamma](hyp:hneighbor). Then [with epsilon equal to one quarter of one minus twice gamma, a equal to one eighth of one minus twice gamma, and p equal to the ratio of one half of one minus epsilon minus a to one minus a, p exceeds gamma and every measurable estimator has supremum vertex probability at least p of error at least one half of b times the square root of the product of a and the dimension](goal). -/
lemma Results.hypercubeProb {Z T : Type*} [MeasurableSpace Z] [MeasurableSpace T]
    [MetricSpace T] [BorelSpace T] {J : ℕ} (P : (Fin J → Bool) → Measure Z) (hlaws : Assumptions.hypercubeLaws P) -- @realizes P_\omega(whole-sample vertex probability laws without an iid restriction)
    (target : (Fin J → Bool) → T) (b gamma : ℝ) -- @realizes \omega(Bool vertices interpreted as real sign vectors) -- @realizes t_\omega(metric target point associated with each vertex law)
    (hsep : Assumptions.hypercubeSeparation target b) -- @realizes \omega'(second vertex universally quantified by the full metric separation atom)
    (hneighbor : Assumptions.hypercubeTv P gamma)
     :
    let epsilonGamma := (1-2*gamma)/4 -- @realizes \tau_\gamma(the exact threshold one minus twice gamma divided by four)
    let aGamma := (1-2*gamma)/8 -- @realizes a_\gamma(the exact Hamming fraction one minus twice gamma divided by eight)
    let pGamma := ((1-epsilonGamma)/2-aGamma)/(1-aGamma)
    gamma < pGamma ∧ ∀ T_hat : Z → T, Measurable T_hat → -- @realizes \hat t(arbitrary measurable metric-valued estimator)
      ENNReal.ofReal pGamma ≤ ⨆ omega, P omega {s |
        b/2*Real.sqrt (aGamma*J) ≤ dist (T_hat s) (target omega)} := by
  exact Prior.hypercube_prob P target b gamma hsep hneighbor
    (fun omega omega' => ⟨hlaws omega, hlaws omega'⟩)

end
end Papers.CateLrNov22
