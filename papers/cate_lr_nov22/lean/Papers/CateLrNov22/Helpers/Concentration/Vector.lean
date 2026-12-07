module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Concentration.Definitions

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

-- PRIOR: Papers.CateLrNov22.Prior.vector_bernstein_iid
-- @node: lem:vector-bernstein-iid
/-- [There is a universal positive constant such that, for any nonempty independent family of measurable, integrable, mean-zero random vectors of positive dimension with directional subexponential norms bounded by a nonnegative scale, the norm of their sample mean is, with probability at least one minus any failure probability strictly between zero and one, at most the constant times the scale times the sum of the square root of the dimension plus the logarithm of two divided by the failure probability, all divided by sample size, and that same ratio without the square root](goal). -/
lemma Results.vectorBernsteinIid : ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
      (N k : ℕ) (W : Fin N → Ω → Euclid k) (A : ℝ), -- @realizes k(Euclidean dimension of the independent vectors)
      Assumptions.vectorIndependent mu W → Assumptions.vectorTails mu W A →
    ∀ delta : ℝ, 0 < delta → delta < 1 →
      ENNReal.ofReal (1-delta) ≤ mu {w |
        ‖(N : ℝ)⁻¹ • ∑ i, W i w‖ ≤ C*A*(Real.sqrt ((k+Real.log (2/delta))/N) +
          (k+Real.log (2/delta))/N)} := by
  obtain ⟨C, hC, hbound⟩ := Prior.vector_bernstein_iid
  refine ⟨C, hC, ?_⟩
  intro Ω instΩ mu instMu N k W A hindependent htails delta hdelta hdelta1
  exact hbound Ω mu N k W A
    ⟨hindependent.1, htails.1, hindependent.2.2.1, hindependent.2.2.2, htails.2⟩
    delta hdelta hdelta1

end
end Papers.CateLrNov22
