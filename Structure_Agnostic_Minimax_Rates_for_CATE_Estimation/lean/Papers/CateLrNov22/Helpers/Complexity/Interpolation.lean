module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.PolynomialInterpolation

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

-- PRIOR: Papers.CateLrNov22.Prior.bounded_eigen_interp
-- @node: lem:bounded-eigen-interp
/-- [There is a positive constant depending only on the capacity exponent, capacity constant, and eigenfunction bound, such that, for every RKHS on a cube satisfying the kernel setup, capacity condition, and uniform Mercer eigenfunction bound, each function's essential supremum is bounded by that constant times its RKHS norm to the capacity exponent times its population L2 norm to one minus that exponent](goal). -/
lemma Results.boundedEigenInterp (p Cl Bphi : ℝ) : ∃ Ci : ℝ, 0 < Ci ∧
    ∀ (d : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hk : Assumptions.rkhsSetup H)
      (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data}),
      Assumptions.capacityCond data.1.1 p Cl →
      Assumptions.boundedEigenfunctions (cubeMeasure d) data.1 Bphi →
      Assumptions.lInfty (cubeMeasure d) H p Ci := by
  obtain ⟨Ci, hCi, hinterp⟩ := Prior.bounded_eigen_interp p Cl Bphi
  refine ⟨Ci, hCi, ?_⟩
  intro d H _ _ _ _ hk data hcap hbound
  exact hinterp (Cube d) H (cubeMeasure d) data.1 data.2 hcap hbound
    data.2.2.2.2.2.2.1

end
end Papers.CateLrNov22
