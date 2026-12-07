module
public import Papers.CateLrNov22.Prior.Helpers.Features
public import StatLean.ConcentrationInequalities.Orlicz.Bernstein
public import Papers.CateLrNov22.Prior.Helpers.VectorBernsteinProof

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped BigOperators ENNReal
/-- [There is a universal positive constant C such that, for any positive number N of
independent, measurable, integrable, mean-zero k-dimensional vectors whose projections
in every unit direction have sub-exponential norm at most a nonnegative A, their
average has Euclidean norm at most C A times the sum of the square root of
(k + log(2/δ))/N and (k + log(2/δ))/N, with probability at least 1 − δ for every
δ strictly between zero and one](goal). -/
lemma vector_bernstein_iid : ∃ C : ℝ, 0 < C ∧
    ∀ (Omega : Type) [MeasurableSpace Omega] (mu : Measure Omega) [IsProbabilityMeasure mu]
      (N k : ℕ) (W : Fin N → Omega → Euclid k) (A : ℝ),
      assumption_vector_bernstein_iid mu W A →
    ∀ delta : ℝ, 0 < delta → delta < 1 →
    ENNReal.ofReal (1-delta) ≤ mu {w |
      ‖(N : ℝ)⁻¹ • ∑ i, W i w‖ ≤ C*A*(Real.sqrt ((k+Real.log (2/delta))/N) +
        (k+Real.log (2/delta))/N)}  := by
  refine ⟨32, by norm_num, ?_⟩
  intro Omega instOmega mu instMu N k W A h delta hdelta hdelta1
  obtain ⟨hN, hA, hW, hindep, hnorm⟩ := h
  have h := VectorBernstein.vector_bernstein_bound W mu (by omega)
    (fun i => (hW i).1) hindep (fun i => (hW i).2.1)
    (fun i => (hW i).2.2) A delta hA hdelta hdelta1 hnorm
  simpa only [ENNReal.ofReal_sub 1 hdelta.le, ENNReal.ofReal_one]
    using h
end Papers.CateLrNov22.Prior
