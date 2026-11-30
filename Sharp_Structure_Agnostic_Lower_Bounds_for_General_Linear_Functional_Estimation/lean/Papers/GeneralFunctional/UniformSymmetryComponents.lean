module
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Tactic.Linarith

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.UniformSymmetryComponents
variable {A : Type*} [Fintype A] [Nonempty A]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- [A permutation of a finite uniform parameter space preserves the integral](goal).

In notation: `∫ (a : A), f (e a) ∂(PMF.uniformOfFintype A).toMeasure = ∫ (a : A), f a ∂(PMF.uniformOfFintype A).toMeasure`. -/
lemma uniform_integral_equiv (e : A ≃ A) (f : A → ℝ) :
    (∫ a, f (e a) ∂(PMF.uniformOfFintype A).toMeasure) =
      ∫ a, f a ∂(PMF.uniformOfFintype A).toMeasure := by
  classical
  simp only [PMF.integral_eq_sum, PMF.uniformOfFintype_apply, smul_eq_mul]
  exact e.sum_comp (fun a => ((Fintype.card A : ℝ≥0∞)⁻¹).toReal * f a)

/-- Assume [the quantified identities and implications `∀ a, f a + f (e a) = 2 * c`](hyp:h). Then [A pointwise central symmetry gives its center as the finite uniform mean](goal).

The conclusion in notation is `∫ (a : A), f a ∂(PMF.uniformOfFintype A).toMeasure = c`. -/
theorem uniform_integral_of_central_symmetry (e : A ≃ A) (f : A → ℝ) (c : ℝ)
    (h : ∀ a, f a + f (e a) = 2 * c) :
    (∫ a, f a ∂(PMF.uniformOfFintype A).toMeasure) = c := by
  have hadd : (∫ a, f a + f (e a) ∂(PMF.uniformOfFintype A).toMeasure) =
      (∫ a, f a ∂(PMF.uniformOfFintype A).toMeasure) +
        ∫ a, f (e a) ∂(PMF.uniformOfFintype A).toMeasure := by
    simp only [PMF.integral_eq_sum, smul_add, Finset.sum_add_distrib]
  have hc : (∫ a, f a + f (e a) ∂(PMF.uniformOfFintype A).toMeasure) = 2 * c := by
    simp_rw [h]
    simp
  rw [uniform_integral_equiv e f] at hadd
  linarith

end Papers.GeneralFunctional.UniformSymmetryComponents
