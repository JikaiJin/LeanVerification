module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic
@[expose] public section

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.CateLrNov22.Prior.NativeFourier.EuclideanMeasureScaling
/-- For [a nonnegative, possibly infinite-valued function f on d-dimensional
Euclidean space](hyp:f), if [the scale a is positive](hyp:ha), then [the Lebesgue
integral of f evaluated at x divided by a equals a to the power d times the
integral of f](goal), allowing infinite integral values. -/
lemma lintegral_inv_smul {d : ℕ} (f : Euclid d → ℝ≥0∞) (a : ℝ) (ha : 0 < a) :
    (∫⁻ x, f (a⁻¹ • x))=ENNReal.ofReal (a^d)*(∫⁻ x, f x) := by
  let e : Euclid d ≃ᵐ Euclid d :=
    (Homeomorph.smul (Units.mk0 a⁻¹ (inv_ne_zero (ne_of_gt ha)))).toMeasurableEquiv
  calc
    _ = ∫⁻ x, f x ∂(volume : Measure (Euclid d)).map (fun x => a⁻¹ • x) :=
      (lintegral_map_equiv (μ:=volume) f e).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul _ (inv_ne_zero (ne_of_gt ha)),lintegral_smul_measure]
      simp only [finrank_euclideanSpace_fin,inv_pow,inv_inv,abs_of_pos (pow_pos ha d),smul_eq_mul]
end Papers.CateLrNov22.Prior.NativeFourier.EuclideanMeasureScaling
