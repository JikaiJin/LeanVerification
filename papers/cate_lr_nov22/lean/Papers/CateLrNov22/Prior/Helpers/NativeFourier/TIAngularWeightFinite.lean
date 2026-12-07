module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.TIAngularSchwartz
public import Mathlib.Tactic
@[expose] public section

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.CateLrNov22.Prior.NativeFourier.TIAngularWeightFinite
/-- [For every Schwartz function and real exponent α, the nonnegative integral
of its squared angular Fourier magnitude weighted by $(1+\|ξ\|^2)^α$ is finite](goal). -/
lemma weighted_finite {d : ℕ} (F : SchwartzMap (Euclid d) ℂ) (α : ℝ) :
    (∫⁻ ξ, ENNReal.ofReal ((1+‖ξ‖^2)^α)*‖angularFourier (fun x => F x) ξ‖ₑ^2)≠⊤ := by
  have hi := TIAngularSchwartz.weighted_angular_integrable F α
  have hn : 0 ≤ᵐ[(volume : Measure (Euclid d))] (fun ξ => (1+‖ξ‖^2)^α*‖angularFourier (fun x => F x) ξ‖^2) :=
    ae_of_all _ (fun ξ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
  have he := ofReal_integral_eq_lintegral_ofReal hi hn
  have hp (ξ : Euclid d) : ENNReal.ofReal ((1+‖ξ‖^2)^α)*‖angularFourier (fun x => F x) ξ‖ₑ^2=
      ENNReal.ofReal ((1+‖ξ‖^2)^α*‖angularFourier (fun x => F x) ξ‖^2) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  rw [lintegral_congr hp,← he]
  exact ENNReal.ofReal_ne_top
end Papers.CateLrNov22.Prior.NativeFourier.TIAngularWeightFinite
