module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.Sobolev
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.TISchwartzWeight
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic
@[expose] public section

set_option autoImplicit false
open MeasureTheory
open scoped FourierTransform ENNReal
namespace Papers.CateLrNov22.Prior.NativeFourier.TIAngularSchwartz
/-- [The angular Fourier transform of any complex-valued Schwartz function
is itself represented by a Schwartz function at every frequency](goal). -/
lemma angular_native {d : ℕ} (F : SchwartzMap (Euclid d) ℂ) :
    ∃ G : SchwartzMap (Euclid d) ℂ, ∀ ξ, G ξ=angularFourier (fun x => F x) ξ := by
  have h : (2*Real.pi)⁻¹≠0 := inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  let g : Euclid d ≃L[ℝ] Euclid d := (LinearEquiv.smulOfNeZero ℝ (Euclid d) (2*Real.pi)⁻¹ h).toContinuousLinearEquiv
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ g (𝓕 F),?_⟩
  intro ξ
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  change (𝓕 F) (g ξ)=angularFourier (fun x => F x) ξ
  rw [SchwartzMap.fourier_coe]
  rfl
/-- [For every Schwartz function and real exponent α, its squared angular Fourier
magnitude multiplied by $(1+\|ξ\|^2)^α$ is integrable over frequency space](goal). -/
lemma weighted_angular_integrable {d : ℕ} (F : SchwartzMap (Euclid d) ℂ) (α : ℝ) :
    Integrable (fun ξ => (1+‖ξ‖^2)^α*‖angularFourier (fun x => F x) ξ‖^2) (volume : Measure (Euclid d)) := by
  obtain ⟨G,hG⟩ := angular_native F
  simpa only [hG] using TISchwartzWeight.weighted_integrable G α
end Papers.CateLrNov22.Prior.NativeFourier.TIAngularSchwartz
