module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.SpectralReciprocal
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternCoefficientEnergy
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.CateLrNov22.Prior.NativeFourier.MaternSpectralEnergyComparison

/-- If [c is positive](hyp:hc), [the spectral density is strictly positive
everywhere](hyp:hp), and [the density is bounded below by c times
$(1+\|\xi\|^2)^{-s}$](hyp:hl), then [the integral of the squared magnitude of
any complex function divided by the density is at most c inverse times its
Sobolev-weighted squared-magnitude integral](goal), allowing infinite integrals. -/
lemma inverse_weight_integral_upper {d : ℕ} (μ : Euclid d → ℝ) (s c : ℝ) (hc : 0 < c)
    (hp : ∀ ξ, 0 < μ ξ) (hl : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ)
    (ψ : Euclid d → ℂ) :
    (∫⁻ ξ, ‖ψ ξ‖ₑ ^ 2 / ENNReal.ofReal (μ ξ)) ≤ ENNReal.ofReal c⁻¹ *
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖ψ ξ‖ₑ ^ 2 := by
  have hPoint (ξ : Euclid d) : ‖ψ ξ‖ₑ ^ 2 / ENNReal.ofReal (μ ξ) ≤
      ENNReal.ofReal c⁻¹ * (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖ψ ξ‖ₑ ^ 2) := by
    rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (hp ξ)]
    have h := ENNReal.ofReal_le_ofReal
      (TIPacketSpectralBound.inverse_spectral ‖ξ‖ s c (μ ξ) hc (hl ξ))
    calc
      _ ≤ ‖ψ ξ‖ₑ ^ 2 * ENNReal.ofReal (c⁻¹ * (1 + ‖ξ‖ ^ 2) ^ s) :=
        mul_le_mul_of_nonneg_left h zero_le
      _ = _ := by rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]; ring
  calc
    _ ≤ ∫⁻ ξ, ENNReal.ofReal c⁻¹ *
        (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖ψ ξ‖ₑ ^ 2) := lintegral_mono hPoint
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- If [C is nonnegative](hyp:hC), [the spectral density is strictly positive
everywhere](hyp:hp), and [the density is bounded above by C times
$(1+\|\xi\|^2)^{-s}$](hyp:hu), then [the Sobolev-weighted squared-magnitude
integral of any complex function is at most C times the integral of its squared
magnitude divided by the density](goal), allowing infinite integrals. -/
lemma weight_inverse_integral_upper {d : ℕ} (μ : Euclid d → ℝ) (s C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ ξ, 0 < μ ξ) (hu : ∀ ξ, μ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-s))
    (ψ : Euclid d → ℂ) :
    (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖ψ ξ‖ₑ ^ 2) ≤
      ENNReal.ofReal C * (∫⁻ ξ, ‖ψ ξ‖ₑ ^ 2 / ENNReal.ofReal (μ ξ)) := by
  have hPoint (ξ : Euclid d) : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖ψ ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal C * (‖ψ ξ‖ₑ ^ 2 / ENNReal.ofReal (μ ξ)) := by
    have hr : (1 + ‖ξ‖ ^ 2) ^ s ≤ C * (μ ξ)⁻¹ := by
      have h := (le_div_iff₀ (hp ξ)).mpr (MaternCoefficientEnergy.weight_density_upper μ s C hu ξ)
      simpa only [div_eq_mul_inv] using h
    calc
      _ ≤ ENNReal.ofReal (C * (μ ξ)⁻¹) * ‖ψ ξ‖ₑ ^ 2 :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hr) zero_le
      _ = _ := by
        rw [ENNReal.ofReal_mul hC, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (hp ξ)]
        ring
  calc
    _ ≤ ∫⁻ ξ, ENNReal.ofReal C * (‖ψ ξ‖ₑ ^ 2 / ENNReal.ofReal (μ ξ)) := lintegral_mono hPoint
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Papers.CateLrNov22.Prior.NativeFourier.MaternSpectralEnergyComparison
