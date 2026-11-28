module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.Sobolev
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.FourierHermitianEnergy

/-- For [a complex-valued function ψ on Euclidean space](hyp:ψ) and [a frequency ξ](hyp:ξ), the [Hermitian part at ξ](goal) is the average of ψ at ξ and the complex conjugate of ψ at the opposite frequency. -/
def hermitianPart {d : ℕ} (ψ : Euclid d → ℂ) (ξ : Euclid d) : ℂ :=
  (ψ ξ + star (ψ (-ξ))) / 2

/-- [The squared absolute value of the average of z and the complex conjugate of w is at most the average of the squared absolute values of z and w](goal). -/
lemma norm_sq_le (z w : ℂ) : ‖(z + star w) / 2‖ ^ 2 ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  simp [div_pow, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im + w.im)]

-- keep: Public Fourier/Sobolev interface retained for source audits and reuse.
/-- [The complex conjugate of the Hermitian part of ψ at the opposite frequency equals its Hermitian part at the original frequency](goal). -/
lemma hermitianPart_symm {d : ℕ} (ψ : Euclid d → ℂ) (ξ : Euclid d) :
    star (hermitianPart ψ (-ξ)) = hermitianPart ψ ξ := by
  simp [hermitianPart, add_comm]

/-- If [ψ is measurable](hyp:hψ), then [its Hermitian part is measurable](goal). -/
lemma hermitianPart_measurable {d : ℕ} (ψ : Euclid d → ℂ) (hψ : Measurable ψ) :
    Measurable (hermitianPart ψ) := by
  unfold hermitianPart
  fun_prop

/-- If [the squared absolute value of ψ weighted by $(1+\|ξ\|^2)^s$ is Lebesgue integrable](hyp:hi), then [the same weighted squared absolute value evaluated at opposite frequencies is integrable](goal). -/
lemma weighted_reflection_integrable {d : ℕ} (ψ : Euclid d → ℂ) (s : ℝ)
    (hi : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖ ^ 2)) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ (-ξ)‖ ^ 2) := by
  simpa only [norm_neg] using hi.comp_neg

/-- [Reflecting ψ to opposite frequencies leaves the Lebesgue integral of its squared absolute value weighted by $(1+\|ξ\|^2)^s$ unchanged](goal). -/
lemma weighted_reflection_integral {d : ℕ} (ψ : Euclid d → ℂ) (s : ℝ) :
    (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ (-ξ)‖ ^ 2) =
      ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖ ^ 2 := by
  simpa only [norm_neg] using
    (integral_neg_eq_self (fun ξ : Euclid d => (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖ ^ 2) volume)

/-- If [ψ is measurable](hyp:hψ) and [its squared absolute value weighted by $(1+\|ξ\|^2)^s$ is Lebesgue integrable](hyp:hi), then [the squared absolute value of its Hermitian part with the same weight is integrable](goal). -/
lemma weighted_integrable {d : ℕ} (ψ : Euclid d → ℂ) (s : ℝ) (hψ : Measurable ψ)
    (hi : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖ ^ 2)) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖hermitianPart ψ ξ‖ ^ 2) := by
  have href := weighted_reflection_integrable ψ s hi
  have hupper : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s *
      ((‖ψ ξ‖ ^ 2 + ‖ψ (-ξ)‖ ^ 2) / 2)) := by
    apply ((hi.add href).div_const 2).congr
    exact ae_of_all _ (fun ξ => by
      change ((1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖ ^ 2 +
        (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ (-ξ)‖ ^ 2) / 2 = _
      ring)
  have hw : Continuous (fun ξ : Euclid d => (1 + ‖ξ‖ ^ 2) ^ s) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun ξ => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖ξ‖ ^ 2)))
  apply hupper.mono_nonneg
    (hw.aestronglyMeasurable.mul ((hermitianPart_measurable ψ hψ).aestronglyMeasurable.norm.pow 2))
  · exact ae_of_all _ (fun ξ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
  · exact ae_of_all _ (fun ξ =>
      mul_le_mul_of_nonneg_left (norm_sq_le (ψ ξ) (ψ (-ξ))) (Real.rpow_nonneg (by positivity) _))

/-- If [ψ is measurable](hyp:hψ) and [its squared absolute value weighted by $(1+\|ξ\|^2)^s$ is Lebesgue integrable](hyp:hi), then [the integral of the weighted squared absolute value of its Hermitian part is at most that of ψ](goal). -/
lemma weighted_integral_le {d : ℕ} (ψ : Euclid d → ℂ) (s : ℝ) (hψ : Measurable ψ)
    (hi : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖ ^ 2)) :
    (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖hermitianPart ψ ξ‖ ^ 2) ≤
      ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖ ^ 2 := by
  have href := weighted_reflection_integrable ψ s hi
  have hupper : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s *
      ((‖ψ ξ‖ ^ 2 + ‖ψ (-ξ)‖ ^ 2) / 2)) := by
    apply ((hi.add href).div_const 2).congr
    exact ae_of_all _ (fun ξ => by
      change ((1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖ ^ 2 +
        (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ (-ξ)‖ ^ 2) / 2 = _
      ring)
  calc
    _ ≤ ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ((‖ψ ξ‖ ^ 2 + ‖ψ (-ξ)‖ ^ 2) / 2) := by
      apply integral_mono_ae (weighted_integrable ψ s hψ hi) hupper
      exact ae_of_all _ (fun ξ => mul_le_mul_of_nonneg_left (norm_sq_le (ψ ξ) (ψ (-ξ)))
        (Real.rpow_nonneg (by positivity) _))
    _ = ∫ ξ, ((1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖ ^ 2 +
        (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ (-ξ)‖ ^ 2) / 2 := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ξ => by
        change (1 + ‖ξ‖ ^ 2) ^ s * ((‖ψ ξ‖ ^ 2 + ‖ψ (-ξ)‖ ^ 2) / 2) = _
        ring)
    _ = ((∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖ ^ 2) +
        ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ (-ξ)‖ ^ 2) / 2 := by
      rw [integral_div, integral_add hi href]
    _ = _ := by rw [weighted_reflection_integral]; ring

/-- If [ψ is measurable](hyp:hψ) and [its squared absolute value weighted by $(1+\|ξ\|^2)^s$ is Lebesgue integrable](hyp:hi), then [the nonnegative integral of the weighted squared absolute value of its Hermitian part is at most that of ψ](goal), with both integrals expressed in the extended nonnegative real numbers. -/
lemma weighted_lintegral_le {d : ℕ} (ψ : Euclid d → ℂ) (s : ℝ) (hψ : Measurable ψ)
    (hi : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖ ^ 2)) :
    (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖hermitianPart ψ ξ‖ₑ ^ 2) ≤
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖ψ ξ‖ₑ ^ 2 := by
  have he (f : Euclid d → ℂ) (ξ : Euclid d) :
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖f ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖f ξ‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [lintegral_congr (he (hermitianPart ψ)), lintegral_congr (he ψ),
    ← ofReal_integral_eq_lintegral_ofReal (weighted_integrable ψ s hψ hi)
      (ae_of_all _ (fun ξ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))),
    ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ (fun ξ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)))]
  exact ENNReal.ofReal_le_ofReal (weighted_integral_le ψ s hψ hi)

end Papers.CateLrNov22.Prior.NativeFourier.FourierHermitianEnergy
