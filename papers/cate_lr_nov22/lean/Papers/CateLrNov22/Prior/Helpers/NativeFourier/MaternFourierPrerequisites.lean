module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.Sobolev
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.EuclideanMeasureScaling
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform
namespace Papers.CateLrNov22.Prior.NativeFourier.MaternFourierPrerequisites

/-- If [the constant $c$ is positive](hyp:hc), [the density is integrable](hyp:hμ), and [the density is bounded below by $c(1+‖ξ‖²)^{-s}$ everywhere](hyp:hlower), then [the inverse Sobolev weight $(1+‖ξ‖²)^{-s}$ is Lebesgue integrable](goal). -/
lemma inverse_weight_integrable {d : ℕ} (μ : Euclid d → ℝ) (s c : ℝ)
    (hc : 0 < c) (hμ : Integrable μ)
    (hlower : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ) :
    Integrable (fun ξ : Euclid d => (1 + ‖ξ‖ ^ 2) ^ (-s)) := by
  have hm : AEStronglyMeasurable (fun ξ : Euclid d => (1 + ‖ξ‖ ^ 2) ^ (-s)) volume :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun ξ => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖ξ‖ ^ 2)))).aestronglyMeasurable
  apply (hμ.const_mul c⁻¹).mono_nonneg hm
  · exact ae_of_all _ (fun ξ => Real.rpow_nonneg (by positivity) _)
  · exact ae_of_all _ (fun ξ => by
      have h := mul_le_mul_of_nonneg_left (hlower ξ) (inv_pos.mpr hc).le
      simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h)

-- keep: Public Fourier/Sobolev interface retained for source audits and reuse.
/-- [The squared Bessel norm of a real square-integrable function at order $s$ equals $(2π)^d$ times the nonnegative extended integral of its complexified Fourier transform's squared modulus weighted by $(1+4π²‖η‖²)^s$](goal). -/
lemma bessel_frequency_bridge {d : ℕ} (s : ℝ)
    (f : Lp ℝ 2 (volume : Measure (Euclid d))) :
    besselNormSq s f = ENNReal.ofReal ((2 * Real.pi) ^ d) *
      ∫⁻ η : Euclid d, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2) ^ s) *
        ‖(𝓕 (complexifyL2 f)) η‖ₑ ^ 2 := by
  have ha : 0 < 2 * Real.pi := by positivity
  let g : Euclid d → ℝ≥0∞ := fun η =>
    ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2) ^ s) *
      ‖(𝓕 (complexifyL2 f)) η‖ₑ ^ 2
  have hw (ξ : Euclid d) : 4 * Real.pi ^ 2 * ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_pow]
    field_simp
    ring
  have he (ξ : Euclid d) : g ((2 * Real.pi)⁻¹ • ξ) =
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖(𝓕 (complexifyL2 f)) ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ 2 := by
    simp only [g, hw]
  rw [besselNormSq, ← lintegral_congr he]
  exact EuclideanMeasureScaling.lintegral_inv_smul g (2 * Real.pi) ha


/-- If [a complex frequency function is almost everywhere strongly measurable](hyp:hψ) and [the nonnegative extended integral of its squared modulus weighted by $(1+‖ξ‖²)^s$ is finite](hyp:hfinite), then [that weighted squared modulus is Lebesgue integrable as a real-valued function](goal). -/
lemma weighted_energy_integrable {d : ℕ} (ψ : Euclid d → ℂ) (s : ℝ)
    (hψ : AEStronglyMeasurable ψ volume)
    (hfinite : (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖ψ ξ‖ₑ ^ 2) < ⊤) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖ψ ξ‖ ^ 2) := by
  have hw : Continuous (fun ξ : Euclid d => (1 + ‖ξ‖ ^ 2) ^ s) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun ξ => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖ξ‖ ^ 2)))
  refine ⟨hw.aestronglyMeasurable.mul (hψ.norm.pow 2), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ξ =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)))]
  convert hfinite using 1
  apply lintegral_congr
  intro ξ
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- If [a complex frequency function is almost everywhere strongly measurable](hyp:hψ), [the inverse weight $(1+‖ξ‖²)^{-s}$ is integrable](hyp:hweight), and [its squared modulus has finite nonnegative extended integral with weight $(1+‖ξ‖²)^s$](hyp:hfinite), then [the frequency function is Lebesgue integrable](goal). -/
lemma integrable_of_weighted_energy {d : ℕ} (ψ : Euclid d → ℂ) (s : ℝ)
    (hψ : AEStronglyMeasurable ψ volume)
    (hweight : Integrable (fun ξ : Euclid d => (1 + ‖ξ‖ ^ 2) ^ (-s)))
    (hfinite : (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖ψ ξ‖ₑ ^ 2) < ⊤) :
    Integrable ψ := by
  have he := weighted_energy_integrable ψ s hψ hfinite
  apply (he.add hweight).mono' hψ
  apply ae_of_all
  intro ξ
  let w : ℝ := (1 + ‖ξ‖ ^ 2) ^ s
  have hw : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hwneg : (1 + ‖ξ‖ ^ 2) ^ (-s) = w⁻¹ := Real.rpow_neg (by positivity) _
  change ‖ψ ξ‖ ≤ w * ‖ψ ξ‖ ^ 2 + (1 + ‖ξ‖ ^ 2) ^ (-s)
  rw [hwneg]
  by_cases ht : ‖ψ ξ‖ ≤ w⁻¹
  · exact ht.trans (le_add_of_nonneg_left (mul_nonneg hw.le (sq_nonneg _)))
  · have hwt : 1 ≤ w * ‖ψ ξ‖ := by
      have hh := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge ht)) hw.le
      simpa only [mul_inv_cancel₀ hw.ne'] using hh
    have hh := mul_le_mul_of_nonneg_right hwt (norm_nonneg (ψ ξ))
    nlinarith [inv_pos.mpr hw]

/-- If [the constant $c$ is positive](hyp:hc), [the spectral density is integrable](hyp:hμ), and [it is bounded below by $c(1+‖ξ‖²)^{-s}$](hyp:hlower), then [a real square-integrable function with finite Sobolev energy of order $s$](hyp:hf) [has an integrable angular-frequency Fourier transform, obtained by evaluating the Fourier transform of its complexification at the frequency divided by $2π$](goal). -/
lemma sobolev_angular_transform_integrable {d : ℕ} (μ : Euclid d → ℝ)
    (s c : ℝ) (hc : 0 < c) (hμ : Integrable μ)
    (hlower : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ)
    (f : Lp ℝ 2 (volume : Measure (Euclid d))) (hf : f ∈ wholeSobolev d s) :
    Integrable (fun ξ => (𝓕 (complexifyL2 f)) ((2 * Real.pi)⁻¹ • ξ)) := by
  apply integrable_of_weighted_energy _ s
  · exact ((Lp.stronglyMeasurable (𝓕 (complexifyL2 f))).comp_measurable
      (by fun_prop : Measurable
        (fun ξ : Euclid d => (2 * Real.pi)⁻¹ • ξ))).aestronglyMeasurable
  · exact inverse_weight_integrable μ s c hc hμ hlower
  · exact hf

end Papers.CateLrNov22.Prior.NativeFourier.MaternFourierPrerequisites
