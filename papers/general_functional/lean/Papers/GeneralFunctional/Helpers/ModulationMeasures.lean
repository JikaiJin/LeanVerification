module

public import Papers.GeneralFunctional.Helpers.Directions

/-!
# Mass and scaling of modulated signed-density measures

Centering is tested on the actual signed measure constructed from its
integrable density. The normalization of a bounded modulation rescales the
same signed measure and preserves zero mass.
-/

public section

open MeasureTheory

namespace Papers.GeneralFunctional

variable {X : Type*} [MeasurableSpace X]

/-- For a [reference measure](hyp:μ) and a [real signed density](hyp:g) satisfying [integrability](hyp:hg), [zero total signed mass is equivalent to a zero density integral](goal). -/
lemma signed_density_zero_mass_iff (μ : Measure X) (g : X → ℝ)
    (hg : Integrable g μ) :
    μ.withDensityᵥ g Set.univ = 0 ↔ (∫ x, g x ∂μ) = 0 := by
  rw [withDensityᵥ_apply hg MeasurableSet.univ, setIntegral_univ]

/-- For a [reference measure](hyp:μ), an [integrable signed density](hyp:g), and a [multiplier](hyp:ψ), [density integrability](hyp:hg), [multiplier measurability](hyp:hψ), and a [pointwise absolute bound](hyp:hbound) by a [real constant](hyp:C) imply [integrability of the modulated density](goal). -/
lemma bounded_modulation_integrable (μ : Measure X) (g ψ : X → ℝ)
    (hg : Integrable g μ) (hψ : Measurable ψ) (C : ℝ)
    (hbound : ∀ x, |ψ x| ≤ C) : Integrable (fun x => ψ x * g x) μ := by
  apply hg.bdd_mul (c := C) hψ.aestronglyMeasurable
  exact ae_of_all μ fun x => by simpa only [Real.norm_eq_abs] using hbound x

/-- For a [reference measure](hyp:μ), a [signed density](hyp:g), a [multiplier](hyp:ψ), and a [scalar](hyp:C) that [is nonzero](hyp:_hC), [dividing the multiplier scales its signed measure by the reciprocal scalar](goal). The identity uses the same raw density functions on both sides. -/
lemma normalized_modulation_measure (μ : Measure X) (g ψ : X → ℝ)
    (C : ℝ) (_hC : C ≠ 0) :
    μ.withDensityᵥ (fun x => ψ x / C * g x) =
      C⁻¹ • μ.withDensityᵥ (fun x => ψ x * g x) := by
  calc
    _ = μ.withDensityᵥ (fun x => C⁻¹ * (ψ x * g x)) := by
      congr 1
      funext x
      simp only [div_eq_mul_inv, mul_assoc, mul_comm]
    _ = _ := by
      simpa only [smul_eq_mul] using
        (withDensityᵥ_smul' (μ := μ) (fun x => ψ x * g x) C⁻¹)

/-- For a [reference measure](hyp:μ), a [signed density](hyp:g), a [multiplier](hyp:ψ), and a [scalar](hyp:C) that [is nonzero](hyp:hC), [zero total mass of the already modulated signed measure](hyp:hzero) implies [zero total mass after dividing the multiplier by that scalar](goal). -/
lemma normalized_modulation_centered (μ : Measure X) (g ψ : X → ℝ)
    (C : ℝ) (hC : C ≠ 0)
    (hzero : μ.withDensityᵥ (fun x => ψ x * g x) Set.univ = 0) :
    μ.withDensityᵥ (fun x => ψ x / C * g x) Set.univ = 0 := by
  rw [normalized_modulation_measure μ g ψ C hC]
  simp only [smul_apply, smul_eq_mul, hzero, mul_zero]

end Papers.GeneralFunctional
