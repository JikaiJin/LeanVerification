module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternCoefficientInverse
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory FourierTransform StatLean.NonparametricStatistics RKHS
open scoped ENNReal NNReal FourierTransform
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.MaternNativeL2
open MaternNativeRepresentation MaternCoefficientEnergy MaternCoefficientInverse MaternAngularInverse
/-- The [complex L² space](goal) in [dimension $d$](hyp:d) consists of complex-valued square-integrable functions on Euclidean space under Lebesgue measure, identified when equal almost everywhere. -/
abbrev L2C (d : ℕ) := Lp ℂ 2 (volume : Measure (Euclid d))

/-- If [a complex frequency function is integrable](hyp:h1) and [square integrable under Lebesgue measure](hyp:h2), then [its inverse Fourier integral agrees almost everywhere with the representative of its L² inverse Fourier transform](goal). -/
lemma inverse_integral_ae {d : ℕ} (ψ : Euclid d → ℂ) (h1 : Integrable ψ)
    (h2 : MemLp ψ 2 (volume : Measure (Euclid d))) :
    (𝓕⁻ ψ : Euclid d → ℂ) =ᵐ[volume] ((𝓕⁻ (h2.toLp ψ) : L2C d) : Euclid d → ℂ) := by
  let g : L2C d := 𝓕⁻ (h2.toLp ψ)
  have hFT : 𝓕 g = h2.toLp ψ := by
    dsimp [g]
    exact fourier_fourierInv_eq _
  have hFI : Integrable (fun ξ => (𝓕 g) ξ) := by
    rw [hFT]
    exact h1.congr h2.coeFn_toLp.symm
  obtain ⟨G, hG, hform⟩ := MaternContinuousRepresentative.exists_complex_representative g hFI
  have he (x : Euclid d) : G x = (𝓕⁻ ψ) x := by
    rw [hform x, hFT]
    exact Real.fourierInv_congr_ae h2.coeFn_toLp x
  filter_upwards [hG] with x hx
  change (𝓕⁻ ψ) x = g x
  rw [← he x]
  exact hx

/-- If [a complex function is measurable](hyp:hm) and [square integrable](hyp:h2), and [a real scaling factor is nonzero](hyp:ha), then [composing the function with multiplication of its argument by that factor preserves square integrability](goal). -/
lemma memLp_comp_smul_two {d : ℕ} (ψ : Euclid d → ℂ) (hm : Measurable ψ)
    (h2 : MemLp ψ 2 (volume : Measure (Euclid d))) (a : ℝ) (ha : a ≠ 0) :
    MemLp (fun x => ψ (a • x)) 2 (volume : Measure (Euclid d)) := by
  have hmeas : Measurable (fun x : Euclid d => ψ (a • x)) := by fun_prop
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
  exact (integrable_comp_smul_iff volume (fun x : Euclid d => ‖ψ x‖ ^ 2) ha).mpr
    ((memLp_two_iff_integrable_sq_norm h2.1).mp h2)

/-- [The angular inverse Fourier transform of a complex frequency function at any point equals the ordinary inverse Fourier transform of the function obtained by multiplying its frequency argument by $2π$](goal). -/
lemma inverseAngular_forward_rescale {d : ℕ} (ψ : Euclid d → ℂ) (x : Euclid d) :
    inverseAngular ψ x = (𝓕⁻ (fun η => ψ ((2 * Real.pi) • η))) x := by
  have ha : 2 * Real.pi ≠ 0 := by positivity
  have he : (fun ξ : Euclid d => ψ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ))) = ψ := by
    funext ξ
    simp only [smul_smul, mul_inv_cancel₀ ha, one_smul]
  have h := inverseAngular_rescale (fun η : Euclid d => ψ ((2 * Real.pi) • η)) x
  rw [he] at h
  exact h

/-- If [a complex frequency function is measurable](hyp:hm), [integrable](hyp:h1), and [square integrable](hyp:h2), then [there exists a complex L² function agreeing almost everywhere with its angular inverse Fourier transform and whose Fourier transform agrees almost everywhere with the original frequency function evaluated at $2π$ times the frequency](goal). -/
lemma inverseAngular_L2_realization {d : ℕ} (ψ : Euclid d → ℂ) (hm : Measurable ψ)
    (h1 : Integrable ψ) (h2 : MemLp ψ 2 (volume : Measure (Euclid d))) :
    ∃ g : L2C d, (inverseAngular ψ : Euclid d → ℂ) =ᵐ[volume] (g : Euclid d → ℂ) ∧
      ((𝓕 g : L2C d) : Euclid d → ℂ) =ᵐ[volume] (fun η => ψ ((2 * Real.pi) • η)) := by
  let θ : Euclid d → ℂ := fun η => ψ ((2 * Real.pi) • η)
  have ha : 2 * Real.pi ≠ 0 := by positivity
  have hθ1 : Integrable θ := (integrable_comp_smul_iff volume ψ ha).mpr h1
  have hθ2 : MemLp θ 2 (volume : Measure (Euclid d)) := memLp_comp_smul_two ψ hm h2 _ ha
  let g : L2C d := 𝓕⁻ (hθ2.toLp θ)
  refine ⟨g, ?_, ?_⟩
  · have he : (inverseAngular ψ : Euclid d → ℂ) = 𝓕⁻ θ := funext (inverseAngular_forward_rescale ψ)
    rw [he]
    exact inverse_integral_ae θ hθ1 hθ2
  · change ((𝓕 (𝓕⁻ (hθ2.toLp θ)) : L2C d) : Euclid d → ℂ) =ᵐ[volume] θ
    rw [fourier_fourierInv_eq]
    exact hθ2.coeFn_toLp

variable {d : ℕ} (k μ : Euclid d → ℝ)
  [Fact (IsKernelFun (fun x y : Euclid d => k (x-y)))]
  (hm : Measurable μ) (hi : Integrable μ) (hp : ∀ ξ, 0 ≤ μ ξ)
  (hk : (fun x => (k x : ℂ)) = inverseAngularFourier d μ)

/-- If the spectral density is measurable, integrable, and nonnegative everywhere, the kernel is its angular inverse Fourier transform, [the smoothness exponent is nonnegative](hyp:hs), and [the density is bounded above by $C(1+‖ξ‖²)^{-s}$](hyp:hu), then for [a function F in the kernel's reproducing kernel Hilbert space](hyp:F), [F agrees almost everywhere with the real part of a complex L² function whose Fourier transform is almost everywhere F's canonical frequency coefficient evaluated at $2π$ times the frequency](goal). -/
lemma native_L2_model (s C : ℝ) (hs : 0 ≤ s)
    (hu : ∀ ξ, μ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-s))
    (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))) :
    ∃ g : L2C d, (fun x => F x) =ᵐ[volume] (fun x => (g x).re) ∧
      ((𝓕 g : L2C d) : Euclid d → ℂ) =ᵐ[volume]
        (fun η => frequency μ (coeff k μ hm hi hp hk F) ((2 * Real.pi) • η)) := by
  let a := coeff k μ hm hi hp hk F
  obtain ⟨g, hg, hFT⟩ := inverseAngular_L2_realization (frequency μ a)
    (frequency_measurable μ hm a) (frequency_integrable μ hm hi hp a)
    (frequency_memLp_two μ hm s C hs hp hu a)
  refine ⟨g, ?_, hFT⟩
  filter_upwards [hg] with x hx
  change F x = (g x).re
  rw [native_inverse k μ hm hi hp hk F x]
  change (inverseAngular (frequency μ a) x).re = (g x).re
  rw [hx]

include hm hi hp hk in
-- keep: Public Fourier/Sobolev interface retained for source audits and reuse.
/-- If the spectral density is measurable, integrable, and nonnegative everywhere, the kernel is its angular inverse Fourier transform, [the smoothness exponent is nonnegative](hyp:hs), and [the density is bounded above by $C(1+‖ξ‖²)^{-s}$](hyp:hu), then for [a function F in the kernel's reproducing kernel Hilbert space](hyp:F), [F is square integrable under Lebesgue measure](goal). -/
lemma native_memLp_two (s C : ℝ) (hs : 0 ≤ s)
    (hu : ∀ ξ, μ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-s))
    (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))) :
    MemLp (fun x => F x) 2 (volume : Measure (Euclid d)) := by
  obtain ⟨g, hg, _⟩ := native_L2_model k μ hm hi hp hk s C hs hu F
  have h2 : MemLp (fun x => (g x).re) 2 (volume : Measure (Euclid d)) := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.comp_memLp' (Lp.memLp g)
  exact h2.ae_eq hg.symm

end Papers.CateLrNov22.Prior.NativeFourier.MaternNativeL2
