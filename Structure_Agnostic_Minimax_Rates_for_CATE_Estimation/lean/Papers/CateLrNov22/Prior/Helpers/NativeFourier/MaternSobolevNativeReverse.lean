module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternReverseCoefficients
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.SobolevFourierEnergy
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternAngularInverse
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternCoefficientInverse
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory FourierTransform StatLean.NonparametricStatistics RKHS
open scoped ENNReal NNReal FourierTransform InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.MaternSobolevNativeReverse
open MaternNativeRepresentation MaternReverseCoefficients MaternAngularInverse

variable {d : ℕ} (k μ : Euclid d → ℝ)
  [Fact (IsKernelFun (fun x y : Euclid d => k (x-y)))]
  (hm : Measurable μ) (hi : Integrable μ)
  (hk : (fun x => (k x : ℂ)) = inverseAngularFourier d μ)

/-- If the spectral density is measurable and integrable,
and its inverse angular Fourier transform equals the kernel profile,
then for [measurable complex Fourier coefficients](hyp:hθ), a [positive lower-bound
constant](hyp:hc), and [a spectral density bounded below by that constant times
the order-s polynomial decay weight](hyp:hl), provided [the Sobolev-weighted
squared coefficients are integrable](hyp:hI) and [the coefficients themselves
are integrable](hyp:h1), [their native-space realization at any point equals
the real part of their inverse angular Fourier transform there](goal). -/
lemma realize_coefficients_inverse (θ : Euclid d → ℂ) (hθ : Measurable θ)
    (s c : ℝ) (hc : 0 < c) (hl : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ)
    (hI : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖θ ξ‖ ^ 2)) (h1 : Integrable θ)
    (x : Euclid d) :
    realize k μ hm hi (fun ξ => (density_positive μ s c hc hl ξ).le) hk
      (coefficients μ hm θ hθ s c hc hl hI) x = (inverseAngular θ x).re := by
  let hp := fun ξ => (density_positive μ s c hc hl ξ).le
  let a := coefficients μ hm θ hθ s c hc hl hI
  rw [realize_apply, L2.inner_def]
  have he : (∫ ξ, ⟪(featureMap μ hi hp x) ξ, a ξ⟫_ℝ ∂spectralMeasure μ) =
      ∫ ξ, ⟪MaternSpectralFeatures.feature x ξ, vector μ θ ξ⟫_ℝ ∂spectralMeasure μ := by
    apply integral_congr_ae
    filter_upwards [featureMap_ae μ hi hp x, coefficients_ae μ hm θ hθ s c hc hl hI] with ξ hΦ ha
    change ⟪(featureMap μ hi hp x) ξ, a ξ⟫_ℝ =
      ⟪MaternSpectralFeatures.feature x ξ, vector μ θ ξ⟫_ℝ
    rw [hΦ, ha]
  rw [he, spectral_integral μ hm hp,
    MaternCoefficientInverse.inverse_real_integral θ h1 x]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun ξ => by
    change μ ξ * ⟪MaternSpectralFeatures.feature x ξ, vector μ θ ξ⟫_ℝ = _
    rw [raw_feature_inner]
    simp [vector]
    field_simp [(density_positive μ s c hc hl ξ).ne'] <;> ring)

include hm hi hk in
/-- Suppose the spectral density is measurable and integrable,
its inverse angular Fourier transform is the kernel profile,
[the Sobolev order exceeds half the dimension](hyp:hs), and [a positive
constant](hyp:hc) gives [a lower bound on the density by the order-s polynomial
decay weight](hyp:hl). Then [every continuous Sobolev representative has a
pointwise equal native-space representative whose norm is at most its Sobolev
norm times the square root of the reciprocal angular Fourier normalization
divided by that constant](goal). -/
lemma sobolev_native_representative (s c : ℝ) (hs : (d : ℝ) / 2 < s)
    (hc : 0 < c) (hl : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ)
    (G : ContinuousSobolevRepresentative d s hs) :
    ∃ F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y)),
      (∀ x, F x = G.toContinuousMap x) ∧
      ‖F‖ ≤ Real.sqrt (((2 * Real.pi) ^ d)⁻¹ / c) * G.norm := by
  let θ := SobolevFourierEnergy.l2Angular G.lp
  have hθ : Measurable θ := SobolevFourierEnergy.ell2Angular_measurable G.lp
  have hI : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖θ ξ‖ ^ 2) :=
    SobolevFourierEnergy.weighted_integrable s G.lp G.mem_wholeSobolev
  have h1 : Integrable θ := MaternFourierPrerequisites.sobolev_angular_transform_integrable
    μ s c hc hi hl G.lp G.mem_wholeSobolev
  let hp := fun ξ => (density_positive μ s c hc hl ξ).le
  let a := coefficients μ hm θ hθ s c hc hl hI
  let F := realize k μ hm hi hp hk a
  obtain ⟨G0, hLp, hInv⟩ := exists_real_sobolev_inverse μ s c hs hc hi hl G.lp G.mem_wholeSobolev
  have hGG : G.toContinuousMap = G0.toContinuousMap :=
    G.continuousMap_eq_of_lp_eq G0 hLp.symm
  refine ⟨F, ?_, ?_⟩
  · intro x
    have hF : F x = (inverseAngular θ x).re :=
      realize_coefficients_inverse k μ hm hi hk θ hθ s c hc hl hI h1 x
    have hG0 : G0.toContinuousMap x = (inverseAngular θ x).re := hInv x
    exact hF.trans (hG0.symm.trans (congrArg (fun H : C(Euclid d, ℝ) => H x) hGG.symm))
  · have hSq := coefficients_norm_sq_upper μ hm θ hθ s c hc hl hI
    have hIntegral : (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖θ ξ‖ ^ 2) = G.norm ^ 2 :=
      SobolevFourierEnergy.integral_eq_norm_sq G
    rw [hIntegral] at hSq
    have hRoot := Real.sqrt_le_sqrt hSq
    have hGnonneg : 0 ≤ G.norm := Real.sqrt_nonneg _
    rw [Real.sqrt_sq (norm_nonneg a),
      Real.sqrt_mul (by positivity : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ * c⁻¹),
      Real.sqrt_sq hGnonneg] at hRoot
    calc
      ‖F‖ ≤ ‖a‖ := realize_norm_le k μ hm hi hp hk a
      _ ≤ _ := by simpa only [div_eq_mul_inv] using hRoot

end Papers.CateLrNov22.Prior.NativeFourier.MaternSobolevNativeReverse
