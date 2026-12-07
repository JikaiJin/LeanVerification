module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.FourierL2RealProjection
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternNativeL2
public import StatLean.NonparametricStatistics.RKHS.Continuity
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory FourierTransform StatLean.NonparametricStatistics RKHS
open scoped ENNReal NNReal FourierTransform InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.MaternNativeSobolevUpper
open MaternNativeRepresentation MaternCoefficientEnergy MaternCoefficientInverse FourierHermitianEnergy

/-- If [two complex functions agree Lebesgue almost everywhere](hyp:h),
[their Hermitian parts also agree Lebesgue almost everywhere](goal). -/
lemma hermitian_ae_congr {d : ℕ} {ψ φ : Euclid d → ℂ} (h : ψ =ᵐ[volume] φ) :
    hermitianPart ψ =ᵐ[volume] hermitianPart φ := by
  have hn := (Measure.measurePreserving_neg (volume : Measure (Euclid d))).quasiMeasurePreserving.ae h
  filter_upwards [h, hn] with ξ hx hnx
  change (ψ ξ + star (ψ (-ξ))) / 2 = (φ ξ + star (φ (-ξ))) / 2
  rw [hx, hnx]

/-- [Taking the Hermitian part after rescaling the argument of ψ by 2π and
evaluating at ξ divided by 2π gives the Hermitian part of ψ at ξ](goal). -/
lemma hermitian_rescale {d : ℕ} (ψ : Euclid d → ℂ) (ξ : Euclid d) :
    hermitianPart (fun η => ψ ((2 * Real.pi) • η)) ((2 * Real.pi)⁻¹ • ξ) = hermitianPart ψ ξ := by
  have ha : 2 * Real.pi ≠ 0 := by positivity
  simp only [hermitianPart, smul_neg, smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- If [the Fourier transform of a square-integrable complex function g agrees
almost everywhere with ψ evaluated at frequencies multiplied by 2π](hyp:hFT),
[the Fourier transform of the real part of g, evaluated at frequencies divided
by 2π, agrees almost everywhere with the Hermitian part of ψ](goal). -/
lemma realProjection_angular_transform {d : ℕ} (ψ : Euclid d → ℂ)
    (g : Lp ℂ 2 (volume : Measure (Euclid d)))
    (hFT : ((𝓕 g : Lp ℂ 2 (volume : Measure (Euclid d))) : Euclid d → ℂ) =ᵐ[volume]
      (fun η => ψ ((2 * Real.pi) • η))) :
    (fun ξ => (𝓕 (complexifyL2 (Complex.reCLM.compLp g))) ((2 * Real.pi)⁻¹ • ξ)) =ᵐ[volume]
      hermitianPart ψ := by
  have hP := FourierL2RealProjection.fourier_realProjection_ae g
  rw [FourierL2RealProjection.realProjection_source] at hP
  have hH := hP.trans (hermitian_ae_congr hFT)
  have ha : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  have hA := (Measure.quasiMeasurePreserving_smul (volume : Measure (Euclid d)) ha).ae hH
  filter_upwards [hA] with ξ hx
  change (𝓕 (complexifyL2 (Complex.reCLM.compLp g))) ((2 * Real.pi)⁻¹ • ξ) = hermitianPart ψ ξ
  exact hx.trans (hermitian_rescale ψ ξ)

variable {d : ℕ} (k μ : Euclid d → ℝ)
  [Fact (IsKernelFun (fun x y : Euclid d => k (x-y)))]
  (hm : Measurable μ) (hi : Integrable μ) (hp : ∀ ξ, 0 ≤ μ ξ)
  (hk : (fun x => (k x : ℂ)) = inverseAngularFourier d μ)

include hm hi hp hk in
/-- Suppose μ is measurable, integrable, and
nonnegative, and k is its inverse angular Fourier transform.
For [nonnegative smoothness s](hyp:hs), if [μ is bounded above by C times
$(1+‖ξ‖^2)^{-s}$ at every frequency](hyp:hu), then for [a native-space function F](hyp:F), [F
has a square-integrable Sobolev representative of order s, equal to F almost
everywhere, whose squared Bessel norm is at most $C(2π)^d‖F‖^2$](goal). -/
lemma native_bessel_bound (s C : ℝ) (hs : 0 ≤ s)
    (hu : ∀ ξ, μ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-s))
    (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))) :
    ∃ r : Lp ℝ 2 (volume : Measure (Euclid d)), r ∈ wholeSobolev d s ∧
      (fun x => F x) =ᵐ[volume] (r : Euclid d → ℝ) ∧
      besselNormSq s r ≤ ENNReal.ofReal (C * (2 * Real.pi) ^ d * ‖F‖ ^ 2) := by
  let a := coeff k μ hm hi hp hk F
  let ψ := frequency μ a
  obtain ⟨g, hg, hFT⟩ := MaternNativeL2.native_L2_model k μ hm hi hp hk s C hs hu F
  let r : Lp ℝ 2 (volume : Measure (Euclid d)) := Complex.reCLM.compLp g
  have hAE := realProjection_angular_transform ψ g hFT
  have hB : besselNormSq s r ≤ ENNReal.ofReal (C * (2 * Real.pi) ^ d * ‖F‖ ^ 2) := by
    calc
      _ = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖hermitianPart ψ ξ‖ₑ ^ 2 := by
        unfold besselNormSq
        apply lintegral_congr_ae
        filter_upwards [hAE] with ξ hx
        change ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
          ‖(𝓕 (complexifyL2 r)) ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ 2 = _
        rw [hx]
      _ ≤ ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖ψ ξ‖ₑ ^ 2 :=
        FourierHermitianEnergy.weighted_lintegral_le ψ s (frequency_measurable μ hm a)
          (MaternCoefficientEnergy.weighted_integrable μ hm s C hp hu a)
      _ ≤ _ := native_frequency_energy k μ hm hi hp hk s C hu F
  refine ⟨r, hB.trans_lt ENNReal.ofReal_lt_top, ?_, hB⟩
  have hRe : (r : Euclid d → ℝ) =ᵐ[volume] (fun x => (g x).re) :=
    Complex.reCLM.coeFn_compLp g
  exact hg.trans hRe.symm

include hm hi hp hk in
/-- Suppose μ is measurable, integrable, and
nonnegative, k is its inverse angular Fourier transform, and
[k is continuous](hyp:hkc). If [s exceeds half the dimension](hyp:hs),
[C is nonnegative](hyp:hC), and [μ is bounded above by C times
$(1+‖ξ‖^2)^{-s}$](hyp:hu), then for [a native-space function F](hyp:F), [F has a continuous
Sobolev representative equal to F everywhere, with norm at most
$\sqrt{C(2π)^d}‖F‖$](goal). -/
lemma native_sobolev_representative (hkc : Continuous k) (s C : ℝ)
    (hs : (d : ℝ) / 2 < s) (hC : 0 ≤ C)
    (hu : ∀ ξ, μ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-s))
    (F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))) :
    ∃ G : ContinuousSobolevRepresentative d s hs, (∀ x, G.toContinuousMap x = F x) ∧
      G.norm ≤ Real.sqrt (C * (2 * Real.pi) ^ d) * ‖F‖ := by
  have hs0 : 0 ≤ s := by
    have hd : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  obtain ⟨r, hr, hF, hB⟩ := native_bessel_bound k μ hm hi hp hk s C hs0 hu F
  let H := OfScalarKernel ℝ (fun x y : Euclid d => k (x-y))
  have he : scalarKernel (𝕜 := ℝ) H = (fun x y : Euclid d => k (x-y)) :=
    scalarKernel_ofScalarKernel _
  have hK : Continuous (fun p : Euclid d × Euclid d => scalarKernel (𝕜 := ℝ) H p.1 p.2) := by
    rw [he]
    exact hkc.comp (continuous_fst.sub continuous_snd)
  have hcF : Continuous (fun x => F x) := continuous_coe_of_continuous_scalarKernel (H := H) hK F
  let G : ContinuousSobolevRepresentative d s hs := ⟨⟨fun x => F x, hcF⟩, r, hr, hF⟩
  have hnonneg : 0 ≤ C * (2 * Real.pi) ^ d * ‖F‖ ^ 2 := by positivity
  have hReal : (besselNormSq s r).toReal ≤ C * (2 * Real.pi) ^ d * ‖F‖ ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    simpa only [ENNReal.toReal_ofReal hnonneg] using h
  have hroot := Real.sqrt_le_sqrt hReal
  have heRoot : Real.sqrt (C * (2 * Real.pi) ^ d * ‖F‖ ^ 2) =
      Real.sqrt (C * (2 * Real.pi) ^ d) * ‖F‖ := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ C * (2 * Real.pi) ^ d), Real.sqrt_sq (norm_nonneg F)]
  refine ⟨G, fun _ => rfl, ?_⟩
  change Real.sqrt ((besselNormSq s r).toReal) ≤ Real.sqrt (C * (2 * Real.pi) ^ d) * ‖F‖
  exact hroot.trans_eq heRoot

end Papers.CateLrNov22.Prior.NativeFourier.MaternNativeSobolevUpper
