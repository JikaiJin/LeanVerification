module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternFourierPrerequisites
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Tactic
@[expose] public section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal FourierTransform InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.MaternContinuousRepresentative

/-- If [the complex frequency function is integrable](hyp:hψ) and [the complex test function is integrable](hyp:hφ), then [the integral of the test function times the inverse Fourier transform of the frequency function equals the integral of the inverse Fourier transform of the test function times the frequency function](goal). -/
lemma inverse_pairing {d : ℕ} (ψ φ : Euclid d → ℂ)
    (hψ : Integrable ψ) (hφ : Integrable φ) :
    (∫ x, φ x * (𝓕⁻ ψ) x) = ∫ ξ, (𝓕⁻ φ) ξ * ψ ξ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -(innerₗ (Euclid d))) Real.continuous_fourierChar
    (by
      simp only [LinearMap.neg_apply, innerₗ_apply_apply]
      exact continuous_neg.comp continuous_inner) hψ hφ
  simpa only [Real.fourierInv_eq, VectorFourier.fourierIntegral,
    LinearMap.neg_apply, innerₗ_apply_apply, LinearMap.flip_apply, neg_neg,
    smul_eq_mul, mul_comm, real_inner_comm] using h

/-- If [a square-integrable complex function has an integrable Fourier transform](hyp:hψ), then [it has a continuous representative equal to it almost everywhere and equal at every point to the inverse Fourier transform of its Fourier transform](goal). -/
lemma exists_complex_representative {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (Euclid d)))
    (hψ : Integrable (fun ξ => (𝓕 f) ξ)) :
    ∃ F : C(Euclid d, ℂ), (F : Euclid d → ℂ) =ᵐ[volume] (f : Euclid d → ℂ) ∧
      ∀ x, F x = (𝓕⁻ (fun ξ => (𝓕 f) ξ)) x := by
  let h1 := memLp_one_iff_integrable.mpr hψ
  let F : C(Euclid d, ℂ) := (Real.Lp.fourierTransformInv (h1.toLp (fun ξ => (𝓕 f) ξ))).toContinuousMap
  have hF (x : Euclid d) : F x = (𝓕⁻ (fun ξ => (𝓕 f) ξ)) x := by
    change Real.Lp.fourierTransformInv (h1.toLp (fun ξ => (𝓕 f) ξ)) x = _
    rw [Real.Lp.fourierTransformInv_apply]
    exact Real.fourierInv_congr_ae h1.coeFn_toLp x
  refine ⟨F, ?_, hF⟩
  apply ae_eq_of_integral_contDiff_smul_eq F.continuous.locallyIntegrable
    ((Lp.memLp f).locallyIntegrable (by norm_num))
  intro g hg hsupp
  have hg1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hsupp.comp_left rfl
  have hg2 : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg
  let φ : SchwartzMap (Euclid d) ℂ := hg1.toSchwartzMap hg2
  have ht := congrArg (fun T : TemperedDistribution (Euclid d) ℂ => T φ)
    (Lp.fourierInv_toTemperedDistribution_eq (𝓕 f))
  have he : (∫ x, (φ x) * f x) = ∫ ξ, (𝓕⁻ φ) ξ * (𝓕 f) ξ := by
    simpa only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
      fourierInv_fourier_eq, smul_eq_mul] using ht.symm
  have hp := inverse_pairing (fun ξ => (𝓕 f) ξ) (fun x => φ x) hψ φ.integrable
  have hleft : (∫ x, g x • F x) = ∫ x, φ x * (𝓕⁻ (fun ξ => (𝓕 f) ξ)) x := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change (g x : ℂ) * F x = φ x * (𝓕⁻ (fun ξ => (𝓕 f) ξ)) x
      rw [hF]
      rfl)
  rw [hleft, hp]
  have hφ : (φ : Euclid d → ℂ) = (fun x => (g x : ℂ)) := by
    funext x
    rfl
  simp only [SchwartzMap.fourierInv_coe] at he
  rw [hφ] at he
  simpa only [Complex.real_smul, hφ] using he.symm

-- keep: Public Fourier/Sobolev interface retained for source audits and reuse.
/-- If [the smoothness exponent exceeds half the dimension](hyp:hs), [the lower-bound constant is positive](hyp:hc), [the spectral density is integrable](hyp:hμ), and [it is bounded below by $c(1+‖ξ‖²)^{-s}$](hyp:hlower), then [a real square-integrable function with finite Sobolev energy of order $s$](hyp:hf) [has a continuous Sobolev representative whose underlying L² element is the original function](goal). -/
lemma exists_real_sobolev_representative {d : ℕ} (μ : Euclid d → ℝ)
    (s c : ℝ) (hs : (d : ℝ) / 2 < s) (hc : 0 < c) (hμ : Integrable μ)
    (hlower : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ)
    (f : Lp ℝ 2 (volume : Measure (Euclid d))) (hf : f ∈ wholeSobolev d s) :
    ∃ F : ContinuousSobolevRepresentative d s hs, F.lp = f := by
  have hang := MaternFourierPrerequisites.sobolev_angular_transform_integrable
    μ s c hc hμ hlower f hf
  have ha : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  have hstandard := (integrable_comp_smul_iff volume
    (fun ξ => (𝓕 (complexifyL2 f)) ξ) ha).mp hang
  obtain ⟨G, hG, _⟩ := exists_complex_representative (complexifyL2 f) hstandard
  let F : C(Euclid d, ℝ) := ⟨fun x => (G x).re, Complex.continuous_re.comp G.continuous⟩
  refine ⟨⟨F, f, hf, ?_⟩, rfl⟩
  filter_upwards [hG, Complex.ofRealCLM.coeFn_compLp f] with x hx hxreal
  change (G x).re = f x
  rw [hx]
  change ((Complex.ofRealCLM.compLp f) x).re = f x
  rw [hxreal]
  rfl
end Papers.CateLrNov22.Prior.NativeFourier.MaternContinuousRepresentative
