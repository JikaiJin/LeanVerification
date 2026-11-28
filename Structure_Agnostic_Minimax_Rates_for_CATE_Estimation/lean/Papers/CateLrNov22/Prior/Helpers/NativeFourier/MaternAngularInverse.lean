module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.Basic
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternContinuousRepresentative
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal FourierTransform InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.MaternAngularInverse

/-- For [a complex-valued frequency function](hyp:ψ) and [a point in Euclidean
space](hyp:x), [the angular inverse Fourier transform is the standard inverse
Fourier transform evaluated at the point divided by 2π, multiplied by
the reciprocal of (2π) to the dimension](goal). -/
def inverseAngular {d : ℕ} (ψ : Euclid d → ℂ) (x : Euclid d) : ℂ :=
  ((2 * Real.pi) ^ d)⁻¹ • (𝓕⁻ ψ ((2 * Real.pi)⁻¹ • x))

-- keep: Public Fourier/Sobolev interface retained for source audits and reuse.
/-- [For a real-valued frequency function, the complex angular inverse transform
agrees with the angular inverse Fourier transform defined for real inputs](goal). -/
lemma inverseAngular_of_real {d : ℕ} (μ : Euclid d → ℝ) :
    inverseAngular (fun ξ => (μ ξ : ℂ)) = inverseAngularFourier d μ := rfl

/-- If [the dilation factor a is positive](hyp:ha), then [the inverse Fourier
transform of the frequency function evaluated at frequencies divided by a equals
a to the dimension times the original inverse transform evaluated at a times
the spatial point](goal). -/
lemma inverse_dilation {d : ℕ} (ψ : Euclid d → ℂ) (a : ℝ) (ha : 0 < a) (x : Euclid d) :
    (𝓕⁻ (fun ξ => ψ (a⁻¹ • ξ))) x = (a^d : ℝ) • (𝓕⁻ ψ) (a • x) := by
  let g : Euclid d → ℂ := fun ξ => Real.fourierChar ⟪ξ, a • x⟫_ℝ • ψ ξ
  have he : (fun ξ => g (a⁻¹ • ξ)) =
      (fun ξ => Real.fourierChar ⟪ξ, x⟫_ℝ • ψ (a⁻¹ • ξ)) := by
    funext ξ
    simp [g, real_inner_smul_left, inner_smul_right, mul_assoc, ne_of_gt ha]
  simp only [Real.fourierInv_eq]
  rw [← he]
  have hi := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Euclid d)) g ha.le
  simpa only [finrank_euclideanSpace_fin, g] using hi

/-- [Applying the angular inverse transform after dividing the frequency argument
by 2π gives the standard inverse Fourier transform at every spatial point](goal). -/
lemma inverseAngular_rescale {d : ℕ} (ψ : Euclid d → ℂ) (x : Euclid d) :
    inverseAngular (fun ξ => ψ ((2 * Real.pi)⁻¹ • ξ)) x = (𝓕⁻ ψ) x := by
  have ha : 0 < 2 * Real.pi := by positivity
  have hne : 2 * Real.pi ≠ 0 := ha.ne'
  unfold inverseAngular
  rw [inverse_dilation ψ (2 * Real.pi) ha]
  simp only [smul_smul, inv_mul_cancel₀ (pow_ne_zero d hne), mul_inv_cancel₀ hne, one_smul]

/-- If [a square-integrable complex function has an integrable Fourier
transform](hyp:hψ), then [it has a continuous representative equal to it almost
everywhere, whose value at every point is the angular inverse transform of its
Fourier transform with the frequency argument divided by 2π](goal). -/
lemma exists_angular_representative {d : ℕ} (f : Lp ℂ 2 (volume : Measure (Euclid d)))
    (hψ : Integrable (fun ξ => (𝓕 f) ξ)) :
    ∃ G : C(Euclid d, ℂ), (G : Euclid d → ℂ) =ᵐ[volume] (f : Euclid d → ℂ) ∧
      ∀ x, G x = inverseAngular (fun ξ => (𝓕 f) ((2 * Real.pi)⁻¹ • ξ)) x := by
  obtain ⟨G, hG, hform⟩ := MaternContinuousRepresentative.exists_complex_representative f hψ
  refine ⟨G, hG, ?_⟩
  intro x
  rw [inverseAngular_rescale]
  exact hform x

/-- Suppose [the Sobolev order s exceeds half the dimension](hyp:hs), [c is
positive](hyp:hc), [the real-valued frequency function μ is integrable](hyp:hμ),
and [μ is everywhere at least c times one plus the squared frequency norm to the
power −s](hyp:hlower). If [the real square-integrable function belongs to the
whole-space Sobolev class of order s](hyp:hf), then [it has a continuous Sobolev
representative of the same L2 element, given pointwise by the real part of the
angular inverse transform of its complex Fourier transform with the frequency
argument divided by 2π](goal). -/
lemma exists_real_sobolev_inverse {d : ℕ} (μ : Euclid d → ℝ)
    (s c : ℝ) (hs : (d : ℝ) / 2 < s) (hc : 0 < c) (hμ : Integrable μ)
    (hlower : ∀ ξ, c * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ μ ξ)
    (f : Lp ℝ 2 (volume : Measure (Euclid d))) (hf : f ∈ wholeSobolev d s) :
    ∃ F : ContinuousSobolevRepresentative d s hs, F.lp = f ∧
      ∀ x, F.toContinuousMap x =
        (inverseAngular (fun ξ => (𝓕 (complexifyL2 f)) ((2 * Real.pi)⁻¹ • ξ)) x).re := by
  have hang := MaternFourierPrerequisites.sobolev_angular_transform_integrable
    μ s c hc hμ hlower f hf
  have ha : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  have hstandard := (integrable_comp_smul_iff volume
    (fun ξ => (𝓕 (complexifyL2 f)) ξ) ha).mp hang
  obtain ⟨G, hG, hform⟩ := exists_angular_representative (complexifyL2 f) hstandard
  let F : C(Euclid d, ℝ) := ⟨fun x => (G x).re, Complex.continuous_re.comp G.continuous⟩
  have hreal : (F : Euclid d → ℝ) =ᵐ[volume] (f : Euclid d → ℝ) := by
    filter_upwards [hG, Complex.ofRealCLM.coeFn_compLp f] with x hx hxreal
    change (G x).re = f x
    rw [hx]
    change ((Complex.ofRealCLM.compLp f) x).re = f x
    rw [hxreal]
    rfl
  refine ⟨⟨F, f, hf, hreal⟩, rfl, ?_⟩
  intro x
  exact congrArg Complex.re (hform x)

end Papers.CateLrNov22.Prior.NativeFourier.MaternAngularInverse
