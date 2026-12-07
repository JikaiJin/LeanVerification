module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Fourier.Definitions
public import Papers.CateLrNov22.Helpers.Fourier.NativeCharacterization

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section


/-- In [dimension d](hyp:d), the [real inverse angular Fourier value](goal) of
[a complex spectral function g](hyp:g) at [a spatial point x](hyp:x) is the real
part of the integral of g against the complex exponential with phase given by
the inner product of x and frequency, multiplied by (2π) to the power minus d. -/
def inverseAngularReal (d : ℕ) (g : Euclid d → ℂ) (x : Euclid d) : ℝ := -- @realizes x(whole-space evaluation point)
  ((2*Real.pi : ℂ)^(-(d : ℤ)) *
    ∫ xi, Complex.exp (Complex.I*(inner ℝ x xi : ℂ))*g xi).re

-- PRIOR: Papers.CateLrNov22.Prior.NativeFourier.nativeFourierNormSq_eq_ofReal
-- @node: lem:ti-rkhs-norm
/-- If [the dimension is at least one](hyp:hd) and [the continuous kernel profile
is the normalized inverse angular Fourier integral of an everywhere positive,
integrable spectral density](hyp:hk),
then [the whole-space native RKHS consists exactly of real inverse angular
Fourier transforms of Hermitian elements of the reciprocal-density weighted
square-integrable space; each such representation has squared native norm equal
to its inverse-density spectral energy multiplied by (2π) to the power minus d,
and every real Schwartz function with finite such Fourier energy belongs to the
native RKHS with this same norm formula](goal). -/
lemma Results.tiRkhsNorm (d : ℕ) (hd : 1 ≤ d) (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (hk : Assumptions.tiKernel d Phi mu) :
    (∀ f : Euclid d → ℝ,
      (∃ F : Prior.WholeNative d Phi, (fun x => F x) = f) ↔
      ∃ g : weightedFourierSpace d mu, fourierSymmetry d mu g ∧ inverseAngularReal d g.1 = f) ∧
    (∀ (g : weightedFourierSpace d mu), fourierSymmetry d mu g →
      ∀ F : Prior.WholeNative d Phi, (∀ x, F x = inverseAngularReal d g.1 x) →
        ‖F‖^2 = (2*Real.pi)^(-(d : ℤ)) * ∫ xi, ‖g.1 xi‖^2/mu xi) ∧
    (∀ f : schwartzSpace d, -- @realizes \gS(\R^d)(real Schwartz function carrier on the Euclidean domain)
      Integrable (fun xi => ‖(fourierConventions d).1 f xi‖^2/mu xi) volume →
      ∃ F : Prior.WholeNative d Phi, (∀ x, F x = f x) ∧
        ‖F‖^2 = (2*Real.pi)^(-(d : ℤ)) * ∫ xi, ‖(fourierConventions d).1 f xi‖^2/mu xi) := by
  have hpos := hk.2.2.1
  have hint := hk.2.2.2.1
  refine ⟨fun f => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨F, hF⟩
    obtain ⟨g, hgm, hgE, hgs, hgF⟩ := HermitianNative.exists_hermitian_of_native Phi mu hk F
    let G : AEEqFun (Euclid d) ℂ volume := AEEqFun.mk g hgm.aestronglyMeasurable
    have hG : ∀ᵐ xi ∂(volume : Measure (Euclid d)), G xi = g xi := AEEqFun.coeFn_mk g _
    have hmem : MemLp (fun xi => G xi) 2 ((volume : Measure (Euclid d)).withDensity
        (fun xi => ENNReal.ofReal (mu xi)⁻¹)) :=
      (HermitianNative.weighted_memLp_iff mu hpos hint _ G.aestronglyMeasurable).mpr
        (hgE.congr (by filter_upwards [hG] with xi h; rw [h]))
    refine ⟨⟨G, hmem⟩, ?_, ?_⟩
    · change ∀ᵐ xi ∂(volume : Measure (Euclid d)), G (-xi) = star (G xi)
      filter_upwards [hG, HermitianNative.ae_neg hG] with xi h1 h2
      rw [h2, h1, hgs]
    · funext x
      rw [← hF]
      change ((2*Real.pi : ℂ)^(-(d : ℤ)) *
        ∫ xi, Complex.exp (Complex.I*(inner ℝ x xi : ℂ))*G xi).re = F x
      rw [hgF x]
      congr 2
      apply integral_congr_ae
      filter_upwards [hG] with xi h
      rw [h]
  · rintro ⟨g, hsym, hf⟩
    obtain ⟨F, hF, -⟩ := HermitianNative.exists_native_of_hermitian Phi mu hk g.1
      g.1.aestronglyMeasurable
      ((HermitianNative.weighted_memLp_iff mu hpos hint _ g.1.aestronglyMeasurable).mp g.2) hsym
    refine ⟨F, ?_⟩
    rw [← hf]
    funext x
    exact hF x
  · intro g hsym F hF
    obtain ⟨F', hF', hN⟩ := HermitianNative.exists_native_of_hermitian Phi mu hk g.1
      g.1.aestronglyMeasurable
      ((HermitianNative.weighted_memLp_iff mu hpos hint _ g.1.aestronglyMeasurable).mp g.2) hsym
    have hFF : F = F' := RKHS.ext (fun x => by rw [hF x, hF' x]; rfl)
    rw [hFF, hN]
  · intro f hE
    obtain ⟨F, hF, hN⟩ := HermitianNative.exists_native_of_hermitian Phi mu hk
      (Prior.angularFourier d f) (HermitianNative.angularFourier_continuous f).aestronglyMeasurable
      hE (ae_of_all _ (fun xi => HermitianNative.angularFourier_neg f xi))
    refine ⟨F, fun x => ?_, hN⟩
    rw [hF x, HermitianNative.re_scale]
    exact HermitianNative.angularFourier_inversion f x

end
end Papers.CateLrNov22
