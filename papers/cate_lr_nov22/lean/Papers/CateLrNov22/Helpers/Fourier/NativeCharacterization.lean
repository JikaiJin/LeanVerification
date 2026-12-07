module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Fourier.Definitions
public import Papers.CateLrNov22.Helpers.Fourier.HermitianRepresentation
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.TIAngularSchwartz
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternAngularInverse
public import Mathlib.Tactic

/-! The native space of a translation-invariant kernel with an integrable, strictly positive
spectral density that is not assumed Borel measurable, and the angular Fourier transform of a
real Schwartz function as a Hermitian spectral function. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology InnerProductSpace FourierTransform
noncomputable section

namespace HermitianNative

variable {d : ℕ}

/-- If [a real density is strictly positive everywhere](hyp:hpos) and
[Lebesgue integrable](hyp:hint), then [it agrees Lebesgue almost everywhere with
a Borel measurable density that is strictly positive everywhere](goal). -/
lemma exists_measurable_density (mu : Euclid d → ℝ) (hpos : ∀ xi, 0 < mu xi)
    (hint : Integrable mu volume) :
    ∃ m : Euclid d → ℝ, Measurable m ∧ (∀ xi, 0 < m xi) ∧ mu =ᵐ[volume] m := by
  let m0 : Euclid d → ℝ := hint.aestronglyMeasurable.mk mu
  have hm0 : Measurable m0 := hint.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmu0 : mu =ᵐ[volume] m0 := hint.aestronglyMeasurable.ae_eq_mk
  refine ⟨fun xi => if 0 < m0 xi then m0 xi else 1,
    Measurable.ite (measurableSet_lt measurable_const hm0) hm0 measurable_const,
    fun xi => ?_, ?_⟩
  · change 0 < if 0 < m0 xi then m0 xi else 1
    split_ifs with h
    exacts [h, one_pos]
  · filter_upwards [hmu0] with xi h
    have h1 : 0 < m0 xi := h ▸ hpos xi
    change mu xi = if 0 < m0 xi then m0 xi else 1
    rw [if_pos h1]
    exact h

/-- If [a continuous real profile has a positive semidefinite difference kernel
and is the normalized inverse angular Fourier integral of an everywhere positive,
integrable density](hyp:hk), then [there is a Borel measurable, everywhere positive,
integrable density agreeing with the original almost everywhere and representing
the same profile by the inverse angular Fourier transform](goal). -/
lemma exists_measurable_spectral (Phi mu : Euclid d → ℝ) (hk : tiSpectralDensity d Phi mu) :
    ∃ m : Euclid d → ℝ, Measurable m ∧ (∀ xi, 0 < m xi) ∧ Integrable m volume ∧
      mu =ᵐ[volume] m ∧ (fun x => (Phi x : ℂ)) = NativeFourier.inverseAngularFourier d m := by
  obtain ⟨_, _, hpos, hint, hform⟩ := hk
  obtain ⟨m, hm, hmp, hmum⟩ := exists_measurable_density mu hpos hint
  refine ⟨m, hm, hmp, hint.congr hmum, hmum, ?_⟩
  funext x
  rw [NativeFourier.inverseAngularFourier_eq_integral, hform x]
  congr 1
  apply integral_congr_ae
  filter_upwards [hmum] with xi h
  rw [h]

/-- If [a density is everywhere strictly positive](hyp:hpos) and
[Lebesgue integrable](hyp:hint), and [a complex function g is strongly measurable
up to a Lebesgue null set](hyp:hg), then [g is square integrable under Lebesgue
measure weighted by the reciprocal density exactly when its squared magnitude
divided by the density is Lebesgue integrable](goal). -/
lemma weighted_memLp_iff (mu : Euclid d → ℝ) (hpos : ∀ xi, 0 < mu xi)
    (hint : Integrable mu volume) (g : Euclid d → ℂ) (hg : AEStronglyMeasurable g volume) :
    MemLp g 2 ((volume : Measure (Euclid d)).withDensity
        (fun xi => ENNReal.ofReal (mu xi)⁻¹)) ↔
      Integrable (fun xi => ‖g xi‖ ^ 2 / mu xi) volume := by
  obtain ⟨m, hm, hmp, hmum⟩ := exists_measurable_density mu hpos hint
  have hW : (volume : Measure (Euclid d)).withDensity (fun xi => ENNReal.ofReal (mu xi)⁻¹) =
      (volume : Measure (Euclid d)).withDensity (fun xi => ENNReal.ofReal (m xi)⁻¹) :=
    withDensity_congr_ae (by filter_upwards [hmum] with xi h; rw [h])
  have hE : Integrable (fun xi => ‖g xi‖ ^ 2 / mu xi) volume ↔
      Integrable (fun xi => ‖g xi‖ ^ 2 / m xi) volume :=
    integrable_congr (by filter_upwards [hmum] with xi h; rw [h])
  rw [hW, hE, memLp_two_iff_integrable_sq_norm
      (hg.mono_ac (withDensity_absolutelyContinuous _ _)),
    integrable_withDensity_iff (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integrable_congr
  filter_upwards [] with xi
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hmp xi).le), div_eq_mul_inv]

/-- If [a continuous real kernel profile is represented by an everywhere positive,
integrable spectral density through the normalized inverse angular Fourier
integral](hyp:hk), and [a complex spectral function g is strongly measurable up
to a Lebesgue null set](hyp:hg), [has integrable squared magnitude divided by the
density](hyp:hE), and [equals the complex conjugate of its value at the negative
frequency almost everywhere](hyp:hsym), then [there is a whole-space native RKHS
element equal pointwise to the real part of the inverse angular Fourier integral
of g, whose squared norm is the integral of the squared magnitude of g divided
by the density, multiplied by (2π) to the power minus d](goal). -/
theorem exists_native_of_hermitian (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (hk : tiSpectralDensity d Phi mu)
    (g : Euclid d → ℂ) (hg : AEStronglyMeasurable g volume)
    (hE : Integrable (fun xi => ‖g xi‖ ^ 2 / mu xi) volume)
    (hsym : ∀ᵐ xi ∂(volume : Measure (Euclid d)), g (-xi) = star (g xi)) :
    ∃ F : Prior.WholeNative d Phi,
      (∀ x, F x = ((2*Real.pi : ℂ)^(-(d : ℤ)) *
        ∫ xi, Complex.exp (Complex.I*(inner ℝ x xi : ℂ))*g xi).re) ∧
      ‖F‖^2 = (2*Real.pi)^(-(d : ℤ)) * ∫ xi, ‖g xi‖^2/mu xi := by
  obtain ⟨m, hm, hmp, hmi, hmum, hkm⟩ := exists_measurable_spectral Phi mu hk
  have hEm : Integrable (fun xi => ‖g xi‖ ^ 2 / m xi) volume :=
    hE.congr (by filter_upwards [hmum] with xi h; rw [h])
  obtain ⟨F, hF, hN⟩ := exists_native_of_hermitian_measurable Phi m hm hmi hmp hkm g hg hEm hsym
  refine ⟨F, fun x => ?_, ?_⟩
  · rw [hF x, re_scale]
  · rw [hN, zpow_neg, zpow_natCast]
    congr 1
    apply integral_congr_ae
    filter_upwards [hmum] with xi h
    rw [h]

/-- If [a continuous real kernel profile is represented by an everywhere positive,
integrable spectral density through the normalized inverse angular Fourier
integral](hyp:hk), then [every whole-space native RKHS element is pointwise the
real part of the inverse angular Fourier integral of a measurable complex
function whose squared magnitude divided by the density is integrable and whose
value at every negative frequency is the conjugate of its value at that
frequency](goal). -/
theorem exists_hermitian_of_native (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (hk : tiSpectralDensity d Phi mu)
    (F : Prior.WholeNative d Phi) :
    ∃ g : Euclid d → ℂ, Measurable g ∧
      Integrable (fun xi => ‖g xi‖ ^ 2 / mu xi) volume ∧
      (∀ xi, g (-xi) = star (g xi)) ∧
      ∀ x, F x = ((2*Real.pi : ℂ)^(-(d : ℤ)) *
        ∫ xi, Complex.exp (Complex.I*(inner ℝ x xi : ℂ))*g xi).re := by
  obtain ⟨m, hm, hmp, hmi, hmum, hkm⟩ := exists_measurable_spectral Phi mu hk
  obtain ⟨g, hgm, hgE, hgs, hgF⟩ :=
    exists_hermitian_of_native_measurable Phi m hm hmi hmp hkm F
  refine ⟨g, hgm, hgE.congr (by filter_upwards [hmum] with xi h; rw [h]), hgs, fun x => ?_⟩
  rw [hgF x, re_scale]

/-- [At every frequency, the angular Fourier integral of a real Schwartz function
equals the angular Fourier transform of the same function viewed as complex
valued](goal). -/
lemma angularFourier_eq_scaled (f : SchwartzMap (Euclid d) ℝ) (xi : Euclid d) :
    Prior.angularFourier d f xi =
      Prior.NativeFourier.angularFourier (fun x => (f x : ℂ)) xi :=
  (Prior.NativeFourier.angularFourier_eq_integral (fun x => f x) xi).symm

/-- [The angular Fourier transform of a real Schwartz function is continuous](goal). -/
lemma angularFourier_continuous (f : SchwartzMap (Euclid d) ℝ) :
    Continuous (Prior.angularFourier d f) := by
  obtain ⟨G, hG⟩ := Prior.NativeFourier.TIAngularSchwartz.angular_native
    (f.postcompCLM Complex.ofRealCLM)
  have he : Prior.angularFourier d f = G := by
    funext xi
    rw [hG xi]
    exact angularFourier_eq_scaled f xi
  rw [he]
  exact G.continuous

/-- [The angular Fourier integral of a real function at the negative of any
frequency equals the complex conjugate of its value at that frequency](goal). -/
lemma angularFourier_neg (f : Euclid d → ℝ) (xi : Euclid d) :
    Prior.angularFourier d f (-xi) = star (Prior.angularFourier d f xi) := by
  unfold Prior.angularFourier
  change _ = (starRingEnd ℂ) _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [map_mul, ← Complex.exp_conj]
  simp [inner_neg_right]

/-- [At every point, a real Schwartz function equals the real part of the
integral of its angular Fourier transform against the positive-phase complex
exponential, multiplied by (2π) to the power minus d](goal). -/
lemma angularFourier_inversion (f : SchwartzMap (Euclid d) ℝ) (x : Euclid d) :
    ((2 * Real.pi) ^ d)⁻¹ * (∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) *
      Prior.angularFourier d f xi).re = f x := by
  let F : SchwartzMap (Euclid d) ℂ := f.postcompCLM Complex.ofRealCLM
  have hinv : 𝓕⁻ (𝓕 (F : Euclid d → ℂ)) x = F x := by
    have h1 := F.continuous.fourierInv_fourier_eq F.integrable
      (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 F).integrable)
    exact congrFun h1 x
  have hres := Prior.NativeFourier.MaternAngularInverse.inverseAngular_rescale
    (𝓕 (F : Euclid d → ℂ)) x
  rw [hinv] at hres
  have hψ : (fun ξ => 𝓕 (F : Euclid d → ℂ) ((2 * Real.pi)⁻¹ • ξ)) =
      Prior.angularFourier d f := by
    funext ξ
    exact (angularFourier_eq_scaled f ξ).symm
  rw [hψ] at hres
  unfold Prior.NativeFourier.MaternAngularInverse.inverseAngular at hres
  rw [Real.fourierInv_eq'] at hres
  have he (xi : Euclid d) : 2 * Real.pi * inner ℝ xi ((2 * Real.pi)⁻¹ • x) = inner ℝ x xi := by
    rw [inner_smul_right, real_inner_comm xi x]
    field_simp
  simp_rw [he, smul_eq_mul] at hres
  have hfun : (fun v : Euclid d => Complex.exp ((inner ℝ x v : ℂ) * Complex.I) *
        Prior.angularFourier d f v) =
      fun v => Complex.exp (Complex.I * (inner ℝ x v : ℂ)) * Prior.angularFourier d f v := by
    funext v
    rw [mul_comm (inner ℝ x v : ℂ) Complex.I]
  rw [hfun] at hres
  have h2 := congrArg Complex.re hres
  rw [Complex.smul_re] at h2
  change _ = ((f x : ℝ) : ℂ).re at h2
  rw [Complex.ofReal_re] at h2
  exact h2

end HermitianNative

end
end Papers.CateLrNov22
