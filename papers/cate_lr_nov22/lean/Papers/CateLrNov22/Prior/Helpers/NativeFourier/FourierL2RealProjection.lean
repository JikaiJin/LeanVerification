module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.FourierHermitianEnergy
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal FourierTransform InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.FourierL2RealProjection

/-- In [dimension d](hyp:d), [the complex L² space](goal) consists of complex-valued,
square-integrable functions on Euclidean space, identified up to equality almost everywhere
with respect to Lebesgue measure. -/
abbrev L2C (d : ℕ) := Lp ℂ 2 (volume : Measure (Euclid d))

/-- [The Fourier transform of the complex conjugate of a function at a frequency equals
the complex conjugate of its Fourier transform at the opposite frequency](goal). -/
lemma raw_conjugate {d : ℕ} (f : Euclid d → ℂ) (ξ : Euclid d) :
    𝓕 (fun x => (starRingEnd ℂ) (f x)) ξ = (starRingEnd ℂ) (𝓕 f (-ξ)) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  have hc : (starRingEnd ℂ) (∫ x : Euclid d,
      Complex.exp ((↑(-2 * Real.pi * ⟪x, -ξ⟫_ℝ) * Complex.I)) * f x) =
      ∫ x : Euclid d, (starRingEnd ℂ)
        (Complex.exp ((↑(-2 * Real.pi * ⟪x, -ξ⟫_ℝ) * Complex.I)) * f x) :=
    (Complex.conjLIE.toLinearIsometry.integral_comp_comm _).symm
  simp only [smul_eq_mul]
  rw [hc]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    change Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I)) * (starRingEnd ℂ) (f x) =
      (starRingEnd ℂ) (Complex.exp ((↑(-2 * Real.pi * ⟪x, -ξ⟫_ℝ) * Complex.I)) * f x)
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
    congr 2
    push_cast
    ring)

/-- In [dimension d](hyp:d), [complex conjugation on L²](goal) is the continuous
real-linear operator that conjugates function values. -/
def conjugate {d : ℕ} : L2C d →L[ℝ] L2C d :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

/-- In [dimension d](hyp:d), [reflection on complex L²](goal) is the continuous
complex-linear operator that evaluates a function at the negative of its argument. -/
def reflect {d : ℕ} : L2C d →L[ℂ] L2C d :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Euclid d => -x)
    (Measure.measurePreserving_neg volume)).toContinuousLinearMap

/-- In [dimension d](hyp:d), [projection onto real-valued L² functions](goal) is the
continuous real-linear operator that takes real parts and regards them as complex values. -/
def realProjection {d : ℕ} : L2C d →L[ℝ] L2C d :=
  (Complex.ofRealCLM.compLpL 2 volume).comp (Complex.reCLM.compLpL 2 volume)

/-- [The L² conjugation operator agrees almost everywhere, with respect to Lebesgue
measure, with pointwise complex conjugation of the original function](goal). -/
lemma conjugate_ae {d : ℕ} (f : L2C d) :
    (conjugate f : Euclid d → ℂ) =ᵐ[volume] (fun x => (starRingEnd ℂ) (f x)) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f

/-- [The L² reflection operator agrees almost everywhere, with respect to Lebesgue
measure, with evaluating the original function at the negative argument](goal). -/
lemma reflect_ae {d : ℕ} (f : L2C d) :
    (reflect f : Euclid d → ℂ) =ᵐ[volume] (fun x => f (-x)) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

/-- [The real projection of a complex L² function agrees almost everywhere, with respect
to Lebesgue measure, with its pointwise real part viewed as a complex number](goal). -/
lemma realProjection_ae {d : ℕ} (f : L2C d) :
    (realProjection f : Euclid d → ℂ) =ᵐ[volume] (fun x => ((f x).re : ℂ)) := by
  filter_upwards [Complex.reCLM.coeFn_compLp f,
    Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp f)] with x hr ho
  change (Complex.ofRealCLM.compLp (Complex.reCLM.compLp f)) x = _
  rw [ho, hr]
  rfl

/-- [Projecting a complex L² function onto its real part equals taking its real-valued
L² real part and then embedding that function into complex L²](goal). -/
lemma realProjection_source {d : ℕ} (f : L2C d) :
    realProjection f = complexifyL2 (Complex.reCLM.compLp f) := rfl

/-- [The real projection of a complex L² function equals half the sum of the function
and its complex conjugate](goal). -/
lemma realProjection_eq_half {d : ℕ} (f : L2C d) :
    realProjection f = (1 / 2 : ℂ) • (f + conjugate f) := by
  apply Lp.ext
  filter_upwards [realProjection_ae f, Lp.coeFn_smul (1 / 2 : ℂ) (f + conjugate f),
    Lp.coeFn_add f (conjugate f), conjugate_ae f] with x hr hs ha hc
  rw [hr, hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ha]
  simp only [Pi.add_apply]
  rw [hc]
  apply Complex.ext <;> simp <;> ring

/-- For [a complex-valued Schwartz function](hyp:φ) on [d-dimensional Euclidean
space](hyp:d), [its conjugate Schwartz function](goal) takes the complex conjugate
of each function value. -/
def conjugateSchwartz {d : ℕ} (φ : SchwartzMap (Euclid d) ℂ) : SchwartzMap (Euclid d) ℂ :=
  φ.postcompCLM Complex.conjCLE.toContinuousLinearMap

/-- For [a complex-valued Schwartz function](hyp:φ) on [d-dimensional Euclidean
space](hyp:d), [its reflected Schwartz function](goal) evaluates the original function
at the negative of each argument. -/
def reflectSchwartz {d : ℕ} (φ : SchwartzMap (Euclid d) ℂ) : SchwartzMap (Euclid d) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := Euclid d)) φ

/-- [Conjugating the L² class of a Schwartz function gives the same L² element as
first conjugating the Schwartz function and then taking its L² class](goal). -/
lemma conjugate_toLp {d : ℕ} (φ : SchwartzMap (Euclid d) ℂ) :
    conjugate (φ.toLp 2 volume) = (conjugateSchwartz φ).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [conjugate_ae (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
    (conjugateSchwartz φ).coeFn_toLp 2 volume] with x hc hφ hφc
  rw [hc, hφ, hφc]
  rfl

/-- [Reflecting the L² class of a Schwartz function gives the same L² element as
first reflecting the Schwartz function and then taking its L² class](goal). -/
lemma reflect_toLp {d : ℕ} (φ : SchwartzMap (Euclid d) ℂ) :
    reflect (φ.toLp 2 volume) = (reflectSchwartz φ).toLp 2 volume := by
  apply Lp.ext
  have hneg := (Measure.measurePreserving_neg (volume : Measure (Euclid d))).quasiMeasurePreserving.ae
    (φ.coeFn_toLp 2 volume)
  filter_upwards [reflect_ae (φ.toLp 2 volume), hneg,
    (reflectSchwartz φ).coeFn_toLp 2 volume] with x hr hφ hφr
  rw [hr, hφ, hφr]
  rfl

/-- [The Fourier transform of a conjugated Schwartz function equals the reflection
of the complex conjugate of its Fourier transform](goal). -/
lemma fourier_conjugateSchwartz {d : ℕ} (φ : SchwartzMap (Euclid d) ℂ) :
    𝓕 (conjugateSchwartz φ) = reflectSchwartz (conjugateSchwartz (𝓕 φ)) := by
  ext ξ
  change 𝓕 (fun x => (starRingEnd ℂ) (φ x)) ξ = (starRingEnd ℂ) (𝓕 (φ : Euclid d → ℂ) (-ξ))
  exact raw_conjugate (φ : Euclid d → ℂ) ξ

/-- [The L² Fourier transform of a conjugated function equals the reflection of the
complex conjugate of its L² Fourier transform](goal). -/
lemma fourier_conjugate {d : ℕ} (f : L2C d) :
    𝓕 (conjugate f) = reflect (conjugate (𝓕 f)) := by
  let p := fun f : L2C d => 𝓕 (conjugate f) = reflect (conjugate (𝓕 f))
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := Euclid d) (F := ℂ) (p := 2)
      (μ := volume) ENNReal.ofNat_ne_top) f
  · apply isClosed_eq
    · exact continuous_fourier.comp conjugate.continuous
    · exact reflect.continuous.comp (conjugate.continuous.comp continuous_fourier)
  · intro φ
    change 𝓕 (conjugate (φ.toLp 2 volume)) = reflect (conjugate (𝓕 (φ.toLp 2 volume)))
    simp only [conjugate_toLp, SchwartzMap.toLp_fourier_eq, reflect_toLp]
    rw [fourier_conjugateSchwartz]

/-- [The Fourier transform of the real projection of an L² function equals half the
sum of its Fourier transform and the reflected complex conjugate of that transform](goal). -/
lemma fourier_realProjection {d : ℕ} (f : L2C d) :
    𝓕 (realProjection f) = (1 / 2 : ℂ) • (𝓕 f + reflect (conjugate (𝓕 f))) := by
  rw [realProjection_eq_half, FourierTransform.fourier_smul, FourierTransform.fourier_add, fourier_conjugate]

/-- [The Fourier transform of the real projection agrees almost everywhere, with respect
to Lebesgue measure, with the Hermitian part of the original Fourier transform: the average
of its value at each frequency and its conjugate at the opposite frequency](goal). -/
lemma fourier_realProjection_ae {d : ℕ} (f : L2C d) :
    ((𝓕 (realProjection f) : L2C d) : Euclid d → ℂ) =ᵐ[volume]
      FourierHermitianEnergy.hermitianPart (fun ξ => (𝓕 f) ξ) := by
  rw [fourier_realProjection]
  have hneg := (Measure.measurePreserving_neg (volume : Measure (Euclid d))).quasiMeasurePreserving.ae
    (conjugate_ae (𝓕 f))
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (𝓕 f + reflect (conjugate (𝓕 f))),
    Lp.coeFn_add (𝓕 f) (reflect (conjugate (𝓕 f))), reflect_ae (conjugate (𝓕 f)), hneg]
    with ξ hs ha hr hc
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ha]
  simp only [Pi.add_apply]
  rw [hr, hc]
  simp only [FourierHermitianEnergy.hermitianPart, starRingEnd_apply]
  ring

end Papers.CateLrNov22.Prior.NativeFourier.FourierL2RealProjection
