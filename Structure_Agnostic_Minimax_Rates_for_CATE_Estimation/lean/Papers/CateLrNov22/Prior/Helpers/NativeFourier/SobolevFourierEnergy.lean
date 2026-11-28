module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternFourierPrerequisites
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.SobolevFourierEnergy

/-- For [a real square-integrable function f on Euclidean space](hyp:f) and
[an angular frequency ξ](hyp:ξ), the [angular-frequency Fourier value](goal)
is the square-integrable Fourier transform of the complexification of f evaluated
at ξ divided by two pi. -/
def l2Angular {d : ℕ} (f : Lp ℝ 2 (volume : Measure (Euclid d))) (ξ : Euclid d) : ℂ :=
  (𝓕 (complexifyL2 f)) ((2 * Real.pi)⁻¹ • ξ)

/-- [The angular-frequency Fourier transform of any real square-integrable
function f is measurable](goal). -/
lemma ell2Angular_measurable {d : ℕ} (f : Lp ℝ 2 (volume : Measure (Euclid d))) :
    Measurable (l2Angular f) := by
  unfold l2Angular
  exact (Lp.stronglyMeasurable (𝓕 (complexifyL2 f))).measurable.comp
    (by fun_prop : Measurable (fun ξ : Euclid d => (2 * Real.pi)⁻¹ • ξ))

/-- If [f belongs to the whole-space Sobolev class of order s](hyp:hf), then
[its squared angular-frequency Fourier magnitude, weighted by one plus squared
frequency norm raised to s, is integrable](goal). -/
lemma weighted_integrable {d : ℕ} (s : ℝ) (f : Lp ℝ 2 (volume : Measure (Euclid d)))
    (hf : f ∈ wholeSobolev d s) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖l2Angular f ξ‖ ^ 2) :=
  MaternFourierPrerequisites.weighted_energy_integrable (l2Angular f) s
    (ell2Angular_measurable f).aestronglyMeasurable hf

/-- If [f belongs to the whole-space Sobolev class of order s](hyp:hf), then
[the integral of its squared angular-frequency Fourier magnitude weighted by
one plus squared frequency norm raised to s equals its squared Bessel norm,
viewed as a real number](goal). -/
lemma integral_eq_bessel_toReal {d : ℕ} (s : ℝ)
    (f : Lp ℝ 2 (volume : Measure (Euclid d))) (hf : f ∈ wholeSobolev d s) :
    (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖l2Angular f ξ‖ ^ 2) = (besselNormSq s f).toReal := by
  have hn (ξ : Euclid d) : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ s * ‖l2Angular f ξ‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  have he : ENNReal.ofReal (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖l2Angular f ξ‖ ^ 2) =
      besselNormSq s f := by
    rw [ofReal_integral_eq_lintegral_ofReal (weighted_integrable s f hf) (ae_of_all _ hn)]
    unfold besselNormSq
    apply lintegral_congr
    intro ξ
    change ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖l2Angular f ξ‖ ^ 2) =
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖l2Angular f ξ‖ₑ ^ 2
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← he, ENNReal.toReal_ofReal (integral_nonneg hn)]

/-- For a continuous Sobolev representative G with [order s exceeding half the
dimension](hyp:hs), [the integral of its squared angular-frequency Fourier
magnitude weighted by one plus squared frequency norm raised to s equals the
square of its Sobolev norm](goal). -/
lemma integral_eq_norm_sq {d : ℕ} {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (G : ContinuousSobolevRepresentative d s hs) :
    (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖l2Angular G.lp ξ‖ ^ 2) = G.norm ^ 2 := by
  rw [integral_eq_bessel_toReal s G.lp G.mem_wholeSobolev,
    ContinuousSobolevRepresentative.norm, Real.sq_sqrt ENNReal.toReal_nonneg]

end Papers.CateLrNov22.Prior.NativeFourier.SobolevFourierEnergy
