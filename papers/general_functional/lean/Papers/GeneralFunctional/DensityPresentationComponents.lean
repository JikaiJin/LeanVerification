module
public import Papers.GeneralFunctional.Helpers.MeasureModel
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.DensityPresentationComponents
variable {Ω : Type*} [MeasurableSpace Ω]

/-- [A real density representing a probability law is absolutely integrable under its reference measure](goal). Use [the reference measure](hyp:μ), [the probability law](hyp:P), and [the real function with its density representation certificate](hyp:p,hp). -/
lemma represented_density_integrable (μ : Measure Ω) (P : ProbabilityMeasure Ω)
    (p : Ω → ℝ) (hp : RepresentsDensity μ P p) : Integrable p μ := by
  have hmass : (∫⁻ x, ENNReal.ofReal (p x) ∂μ) = 1 := by
    have h := congrArg (fun ν : Measure Ω => ν Set.univ) hp.2.2
    simpa [withDensity_apply _ MeasurableSet.univ] using h
  refine ⟨hp.1.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp.2.1).mpr ?_⟩
  rw [hmass]
  exact ENNReal.one_lt_top

/-- [The signed measure of a represented real density equals the signed measure of its probability law](goal). Use [the reference measure](hyp:μ), [the probability law](hyp:P), and [its represented real density](hyp:p,hp). -/
lemma represented_density_signed (μ : Measure Ω) (P : ProbabilityMeasure Ω)
    (p : Ω → ℝ) (hp : RepresentsDensity μ P p) :
    μ.withDensityᵥ p = (P : Measure Ω).toSignedMeasure := by
  ext s hs
  rw [withDensityᵥ_apply (represented_density_integrable μ P p hp) hs,
    Measure.toSignedMeasure_apply_measurable hs]
  rw [Measure.real, ← hp.2.2, withDensity_apply _ hs]
  exact integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hp.2.1)
    hp.1.aestronglyMeasurable.restrict

/-- [The endpoint density equals the anchor density plus t times the direction density almost everywhere under the reference](goal). Use [the reference and endpoint laws](hyp:μ,P,Q), [their represented densities](hyp:p,q,hp,hq), [an integrable direction density](hyp:g,hg), [the real path parameter](hyp:t), and [the actual signed affine law identity](hyp:hpath). No pointwise density equality is asserted. -/
lemma density_ae_eq_of_signed_affine (μ : Measure Ω)
    (P Q : ProbabilityMeasure Ω) (p q g : Ω → ℝ)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity μ Q q)
    (hg : Integrable g μ) (t : ℝ)
    (hpath : (Q : Measure Ω).toSignedMeasure =
      (P : Measure Ω).toSignedMeasure + t • μ.withDensityᵥ g) :
    q =ᵐ[μ] (fun x => p x + t * g x) := by
  have hpI := represented_density_integrable μ P p hp
  have hqI := represented_density_integrable μ Q q hq
  apply hqI.ae_eq_of_withDensityᵥ_eq (hpI.add (hg.const_mul t))
  calc
    _ = (Q : Measure Ω).toSignedMeasure := represented_density_signed μ Q q hq
    _ = (P : Measure Ω).toSignedMeasure + t • μ.withDensityᵥ g := hpath
    _ = μ.withDensityᵥ p + t • μ.withDensityᵥ g := by
      rw [represented_density_signed μ P p hp]
    _ = _ := by
      rw [withDensityᵥ_add hpI (hg.const_mul t)]
      congr 1
      simpa only [smul_eq_mul] using (withDensityᵥ_smul' (μ := μ) g t).symm

/-- [The affine raw density represents the actual endpoint probability law](goal). Use [the reference and endpoint laws](hyp:μ,P,Q), [their represented densities](hyp:p,q,hp,hq), [a measurable integrable direction density](hyp:g,hgm,hg), [the path parameter](hyp:t), and [the signed affine law identity](hyp:hpath). -/
lemma affine_density_represents (μ : Measure Ω)
    (P Q : ProbabilityMeasure Ω) (p q g : Ω → ℝ)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity μ Q q)
    (hgm : Measurable g) (hg : Integrable g μ) (t : ℝ)
    (hpath : (Q : Measure Ω).toSignedMeasure =
      (P : Measure Ω).toSignedMeasure + t • μ.withDensityᵥ g) :
    RepresentsDensity μ Q (fun x => p x + t * g x) := by
  have hae := density_ae_eq_of_signed_affine μ P Q p q g hp hq hg t hpath
  refine ⟨hp.1.add (measurable_const.mul hgm), ?_, ?_⟩
  · filter_upwards [hae, hq.2.1] with x hx h0
    simpa only [← hx] using h0
  · rw [← hq.2.2]
    exact withDensity_congr_ae (hae.symm.fun_comp ENNReal.ofReal)

/-- [The endpoint density has finite essential supremum distance from the anchor density](goal). Use [the reference and endpoint laws](hyp:μ,P,Q), [their represented densities](hyp:p,q,hp,hq), [a measurable integrable direction with finite essential supremum norm](hyp:g,hgm,hg,hbound), [the real path parameter](hyp:t), and [the signed affine law identity](hyp:hpath). Arbitrary null-set versions of either represented density are allowed. -/
lemma affine_density_error_lt_top (μ : Measure Ω)
    (P Q : ProbabilityMeasure Ω) (p q g : Ω → ℝ)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity μ Q q)
    (hgm : Measurable g) (hg : Integrable g μ)
    (hbound : eLpNorm g ⊤ μ < ⊤) (t : ℝ)
    (hpath : (Q : Measure Ω).toSignedMeasure =
      (P : Measure Ω).toSignedMeasure + t • μ.withDensityᵥ g) :
    eLpNorm (fun x => q x - p x) ⊤ μ < ⊤ := by
  have hae := density_ae_eq_of_signed_affine μ P Q p q g hp hq hg t hpath
  have hdiff : (fun x => q x - p x) =ᵐ[μ] (fun x => t * g x) := by
    filter_upwards [hae] with x hx
    rw [hx]
    ring
  rw [eLpNorm_congr_ae hdiff]
  exact ((show MemLp g ⊤ μ from ⟨hgm.aestronglyMeasurable, hbound⟩).const_mul t).2

end Papers.GeneralFunctional.DensityPresentationComponents
