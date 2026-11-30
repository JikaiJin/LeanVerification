module
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Prod

public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.MixtureDensityComponents
variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- With [the function `L` with input and output type `Θ → Ω → ENNReal`](hyp:L); [measurability of `(Function.uncurry L)`](hyp:hL), [The function `fun θ => P.withDensity (L θ)` is measurable](goal). -/
lemma measurable_density_laws (P : Measure Ω) [SFinite P]
    (L : Θ → Ω → ℝ≥0∞) (hL : Measurable (Function.uncurry L)) :
    Measurable (fun θ => P.withDensity (L θ)) := by
  have heq : (fun θ => P.withDensity (L θ)) = (Kernel.const Θ P).withDensity L := by
    funext θ
    rw [Kernel.withDensity_apply _ hL]
    rfl
  rw [heq]
  exact Kernel.measurable _

/-- Assume [the function `L` of type `Θ → Ω → ℝ≥0∞`](hyp:L); [`(Function.uncurry L)` is measurable](hyp:hL). Then [A prior mixture of laws with a common reference has the prior-averaged density. The whole-experiment likelihood can be supplied as L](goal). -/
theorem mixture_withDensity_eq (π : Measure Θ) [SFinite π]
    (P : Measure Ω) [SFinite P]
    (L : Θ → Ω → ℝ≥0∞) (hL : Measurable (Function.uncurry L)) :
    π.bind (fun θ => P.withDensity (L θ)) =
      P.withDensity (fun x => ∫⁻ θ, L θ x ∂π) := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_density_laws P L hL).aemeasurable,
    withDensity_apply _ hs]
  simp_rw [withDensity_apply _ hs]
  exact lintegral_lintegral_swap hL.aemeasurable

end Papers.GeneralFunctional.MixtureDensityComponents
