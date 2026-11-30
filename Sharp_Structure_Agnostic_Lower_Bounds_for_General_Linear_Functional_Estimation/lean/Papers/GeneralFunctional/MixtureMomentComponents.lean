module
public import Mathlib.MeasureTheory.Measure.Prod

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.MixtureMomentComponents
variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- Assume [the quantitative bound `Θ → Ω → ℝ≥0∞`](hyp:L), and [measurability of `(Function.uncurry L)`](hyp:hL). Then [Tonelli expresses the squared mixture likelihood through two independent
prior draws. Nonnegative extended integrals retain possible infinite moments](goal).

The conclusion in notation is `∫⁻ (x : Ω), (∫⁻ (θ : Θ), L θ x ∂π) ^ 2 ∂P = ∫⁻ (a : Θ × Θ), ∫⁻ (x : Ω), L a.1 x * L a.2 x ∂P ∂π.prod π`. -/
theorem mixture_second_moment_lintegral
    (π : Measure Θ) [SFinite π] (P : Measure Ω) [SFinite P]
    (L : Θ → Ω → ℝ≥0∞) (hL : Measurable (Function.uncurry L)) :
    (∫⁻ x, (∫⁻ θ, L θ x ∂π) ^ 2 ∂P) =
      ∫⁻ a : Θ × Θ, ∫⁻ x, L a.1 x * L a.2 x ∂P ∂π.prod π := by
  have hpair : Measurable (fun xa : Ω × (Θ × Θ) =>
      L xa.2.1 xa.1 * L xa.2.2 xa.1) :=
    (hL.comp (measurable_snd.fst.prodMk measurable_fst)).mul
      (hL.comp (measurable_snd.snd.prodMk measurable_fst))
  calc
    _ = ∫⁻ x, ∫⁻ a : Θ × Θ, L a.1 x * L a.2 x ∂π.prod π ∂P := by
      apply lintegral_congr
      intro x
      have hx : Measurable (fun θ => L θ x) := hL.comp (measurable_id.prodMk measurable_const)
      rw [pow_two, lintegral_prod_mul hx.aemeasurable hx.aemeasurable]
    _ = _ := lintegral_lintegral_swap hpair.aemeasurable

end Papers.GeneralFunctional.MixtureMomentComponents
