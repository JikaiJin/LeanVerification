module
public import Papers.GeneralFunctional.Helpers.PopulationAnchorTransport
public import Papers.GeneralFunctional.AlignmentV2SupportComponents

/-! Mixed second-limit transport for actual population curves at a fixed anchor. -/
public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace Papers.GeneralFunctional.PopulationAnchorTransport
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Suppose [the three original time radii are positive](hyp:ha),
[the three modulated time radii are positive](hyp:hb), and
[the original](hyp:hLaw) and [modulated probability paths](hyp:hLawM) are affine signed-measure perturbations of the same anchor on their respective intervals.
If [the multiplier takes only the values plus and minus one](hyp:hSign),
[its positive region is measurable](hyp:hS), [the original nuisance functions represent the original L2 classes](hyp:hf),
and [the time-modulated functions represent the modulated L2 classes](hyp:hfM), then
[convergence of the original mixed second difference in the anchor L2 space](hyp:hLimit)
implies [convergence of the modulated mixed second difference to the same limit](goal).

The indices 0, 1, and 2 denote the sum and the two axes, respectively. -/
-- @node: second_limit_sign_time_transport
lemma second_limit_sign_time_transport
    (P : ProbabilityMeasure (Z × W))
    (D DM : Fin 3 → SignedMeasure (Z × W))
    (F FM : Fin 3 → ℝ → ProbabilityMeasure (Z × W))
    (a b : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hLaw : ∀ i s, |s| ≤ a i →
      (F i s : Measure (Z × W)).toSignedMeasure =
        (P : Measure (Z × W)).toSignedMeasure + s • D i)
    (hLawM : ∀ i s, |s| ≤ b i →
      (FM i s : Measure (Z × W)).toSignedMeasure =
        (P : Measure (Z × W)).toSignedMeasure + s • DM i)
    (η : (i : Fin 3) → (s : ℝ) → PopulationL2 (F i s))
    (ηM : (i : Fin 3) → (s : ℝ) → PopulationL2 (FM i s))
    (f : Fin 3 → ℝ → Z → ℝ) (ψ : Z → ℝ)
    (hSign : ∀ z, ψ z = 1 ∨ ψ z = -1)
    (hS : MeasurableSet {z | ψ z = 1})
    (hf : ∀ i s, |s| ≤ a i → Assumptions.IsSelectedL2Version
      (trainingMarginal (F i s) : Measure Z) (η i s) (f i s))
    (hfM : ∀ i s, |s| ≤ b i → Assumptions.IsSelectedL2Version
      (trainingMarginal (FM i s) : Measure Z) (ηM i s)
        (fun z => f i (s * ψ z) z))
    (base v : PopulationL2 P)
    (hLimit : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ •
      (PopulationAnchorView.view (trainingMarginal P : Measure Z)
          (trainingMarginal (F 0 t) : Measure Z) (η 0 t)
        - PopulationAnchorView.view (trainingMarginal P : Measure Z)
          (trainingMarginal (F 1 t) : Measure Z) (η 1 t)
        - PopulationAnchorView.view (trainingMarginal P : Measure Z)
          (trainingMarginal (F 2 t) : Measure Z) (η 2 t) + base))
      (𝓝[≠] (0 : ℝ)) (𝓝 v)) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ •
      (PopulationAnchorView.view (trainingMarginal P : Measure Z)
          (trainingMarginal (FM 0 t) : Measure Z) (ηM 0 t)
        - PopulationAnchorView.view (trainingMarginal P : Measure Z)
          (trainingMarginal (FM 1 t) : Measure Z) (ηM 1 t)
        - PopulationAnchorView.view (trainingMarginal P : Measure Z)
          (trainingMarginal (FM 2 t) : Measure Z) (ηM 2 t) + base))
      (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
  have hSplice (i : Fin 3) := sign_curve_eventually_eq P (D i) (DM i)
    (F i) (FM i) (a i) (b i) (ha i) (hb i) (hLaw i) (hLawM i)
    (η i) (ηM i) (f i) ψ hSign hS (hf i) (hfM i)
  exact DirectLawL2Transport.spliced_second_limit
    (trainingMarginal P : Measure Z) {z | ψ z = 1} hS base v
    _ _ _ _ _ _ (hSplice 0) (hSplice 1) (hSplice 2) hLimit

end Papers.GeneralFunctional.PopulationAnchorTransport
