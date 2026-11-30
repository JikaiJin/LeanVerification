module
public import Papers.GeneralFunctional.Helpers.PresentationBridges
public import Papers.GeneralFunctional.Helpers.Regression
public import Papers.GeneralFunctional.Helpers.PopulationAffineDomination

/-! Fixed-anchor realizations are used only where finite measure domination is proved. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationAnchorView
variable {X : Type*} [MeasurableSpace X]

/-- For [an anchor measure](hyp:μ), [a population measure](hyp:ν), and [a square-integrable population class](hyp:v), [the anchor view](goal) is the anchor L2 presentation of the population class representative. This presentation is zero if that representative is not square integrable under the anchor. -/
noncomputable def view (μ ν : Measure X) (v : Lp ℝ 2 ν) : Lp ℝ 2 μ :=
  presentationL2 μ (v : X → ℝ)

/-- For [a domination factor](hyp:c) that [is finite](hyp:hc), if [the anchor measure is bounded by that factor times the population measure](hyp:hdom), then [every population L2 class representative is square integrable under the anchor](goal). -/
lemma representative_memLp (μ ν : Measure X) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hdom : μ ≤ c • ν) (v : Lp ℝ 2 ν) : MemLp (v : X → ℝ) 2 μ :=
  (Lp.memLp v).of_measure_le_smul hc hdom

/-- For [a domination factor](hyp:c) that [is finite](hyp:hc), suppose [the anchor measure is bounded by that factor times the population measure](hyp:hdom) and [the function is a selected representative of the population L2 class](hyp:hf). Then [the same function is a selected representative of its anchor view](goal). -/
lemma selectedVersion (μ ν : Measure X) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hdom : μ ≤ c • ν) (v : Lp ℝ 2 ν) (f : X → ℝ)
    (hf : Assumptions.IsSelectedL2Version ν v f) :
    Assumptions.IsSelectedL2Version μ (view μ ν v) f := by
  obtain ⟨_, hfMem, hfEq⟩ := hf
  have hm : MemLp f 2 μ := hfMem.of_measure_le_smul hc hdom
  have hv : MemLp (v : X → ℝ) 2 μ := representative_memLp μ ν c hc hdom v
  have hae : f =ᵐ[μ] (v : X → ℝ) :=
    (selectedVersion_ae_eq v f ⟨hfMem.aestronglyMeasurable, hfMem, hfEq⟩).filter_mono
      (Measure.absolutelyContinuous_of_le_smul hdom).ae_le
  refine ⟨hm.aestronglyMeasurable, hm, ?_⟩
  change hm.toLp f = presentationL2 μ (v : X → ℝ)
  rw [presentationL2, dif_pos hv]
  exact (hm.toLp_eq_toLp_iff hv).mpr hae

/-- For [a domination factor](hyp:c) that [is finite](hyp:hc), if [the anchor measure is bounded by that factor times the population measure](hyp:hdom) and [the function is a selected representative of the population L2 class](hyp:hf), then [the function's anchor L2 presentation equals the anchor view of that class](goal). -/
-- keep: Public selected-presentation to fixed-anchor L2-view identity retained on its
-- explicit finite-domination domain.
lemma presentation_eq_view (μ ν : Measure X) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hdom : μ ≤ c • ν) (v : Lp ℝ 2 ν) (f : X → ℝ)
    (hf : Assumptions.IsSelectedL2Version ν v f) :
    presentationL2 μ f = view μ ν v :=
  presentationL2_eq_class _ _ (selectedVersion μ ν c hc hdom v f hf)

section ProbabilityPath
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- If [the time radius is positive](hyp:ha), [the probability-law path equals the baseline law plus time times a fixed signed direction throughout the two-sided interval](hyp:hLaw), and [the time lies within half that radius](hyp:ht), then [the baseline covariate marginal is bounded by twice the path's covariate marginal at that time](goal). -/
lemma marginal_reverse_domination
    (P : ProbabilityMeasure (Z × W)) (D : SignedMeasure (Z × W))
    (F : ℝ → ProbabilityMeasure (Z × W)) (a : ℝ) (ha : 0 < a)
    (hLaw : ∀ s : ℝ, |s| ≤ a →
      (F s : Measure (Z × W)).toSignedMeasure =
        (P : Measure (Z × W)).toSignedMeasure + s • D)
    (t : ℝ) (ht : |t| ≤ a / 2) :
    (trainingMarginal P : Measure Z) ≤
      (2 : ℝ≥0∞) • (trainingMarginal (F t) : Measure Z) :=
  Case1FeasibilityComponents.training_marginal_domination (F t) P
    (PopulationAffineDomination.base_le_twice_affine_probability P D F a ha hLaw t ht)

/-- Suppose [the time radius is positive](hyp:ha), [the probability laws follow a fixed affine signed direction throughout the two-sided interval](hyp:hLaw), and [the function family gives selected representatives of the population L2 classes on that interval](hyp:hf). At [any time within half the radius](hyp:ht), [the same function represents the class's view under the baseline covariate marginal](goal). -/
lemma population_path_selectedVersion
    (P : ProbabilityMeasure (Z × W)) (D : SignedMeasure (Z × W))
    (F : ℝ → ProbabilityMeasure (Z × W)) (a : ℝ) (ha : 0 < a)
    (hLaw : ∀ s : ℝ, |s| ≤ a →
      (F s : Measure (Z × W)).toSignedMeasure =
        (P : Measure (Z × W)).toSignedMeasure + s • D)
    (η : (s : ℝ) → PopulationL2 (F s)) (f : ℝ → Z → ℝ)
    (hf : ∀ s : ℝ, |s| ≤ a → Assumptions.IsSelectedL2Version
      (trainingMarginal (F s) : Measure Z) (η s) (f s))
    (t : ℝ) (ht : |t| ≤ a / 2) :
    Assumptions.IsSelectedL2Version (trainingMarginal P : Measure Z)
      (view (trainingMarginal P : Measure Z)
        (trainingMarginal (F t) : Measure Z) (η t)) (f t) := by
  have htFull : |t| ≤ a := ht.trans (by linarith)
  exact selectedVersion _ _ 2 (by norm_num)
    (marginal_reverse_domination P D F a ha hLaw t ht) _ _ (hf t htFull)

/-- Suppose [the time radius is positive](hyp:ha), [the probability-law path is affine in a fixed signed direction throughout the two-sided interval](hyp:hLaw), and [the functions represent the population L2 classes throughout that interval](hyp:hf). At [a time within half the radius](hyp:ht), [the function's L2 presentation under the baseline marginal equals the anchor view of its population class](goal). -/
lemma population_path_presentation_eq_view
    (P : ProbabilityMeasure (Z × W)) (D : SignedMeasure (Z × W))
    (F : ℝ → ProbabilityMeasure (Z × W)) (a : ℝ) (ha : 0 < a)
    (hLaw : ∀ s : ℝ, |s| ≤ a →
      (F s : Measure (Z × W)).toSignedMeasure =
        (P : Measure (Z × W)).toSignedMeasure + s • D)
    (η : (s : ℝ) → PopulationL2 (F s)) (f : ℝ → Z → ℝ)
    (hf : ∀ s : ℝ, |s| ≤ a → Assumptions.IsSelectedL2Version
      (trainingMarginal (F s) : Measure Z) (η s) (f s))
    (t : ℝ) (ht : |t| ≤ a / 2) :
    presentationL2 (trainingMarginal P : Measure Z) (f t) =
      view (trainingMarginal P : Measure Z)
        (trainingMarginal (F t) : Measure Z) (η t) :=
  presentationL2_eq_class _ _
    (population_path_selectedVersion P D F a ha hLaw η f hf t ht)
/- The derivative comparison below uses a neighborhood only; it does not alter
the original or modulation intervals in any source-facing feasibility statement. -/
/-- If [the time radius is positive](hyp:ha), [the probability-law path follows a fixed affine signed direction throughout the two-sided interval](hyp:hLaw), and [the functions are selected representatives of the population L2 classes on that interval](hyp:hf), then [the function presentations have the proposed derivative at zero under the baseline marginal if and only if the population classes' anchor views have that same derivative](goal). -/
lemma population_path_hasDerivAt_iff
    (P : ProbabilityMeasure (Z × W)) (D : SignedMeasure (Z × W))
    (F : ℝ → ProbabilityMeasure (Z × W)) (a : ℝ) (ha : 0 < a)
    (hLaw : ∀ s : ℝ, |s| ≤ a →
      (F s : Measure (Z × W)).toSignedMeasure =
        (P : Measure (Z × W)).toSignedMeasure + s • D)
    (η : (s : ℝ) → PopulationL2 (F s)) (f : ℝ → Z → ℝ)
    (hf : ∀ s : ℝ, |s| ≤ a → Assumptions.IsSelectedL2Version
      (trainingMarginal (F s) : Measure Z) (η s) (f s))
    (u : PopulationL2 P) :
    HasDerivAt (fun t => presentationL2 (trainingMarginal P : Measure Z) (f t)) u 0 ↔
      HasDerivAt (fun t => view (trainingMarginal P : Measure Z)
        (trainingMarginal (F t) : Measure Z) (η t)) u 0 := by
  have hI : Set.Ioo (-(a / 2)) (a / 2) ∈ nhds (0 : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have heq : (fun t => presentationL2 (trainingMarginal P : Measure Z) (f t))
      =ᶠ[nhds (0 : ℝ)] (fun t => view (trainingMarginal P : Measure Z)
        (trainingMarginal (F t) : Measure Z) (η t)) := by
    filter_upwards [hI] with t ht
    exact population_path_presentation_eq_view P D F a ha hLaw η f hf t
      (le_of_lt (abs_lt.mpr ht))
  exact ⟨fun h => h.congr_of_eventuallyEq heq.symm,
    fun h => h.congr_of_eventuallyEq heq⟩
end ProbabilityPath
end Papers.GeneralFunctional.PopulationAnchorView
