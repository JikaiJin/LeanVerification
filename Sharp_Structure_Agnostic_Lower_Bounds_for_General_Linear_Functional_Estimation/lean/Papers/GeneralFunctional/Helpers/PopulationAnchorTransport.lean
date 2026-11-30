module
public import Papers.GeneralFunctional.Helpers.PopulationAnchorView
public import Papers.GeneralFunctional.BumpFiniteModulationComponents

/-! First-order finite-modulation transport for actual population curves. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.PopulationAnchorTransport
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Suppose [both time radii are positive](hyp:ha,hb), [the original laws follow their affine signed direction](hyp:hLaw), [the modulated laws follow their affine signed direction](hyp:hLawM), [the common function family represents the original population classes](hyp:hf), and [its finite-valued time modulation represents the modulated classes](hyp:hfM). If [the original anchor-view curve has derivative equal to the proposed L2 class at zero](hyp:hD), then [the modulated anchor-view curve has a derivative at zero whose representative equals the finite-valued multiplier times the original derivative almost everywhere under the baseline marginal](goal). -/
-- keep: Direct simple-time first-derivative transport API retained alongside the
-- later pair-frame transport interfaces.
lemma first_derivative_simple_time_transport
    (P : ProbabilityMeasure (Z × W))
    (D DM : SignedMeasure (Z × W))
    (F FM : ℝ → ProbabilityMeasure (Z × W))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hLaw : ∀ s : ℝ, |s| ≤ a →
      (F s : Measure (Z × W)).toSignedMeasure =
        (P : Measure (Z × W)).toSignedMeasure + s • D)
    (hLawM : ∀ s : ℝ, |s| ≤ b →
      (FM s : Measure (Z × W)).toSignedMeasure =
        (P : Measure (Z × W)).toSignedMeasure + s • DM)
    (η : (s : ℝ) → PopulationL2 (F s))
    (ηM : (s : ℝ) → PopulationL2 (FM s))
    (f : ℝ → Z → ℝ) (ψ : SimpleFunc Z ℝ)
    (hf : ∀ s : ℝ, |s| ≤ a → Assumptions.IsSelectedL2Version
      (trainingMarginal (F s) : Measure Z) (η s) (f s))
    (hfM : ∀ s : ℝ, |s| ≤ b → Assumptions.IsSelectedL2Version
      (trainingMarginal (FM s) : Measure Z) (ηM s) (fun z => f (s * ψ z) z))
    (u : PopulationL2 P)
    (hD : HasDerivAt (fun t => PopulationAnchorView.view
      (trainingMarginal P : Measure Z) (trainingMarginal (F t) : Measure Z) (η t)) u 0) :
    ∃ v : PopulationL2 P,
      HasDerivAt (fun t => PopulationAnchorView.view
        (trainingMarginal P : Measure Z) (trainingMarginal (FM t) : Measure Z) (ηM t)) v 0 ∧
      (v : Z → ℝ) =ᵐ[(trainingMarginal P : Measure Z)] (fun z => ψ z * u z) := by
  have hRawD := (PopulationAnchorView.population_path_hasDerivAt_iff
    P D F a ha hLaw η f hf u).mpr hD
  have hI : Set.Ioo (-(a / 2)) (a / 2) ∈ nhds (0 : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hMem : ∀ᶠ t in nhds (0 : ℝ), MemLp (f t) 2 (trainingMarginal P : Measure Z) := by
    filter_upwards [hI] with t ht
    exact (PopulationAnchorView.population_path_selectedVersion
      P D F a ha hLaw η f hf t (le_of_lt (abs_lt.mpr ht))).2.choose
  obtain ⟨_, v, hRawM, hCoeff⟩ := BumpFiniteModulationComponents.simple_time_path
    (trainingMarginal P : Measure Z) f u hMem hRawD ψ
  exact ⟨v, (PopulationAnchorView.population_path_hasDerivAt_iff
    P DM FM b hb hLawM ηM (fun t z => f (t * ψ z) z) hfM v).mp hRawM, hCoeff⟩

/-- Suppose [both time radii are positive](hyp:ha,hb), [the original](hyp:hLaw) and [modulated](hyp:hLawM) probability paths follow their respective affine signed directions, [the multiplier takes only the values plus and minus one](hyp:hSign), and [its positive-sign cell is measurable](hyp:hS). If [the common functions represent the original population classes](hyp:hf) and [their sign-modulated time evaluations represent the modulated classes](hyp:hfM), then [for all times sufficiently close to zero the modulated anchor view equals the original anchor view at that time restricted to the positive cell plus the original anchor view at the negative time restricted to the complementary cell](goal). -/
lemma sign_curve_eventually_eq
    (P : ProbabilityMeasure (Z × W))
    (D DM : SignedMeasure (Z × W))
    (F FM : ℝ → ProbabilityMeasure (Z × W))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hLaw : ∀ s : ℝ, |s| ≤ a →
      (F s : Measure (Z × W)).toSignedMeasure =
        (P : Measure (Z × W)).toSignedMeasure + s • D)
    (hLawM : ∀ s : ℝ, |s| ≤ b →
      (FM s : Measure (Z × W)).toSignedMeasure =
        (P : Measure (Z × W)).toSignedMeasure + s • DM)
    (η : (s : ℝ) → PopulationL2 (F s))
    (ηM : (s : ℝ) → PopulationL2 (FM s))
    (f : ℝ → Z → ℝ) (ψ : Z → ℝ)
    (hSign : ∀ z, ψ z = 1 ∨ ψ z = -1)
    (hS : MeasurableSet {z | ψ z = 1})
    (hf : ∀ s : ℝ, |s| ≤ a → Assumptions.IsSelectedL2Version
      (trainingMarginal (F s) : Measure Z) (η s) (f s))
    (hfM : ∀ s : ℝ, |s| ≤ b → Assumptions.IsSelectedL2Version
      (trainingMarginal (FM s) : Measure Z) (ηM s) (fun z => f (s * ψ z) z)) :
    ∀ᶠ t in nhds (0 : ℝ),
      PopulationAnchorView.view (trainingMarginal P : Measure Z)
          (trainingMarginal (FM t) : Measure Z) (ηM t) =
        BumpFiniteModulationComponents.cutOperator (trainingMarginal P : Measure Z)
            {z | ψ z = 1} hS
            (PopulationAnchorView.view (trainingMarginal P : Measure Z)
              (trainingMarginal (F t) : Measure Z) (η t)) +
          BumpFiniteModulationComponents.cutOperator (trainingMarginal P : Measure Z)
            {z | ψ z = 1}ᶜ hS.compl
            (PopulationAnchorView.view (trainingMarginal P : Measure Z)
              (trainingMarginal (F (-t)) : Measure Z) (η (-t))) := by
  classical
  have hr : 0 < min (a / 2) (b / 2) := lt_min (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
  have htAbs : |t| < min (a / 2) (b / 2) := abs_lt.mpr ht
  have htA : |t| ≤ a / 2 := le_of_lt (htAbs.trans_le (min_le_left _ _))
  have htB : |t| ≤ b / 2 := le_of_lt (htAbs.trans_le (min_le_right _ _))
  have htNeg : |(-t)| ≤ a / 2 := by simpa only [abs_neg] using htA
  have hPlus := PopulationAnchorView.population_path_selectedVersion
    P D F a ha hLaw η f hf t htA
  have hMinus := PopulationAnchorView.population_path_selectedVersion
    P D F a ha hLaw η f hf (-t) htNeg
  have hRaw : (fun z => f (t * ψ z) z) =
      Set.piecewise {z | ψ z = 1} (f t) (f (-t)) := by
    funext z
    change f (t * ψ z) z = if ψ z = 1 then f t z else f (-t) z
    by_cases hz : ψ z = 1
    · rw [if_pos hz, hz, mul_one]
    · have hn : ψ z = -1 := (hSign z).resolve_left hz
      rw [if_neg hz, hn, mul_neg_one]
  calc
    _ = presentationL2 (trainingMarginal P : Measure Z) (fun z => f (t * ψ z) z) :=
      (PopulationAnchorView.population_path_presentation_eq_view
        P DM FM b hb hLawM ηM (fun s z => f (s * ψ z) z) hfM t htB).symm
    _ = presentationL2 (trainingMarginal P : Measure Z)
        (Set.piecewise {z | ψ z = 1} (f t) (f (-t))) := congrArg _ hRaw
    _ = _ := by
      rw [BumpFiniteModulationComponents.presentation_piecewise
        (trainingMarginal P : Measure Z) _ hS (f t) (f (-t))
        hPlus.2.choose hMinus.2.choose]
      rw [PopulationAnchorView.population_path_presentation_eq_view
        P D F a ha hLaw η f hf t htA,
        PopulationAnchorView.population_path_presentation_eq_view
        P D F a ha hLaw η f hf (-t) htNeg]

end Papers.GeneralFunctional.PopulationAnchorTransport
