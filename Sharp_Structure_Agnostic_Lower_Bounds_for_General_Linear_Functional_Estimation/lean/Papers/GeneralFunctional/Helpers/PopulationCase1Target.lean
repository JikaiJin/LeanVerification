module
public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents
public import Papers.GeneralFunctional.Helpers.PopulationCase1Errors

/-! Local target affinity from certified integrated moments and actual population classes. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationCase1Ports
open RieszExtensionCalculusRepair
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- If [every law pair in the model admits a continuous linear extension of the target moments on the function domain](hyp:extensions), [there exists an affine family of moment operators transferred to the anchor population space over the local law rectangle](goal). -/
-- @node: population_case1_local_moment_operators
lemma population_case1_local_moment_operators
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (extensions : ∀ P Q, (P, Q) ∈ model → ∃ L : StrongDual ℝ (PopulationL2 P),
      RieszMomentComponents.IsTargetMomentExtension P Q m₁ H L) :
    Nonempty (LocalAffineMomentOperators μ model P₀ Q₀ R H m₁) := by
  classical
  have h₀ := extensions P₀ Q₀ (LocalRieszLawRectangle.anchor_mem μ model P₀ Q₀ R)
  let A := RieszMomentComponents.momentExtension P₀ Q₀ m₁ H h₀
  have hSpec := RieszMomentComponents.chosen_extension_certified P₀ Q₀ m₁ H h₀
  have hA := hSpec.2.2
  have hIB₀ := hSpec.2.1
  have hma : |-R.a| ≤ R.a := by rw [abs_neg,abs_of_pos R.positive_a]
  have hpa : |R.a| ≤ R.a := by rw [abs_of_pos R.positive_a]
  have hmb : |-R.b| ≤ R.b := by rw [abs_neg,abs_of_pos R.positive_b]
  have hpb : |R.b| ≤ R.b := by rw [abs_of_pos R.positive_b]
  have hza : |(0 : ℝ)| ≤ R.a := by simpa using R.positive_a.le
  have hzb : |(0 : ℝ)| ≤ R.b := by simpa using R.positive_b.le
  have hQBm : RepresentsDensity μ (R.Qpath (-R.a) 0)
      (Definitions.affineDensity R.q₀ R.k₀ (-R.a)) := by
    have hFn : Definitions.twoParameterDensity R.q₀ R.k₀ R.k₁ (-R.a) 0 =
        Definitions.affineDensity R.q₀ R.k₀ (-R.a) := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    rw [← hFn]
    exact R.target_path (-R.a) 0 hma hzb
  have hQBp : RepresentsDensity μ (R.Qpath R.a 0)
      (Definitions.affineDensity R.q₀ R.k₀ R.a) := by
    have hFn : Definitions.twoParameterDensity R.q₀ R.k₀ R.k₁ R.a 0 =
        Definitions.affineDensity R.q₀ R.k₀ R.a := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    rw [← hFn]
    exact R.target_path R.a 0 hpa hzb
  have hQCm : RepresentsDensity μ (R.Qpath 0 (-R.b))
      (Definitions.affineDensity R.q₀ R.k₁ (-R.b)) := by
    have hFn : Definitions.twoParameterDensity R.q₀ R.k₀ R.k₁ 0 (-R.b) =
        Definitions.affineDensity R.q₀ R.k₁ (-R.b) := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    rw [← hFn]
    exact R.target_path 0 (-R.b) hza hmb
  have hQCp : RepresentsDensity μ (R.Qpath 0 R.b)
      (Definitions.affineDensity R.q₀ R.k₁ R.b) := by
    have hFn : Definitions.twoParameterDensity R.q₀ R.k₀ R.k₁ 0 R.b =
        Definitions.affineDensity R.q₀ R.k₁ R.b := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    rw [← hFn]
    exact R.target_path 0 R.b hza hpb
  obtain ⟨Cm,hCm,hBm⟩ := R.population_domination (-R.a) 0 hma hzb
  obtain ⟨Cp,hCp,hBp⟩ := R.population_domination R.a 0 hpa hzb
  have hBmCert := extensions _ _ (R.in_model (-R.a) 0 hma hzb)
  have hBpCert := extensions _ _ (R.in_model R.a 0 hpa hzb)
  have hBmSpec := RieszMomentComponents.chosen_extension_certified _ _ m₁ H hBmCert
  have hBpSpec := RieszMomentComponents.chosen_extension_certified _ _ m₁ H hBpCert
  obtain ⟨B,hB⟩ := TargetDifferentialComponents.directional_extension_from_endpoints
    μ P₀ (R.Ppath (-R.a) 0) (R.Ppath R.a 0) (R.Qpath (-R.a) 0) (R.Qpath R.a 0)
    R.q₀ R.k₀ R.a R.positive_a hQBm hQBp H m₁
    (RieszMomentComponents.momentExtension _ _ m₁ H hBmCert)
    (RieszMomentComponents.momentExtension _ _ m₁ H hBpCert)
    hBmSpec.2.2 hBpSpec.2.2 hBmSpec.2.1 hBpSpec.2.1 Cm Cp hCm hCp hBm hBp
  have hBI (f : Z → ℝ) (hf : f ∈ H) : Integrable (fun z => m₁ z f * R.k₀ z) μ :=
    (TargetDifferentialComponents.endpoint_integral_difference μ _ _ R.q₀ R.k₀ R.a
      R.positive_a hQBm hQBp (fun z => m₁ z f) (hBmSpec.2.1 f hf) (hBpSpec.2.1 f hf)).1
  obtain ⟨Dm,hDm,hDmB⟩ := R.population_domination 0 (-R.b) hza hmb
  obtain ⟨Dp,hDp,hDpB⟩ := R.population_domination 0 R.b hza hpb
  have hCmCert := extensions _ _ (R.in_model 0 (-R.b) hza hmb)
  have hCpCert := extensions _ _ (R.in_model 0 R.b hza hpb)
  have hCmSpec := RieszMomentComponents.chosen_extension_certified _ _ m₁ H hCmCert
  have hCpSpec := RieszMomentComponents.chosen_extension_certified _ _ m₁ H hCpCert
  obtain ⟨C,hC⟩ := TargetDifferentialComponents.directional_extension_from_endpoints
    μ P₀ (R.Ppath 0 (-R.b)) (R.Ppath 0 R.b) (R.Qpath 0 (-R.b)) (R.Qpath 0 R.b)
    R.q₀ R.k₁ R.b R.positive_b hQCm hQCp H m₁
    (RieszMomentComponents.momentExtension _ _ m₁ H hCmCert)
    (RieszMomentComponents.momentExtension _ _ m₁ H hCpCert)
    hCmSpec.2.2 hCpSpec.2.2 hCmSpec.2.1 hCpSpec.2.1 Dm Dp hDm hDp hDmB hDpB
  have hCI (f : Z → ℝ) (hf : f ∈ H) : Integrable (fun z => m₁ z f * R.k₁ z) μ :=
    (TargetDifferentialComponents.endpoint_integral_difference μ _ _ R.q₀ R.k₁ R.b
      R.positive_b hQCm hQCp (fun z => m₁ z f) (hCmSpec.2.1 f hf) (hCpSpec.2.1 f hf)).1
  refine ⟨⟨A,B,C,hA,hB,hC,hBI,hCI,?_⟩⟩
  intro s t hs ht L hL
  exact local_extension_operator_affine μ model P₀ Q₀ R H m₁ hSpec.1 A B C
    hA hB hC hBI hCI hIB₀ s t hs ht L hL

/-- If [each model law pair admits a continuous linear target-moment extension](hyp:extensions), [the anchor regression is square-integrable under its training marginal](hyp:hStart), and [the regression along the first axis equals the anchor regression almost everywhere under each perturbed training marginal](hyp:hInv), [the extended target evaluated at the regression is one affine function of time throughout that axis interval, for every square-integrability certificate used in the evaluation](goal). -/
-- @node: population_case1_extension_axis_affine
lemma population_case1_extension_axis_affine
    (μ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (R : LocalRieszLawRectangle μ model P₀ Q₀)
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (extensions : ∀ P Q, (P, Q) ∈ model → ∃ L : StrongDual ℝ (PopulationL2 P),
      RieszMomentComponents.IsTargetMomentExtension P Q m₁ H L)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (hStart : MemLp (γ P₀) 2 (trainingMarginal P₀ : Measure Z))
    (hInv : ∀ s : ℝ, |s| ≤ R.a →
      γ (R.Ppath s 0) =ᵐ[(trainingMarginal (R.Ppath s 0) : Measure Z)] γ P₀) :
    ∃ A B : ℝ, ∀ (s : ℝ) (hs : |s| ≤ R.a)
      (hγ : MemLp (γ (R.Ppath s 0)) 2
        (trainingMarginal (R.Ppath s 0) : Measure Z)),
      RieszExtensionSourceBindings.SourceExtendedCsTargetAtGamma
        (R.Ppath s 0) (R.Qpath s 0) m₁ H γ
        (extensions _ _ (R.in_model s 0 hs (by simpa using R.positive_b.le))) hγ =
          A * s + B := by
  classical
  obtain ⟨O⟩ := population_case1_local_moment_operators μ model P₀ Q₀ R H m₁ extensions
  let g := hStart.toLp (γ P₀)
  refine ⟨O.B g, O.A g, ?_⟩
  intro s hs hγ
  have hz : |(0 : ℝ)| ≤ R.b := by simpa using R.positive_b.le
  obtain ⟨c,hc,hBound⟩ := R.population_domination s 0 hs hz
  have hLocal := hStart.of_measure_le_smul hc hBound
  have hClass : hγ.toLp (γ (R.Ppath s 0)) = hLocal.toLp (γ P₀) :=
    hγ.toLp_congr hLocal (hInv s hs)
  let cert := extensions _ _ (R.in_model s 0 hs hz)
  let L := RieszMomentComponents.momentExtension _ _ m₁ H cert
  have hSpec := RieszMomentComponents.chosen_extension_certified _ _ m₁ H cert
  have hAffine := O.affine s 0 hs hz L hSpec.2.2
  have hTransfer := LocalRieszLawRectangle.transfer_toLp μ model P₀ Q₀ R s 0 hs hz
    (γ P₀) hStart hLocal
  change L (hγ.toLp (γ (R.Ppath s 0))) = O.B g * s + O.A g
  rw [hClass, ← hTransfer]
  have hEval := congrArg (fun T : StrongDual ℝ (PopulationL2 P₀) => T g) hAffine
  change L (LocalRieszLawRectangle.populationTransfer μ model P₀ Q₀ R s 0 hs hz g) =
    O.A g + s * O.B g + 0 * O.C g at hEval
  rw [hEval]
  ring

/-- For [the three reference measures](hyp:μ₁,μ₂,μW), [the conditional density class](hyp:M), [the model of training and target laws](hyp:model), [anchor laws](hyp:P,Q) with [density presentations](hyp:p,q) satisfying [anchor admissibility](hyp:hAnchor), and [two raw perturbation directions](hyp:d,e), [the local target law rectangle](goal) is constructed on [a common time cap](hyp:ct) that is [positive](hyp:hct), using [the admissible two-parameter density rectangle](hyp:hRectangle). The construction forms [the two-parameter training-law path](step:1) and [the two-parameter target-law path](step:2); opposite corners supply the population domination bound. -/
-- @node: population_case1_target_rectangle
noncomputable def population_case1_target_rectangle
    {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q)
    (d e : RawDirection (Z₁ × Z₂) W) (ct : ℝ) (hct : 0 < ct)
    (hRectangle : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct) :
    LocalRieszLawRectangle (μ₁.prod μ₂) model P Q := by
  let Ppath := fun s t => signedTwoParameterLaw P
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
    (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t
  let Qpath := fun s t => signedTwoParameterLaw Q
    ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t
  have hAd (s t : ℝ) (hs : |s| ≤ ct) (ht : |t| ≤ ct) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (Ppath s t) (Qpath s t)
        (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) :=
    Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q
      d e ct ct s t hRectangle hs ht
  refine
    { a := ct
      b := ct
      positive_a := hct
      positive_b := hct
      Ppath := Ppath
      Qpath := Qpath
      origin_P := ?_
      origin_Q := ?_
      q₀ := q
      k₀ := d.2
      k₁ := e.2
      target_anchor := hAnchor.2.2.1
      target_path := fun s t hs ht => (hAd s t hs ht).2.2.1
      in_model := fun s t hs ht => (hAd s t hs ht).1
      population_domination := ?_ }
  · simp only [Ppath, signedTwoParameterLaw, Case1GapComponents.signedPathLaw_time_zero]
  · simp only [Qpath, signedTwoParameterLaw, Case1GapComponents.signedPathLaw_time_zero]
  · intro s t hs ht
    exact ⟨2, by norm_num,
      population_case1_rectangle_marginal_domination μ₁ μ₂ μW M model P p q ct Q d e
        s t hRectangle hs ht⟩

end Papers.GeneralFunctional.PopulationCase1Ports
