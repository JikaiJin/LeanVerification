module
public import Papers.GeneralFunctional.Helpers.PopulationInvariance
public import Papers.GeneralFunctional.AlignmentV2CommonMainComponents
public import Papers.GeneralFunctional.Helpers.PopulationJointClosure
public import Papers.GeneralFunctional.Helpers.PopulationRectangleClosure

/-! The original Main direction package with the approved population auxiliary domain. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationModelRestriction
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the references, model and anchor laws](hyp:μ₁,μ₂,μW,model,Phat,Qhat),
[density choices and direction norms](hyp:p,q,normG,normK), [the actual target](hyp:χ),
[reference regression and population auxiliary classes](hyp:γClass,αClass),
and [the original two flags](hyp:modulated,quadratic), [one fixed tuple supplies the complete source directions, invariance, rectangles, curvature, parametric and flagged modulation data](goal). -/
def PopulationMainDirectionsWithLaw
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (modulated quadratic : Bool) : Prop :=
  ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ct : ℝ),
    Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct ∧
    PopulationLawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct ∧
    RawCommonVersionsProposal.LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct ∧
    Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧
    Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧
    (modulated = true → Assumptions.MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧
    (quadratic = true → Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)

/-- For [reference measures](hyp:μ₁,μ₂,μW), [a conditional density class](hyp:M), [a law model](hyp:model), [anchor laws](hyp:Phat,Qhat), [training and target density choices](hyp:p,q), [training and target direction gauges](hyp:normG,normK), [a target functional](hyp:χ), [regression and population auxiliary classes](hyp:γClass,αClass), [their slice output maps](hyp:valueγ,valueα), and [modulation and quadratic-curvature flags](hyp:modulated,quadratic), [the source direction condition](goal) asks for five raw directions and a common time cap with [finite feasible main directions](step:1), [compatible fixed-anchor invariance for both nuisances](step:2), [two-step law feasibility](step:3), [nonzero mixed target curvatures](step:4), [a feasible nonzero parametric direction](step:5), [modulation feasibility when its flag is enabled](step:6), and [nonzero auxiliary diagonal curvature when its flag is enabled](step:7). -/
def SourceMainDirectionsAnchorWithLaw
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      Lp ℝ 2 (μ₁.prod μ₂)) -- @realizes \gamma(reference L2 carrier)
    (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) -- @realizes \alpha(population L2 carrier)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (modulated quadratic : Bool) : Prop :=
  ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ct : ℝ),
    Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct ∧
    SourceAnchorInvariantDirections μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      γClass αClass valueγ valueα d₀ e₀ ct ∧
    RawCommonVersionsProposal.LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct ∧
    Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧
    Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧
    (modulated = true → Assumptions.MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧
    (quadratic = true → Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)

/-- For [reference measures](hyp:μ₁,μ₂,μW), [a law model](hyp:model), [anchor laws](hyp:Phat,Qhat), [training and target density choices](hyp:p,q), [direction gauges](hyp:normG,normK), [a target functional](hyp:χ), [raw regression and auxiliary families](hyp:γRaw,αRaw), and [modulation and quadratic-curvature flags](hyp:modulated,quadratic), [the physical source direction condition](goal) asks for five raw directions and a common time cap satisfying [the finite feasible main-direction requirements](step:1), [direct invariance of both physical nuisances in the anchor square-integrable space](step:2), [two-step law feasibility](step:3), [nonzero mixed target curvatures](step:4), [a feasible nonzero parametric direction](step:5), [modulation feasibility when enabled](step:6), and [nonzero auxiliary diagonal curvature when enabled](step:7). -/
def SourceMainDirectionsPhysicalWithLaw
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (modulated quadratic : Bool) : Prop :=
  ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ct : ℝ),
    Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct ∧
    PhysicalSource.SourceAnchorInvariantDirections μ₁ μ₂ μW Phat Qhat γRaw αRaw d₀ e₀ ct ∧
    RawCommonVersionsProposal.LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct ∧
    Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧
    Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧
    (modulated = true → Assumptions.MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧
    (quadratic = true → Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)

/-- For [training and target direction gauges](hyp:normG,normK), suppose [the anchor law pair belongs to the model](hyp:hAnchor), [the raw nuisance families represent the regression reference classes and auxiliary population classes](hyp:hVersions), [the product reference is absolutely continuous with respect to the anchor training marginal](hyp:hRef), and [every model training marginal is absolutely continuous with respect to the product reference](hyp:hAC). Then [a physical source package of five directions, anchor invariance, feasibility and flagged curvature conditions](hyp:h) yields [the population direction package with the same directions, time cap and flags](goal). -/
-- @node: sourceMainDirectionsPhysical_to_population
lemma sourceMainDirectionsPhysical_to_population
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : (A : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 A)
    (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (modulated quadratic : Bool)
    (hAnchor : (P,Q) ∈ model)
    (hVersions : PhysicalSource.NuisanceVersions (μ₁.prod μ₂) model γClass αClass γRaw αRaw)
    (hRef : μ₁.prod μ₂ ≪ (trainingMarginal P : Measure (Z₁ × Z₂)))
    (hAC : ∀ A B, (A,B) ∈ model → (trainingMarginal A : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂)
    (h : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model P Q p q normG normK
      χ γRaw αRaw modulated quadratic) :
    PopulationMainDirectionsWithLaw μ₁ μ₂ μW model P Q p q normG normK
      χ γClass αClass modulated quadratic := by
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hDirs,hInv,hRect,hMixed,hParam,hMod,hPure⟩ := h
  have hCenter (d : RawDirection (Z₁ × Z₂) W) (hd : d ∈ ({d₀,d₁,e₀,e₁} : Set _)) :
      RawCentered μ₁ μ₂ μW (modulateRaw (fun _ => 1) d) := by
    have hc := (hDirs.2 d hd).2.density
    simpa only [RawCentered,modulateRaw,one_mul] using And.intro hc.1 hc.2.1
  have hOne := hRect (fun _ => 1) measurable_const (fun _ => by norm_num)
  have hG : RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW model P Q d₀ d₁ ct ct := by
    simpa only [modulateRaw,one_mul,Prod.eta] using
      hOne.1 (hCenter d₀ (by simp)) (hCenter d₁ (by simp))
  have hE : RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW model P Q e₀ e₁ ct ct := by
    simpa only [modulateRaw,one_mul,Prod.eta] using
      hOne.2 (hCenter e₀ (by simp)) (hCenter e₁ (by simp))
  have hZero : |(0 : ℝ)| ≤ ct := by simpa only [abs_zero] using hDirs.1.le
  have hAxis (d e : RawDirection (Z₁ × Z₂) W)
      (hR : RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW model P Q d e ct ct) :
      ∀ t : ℝ, |t| ≤ ct →
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t,
         signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) ∈ model := by
    have hw : RawCommonVersionsProposal.LawSegment μ₁ μ₂ μW model P Q d ct := by
      intro t ht
      simpa only [zero_smul,add_zero] using hR t 0 ht hZero
    intro t ht
    exact (BumpPresentationComponents.Full.actual_members_at_radius model P Q _ _ ct hw t ht).2.2
  have hPopulation : PopulationLawInvariantDirections μ₁ μ₂ μW P Q γClass αClass d₀ e₀ ct := by
    apply DirectAnchorInvariance.pair_to_reference_and_population
      (μ₁.prod μ₂) (trainingMarginal P : Measure _) _ _ _ _ _
      (γRaw P) (αRaw P Q) _ _ ct hInv.1 hInv.2 (hVersions P Q hAnchor).1
      (fun t ht => (hVersions _ _ (hAxis d₀ d₁ hG t ht)).1)
      (hVersions P Q hAnchor).2
      (fun t ht => (hVersions _ _ (hAxis e₀ e₁ hE t ht)).2) hRef
    intro t ht
    exact (hAC _ _ (hAxis e₀ e₁ hE t ht)).trans hRef
  exact ⟨d₀,d₁,e₀,e₁,dc,ct,hDirs,hPopulation,hRect,hMixed,hParam,hMod,hPure⟩

/-- For [training and target direction gauges](hyp:normG,normK), if [the product reference measure is absolutely continuous with respect to the anchor training marginal](hyp:hμν), then [the source package with compatible anchor invariance](hyp:h) implies [the population direction package with the same five witnesses, time cap, modulation flag and quadratic-curvature flag](goal). -/
lemma sourceMainDirectionsAnchor_to_population
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      Lp ℝ 2 (μ₁.prod μ₂)) -- @realizes \gamma(reference L2 carrier)
    (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) -- @realizes \alpha(population L2 carrier)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (modulated quadratic : Bool)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (hμν : μ₁.prod μ₂ ≪ (trainingMarginal Phat : Measure (Z₁ × Z₂)))
    (h : SourceMainDirectionsAnchorWithLaw μ₁ μ₂ μW M model Phat Qhat p q normG normK
      χ γClass αClass valueγ valueα modulated quadratic) :
    PopulationMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q normG normK
      χ γClass αClass modulated quadratic := by
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hDirs,hInv,hRect,hMixed,hParam,hMod,hPure⟩ := h
  exact ⟨d₀,d₁,e₀,e₁,dc,ct,hDirs,
    sourceAnchorInvariantDirections_to_population μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      γClass αClass valueγ valueα d₀ e₀ ct hμν hInv,
    hRect,hMixed,hParam,hMod,hPure⟩



/-- Given [the full population direction package](hyp:hDirections),
[the source references, norms, model, laws, density choices, classes and maps](hyp:μ₁,μ₂,μW,M,full,Phat,Qhat,pStat,qStat,normG,normK,hG,hK,χ,γC,αPop,αRef,Γγ,Γα,valueγ,valueα),
[valid anchor densities and a positive narrow law neighborhood](hyp:phat,qhat,hp,hq,b₀,η,hb₀,hη,hsmall,hpLower,hqLower),
[the full population and local reference owners](hyp:hPop,hReference), [admissible choices and forward/local reverse absolute continuity](hyp:hSelected,hAC,hReverse),
and [anchor membership](hyp:hAnchor), [the same five witnesses satisfy the complete old reference package on the internal model](goal),
with [both original flags](hyp:modulated,quadratic). The common cap is fixed before tolerance sequences. -/
lemma population_main_directions_local_reference
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (full : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αPop : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (αRef : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat phat)
    (hq : RepresentsDensity (μ₁.prod μ₂) Qhat qhat)
    (b₀ η : ℝ) (hb₀ : 0 < b₀) (hη : 0 < η) (hsmall : η ≤ b₀ / 2)
    (hpLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ phat o)
    (hqLower : ∀ᵐ z ∂μ₁.prod μ₂, b₀ ≤ qhat z)
    (hPop : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M full γC αPop Γγ Γα valueγ valueα)
    (hReference : AENuisanceVersions.RawOwner μ₁ μ₂ μW M
      (LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) full phat qhat η)
      γC αRef Γγ Γα valueγ valueα)
    (hSelected : ∀ P Q, (P,Q) ∈ full →
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M full P Q (pStat P) (qStat Q))
    (hAC : ∀ P Q, (P,Q) ∈ full → (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂)
    (hReverse : ∀ P Q,
      (P,Q) ∈ LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) full phat qhat η →
      μ₁.prod μ₂ ≪ (trainingMarginal P : Measure (Z₁ × Z₂)))
    (hAnchor : (Phat,Qhat) ∈ LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) full phat qhat η)
    (modulated quadratic : Bool)
    (hDirections : PopulationMainDirectionsWithLaw μ₁ μ₂ μW full Phat Qhat pStat qStat
      normG normK χ γC αPop modulated quadratic) :
    RawCommonVersionsProposal.SourceMainDirectionsWithLaw μ₁ μ₂ μW
      (LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) full phat qhat η)
      Phat Qhat pStat qStat normG normK χ γC αRef modulated quadratic := by
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hDirs,hInv,hRect,hMixed,hParam,hMod,hPure⟩ := hDirections
  let small := LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) full phat qhat η
  let family : Fin 5 → RawDirection (Z₁ × Z₂) W := ![d₀,d₁,e₀,e₁,dc]
  have hFinite (i : Fin 5) : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      normG normK (family i) := by
    fin_cases i
    · simpa [family] using (hDirs.2 d₀ (by simp)).1
    · simpa [family] using (hDirs.2 d₁ (by simp)).1
    · simpa [family] using (hDirs.2 e₀ (by simp)).1
    · simpa [family] using (hDirs.2 e₁ (by simp)).1
    · simpa [family] using hParam.1
  obtain ⟨B,hB,hBound⟩ := finite_family_direction_budget ((μ₁.prod μ₂).prod μW)
    (μ₁.prod μ₂) normG normK hG hK family hFinite
  have hData (i : Fin 5) : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      (family i) B :=
    ⟨(hFinite i).1,(hFinite i).2.1,(hFinite i).2.2.1,(hFinite i).2.2.2.1,
      (hBound i).1,(hBound i).2.1⟩
  have hD₀ : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d₀ B := by simpa [family] using hData 0
  have hD₁ : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d₁ B := by simpa [family] using hData 1
  have hE₀ : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e₀ B := by simpa [family] using hData 2
  have hE₁ : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e₁ B := by simpa [family] using hData 3
  have hDC : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) dc B := by simpa [family] using hData 4
  have hAll : ∀ d ∈ ({d₀,d₁,e₀,e₁,dc} : Set (RawDirection (Z₁ × Z₂) W)),
      DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d B := by
    intro d hd
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨τ,hτ,hτct,hRectSmall⟩ := lawTwoStepFeasibility_local μ₁ μ₂ μW full Phat Qhat
    phat qhat hp hq b₀ B η ct hb₀ hB.le hη hsmall hDirs.1 hpLower hqLower
    d₀ d₁ e₀ e₁ hD₀ hD₁ hE₀ hE₁ hRect
  have hJointSmall (d : RawDirection (Z₁ × Z₂) W)
      (hd : d ∈ ({d₀,d₁,e₀,e₁,dc} : Set (RawDirection (Z₁ × Z₂) W)))
      (hJ : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
        pStat qStat full Phat Qhat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
        ((μ₁.prod μ₂).withDensityᵥ d.2)) :
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
        pStat qStat small Phat Qhat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
        ((μ₁.prod μ₂).withDensityᵥ d.2) := by
    obtain ⟨hgm,hgi,hkm,hki,hgb,hkb⟩ := hAll d hd
    exact jointPerturbation_local ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) full pStat qStat
      Phat Qhat phat qhat hp hq b₀ B η hb₀ hB.le hη hsmall hpLower hqLower
      d hgm hgi hkm hki hgb hkb hJ
  have hDirsSmall : Assumptions.MainDirectionsAt μ₁ μ₂ μW small Phat Qhat pStat qStat
      normG normK d₀ d₁ e₀ e₁ τ := by
    refine ⟨hτ,?_⟩
    intro d hd
    have hOld := hDirs.2 d hd
    have hd5 : d ∈ ({d₀,d₁,e₀,e₁,dc} : Set (RawDirection (Z₁ × Z₂) W)) := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hd ⊢
      tauto
    exact ⟨hOld.1,hJointSmall d hd5 hOld.2⟩
  have hc₀ : RawCentered μ₁ μ₂ μW e₀ :=
    ⟨(hDirs.2 e₀ (by simp)).2.density.1,(hDirs.2 e₀ (by simp)).2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW e₁ :=
    ⟨(hDirs.2 e₁ (by simp)).2.density.1,(hDirs.2 e₁ (by simp)).2.density.2.1⟩
  have hcm₀ : RawCentered μ₁ μ₂ μW (modulateRaw (fun _ => 1) e₀) := by simpa [modulateRaw] using hc₀
  have hcm₁ : RawCentered μ₁ μ₂ μW (modulateRaw (fun _ => 1) e₁) := by simpa [modulateRaw] using hc₁
  have hAxis : ∀ t : ℝ, |t| ≤ τ →
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ e₀.1) t,
       signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ e₀.2) t) ∈ small := by
    have hWitness : ∀ t : ℝ, |t| ≤ τ → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
        ∃ Q : ProbabilityMeasure (Z₁ × Z₂),
          (P : Measure _).toSignedMeasure = (Phat : Measure _).toSignedMeasure +
            t • (((μ₁.prod μ₂).prod μW).withDensityᵥ e₀.1) ∧
          (Q : Measure _).toSignedMeasure = (Qhat : Measure _).toSignedMeasure +
            t • ((μ₁.prod μ₂).withDensityᵥ e₀.2) ∧ (P,Q) ∈ small := by
      intro t ht
      obtain ⟨P,Q,hP,hQ,hPQ⟩ := ((hRectSmall (fun _ => 1) measurable_const (by intro _; norm_num)).2 hcm₀ hcm₁)
        t 0 ht (by simpa only [abs_zero] using hτ.le)
      exact ⟨P,Q,by simpa [modulateRaw] using hP,by simpa [modulateRaw] using hQ,hPQ⟩
    intro t ht
    exact (BumpPresentationComponents.Full.actual_members_at_radius small Phat Qhat _ _ τ hWitness t ht).2.2
  have hInvSmall := population_invariance_local_reference μ₁ μ₂ μW M small full γC αPop αRef
    Γγ Γα valueγ valueα pStat qStat Phat Qhat d₀ e₀ ct τ
    (localModel_subset _ _ full phat qhat η) hτct hPop hReference hSelected hAC hReverse hAnchor hAxis hInv
  have hParamSmall : Assumptions.ParametricDirectionAt μ₁ μ₂ μW small Phat Qhat pStat qStat
      normG normK χ dc :=
    ⟨hParam.1,hJointSmall dc (by simp) hParam.2.1,hParam.2.2⟩
  refine ⟨d₀,d₁,e₀,e₁,dc,τ,hDirsSmall,hInvSmall,hRectSmall,hMixed,hParamSmall,?_,hPure⟩
  intro hflag d hd
  exact z1ModulationPath_local μ₁ μ₂ μW full Phat Qhat phat qhat hp hq b₀ B η
    hb₀ hB.le hη hsmall hpLower hqLower d (hAll d hd) (hMod hflag d hd)

end Papers.GeneralFunctional.PopulationModelRestriction
