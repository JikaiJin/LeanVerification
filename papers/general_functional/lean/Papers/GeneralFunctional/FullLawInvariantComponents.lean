module
public import Papers.GeneralFunctional.ApplicationDensityComponents
public import Papers.GeneralFunctional.T5
public import Papers.GeneralFunctional.Case1FeasibilityComponents
public import Papers.GeneralFunctional.AteApplicationComponents
public import Papers.GeneralFunctional.DensityPresentationComponents
/-!
# Feasible laws and nuisance invariance

Raw density witnesses define the feasible law model. The L1-class specialization
and its compatibility proofs remain available alongside this general model.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal
namespace Papers.GeneralFunctional.FullLawInvariantComponents

/-- For [a reference measure](hyp:μ) and [a raw function class](hyp:M), [stability under null-set changes](goal) requires membership to be equivalent for any two almost-everywhere equal functions. This is proved for the raw representatives of an L1 class below; it is not assumed for arbitrary pointwise smooth-function classes. -/
def AEsaturated {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Set (Ω → ℝ)) : Prop :=
  ∀ f g : Ω → ℝ, f =ᵐ[μ] g → (f ∈ M ↔ g ∈ M)

/-- For [a reference measure](hyp:μ) and [a class of L1 equivalence classes](hyp:C), [the raw lift](goal) consists of functions with an L1 certificate whose resulting class belongs to C. Different choices of the certificate give the same L1 class. -/
def rawL1Class {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C : Set (Lp ℝ 1 μ)) : Set (Ω → ℝ) :=
  {f | ∃ hf : MemLp f 1 μ, hf.toLp f ∈ C}

/-- For [a reference measure](hyp:μ) and [an L1 class](hyp:C), [its raw lift is stable under almost-everywhere equality](goal). The proof transports both L1 membership and the represented vector, so no additional stability premise is required from the source. -/
lemma rawL1Class_saturated {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C : Set (Lp ℝ 1 μ)) : AEsaturated μ (rawL1Class μ C) := by
  intro f g hfg
  constructor
  · rintro ⟨hf, hfC⟩
    have hg : MemLp g 1 μ := (memLp_congr_ae hfg).1 hf
    refine ⟨hg, ?_⟩
    simpa only [← hf.toLp_congr hg hfg] using hfC
  · rintro ⟨hg, hgC⟩
    have hf : MemLp f 1 μ := (memLp_congr_ae hfg).2 hg
    refine ⟨hf, ?_⟩
    simpa only [hf.toLp_congr hg hfg] using hgC

/-- For [coordinate and outcome references](hyp:μ₁,μ₂,μW), take [two measurable joint densities](hyp:p,p',hp,hp') with [joint almost-everywhere equality](hyp:heq). [Almost every first-coordinate section agrees almost everywhere under the remaining product reference](goal). The recombination of the remaining coordinates uses a measurable equality set, in addition to the two section extractions. -/
lemma sections_ae_eq {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₂] [SigmaFinite μW]
    (p p' : (Z₁ × Z₂) × W → ℝ) (hp : Measurable p) (hp' : Measurable p')
    (heq : p =ᵐ[(μ₁.prod μ₂).prod μW] p') :
    ∀ᵐ z₁ ∂μ₁, (fun zw : Z₂ × W => p ((z₁,zw.1),zw.2)) =ᵐ[μ₂.prod μW]
      (fun zw => p' ((z₁,zw.1),zw.2)) := by
  have nested := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod heq)
  filter_upwards [nested] with z₁ hz₁
  have hps : Measurable (fun zw : Z₂ × W => p ((z₁,zw.1),zw.2)) := by fun_prop
  have hp's : Measurable (fun zw : Z₂ × W => p' ((z₁,zw.1),zw.2)) := by fun_prop
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hps hp's)).2 hz₁

/-- For [coordinate references](hyp:μ₁,μ₂,μW), [a raw slice class](hyp:M) with [null-set stability](hyp:hM), and [a training law](hyp:P), take [two measurable density versions](hyp:p,p',hp,hp') with [almost-everywhere equality](hyp:heq). [Training feasibility is equivalent for those versions](goal). Integrability and slice membership are transported on one full-measure set of first coordinates, and the law domination condition remains unchanged. -/
lemma feasible_training_congr {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ)) (hM : AEsaturated (μ₂.prod μW) M)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (p p' : (Z₁ × Z₂) × W → ℝ) (hp : Measurable p) (hp' : Measurable p')
    (heq : p =ᵐ[(μ₁.prod μ₂).prod μW] p') :
    Assumptions.FeasibleTrainingProperties μ₁ μ₂ μW M P p ↔
      Assumptions.FeasibleTrainingProperties μ₁ μ₂ μW M P p' := by
  have hs := sections_ae_eq μ₁ μ₂ μW p p' hp hp' heq
  constructor
  · rintro ⟨hDom,hSlice⟩
    refine ⟨hDom, ?_⟩
    filter_upwards [hSlice,hs] with z hz he
    exact ⟨(integrable_congr he).1 hz.1, (hM _ _ he).1 hz.2⟩
  · rintro ⟨hDom,hSlice⟩
    refine ⟨hDom, ?_⟩
    filter_upwards [hSlice,hs] with z hz he
    exact ⟨(integrable_congr he).2 hz.1, (hM _ _ he).2 hz.2⟩

/-- For [coordinate and outcome references](hyp:μ₁,μ₂,μW), [a raw slice class](hyp:M), and [a coupling of the two laws](hyp:coupling), [the feasible-law model](goal) contains exactly pairs admitting valid joint and target density representatives that satisfy pair feasibility and that coupling. Density representatives are existential data for each pair; fixed selectors do not restrict the candidate class. -/
def lawFeasibleModel {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop) :
    Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)) :=
  {PQ | ∃ p : (Z₁ × Z₂) × W → ℝ, ∃ q : Z₁ × Z₂ → ℝ,
    ∃ hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 p,
    ∃ hq : RepresentsDensity (μ₁.prod μ₂) PQ.2 q,
      Definitions.FeasiblePair μ₁ μ₂ μW M PQ.1 PQ.2 p q hp hq ∧ coupling PQ.1 PQ.2}

/-- For [references](hyp:μ₁,μ₂,μW), [a slice class](hyp:M) with [null-set stability](hyp:hM), [training and target density selections](hyp:p,q), and [a coupling](hyp:coupling), assume [validity and density agreement for the training selection](hyp:hp) and [validity for the target selection](hyp:hq). [The selector model equals the full feasible-law model](goal). Both inclusions are proved; law-class equality is a conclusion, not a supplied premise. -/
lemma selector_model_eq_law_model {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ)) (hM : AEsaturated (μ₂.prod μW) M)
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (hp : ∀ P p₀, RepresentsDensity ((μ₁.prod μ₂).prod μW) P p₀ →
      RepresentsDensity ((μ₁.prod μ₂).prod μW) P (p P) ∧ p P =ᵐ[(μ₁.prod μ₂).prod μW] p₀)
    (hq : ∀ Q q₀, RepresentsDensity (μ₁.prod μ₂) Q q₀ →
      RepresentsDensity (μ₁.prod μ₂) Q (q Q)) :
    feasibleModel μ₁ μ₂ μW M p q coupling = lawFeasibleModel μ₁ μ₂ μW M coupling := by
  ext PQ
  constructor
  · rintro ⟨hpq,hqq,hPair,hCouple⟩
    exact ⟨p PQ.1,q PQ.2,hpq,hqq,hPair,hCouple⟩
  · rintro ⟨p₀,q₀,hp₀,hq₀,hPair,hCouple⟩
    obtain ⟨hpSel,hpAE⟩ := hp PQ.1 p₀ hp₀
    have hqSel := hq PQ.2 q₀ hq₀
    refine ⟨hpSel,hqSel,⟨?_,hPair.target⟩,hCouple⟩
    exact (feasible_training_congr μ₁ μ₂ μW M hM PQ.1 (p PQ.1) p₀ hpSel.1 hp₀.1 hpAE).2
      hPair.training

/-- For [references](hyp:μ₁,μ₂,μW), [a slice class](hyp:M) with [null-set stability](hyp:hM), and [a law coupling](hyp:coupling), [the existing canonical density selections give exactly the full feasible-law model](goal). Their representation and density agreement properties follow from existing Radon-Nikodym selection proofs for every law admitting valid density data. -/
lemma canonical_model_eq_law_model {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ)) (hM : AEsaturated (μ₂.prod μW) M)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop) :
    feasibleModel μ₁ μ₂ μW M
      (applicationDensity ((μ₁.prod μ₂).prod μW) (fun _ => True))
      (applicationDensity (μ₁.prod μ₂) (fun _ => True)) coupling =
      lawFeasibleModel μ₁ μ₂ μW M coupling := by
  apply selector_model_eq_law_model μ₁ μ₂ μW M hM _ _ coupling
  · intro P p₀ hp₀
    exact ⟨ApplicationDensityComponents.application_density_represents _ _ P p₀ hp₀,
      ApplicationDensityComponents.application_density_ae _ _ P p₀ hp₀⟩
  · intro Q q₀ hq₀
    exact ApplicationDensityComponents.application_density_represents _ _ Q q₀ hq₀

/-- For [references](hyp:μ₁,μ₂,μW), [an L1 slice class](hyp:C), and [a coupling](hyp:coupling), [canonical density selections preserve the entire feasible-law class](goal). The raw lift supplies the required null-set stability by proof, so the theorem needs no separate stability or model-equality assumption. -/
lemma canonical_l1_model_eq {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (C : Set (Lp ℝ 1 (μ₂.prod μW)))
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop) :
    feasibleModel μ₁ μ₂ μW (rawL1Class (μ₂.prod μW) C)
      (applicationDensity ((μ₁.prod μ₂).prod μW) (fun _ => True))
      (applicationDensity (μ₁.prod μ₂) (fun _ => True)) coupling =
      lawFeasibleModel μ₁ μ₂ μW (rawL1Class (μ₂.prod μW) C) coupling := by
  exact canonical_model_eq_law_model μ₁ μ₂ μW _ (rawL1Class_saturated _ C) coupling


/-- For [references](hyp:μ₁,μ₂,μW), [a slice class](hyp:M) with [null-set stability](hyp:hM), fix [anchor laws](hyp:Phat,Qhat), [their raw densities](hyp:phat,qhat), and [their density certificates](hyp:hp,hq). For [a coupling](hyp:coupling), [the anchored density selections preserve the full feasible-law model](goal). They keep the supplied anchor versions exactly and represent every other feasible candidate through the existing canonical selection construction. -/
lemma anchored_model_eq_law_model {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ)) (hM : AEsaturated (μ₂.prod μW) M)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat phat)
    (hq : RepresentsDensity (μ₁.prod μ₂) Qhat qhat)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop) :
    feasibleModel μ₁ μ₂ μW M
      (anchoredApplicationDensity ((μ₁.prod μ₂).prod μW) (fun _ => True) Phat phat)
      (anchoredApplicationDensity (μ₁.prod μ₂) (fun _ => True) Qhat qhat) coupling =
      lawFeasibleModel μ₁ μ₂ μW M coupling := by
  apply selector_model_eq_law_model μ₁ μ₂ μW M hM _ _ coupling
  · intro P p₀ hp₀
    exact ⟨AteApplicationComponents.anchored_application_density_represents _ _ Phat phat hp P p₀ hp₀,
      AteApplicationComponents.anchored_application_density_ae _ _ Phat phat hp P p₀ hp₀⟩
  · intro Q q₀ hq₀
    exact AteApplicationComponents.anchored_application_density_represents _ _ Qhat qhat hq Q q₀ hq₀


/-- For [observation and covariate references](hyp:μ,μZ), [a law model](hyp:model), [anchor laws](hyp:Phat,Qhat), and [signed directions](hyp:G,K), [a law-based joint perturbation](goal) has zero total masses and measurable integrable signed density representations of finite essential supremum. One positive common radius realizes both exact signed affine probability-law paths inside the model. The definition contains no arbitrary density selections. -/
-- @node: def:joint-perturbation
def LawJointPerturbation {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (μZ : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (Phat : ProbabilityMeasure (Z × W)) (Qhat : ProbabilityMeasure Z)
    (G : SignedMeasure (Z × W)) (K : SignedMeasure Z) : Prop :=
  Assumptions.JointDirectionMassAndDensity μ μZ G K ∧
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r →
      ∃ P : ProbabilityMeasure (Z × W), ∃ Q : ProbabilityMeasure Z,
        (P : Measure (Z × W)).toSignedMeasure =
          (Phat : Measure (Z × W)).toSignedMeasure + t • G ∧
        (Q : Measure Z).toSignedMeasure = (Qhat : Measure Z).toSignedMeasure + t • K ∧
        (P,Q) ∈ model

/-- For [references](hyp:μ,μZ), [density selections](hyp:p,q), [a law model](hyp:model), [anchor laws](hyp:Phat,Qhat), and [signed directions](hyp:G,K), assume [valid anchor representations](hyp:hpAnchor,hqAnchor) and [valid selected representations throughout the model](hyp:hpModel,hqModel). [Law-based and existing selector-based joint perturbations are equivalent](goal). Bounded signed density directions and exact affine law identities imply the finite density-distance conditions for any such valid selections; no condition is discarded. -/
lemma law_joint_iff_selected {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (μZ : Measure Z)
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (q : ProbabilityMeasure Z → Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (Phat : ProbabilityMeasure (Z × W)) (Qhat : ProbabilityMeasure Z)
    (hpAnchor : RepresentsDensity μ Phat (p Phat))
    (hqAnchor : RepresentsDensity μZ Qhat (q Qhat))
    (hpModel : ∀ PQ ∈ model, RepresentsDensity μ PQ.1 (p PQ.1))
    (hqModel : ∀ PQ ∈ model, RepresentsDensity μZ PQ.2 (q PQ.2))
    (G : SignedMeasure (Z × W)) (K : SignedMeasure Z) :
    LawJointPerturbation μ μZ model Phat Qhat G K ↔
      Definitions.JointPerturbation μ μZ p q model Phat Qhat G K := by
  constructor
  · rintro ⟨hDensity,r,hr,hPath⟩
    refine ⟨hDensity,r,hr,?_⟩
    obtain ⟨_hG0,_hK0,⟨g,hgm,hg,hG,hgb⟩,⟨k,hkm,hk,hK,hkb⟩⟩ := hDensity
    intro t ht
    obtain ⟨P,Q,hP,hQ,hMem⟩ := hPath t ht
    refine ⟨P,Q,hP,hQ,hMem,?_,?_⟩
    · apply DensityPresentationComponents.affine_density_error_lt_top μ Phat P
        (p Phat) (p P) g hpAnchor (hpModel (P,Q) hMem) hgm hg hgb t
      simpa only [hG] using hP
    · apply DensityPresentationComponents.affine_density_error_lt_top μZ Qhat Q
        (q Qhat) (q Q) k hqAnchor (hqModel (P,Q) hMem) hkm hk hkb t
      simpa only [hK] using hQ
  · intro h
    obtain ⟨r,hr,hPath⟩ := h.path
    refine ⟨h.density,r,hr,?_⟩
    intro t ht
    obtain ⟨P,Q,hP,hQ,hMem,_hpDist,_hqDist⟩ := hPath t ht
    exact ⟨P,Q,hP,hQ,hMem⟩


/-- For [coordinate references](hyp:μ₁,μ₂,μW) and [an L1 slice class](hyp:C), [the full no-shift model](goal) consists of every feasible law pair whose target law is its training covariate marginal. Membership is witnessed by valid density representatives and the raw lift of C; no fixed density selector creates additional exclusions. -/
def fullNoShiftModel {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (C : Set (Lp ℝ 1 (μ₂.prod μW))) :=
  lawFeasibleModel μ₁ μ₂ μW (rawL1Class (μ₂.prod μW) C)
    (fun P Q => Q = trainingMarginal P)


/-- For [references](hyp:μ₁,μ₂,μW), [an L1 slice class](hyp:C), [a law-pair model](hyp:model), [a nuisance family](hyp:α), and [fixed numerator and denominator functions](hyp:F₀,F₁), [the full-model ratio condition](goal) requires exactly the unrestricted no-shift model. It retains the original measurable, bounded and L2 conditions on both functions and uniform bounds on the nuisance and denominator margin. For every candidate and every represented joint density, the ratio identity holds almost everywhere under that candidate covariate marginal. -/
-- @node: ass:invariant-ratio-representation
def FullRatioRepresentation {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (C : Set (Lp ℝ 1 (μ₂.prod μW)))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (α : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (F₀ F₁ : (Z₁ × Z₂) × W → ℝ) : Prop :=
  model = fullNoShiftModel μ₁ μ₂ μW C ∧
  Measurable F₀ ∧ Measurable F₁ ∧
  MemLp F₀ 2 ((μ₁.prod μ₂).prod μW) ∧ MemLp F₁ 2 ((μ₁.prod μ₂).prod μW) ∧
  (∃ C : ℝ, ∀ o, |F₀ o| ≤ C ∧ |F₁ o| ≤ C) ∧
  ∃ A δ : ℝ, 0 < δ ∧ ∀ PQ ∈ model,
    ∀ p' : (Z₁ × Z₂) × W → ℝ,
    RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 p' →
    ∀ᵐ z ∂(trainingMarginal PQ.1 : Measure (Z₁ × Z₂)),
      δ ≤ |conditionalRawMoment μW p' F₁ z| ∧ |α PQ.1 PQ.2 z| ≤ A ∧
      α PQ.1 PQ.2 z = conditionalRawMoment μW p' F₀ z / conditionalRawMoment μW p' F₁ z

/-- For [references](hyp:μ₁,μ₂,μW), [an L1 slice class](hyp:C), [density selections](hyp:p,q), [a model](hyp:model), [a nuisance](hyp:α), and [moment functions](hyp:F₀,F₁), suppose [the selected no-shift model equals the actual full model](hyp:hEq). [The full-model and original selected ratio conditions are equivalent](goal). All moment, integrability, bound and density-version clauses are identical; only the model presentation changes. The final endpoint derives this model equality from the anchored selector theorem. -/
lemma full_ratio_iff_selected {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (C : Set (Lp ℝ 1 (μ₂.prod μW)))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (α : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (F₀ F₁ : (Z₁ × Z₂) × W → ℝ)
    (hEq : feasibleModel μ₁ μ₂ μW (rawL1Class (μ₂.prod μW) C) p q
      (fun P Q => Q = trainingMarginal P) = fullNoShiftModel μ₁ μ₂ μW C) :
    FullRatioRepresentation μ₁ μ₂ μW C model α F₀ F₁ ↔
      Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW (rawL1Class (μ₂.prod μW) C)
        p q model α F₀ F₁ := by
  constructor
  · intro h
    exact ⟨h.1.trans hEq.symm, h.2⟩
  · intro h
    exact ⟨h.1.trans hEq, h.2⟩

/-- For [covariate and outcome references](hyp:μZ,μW), [a law model](hyp:model), [an anchor law](hyp:Phat), and [its raw density](hyp:phat), [the conditional interior condition](goal) selects one positive radius for all measurable, conditionally centered directions bounded by one. Every time within that radius has a represented feasible law with the same anchor marginal. This predicate retains the complete original Pin24 clause while placing its radius inside the existence statement. -/
-- @node: ass:pin-24
def ConditionalInteriorExists {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μZ : Measure (Z₁ × Z₂)) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (phat : (Z₁ × Z₂) × W → ℝ) : Prop :=
  ∃ ct : ℝ, Assumptions.Pin24 μZ μW model Phat phat ct

/-- For [references](hyp:μZ,μW), [a model](hyp:model), [an anchor law](hyp:Phat), and [its raw density](hyp:phat), [the nondegenerate interior condition](goal) selects a positive radius satisfying the original interior clause together with index-three nondegeneracy of the outcome reference. The radius is fixed before all conditional perturbations and times. -/
-- @node: ass:invariant-interior-nondegeneracy
def InteriorNondegeneracyExists {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μZ : Measure (Z₁ × Z₂)) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (phat : (Z₁ × Z₂) × W → ℝ) : Prop :=
  ∃ ct : ℝ, Assumptions.InvariantInteriorNondegeneracy μZ μW model Phat phat ct

/-- For [references](hyp:μZ,μW), [a model](hyp:model), [an anchor law](hyp:Phat), and [its raw density](hyp:phat), [the existential nondegenerate interior condition is equivalent to outcome-reference nondegeneracy and the existential conditional interior condition](goal). The two formulations use the same positive radius and retain every centered-direction and time quantifier. -/
lemma interior_exists_iff {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μZ : Measure (Z₁ × Z₂)) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (phat : (Z₁ × Z₂) × W → ℝ) :
    InteriorNondegeneracyExists μZ μW model Phat phat ↔
      Nonempty (Definitions.Nondegenerate μW 3) ∧
        ConditionalInteriorExists μZ μW model Phat phat := by
  constructor
  · rintro ⟨ct,hNondeg,hct,hPath⟩
    exact ⟨hNondeg,ct,hct,hPath⟩
  · rintro ⟨hNondeg,ct,hct,hPath⟩
    exact ⟨ct,hNondeg,hct,hPath⟩

/-- For [an outcome reference](hyp:μW) and [the fixed numerator and denominator functions](hyp:F₀,F₁), [the nonaffinity condition](goal) selects one positive constant below the integrated residual-square infimum at every covariate. It retains the original condition and its common constant; callers do not supply an unrelated scalar. -/
-- @node: ass:invariant-non-affine-ratio
def NonAffineRatioExists {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μW : Measure W) (F₀ F₁ : Z × W → ℝ) : Prop :=
  ∃ c : ℝ, Assumptions.InvariantNonAffineRatio μW F₀ F₁ c


/-- For [covariate and outcome references](hyp:μZ,μW) and [an anchor training law](hyp:P), [the normalized bounded-marginal condition](goal) requires a probability outcome reference and existence of a bounded represented covariate-marginal density. The bound is almost everywhere under the covariate reference. This law-defined property is independent of arbitrary changes to a supplied raw density on a null set. -/
-- @node: ass:invariant-anchor-marginal
def NormalizedBoundedMarginal {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) (P : ProbabilityMeasure (Z × W)) : Prop :=
  IsProbabilityMeasure μW ∧ ∃ q : Z → ℝ,
    RepresentsDensity μZ (trainingMarginal P) q ∧
      ∃ B : ℝ, ∀ᵐ z ∂μZ, |q z| ≤ B

/-- For [references](hyp:μZ,μW), [an anchor training law](hyp:P), and [joint and marginal density versions](hyp:phat,qhat), [the approved standing density condition](hyp:hDensity) and [outcome-reference normalization](hyp:hNormalized) imply [the law-defined normalized bounded-marginal condition](goal). The marginal density representation and essential upper bound are extracted from the same standing premise; no pointwise raw marginal bound is added. -/
lemma normalized_bounded_marginal_of_density {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) (P : ProbabilityMeasure (Z × W))
    (phat : Z × W → ℝ) (qhat : Z → ℝ)
    (hDensity : Assumptions.DensityBounded (μZ.prod μW) μZ
      P (trainingMarginal P) phat qhat)
    (hNormalized : IsProbabilityMeasure μW) :
    NormalizedBoundedMarginal μZ μW P := by
  obtain ⟨b₀,b₁,_hp,hq,hb₀,_hb01,_hPBound,hQBound⟩ := hDensity
  refine ⟨hNormalized,qhat,hq,b₁,?_⟩
  filter_upwards [hQBound] with z hz
  rw [abs_of_nonneg (hb₀.le.trans hz.1)]
  exact hz.2

/-- For [coordinate references](hyp:μ₁,μ₂,μW), [an L1 slice class](hyp:C), [an anchor law and density versions](hyp:Phat,phat,qhat), [auxiliary and analogous nuisance families](hyp:α,γ), and [fixed moment functions](hyp:F₀,F₁), assume [actual full-model anchor membership](hyp:hanchor), [the approved standing density bounds](hyp:hDensity), [the full-model ratio condition](hyp:hratio), [outcome-reference normalization](hyp:hNormalized), [existence of a nonaffinity constant](hyp:hnonaffine), and [nondegenerate conditional interior](hyp:hinterior). [Nonzero feasible invariant directions exist for the auxiliary and, when its ratio condition holds, the analogous nuisance](goal). Both original invariance conclusions hold almost everywhere under the product covariate reference on the full no-shift model. Anchored selector equality and anchor admissibility are derived, and the existing theorem supplies the directions. Law-based joint feasibility is equivalent to the complete existing selected-density conditions. -/
theorem MainAsmpSuffCondFullLaw {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (C : Set (Lp ℝ 1 (μ₂.prod μW)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (α γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (F₀ F₁ : (Z₁ × Z₂) × W → ℝ)
    (hanchor : (Phat,trainingMarginal Phat) ∈ fullNoShiftModel μ₁ μ₂ μW C)
    (hDensity : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat (trainingMarginal Phat) phat qhat)
    (hratio : FullRatioRepresentation μ₁ μ₂ μW C (fullNoShiftModel μ₁ μ₂ μW C) α F₀ F₁)
    (hNormalized : IsProbabilityMeasure μW)
    (hnonaffine : NonAffineRatioExists μW F₀ F₁)
    (hinterior : InteriorNondegeneracyExists (μ₁.prod μ₂) μW
      (fullNoShiftModel μ₁ μ₂ μW C) Phat phat) :
    let model := fullNoShiftModel μ₁ μ₂ μW C
    (∃ H₀ : SignedMeasure ((Z₁ × Z₂) × W), H₀ ≠ 0 ∧
      LawJointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model
        Phat (trainingMarginal Phat) H₀ (H₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        α (signedPathLaw Phat H₀ t)
          (signedPathLaw (trainingMarginal Phat) (H₀.map Prod.fst) t) =ᵐ[μ₁.prod μ₂]
            α Phat (trainingMarginal Phat)) ∧
    (FullRatioRepresentation μ₁ μ₂ μW C model γ F₀ F₁ →
      ∃ G₀ : SignedMeasure ((Z₁ × Z₂) × W), G₀ ≠ 0 ∧
      LawJointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model
        Phat (trainingMarginal Phat) G₀ (G₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        γ (signedPathLaw Phat G₀ t)
          (signedPathLaw (trainingMarginal Phat) (G₀.map Prod.fst) t) =ᵐ[μ₁.prod μ₂]
            γ Phat (trainingMarginal Phat)) := by
  classical
  let model := fullNoShiftModel μ₁ μ₂ μW C
  let M := rawL1Class (μ₂.prod μW) C
  let p := anchoredApplicationDensity ((μ₁.prod μ₂).prod μW) (fun _ => True) Phat phat
  let q := anchoredApplicationDensity (μ₁.prod μ₂) (fun _ => True) (trainingMarginal Phat) qhat
  obtain ⟨b₀,b₁,hp,hq,hBounds⟩ := hDensity
  have hDensityRaw : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat (trainingMarginal Phat) phat qhat := ⟨b₀,b₁,hp,hq,hBounds⟩
  have hpAnchor : p Phat = phat := by simp [p,anchoredApplicationDensity]
  have hqAnchor : q (trainingMarginal Phat) = qhat := by simp [q,anchoredApplicationDensity]
  have hModelEq : feasibleModel μ₁ μ₂ μW M p q
      (fun P Q => Q = trainingMarginal P) = model :=
    anchored_model_eq_law_model μ₁ μ₂ μW M (rawL1Class_saturated _ C)
      Phat (trainingMarginal Phat) phat qhat hp hq _
  have hAnchorSelected : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)) := by
    have hMem : (Phat,trainingMarginal Phat) ∈ feasibleModel μ₁ μ₂ μW M p q
        (fun P Q => Q = trainingMarginal P) := by
      rw [hModelEq]
      exact hanchor
    simpa only [hModelEq] using
      Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q
        (fun P Q => Q = trainingMarginal P) Phat (trainingMarginal Phat) hMem
  have hDensitySelected : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)) := by
    simpa only [hpAnchor,hqAnchor] using hDensityRaw
  have hRatioSelected := (full_ratio_iff_selected μ₁ μ₂ μW C p q model α F₀ F₁ hModelEq).1 hratio
  obtain ⟨c,hNonaffine⟩ := hnonaffine
  obtain ⟨ct,hInterior⟩ := hinterior
  have hInteriorSelected : Assumptions.InvariantInteriorNondegeneracy (μ₁.prod μ₂) μW
      model Phat (p Phat) ct := by
    simpa only [hpAnchor] using hInterior
  obtain ⟨hAlpha,hGamma⟩ := Papers.GeneralFunctional.MainAsmpSuffCond μ₁ μ₂ μW M p q model
    Phat α γ F₀ F₁ c ct hAnchorSelected hDensitySelected hRatioSelected
    hNormalized hNonaffine hInteriorSelected
  have hReps : ∀ PQ ∈ model, RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2) := by
    intro PQ hMem
    have hOld : PQ ∈ feasibleModel μ₁ μ₂ μW M p q (fun P Q => Q = trainingMarginal P) := by
      rw [hModelEq]
      exact hMem
    obtain ⟨hpPQ,hqPQ,_hPair,_hCouple⟩ := hOld
    exact ⟨hpPQ,hqPQ⟩
  have toLaw (G : SignedMeasure ((Z₁ × Z₂) × W)) (K : SignedMeasure (Z₁ × Z₂))
      (hJoint : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
        p q model Phat (trainingMarginal Phat) G K) :
      LawJointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
        model Phat (trainingMarginal Phat) G K :=
    (law_joint_iff_selected _ _ p q model Phat (trainingMarginal Phat)
      (hReps _ hanchor).1 (hReps _ hanchor).2
      (fun PQ hm => (hReps PQ hm).1) (fun PQ hm => (hReps PQ hm).2) G K).2 hJoint
  constructor
  · obtain ⟨H,hNonzero,hJoint,a,ha,hInv⟩ := hAlpha
    exact ⟨H,hNonzero,toLaw H _ hJoint,a,ha,hInv⟩
  · intro hGammaFull
    have hGammaSelected := (full_ratio_iff_selected μ₁ μ₂ μW C p q model γ F₀ F₁ hModelEq).1 hGammaFull
    obtain ⟨G,hNonzero,hJoint,a,ha,hInv⟩ := hGamma hGammaSelected
    exact ⟨G,hNonzero,toLaw G _ hJoint,a,ha,hInv⟩


/-- For [references](hyp:μ₁,μ₂,μW), [an L1 slice class](hyp:C), and [training and target laws](hyp:P,Q), [law-pair feasibility](goal) means that valid density witnesses satisfy the original pair conditions with the raw lift of C. This definition imposes no application-specific coupling and is invariant under changes of valid density representatives. -/
def FeasibleLawPairL1 {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (C : Set (Lp ℝ 1 (μ₂.prod μW)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂)) : Prop :=
  (P,Q) ∈ lawFeasibleModel μ₁ μ₂ μW (rawL1Class (μ₂.prod μW) C) (fun _ _ => True)

/-- For [references](hyp:μ₁,μ₂,μW), [an L1 slice class](hyp:C), and [training and target laws](hyp:P,Q), [full no-shift model membership is equivalent to law-pair feasibility together with equality of the target and training covariate marginal](goal). The equivalence reuses the same density witnesses and separates the coupling from the source feasibility definition. -/
lemma full_no_shift_mem_iff {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (C : Set (Lp ℝ 1 (μ₂.prod μW)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂)) :
    (P,Q) ∈ fullNoShiftModel μ₁ μ₂ μW C ↔
      FeasibleLawPairL1 μ₁ μ₂ μW C P Q ∧ Q = trainingMarginal P := by
  constructor
  · rintro ⟨p,q,hp,hq,hPair,hShift⟩
    exact ⟨⟨p,q,hp,hq,hPair,trivial⟩,hShift⟩
  · rintro ⟨⟨p,q,hp,hq,hPair,_hTrue⟩,hShift⟩
    exact ⟨p,q,hp,hq,hPair,hShift⟩

end Papers.GeneralFunctional.FullLawInvariantComponents



#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.AEsaturated
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.rawL1Class
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.rawL1Class_saturated
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.sections_ae_eq
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.feasible_training_congr
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.lawFeasibleModel
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.selector_model_eq_law_model
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.canonical_model_eq_law_model
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.canonical_l1_model_eq
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.anchored_model_eq_law_model
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.LawJointPerturbation
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.law_joint_iff_selected
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.fullNoShiftModel
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.FullRatioRepresentation
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.full_ratio_iff_selected
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.ConditionalInteriorExists
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.InteriorNondegeneracyExists
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.interior_exists_iff
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.NonAffineRatioExists
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.NormalizedBoundedMarginal
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.normalized_bounded_marginal_of_density
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.MainAsmpSuffCondFullLaw
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.FeasibleLawPairL1
#print axioms Papers.GeneralFunctional.FullLawInvariantComponents.full_no_shift_mem_iff
