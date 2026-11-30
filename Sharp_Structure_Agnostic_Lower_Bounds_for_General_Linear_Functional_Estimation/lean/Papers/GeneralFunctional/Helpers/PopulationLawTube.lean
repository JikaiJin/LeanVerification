module
public import Papers.GeneralFunctional.Helpers.PopulationLocalVersions
public import Papers.GeneralFunctional.BumpReferenceComponents
public import Papers.GeneralFunctional.AlignmentV2SourceOwnerComponents

/-! Internal law neighborhoods for proof reuse; the final candidate class remains full. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationModelRestriction

section Generic
variable {Z W X : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace X]
/-- [Almost-everywhere equal first densities](hyp:hfg) have [the same anchor density distance](goal),
for [the reference, densities and anchor](hyp:μ,f,g,base). -/
lemma densityDistance_congr_left
    (μ : Measure X) (f g base : X → ℝ) (hfg : f =ᵐ[μ] g) :
    densityDistance μ f base = densityDistance μ g base := by
  apply eLpNorm_congr_ae
  filter_upwards [hfg] with x hx
  exact congrArg (fun v => v - base x) hx

/-- For [joint and marginal references](hyp:μ,ν), [fixed anchor densities](hyp:phat,qhat),
and [a fixed width](hyp:δ), [the law neighborhood](goal) consists of laws admitting
valid density representations within both anchor distances; no selector or slice-membership filter is added. -/
def LawTube
    (μ : Measure (Z × W)) (ν : Measure Z) (phat : Z × W → ℝ) (qhat : Z → ℝ) (δ : ℝ) :
    Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) :=
  {PQ | ∃ p q, RepresentsDensity μ PQ.1 p ∧ RepresentsDensity ν PQ.2 q ∧
    densityDistance μ p phat ≤ ENNReal.ofReal δ ∧
    densityDistance ν q qhat ≤ ENNReal.ofReal δ}

/-- For [references, anchor densities and width](hyp:μ,ν,phat,qhat,δ),
[the internal local model](goal) intersects [the original model](hyp:model) with its law neighborhood.
It is an internal testing submodel, not the final uncertainty class. -/
def LocalModel
    (μ : Measure (Z × W)) (ν : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (phat : Z × W → ℝ) (qhat : Z → ℝ) (δ : ℝ) :=
  model ∩ LawTube μ ν phat qhat δ

/-- [The internal local model is contained in its full model](goal),
for [the references, model, anchors and width](hyp:μ,ν,model,phat,qhat,δ). -/
lemma localModel_subset
    (μ : Measure (Z × W)) (ν : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (phat : Z × W → ℝ) (qhat : Z → ℝ) (δ : ℝ) :
    LocalModel μ ν model phat qhat δ ⊆ model := fun _ h => h.1

/-- [The anchor laws belong to their own law neighborhood](goal),
for [the references, laws, anchor densities and width](hyp:μ,ν,P,Q,p,q,δ)
with [the two valid density representations](hyp:hp,hq). -/
lemma lawTube_anchor
    (μ : Measure (Z × W)) (ν : Measure Z)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (p : Z × W → ℝ) (q : Z → ℝ) (δ : ℝ)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity ν Q q) :
    (P,Q) ∈ LawTube μ ν p q δ := by
  refine ⟨p,q,hp,hq,?_,?_⟩
  · rw [ParametricPathComponents.density_distance_zero_of_ae μ p p Filter.EventuallyEq.rfl]
    exact bot_le
  · rw [ParametricPathComponents.density_distance_zero_of_ae ν q q Filter.EventuallyEq.rfl]
    exact bot_le

/-- [The internal local model retains the actual anchor](goal),
for [the references, full model, anchor laws, densities and width](hyp:μ,ν,model,P,Q,p,q,δ)
when [the anchor is in the full model and the density representations are valid](hyp:hModel,hp,hq). -/
lemma localModel_anchor
    (μ : Measure (Z × W)) (ν : Measure Z)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (p : Z × W → ℝ) (q : Z → ℝ) (δ : ℝ)
    (hModel : (P,Q) ∈ model)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity ν Q q) :
    (P,Q) ∈ LocalModel μ ν model p q δ :=
  ⟨hModel, lawTube_anchor μ ν P Q p q δ hp hq⟩

/-- [A density-distance bound](hyp:hDistance) and [an anchor lower bound](hyp:hLower)
give [a half-sized lower bound for the candidate density](goal) when
[the nonnegative width is at most half that anchor bound](hyp:hδ,hsmall),
for [the reference, densities, floor and width](hyp:μ,p,phat,b₀,δ). -/
lemma density_floor_of_distance
    (μ : Measure X) (p phat : X → ℝ) (b₀ δ : ℝ)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ b₀ / 2)
    (hLower : ∀ᵐ x ∂μ, b₀ ≤ phat x)
    (hDistance : densityDistance μ p phat ≤ ENNReal.ofReal δ) :
    ∀ᵐ x ∂μ, b₀ / 2 ≤ p x := by
  have hd : eLpNorm (fun x => p x - phat x) ⊤ μ ≤ ENNReal.ofReal δ := hDistance
  have hAbs := BumpReferenceComponents.essential_bound_to_reference μ μ
    (Measure.AbsolutelyContinuous.refl μ) (fun x => p x - phat x) δ hδ hd
  filter_upwards [hAbs, hLower] with x hx hL
  rw [Real.norm_eq_abs] at hx
  have hLeft := (abs_le.mp hx).1
  linarith
end Generic

section Presented
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
/-- [Nested models](hyp:hsub) preserve [the same admissible density presentation](goal),
for [the references, slice class, models, laws and raw densities](hyp:small,large,P,Q,p,q,h). -/
lemma admissible_mono_model
    (small large : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hsub : small ⊆ large)
    (h : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M small P Q p q) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M large P Q p q :=
  ⟨hsub h.1, h.2⟩

/-- For [the references, slice class, full model and anchor densities](hyp:model,phat,qhat),
[every local admissible presentation](hyp:hRaw) is [a regular base in the full model](goal)
when [the neighborhood width does not exceed the regularity radius](hyp:δ,r,hδr),
for [the actual laws and supplied raw densities](hyp:P,Q,p,q). -/
lemma regularBase_of_local_admissible
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (δ r : ℝ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (hδr : δ ≤ r)
    (hRaw : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model phat qhat δ) P Q p q) :
    RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q := by
  have hFull := admissible_mono_model μ₁ μ₂ μW M _ model P Q p q
    (localModel_subset _ _ model phat qhat δ) hRaw
  obtain ⟨pW, qW, hpW, hqW, hpDist, hqDist⟩ := hRaw.1.2
  have hp := RawCommonVersionsProposal.represented_densities_ae
    ((μ₁.prod μ₂).prod μW) P p pW hFull.2.1 hpW
  have hq := RawCommonVersionsProposal.represented_densities_ae
    (μ₁.prod μ₂) Q q qW hFull.2.2.1 hqW
  refine ⟨hFull, ?_, ?_⟩
  · rw [densityDistance_congr_left _ p pW phat hp]
    exact hpDist.trans (ENNReal.ofReal_le_ofReal hδr)
  · rw [densityDistance_congr_left _ q qW qhat hq]
    exact hqDist.trans (ENNReal.ofReal_le_ofReal hδr)

/-- [The positive anchor density floor and a sufficiently narrow law neighborhood](hyp:hb₀,hδ,hsmall,hLower)
ensure [reference absolute continuity with respect to each local training marginal](goal),
for [the sigma-finite references, model, anchors, laws and admissible densities](hyp:model,phat,qhat,b₀,δ,P,Q,p,q,hRaw).
This proves local reverse absolute continuity and makes no global L2 transport claim. -/
lemma reference_ac_of_local_admissible
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (b₀ δ : ℝ)
    (hb₀ : 0 < b₀) (hδ : 0 ≤ δ) (hsmall : δ ≤ b₀ / 2)
    (hLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ phat o)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hRaw : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model phat qhat δ) P Q p q) :
    μ₁.prod μ₂ ≪ (trainingMarginal P : Measure (Z₁ × Z₂)) := by
  have hBase := regularBase_of_local_admissible μ₁ μ₂ μW M model phat qhat δ δ
    P Q p q le_rfl hRaw
  have hFloor := density_floor_of_distance ((μ₁.prod μ₂).prod μW) p phat b₀ δ
    hδ hsmall hLower hBase.2.1
  exact BumpReferenceComponents.positive_joint_marginal_reference_ac (μ₁.prod μ₂) μW P p
    hBase.1.2.1 (hFloor.mono fun _ h => lt_of_lt_of_le (half_pos hb₀) h)
end Presented
end Papers.GeneralFunctional.PopulationModelRestriction
