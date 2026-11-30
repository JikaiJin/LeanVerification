module
public import Papers.GeneralFunctional.Helpers.PopulationOwnerCompatible
public import Papers.GeneralFunctional.Helpers.SourceBumpedSliceOwner
public import Papers.GeneralFunctional.Helpers.AENuisanceVersions
public import Papers.GeneralFunctional.AlignmentV2SupportComponents

/-! Population nuisance owner extractions on complete compatible path families. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal

namespace Papers.GeneralFunctional.PopulationBumpedSliceOwner
open RawCommonVersionsProposal

/-- If [a function represents the probability law](hyp:hf), [its replacement is measurable](hyp:hg), and [the two functions agree almost everywhere](hyp:hfg), then [the replacement represents the same law under the same reference measure](goal). -/
lemma representsDensity_rebase {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ProbabilityMeasure X) (f g : X → ℝ)
    (hf : RepresentsDensity μ P f) (hg : Measurable g) (hfg : f =ᵐ[μ] g) :
    RepresentsDensity μ P g := by
  refine ⟨hg, ?_, ?_⟩
  · filter_upwards [hf.2.1,hfg] with x hx heq
    simpa only [← heq] using hx
  · calc
      μ.withDensity (fun x => ENNReal.ofReal (g x)) =
          μ.withDensity (fun x => ENNReal.ofReal (f x)) :=
        withDensity_congr_ae (hfg.symm.fun_comp ENNReal.ofReal)
      _ = (P : Measure X) := hf.2.2

section PathVersions
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
/-- [The original raw presentation and full interval](hyp:μ₁,μ₂,μW,M,model,P,Q,phat,qhat,d,a) admit [one common nuisance version family](goal), with [reference regression and population auxiliary classes](hyp:γClass,αClass) and [the same value maps](hyp:valueγ,valueα). -/
def OriginalPathNuisanceVersions
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a : ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  ∃ p0 : (Z₁ × Z₂) × W → ℝ, ∃ q0 : Z₁ × Z₂ → ℝ, ∃ e : RawDirection (Z₁ × Z₂) W,
    p0 =ᵐ[((μ₁.prod μ₂).prod μW)] phat ∧ q0 =ᵐ[μ₁.prod μ₂] qhat ∧
    e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1 ∧ e.2 =ᵐ[μ₁.prod μ₂] d.2 ∧
    ∀ t : ℝ, |t| ≤ a →
      let R := signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t
      let S := signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S
        (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t) ∧
      RepresentsDensity ((μ₁.prod μ₂).prod μW) R (Definitions.affineDensity phat d.1 t) ∧
      RepresentsDensity (μ₁.prod μ₂) S (Definitions.affineDensity qhat d.2 t) ∧
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass R)
        (rawGamma valueγ (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t)) ∧
      Assumptions.IsSelectedL2Version (trainingMarginal R : Measure (Z₁ × Z₂)) (αClass R S)
        (rawAlpha valueα (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t))

end PathVersions

section Anchor
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (hOwner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
    γClass αClass Γγ Γα valueγ valueα pStat qStat P Q)
  (hMember : (P,Q) ∈ model)
  (hpStat : RepresentsDensity ((μ₁.prod μ₂).prod μW) P (pStat P))
  (hqStat : RepresentsDensity (μ₁.prod μ₂) Q (qStat Q))

include hOwner hMember hpStat hqStat

/- A pure path needs no modulation premise. Apply the already accepted source
   owner with rmod=0; its modulation callback has only s=0. Rebase only the
   literal density representatives, keeping the source common p0/q0/e. -/
/-- Assume law-indexed nuisance classes have the source common-presentation property at this anchor, the anchor belongs to the model, and the owner's specified anchor densities represent its two laws. For [any other represented anchor densities](hyp:hp,hq), [a measurable, integrable, essentially bounded raw direction pair](hyp:hd), and [a positive time radius](hyp:ha) with [model probability laws along the whole closed original interval](hyp:hLaw), [one common anchor-and-direction version agrees almost everywhere with these originals and gives admissible density presentations and the same statistical nuisance L2 classes throughout that full interval; the literal original affine densities represent those same laws](goal). -/
lemma originalPath_rebased
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : SupportScopeFollowup.BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (a : ℝ) (ha : 0 < a)
    (hLaw : LawSegment μ₁ μ₂ μW model P Q d a) :
    OriginalPathNuisanceVersions μ₁ μ₂ μW M model P Q p q d a
      γClass αClass valueγ valueα := by
  have hActual := BumpPresentationComponents.Full.actual_members_at_radius model P Q
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
    ((μ₁.prod μ₂).withDensityᵥ d.2) a hLaw
  obtain ⟨p0,q0,g0,k0,hp0,hq0,hg0,hk0,hAll,_hMod⟩ :=
    hOwner.2 d.1 d.2 a 0 hMember hpStat hqStat
      hd.1.1 hd.1.2.1 hd.2.1 hd.2.2.1 hd.1.2.2 hd.2.2.2 ha (le_refl 0)
      hActual (by
        intro ψ C _hψ _hC _hBound
        dsimp only
        intro _hcG _hcK s hs
        have hs0 : s = 0 := abs_nonpos_iff.mp (by simpa only [mul_zero] using hs)
        subst s
        simp only [Case1GapComponents.signedPathLaw_time_zero,zero_smul,add_zero]
        exact ⟨trivial,trivial,hMember⟩)
  have hpEq := represented_densities_ae ((μ₁.prod μ₂).prod μW) P (pStat P) p hpStat hp
  have hqEq := represented_densities_ae (μ₁.prod μ₂) Q (qStat Q) q hqStat hq
  refine ⟨p0,q0,(g0,k0),hp0.trans hpEq,hq0.trans hqEq,hg0,hk0,?_⟩
  intro t ht
  have hAt := hAll t ht
  refine ⟨hAt.1,?_,?_,hAt.2.2.2.1,hAt.2.2.2.2⟩
  · apply representsDensity_rebase _ _ _ _ hAt.2.1
      (hp.1.add (measurable_const.mul hd.1.1))
    filter_upwards [hpEq] with x hx
    simp [Definitions.affineDensity,hx]
  · apply representsDensity_rebase _ _ _ _ hAt.2.2.1
      (hq.1.add (measurable_const.mul hd.2.1))
    filter_upwards [hqEq] with x hx
    simp [Definitions.affineDensity,hx]

/- One source request at max(a,rmod) supplies the SAME p0/q0/e for the whole
   original interval and every multiplier. No narrowing of either interval. -/
/-- Assume the source common-presentation property at the fixed anchor, anchor model membership, and valid density representations at the owner's specified anchor choices. Given [other valid anchor representations](hyp:hp,hq), [a measurable, integrable, essentially bounded raw direction pair](hyp:hd), [a positive original time radius](hyp:ha), [model laws on its complete original interval](hyp:hLaw), and [feasibility of the original direction and every centered bounded first-coordinate modulation on its full scaled time interval](hyp:hMod), [one common compatible presentation covers both original and modulated intervals before multiplier or time varies, and the literal affine densities based on the other anchor representations describe the same modulated laws](goal). -/
lemma jointModulation_rebased
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : SupportScopeFollowup.BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (a rmod : ℝ) (ha : 0 < a)
    (hLaw : LawSegment μ₁ μ₂ μW model P Q d a)
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW ps qs model P Q d rmod) :
    JointOriginalModulationPresentation μ₁ μ₂ μW M model P Q p q d a rmod ∧
    OriginalModulatedDensityRepresentations μ₁ μ₂ μW P Q p q d rmod := by
  have hOne : modulateRaw (fun _ : Z₁ => (1:ℝ)) d = d := by
    ext x <;> simp [modulateRaw]
  have hCenter : RawCentered μ₁ μ₂ μW (modulateRaw (fun _ : Z₁ => (1:ℝ)) d) := by
    rw [hOne]
    exact ⟨hMod.1.density.1,hMod.1.density.2.1⟩
  have hUnmod : LawSegment μ₁ μ₂ μW model P Q d rmod := by
    simpa only [LawSegment,hOne,inv_one,one_mul] using
      BumpPathComponents.modulated_endpoint_laws μ₁ μ₂ μW model P Q d rmod hMod.2.1
        (fun _ => 1) 1 ⟨measurable_const,by norm_num,fun _ => by simp⟩ hCenter
  let A := max a rmod
  have hA : 0 < A := lt_of_lt_of_le ha (le_max_left _ _)
  have hLarge : LawSegment μ₁ μ₂ μW model P Q d A := by
    intro t ht
    by_cases har : rmod ≤ a
    · exact hLaw t (by simpa only [A,max_eq_left har] using ht)
    · exact hUnmod t (by simpa only [A,max_eq_right (lt_of_not_ge har).le] using ht)
  have hActual := BumpPresentationComponents.Full.actual_members_at_radius model P Q
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
    ((μ₁.prod μ₂).withDensityᵥ d.2) A hLarge
  obtain ⟨p0,q0,g0,k0,hp0,hq0,hg0,hk0,hAll,hMods⟩ :=
    hOwner.2 d.1 d.2 A rmod hMember hpStat hqStat
      hd.1.1 hd.1.2.1 hd.2.1 hd.2.2.1 hd.1.2.2 hd.2.2.2 hA hMod.2.1.1.le hActual (by
        intro ψ C hψ hC hBound
        dsimp only
        intro hcG hcK s hs
        have hAt := BumpPresentationComponents.Full.actual_members_at_radius model P Q
          (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)
          ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) (C⁻¹*rmod)
          (BumpPathComponents.modulated_endpoint_laws μ₁ μ₂ μW model P Q d rmod hMod.2.1
            ψ C ⟨hψ,hC,hBound⟩ ⟨hcG,hcK⟩) s hs
        simpa only [modulateRaw] using hAt)
  have hpEq := represented_densities_ae ((μ₁.prod μ₂).prod μW) P (pStat P) p hpStat hp
  have hqEq := represented_densities_ae (μ₁.prod μ₂) Q (qStat Q) q hqStat hq
  constructor
  · refine ⟨p0,q0,(g0,k0),?_,?_⟩
    · refine ⟨hp0.trans hpEq,hq0.trans hqEq,hg0,hk0,?_,?_⟩
      · intro t ht
        exact (hAll t (ht.trans (le_max_right a rmod))).1
      · intro ψ C hψ hc s hs
        exact (hMods ψ C hψ.1 hψ.2.1 hψ.2.2 hc.1 hc.2 s hs).1
    · intro t ht
      exact (hAll t (ht.trans (le_max_left a rmod))).1
  · intro ψ C hψ hc s hs
    have hAt := hMods ψ C hψ.1 hψ.2.1 hψ.2.2 hc.1 hc.2 s hs
    constructor
    · apply representsDensity_rebase _ _ _ _ hAt.2.1
        (hp.1.add (measurable_const.mul
          ((hψ.1.comp (measurable_fst.comp measurable_fst)).mul hd.1.1)))
      filter_upwards [hpEq] with x hx
      simp [Definitions.affineDensity,hx]
    · apply representsDensity_rebase _ _ _ _ hAt.2.2.1
        (hq.1.add (measurable_const.mul ((hψ.1.comp measurable_fst).mul hd.2.1)))
      filter_upwards [hqEq] with x hx
      simp [Definitions.affineDensity,hx]
end Anchor

section Certificate
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))

/- Private integration certificate. It promises nothing at any other anchor.
   Its bounded raw direction condition imposes NO finite direction-norm premise. -/
/-- For [the coordinate and outcome references](hyp:μ₁,μ₂,μW), [raw slice class and law model](hyp:M,model), [global and fibre nuisance L2 classes](hyp:γClass,αClass,Γγ,Γα), [raw nuisance slice evaluators](hyp:valueγ,valueα), [fixed anchor laws](hyp:P,Q), and [the density selections used in perturbation and modulation conditions](hyp:ps,qs), [the local owner records almost-everywhere agreement with the statistical nuisance classes for every admissible presentation, together with common original-path and common-modulation presentations for all bounded raw directions at this anchor](goal). -/
structure LocalOwner
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ) : Prop where
  raw : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model
    γClass αClass Γγ Γα valueγ valueα
  original : ∀ (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ),
    RepresentsDensity ((μ₁.prod μ₂).prod μW) P p →
    RepresentsDensity (μ₁.prod μ₂) Q q →
    ∀ (d : RawDirection (Z₁ × Z₂) W),
      SupportScopeFollowup.BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d →
      ∀ a : ℝ, 0 < a → LawSegment μ₁ μ₂ μW model P Q d a →
      OriginalPathNuisanceVersions μ₁ μ₂ μW M model P Q p q d a
        γClass αClass valueγ valueα
  modulation : ∀ (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ),
    RepresentsDensity ((μ₁.prod μ₂).prod μW) P p →
    RepresentsDensity (μ₁.prod μ₂) Q q →
    ∀ (d : RawDirection (Z₁ × Z₂) W),
      SupportScopeFollowup.BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d →
      ∀ a rmod : ℝ, 0 < a → LawSegment μ₁ μ₂ μW model P Q d a →
      Assumptions.BumpModulationClosure μ₁ μ₂ μW ps qs model P Q d rmod →
      JointOriginalModulationPresentation μ₁ μ₂ μW M model P Q p q d a rmod ∧
      OriginalModulatedDensityRepresentations μ₁ μ₂ μW P Q p q d rmod

/-- Under [the accepted source common-presentation condition at this fixed anchor](hyp:hOwner), [anchor model membership](hyp:hMember), and [validity of the owner's two specified density representatives](hyp:hpStat,hqStat), [the fixed-anchor local owner follows for the original perturbation and modulation selections, including global and fibre nuisance-class agreement and all bounded original and modulated path families](goal). -/
lemma localOwner_of_source
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (hOwner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      γClass αClass Γγ Γα valueγ valueα pStat qStat P Q)
    (hMember : (P,Q) ∈ model)
    (hpStat : RepresentsDensity ((μ₁.prod μ₂).prod μW) P (pStat P))
    (hqStat : RepresentsDensity (μ₁.prod μ₂) Q (qStat Q)) :
    LocalOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα P Q ps qs := by
  refine ⟨hOwner.1, ?_, ?_⟩
  · intro p q hp hq d hd a ha hLaw
    exact originalPath_rebased μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα
      pStat qStat P Q hOwner hMember hpStat hqStat p q hp hq d hd a ha hLaw
  · intro p q hp hq d hd a rmod ha hLaw hMod
    exact jointModulation_rebased μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα
      pStat qStat P Q hOwner hMember hpStat hqStat ps qs p q hp hq d hd a rmod ha hLaw hMod
end Certificate
end Papers.GeneralFunctional.PopulationBumpedSliceOwner


