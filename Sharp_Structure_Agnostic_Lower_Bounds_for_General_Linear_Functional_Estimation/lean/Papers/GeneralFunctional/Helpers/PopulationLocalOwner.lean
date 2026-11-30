module
public import Papers.GeneralFunctional.Helpers.PopulationLawTube
public import Papers.GeneralFunctional.Helpers.PopulationOwnerCompatible
public import Papers.GeneralFunctional.Helpers.SourceOwnerCompatible

/-! Reference auxiliary views used only on the internal local testing model. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationModelRestriction

/-- For [a reference, class and two raw functions](hyp:μ,v,f,g),
[a selected-version certificate](hyp:hf) and [raw almost-everywhere equality](hyp:hgf)
give [a certificate for the second function and the same class](goal). -/
lemma selectedVersion_congr_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (v : Lp ℝ 2 μ) (f g : X → ℝ)
    (hf : Assumptions.IsSelectedL2Version μ v f) (hgf : g =ᵐ[μ] f) :
    Assumptions.IsSelectedL2Version μ v g := by
  obtain ⟨_, hfMem, hfClass⟩ := hf
  have hgMem : MemLp g 2 μ := (memLp_congr_ae hgf).mpr hfMem
  exact ⟨hgMem.aestronglyMeasurable, hgMem,
    ((hgMem.toLp_eq_toLp_iff hfMem).mpr hgf).trans hfClass⟩

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the references, output map and represented-density choices](hyp:μ₁,μ₂,valueα,pStat,qStat),
[the proof-local reference view](goal) is the raw output's reference class when it is square-integrable,
for [the candidate laws](hyp:P,Q). Outside the local model this total definition makes no statistical identification claim. -/
noncomputable def referenceAlphaShadow
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂)) :
    Lp ℝ 2 (μ₁.prod μ₂) :=
  presentationL2 (μ₁.prod μ₂) (Definitions.selectedAlpha valueα (pStat P) (qStat Q))

section LocalOwner
variable
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (full : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (δ r b₀ : ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
    ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
local notation "small" => LocalModel (Measure.prod (Measure.prod μ₁ μ₂) μW) (Measure.prod μ₁ μ₂) full phat qhat δ
local notation "shadow" => referenceAlphaShadow μ₁ μ₂ valueα pStat qStat

/-- Given [raw slice outputs representing the population nuisance classes](hyp:hPop), [twice differentiable nuisance maps on the regularity neighborhood](hyp:hC2), and [admissible density choices throughout the full model](hyp:hSelected), assume [the local width does not exceed the regularity radius](hyp:hδr), [the anchor density floor is positive](hyp:hb₀), [the width is nonnegative](hyp:hδ), [the width is at most half the floor](hyp:hsmall), and [the anchor training density is almost everywhere above that floor](hyp:hLower). Then [the same slice outputs give a reference-version owner on the internal local model, with the auxiliary replaced by its reference square-integrable shadow](goal). -/
lemma population_owner_local_reference
    (hδr : δ ≤ r) (hb₀ : 0 < b₀) (hδ : 0 ≤ δ) (hsmall : δ ≤ b₀ / 2)
    (hLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ phat o)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M full phat qhat
      normG normK r valueγ valueα)
    (hPop : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M full
      γClass αClass Γγ Γα valueγ valueα)
    (hSelected : ∀ P Q, (P,Q) ∈ full → Assumptions.AdmissiblePresentation
      μ₁ μ₂ μW M full P Q (pStat P) (qStat Q)) :
    AENuisanceVersions.RawOwner μ₁ μ₂ μW M small
      γClass shadow Γγ Γα valueγ valueα := by
  intro P Q p q hRaw
  have hFull := admissible_mono_model μ₁ μ₂ μW M small full P Q p q
    (localModel_subset _ _ full phat qhat δ) hRaw
  have hStatFull := hSelected P Q hFull.1
  have hStatSmall : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M small P Q
      (pStat P) (qStat Q) := ⟨hRaw.1, hStatFull.2⟩
  have hBaseStat := regularBase_of_local_admissible μ₁ μ₂ μW M full phat qhat δ r
    P Q (pStat P) (qStat Q) hδr hStatSmall
  have hRefStat := PopulationNuisanceVersions.regular_alpha_reference_version
    μ₁ μ₂ μW M full phat qhat normG normK r valueγ valueα hC2
    P Q (pStat P) (qStat Q) hBaseStat
  have hReverse := reference_ac_of_local_admissible μ₁ μ₂ μW M full phat qhat b₀ δ
    hb₀ hδ hsmall hLower P Q p q hRaw
  have hPopRaw := hPop P Q p q hFull
  have hPopStat := hPop P Q (pStat P) (qStat Q) hStatFull
  have hAE := PopulationNuisanceVersions.raw_versions_agree_on_reference
    (μ₁.prod μ₂) P (αClass P Q)
    (Definitions.selectedAlpha valueα p q)
    (Definitions.selectedAlpha valueα (pStat P) (qStat Q))
    hPopRaw.2.1 hPopStat.2.1 hReverse
  refine ⟨hPopRaw.1, ?_, hPopRaw.2.2⟩
  exact selectedVersion_congr_ae (μ₁.prod μ₂) (shadow P Q)
    (Definitions.selectedAlpha valueα (pStat P) (qStat Q))
    (Definitions.selectedAlpha valueα p q) hRefStat hAE
end LocalOwner

/-- For [the references, model, reference classes, fibre maps and raw outputs](hyp:μ₁,μ₂,μW,M,model,γC,αRef,Γγ,Γα,valueγ,valueα),
[a proved reference owner on the considered model](hyp:hOwner) yields
[the complete reference-class fibre factorization](goal).
This bridge is used on the internal local model and never takes fibres of a population-class representative. -/
lemma reference_slice_dependence_of_raw_owner
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₂]
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αRef : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γC αRef Γγ Γα valueγ valueα) :
    Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γC αRef Γγ Γα valueγ valueα := by
  intro P Q p q hAd
  obtain ⟨hG,hA,hSlices⟩ := hOwner P Q p q hAd
  have hg := Measure.ae_ae_of_ae_prod (selectedVersion_ae_eq _ _ hG).symm
  have ha := Measure.ae_ae_of_ae_prod (selectedVersion_ae_eq _ _ hA).symm
  filter_upwards [hSlices,hg,ha] with z₁ hx hgx hax
  refine ⟨hx.1,hx.2,?_,?_⟩
  · have hf := hx.1.2.choose.ae_eq (Filter.EventuallyEq.symm hgx)
    refine ⟨hf,?_⟩
    exact ((hf.toLp_eq_toLp_iff hx.1.2.choose).mpr hgx).trans hx.1.2.choose_spec
  · have hf := hx.2.2.choose.ae_eq (Filter.EventuallyEq.symm hax)
    refine ⟨hf,?_⟩
    exact ((hf.toLp_eq_toLp_iff hx.2.2.choose).mpr hax).trans hx.2.2.choose_spec


/-- For [nested models and the same references, maps, choices and anchor](hyp:μ₁,μ₂,μW,M,small,full,γC,αPop,αRef,Γγ,Γα,valueγ,valueα,pStat,qStat,Phat,Qhat,hSubset),
[the full population-compatible owner](hyp:hCompatible) and [the proved reference owner on the smaller model](hyp:hReference)
give [the reference-compatible owner on that smaller model](goal).
The same common presentation covers every supplied original and modulated interval without shortening them. -/
-- keep: Conditional local reference-owner adapter retained with its separate
-- reference certificate; it imposes no new global reference-alpha premise.
lemma compatible_owner_restrict_reference
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (small full : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αPop : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (αRef : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (hSubset : small ⊆ full)
    (hCompatible : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M full
      γC αPop Γγ Γα valueγ valueα pStat qStat Phat Qhat)
    (hReference : AENuisanceVersions.RawOwner μ₁ μ₂ μW M small
      γC αRef Γγ Γα valueγ valueα) :
    Assumptions.SourceBkOwner1AtAnchorCompatible μ₁ μ₂ μW M small
      γC αRef Γγ Γα valueγ valueα pStat qStat Phat Qhat := by
  refine ⟨hReference, ?_⟩
  intro g k a rmod hAnchor hp hq hgm hgi hkm hki hgBound hkBound ha hrmod hPathsSmall hModsSmall
  obtain ⟨p0,q0,g0,k0,hp0,hq0,hg0,hk0,hOriginal,hModulated⟩ :=
    hCompatible.2 g k a rmod (hSubset hAnchor) hp hq hgm hgi hkm hki hgBound hkBound ha hrmod
      (by
        intro t ht
        have h := hPathsSmall t ht
        exact ⟨h.1,h.2.1,hSubset h.2.2⟩)
      (by
        intro ψ C hψm hC hψb
        dsimp only
        intro hG hK t ht
        have h := hModsSmall ψ C hψm hC hψb hG hK t ht
        exact ⟨h.1,h.2.1,hSubset h.2.2⟩)
  refine ⟨p0,q0,g0,k0,hp0,hq0,hg0,hk0,?_,?_⟩
  · intro t ht
    have h := hOriginal t ht
    have hSmall : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M small
        (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t)
        (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ k) t)
        (Definitions.affineDensity p0 g0 t) (Definitions.affineDensity q0 k0 t) :=
      ⟨(hPathsSmall t ht).2.2,h.1.2⟩
    have hv := hReference _ _ _ _ hSmall
    exact ⟨hSmall,h.2.1,h.2.2.1,hv.1,hv.2.1⟩
  · intro ψ C hψm hC hψb
    dsimp only
    intro hG hK t ht
    have h := hModulated ψ C hψm hC hψb hG hK t ht
    have hSmall : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M small
        (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) t)
        (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) t)
        (Definitions.affineDensity p0 (fun o => ψ o.1.1 * g0 o) t)
        (Definitions.affineDensity q0 (fun z => ψ z.1 * k0 z) t) :=
      ⟨(hModsSmall ψ C hψm hC hψb hG hK t ht).2.2,h.1.2⟩
    have hv := hReference _ _ _ _ hSmall
    exact ⟨hSmall,h.2.1,h.2.2.1,hv.1,hv.2.1⟩

end Papers.GeneralFunctional.PopulationModelRestriction
