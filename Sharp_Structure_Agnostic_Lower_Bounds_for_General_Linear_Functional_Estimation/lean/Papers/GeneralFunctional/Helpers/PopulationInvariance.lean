module
public import Papers.GeneralFunctional.Helpers.PopulationLocalOwner
public import Papers.GeneralFunctional.LawInvariantComponents
public import Papers.GeneralFunctional.Helpers.DirectAnchorInvariance

/-! Population auxiliary invariance and its justified local reference view. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationModelRestriction
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the references, anchor, nuisance classes, directions and time cap](hyp:μ₁,μ₂,μW,Phat,Qhat,γC,αPop,d₀,e₀,ct),
[population invariance](goal) keeps the reference regression class fixed and equates the auxiliary representatives
under each actual perturbed training marginal, rather than equating different dependent L2 types. -/
def PopulationLawInvariantDirections
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αPop : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (d₀ e₀ : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    γC (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) t) = γC Phat ∧
    let P := signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ e₀.1) t
    let Q := signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ e₀.2) t
    (αPop P Q : Z₁ × Z₂ → ℝ) =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))]
      (αPop Phat Qhat : Z₁ × Z₂ → ℝ)

/-- For [the model, same source data and nested caps](hyp:μ₁,μ₂,μW,M,small,full,γC,αPop,αRef,Γγ,Γα,valueγ,valueα,pStat,qStat,Phat,Qhat,d₀,e₀,ct,τ,hSubset,hτct),
[population and local reference owners](hyp:hPop,hReference), [admissible choices](hyp:hSelected),
[forward and local reverse absolute continuity](hyp:hAC,hReverse), [anchor and path membership](hyp:hAnchor,hPaths),
and [population invariance](hyp:hInv) imply [the old reference-class invariance on the local cap](goal).
No global reference auxiliary or global population regression condition is added. -/
lemma population_invariance_local_reference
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
    (d₀ e₀ : RawDirection (Z₁ × Z₂) W) (ct τ : ℝ)
    (hSubset : small ⊆ full) (hτct : τ ≤ ct)
    (hPop : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M full γC αPop Γγ Γα valueγ valueα)
    (hReference : AENuisanceVersions.RawOwner μ₁ μ₂ μW M small γC αRef Γγ Γα valueγ valueα)
    (hSelected : ∀ P Q, (P,Q) ∈ full →
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M full P Q (pStat P) (qStat Q))
    (hAC : ∀ P Q, (P,Q) ∈ full → (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂)
    (hReverse : ∀ P Q, (P,Q) ∈ small → μ₁.prod μ₂ ≪ (trainingMarginal P : Measure (Z₁ × Z₂)))
    (hAnchor : (Phat,Qhat) ∈ small)
    (hPaths : ∀ t : ℝ, |t| ≤ τ →
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ e₀.1) t,
       signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ e₀.2) t) ∈ small)
    (hInv : PopulationLawInvariantDirections μ₁ μ₂ μW Phat Qhat γC αPop d₀ e₀ ct) :
    LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γC αRef d₀ e₀ τ := by
  have hAnchorFull := hSelected Phat Qhat (hSubset hAnchor)
  have hAnchorSmall : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M small
      Phat Qhat (pStat Phat) (qStat Qhat) := ⟨hAnchor,hAnchorFull.2⟩
  have hPA := hPop Phat Qhat _ _ hAnchorFull
  have hRA := hReference Phat Qhat _ _ hAnchorSmall
  have hAnchorPair := PopulationNuisanceVersions.population_reference_agree (μ₁.prod μ₂) Phat
    (αPop Phat Qhat) (αRef Phat Qhat) (Definitions.selectedAlpha valueα (pStat Phat) (qStat Qhat))
    hPA.2.1 hRA.2.1 (hAC Phat Qhat (hSubset hAnchor))
  have hAnchorMu := hAnchorPair.filter_mono (hReverse Phat Qhat hAnchor).ae_le
  intro t ht
  refine ⟨(hInv t (ht.trans hτct)).1,?_⟩
  let P := signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ e₀.1) t
  let Q := signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ e₀.2) t
  have hHere : (P,Q) ∈ small := hPaths t ht
  have hHereFull := hSelected P Q (hSubset hHere)
  have hHereSmall : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M small
      P Q (pStat P) (qStat Q) := ⟨hHere,hHereFull.2⟩
  have hPH := hPop P Q _ _ hHereFull
  have hRH := hReference P Q _ _ hHereSmall
  have hHerePair := PopulationNuisanceVersions.population_reference_agree (μ₁.prod μ₂) P
    (αPop P Q) (αRef P Q) (Definitions.selectedAlpha valueα (pStat P) (qStat Q))
    hPH.2.1 hRH.2.1 (hAC P Q (hSubset hHere))
  have hPopInv : (αPop P Q : Z₁ × Z₂ → ℝ) =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))]
      (αPop Phat Qhat : Z₁ × Z₂ → ℝ) := (hInv t (ht.trans hτct)).2
  have hAE := hHerePair.symm.trans
    (hPopInv.trans (hAnchorMu.filter_mono (hAC P Q (hSubset hHere)).ae_le))
  apply Lp.ext
  exact hAE.filter_mono (hReverse P Q hHere).ae_le

section SourceAnchor
-- @env: S3
variable
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)

/-- For [reference measures](hyp:μ₁,μ₂,μW), [a conditional density class](hyp:M), [a law model](hyp:model), [anchor laws](hyp:Phat,Qhat) and [anchor densities](hyp:phat,qhat), [an invariant affine frame](goal) relates [the law-dependent nuisance measures](hyp:ν), [nuisance classes](hyp:η), [slice output map](hyp:value), [raw direction](hyp:d), [time cap](hyp:ct), [alternative anchor densities](hyp:p0,q0), [alternative direction](hyp:e), and [an anchor-square-integrable curve](hyp:v). It requires [the training anchor densities to agree almost everywhere](step:1), [the target anchor densities to agree almost everywhere](step:2), [the training directions to agree almost everywhere](step:3), [the target directions to agree almost everywhere](step:4), and [every time within the cap to give an admissible affine presentation whose slice output represents both the constant anchor curve and the actual nuisance class](step:5). -/
def AnchorInvariantFrame
    (ν : ProbabilityMeasure ((Z₁ × Z₂) × W) → Measure (Z₁ × Z₂))
    (η : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (ν P))
    (value : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (e : RawDirection (Z₁ × Z₂) W)
    (v : ℝ → Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂))) : Prop :=
    p0 =ᵐ[((μ₁.prod μ₂).prod μW)] phat ∧ q0 =ᵐ[μ₁.prod μ₂] qhat ∧
    e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1 ∧ e.2 =ᵐ[μ₁.prod μ₂] d.2 ∧
    ∀ t : ℝ, |t| ≤ ct →
      let P := signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t
      let Q := signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ d.2) t
      let p := Definitions.affineDensity p0 e.1 t
      let q := Definitions.affineDensity q0 e.2 t
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q ∧
      Assumptions.IsSelectedL2Version (trainingMarginal Phat : Measure (Z₁ × Z₂))
        (v t) (Definitions.selectedAlpha value p q) ∧ v t = v 0 ∧
      Assumptions.IsSelectedL2Version (ν P) (η P Q)
        (Definitions.selectedAlpha value p q)

/-- For [reference measures](hyp:μ₁,μ₂,μW), [a conditional density class](hyp:M), [a law model](hyp:model), [anchor laws](hyp:Phat,Qhat), [anchor densities](hyp:phat,qhat), [nuisance measures](hyp:ν), [nuisance classes](hyp:η), [a slice output map](hyp:value), [a raw direction](hyp:d), and [a time cap](hyp:ct), [original-path anchor invariance](goal) means that there exist alternative anchor densities, an alternative direction and a square-integrable anchor curve such that [they form an invariant affine frame throughout the closed time interval](step:1). -/
def AnchorInvariantOriginal
    (ν : ProbabilityMeasure ((Z₁ × Z₂) × W) → Measure (Z₁ × Z₂))
    (η : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (ν P))
    (value : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  ∃ (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (e : RawDirection (Z₁ × Z₂) W)
    (v : ℝ → Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂))),
    AnchorInvariantFrame μ₁ μ₂ μW M model Phat Qhat phat qhat ν η value d ct p0 q0 e v

/-- For [reference measures](hyp:μ₁,μ₂,μW), [the conditional density class](hyp:M), [the law model](hyp:model), [anchor laws](hyp:Phat,Qhat), [anchor densities](hyp:phat,qhat), [nuisance measures](hyp:ν), [nuisance classes](hyp:η), [the slice output map](hyp:value), [the raw direction](hyp:d), [a modulation radius](hyp:rmod), [alternative anchor densities](hyp:p0,q0), and [an alternative direction](hyp:e), [a modulation frame](goal) requires every bounded measurable multiplier that centers both perturbations to yield, up to the radius divided by its positive bound, [an admissible alternative affine presentation](step:1), [the original affine training-density representation](step:2), [the original affine target-density representation](step:3), and [a slice output representing the actual nuisance class](step:4). -/
def AnchorModulationFrame
    (ν : ProbabilityMeasure ((Z₁ × Z₂) × W) → Measure (Z₁ × Z₂))
    (η : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (ν P))
    (value : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (e : RawDirection (Z₁ × Z₂) W) : Prop :=
  ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → 0 < C → (∀ z, |ψ z| ≤ C) →
    let Gψ := ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * d.1 o)
    let Kψ := (μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * d.2 z)
    Gψ Set.univ = 0 → Kψ Set.univ = 0 → ∀ t : ℝ, |t| ≤ C⁻¹ * rmod →
      let P := signedPathLaw Phat Gψ t
      let Q := signedPathLaw Qhat Kψ t
      let p := Definitions.affineDensity p0 (fun o => ψ o.1.1 * e.1 o) t
      let q := Definitions.affineDensity q0 (fun z => ψ z.1 * e.2 z) t
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q ∧
      RepresentsDensity ((μ₁.prod μ₂).prod μW) P
        (Definitions.affineDensity phat (fun o => ψ o.1.1 * d.1 o) t) ∧
      RepresentsDensity (μ₁.prod μ₂) Q
        (Definitions.affineDensity qhat (fun z => ψ z.1 * d.2 z) t) ∧
      Assumptions.IsSelectedL2Version (ν P) (η P Q)
        (Definitions.selectedAlpha value p q)

/-- For [reference measures](hyp:μ₁,μ₂,μW), [a conditional density class](hyp:M), [a law model](hyp:model), [anchor laws](hyp:Phat,Qhat), [anchor densities](hyp:phat,qhat), [nuisance measures](hyp:ν), [nuisance classes](hyp:η), [a slice output map](hyp:value), [a raw direction](hyp:d), and [a time cap](hyp:ct), [anchor-invariant path compatibility](goal) requires [an invariant original path throughout the closed interval](step:1) and [for every feasible modulation radius, common density, direction and anchor-curve witnesses satisfying both the original invariant frame and the whole modulation frame](step:2). -/
def AnchorInvariantPath
    (ν : ProbabilityMeasure ((Z₁ × Z₂) × W) → Measure (Z₁ × Z₂))
    (η : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (ν P))
    (value : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  AnchorInvariantOriginal μ₁ μ₂ μW M model Phat Qhat phat qhat ν η value d ct ∧
  ∀ rmod : ℝ, ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod →
    ∃ (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
      (e : RawDirection (Z₁ × Z₂) W)
      (v : ℝ → Lp ℝ 2 (trainingMarginal Phat : Measure (Z₁ × Z₂))),
      AnchorInvariantFrame μ₁ μ₂ μW M model Phat Qhat phat qhat
        ν η value d ct p0 q0 e v ∧
      AnchorModulationFrame μ₁ μ₂ μW M model Phat Qhat phat qhat
        ν η value d rmod p0 q0 e

/-- For [reference measures](hyp:μ₁,μ₂,μW), [a conditional density class](hyp:M), [a law model](hyp:model), [anchor laws](hyp:Phat,Qhat), [anchor densities](hyp:phat,qhat), [reference regression classes](hyp:γC), [population auxiliary classes](hyp:αPop), [their slice output maps](hyp:valueγ,valueα), [regression and auxiliary directions](hyp:d₀,e₀), and [a common time cap](hyp:ct), [source anchor-invariant directions](goal) require [a compatible anchor-invariant regression path along the first direction](step:1) and [a compatible anchor-invariant auxiliary path along the second direction](step:2). -/
def SourceAnchorInvariantDirections
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      Lp ℝ 2 (μ₁.prod μ₂)) -- @realizes \gamma(reference L2 carrier)
    (αPop : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) -- @realizes \alpha(population L2 carrier)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d₀ e₀ : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  AnchorInvariantPath μ₁ μ₂ μW M model Phat Qhat phat qhat
    (fun _ => μ₁.prod μ₂) (fun P _ => γC P)
    (fun z p _q => valueγ z p) d₀ ct ∧
  AnchorInvariantPath μ₁ μ₂ μW M model Phat Qhat phat qhat
    (fun P => (trainingMarginal P : Measure (Z₁ × Z₂))) αPop valueα e₀ ct


/-- If [the nuisance path has compatible anchor invariance](hyp:h), [the time lies within its closed interval](hyp:ht), and [the comparison measure is absolutely continuous with respect to the anchor training marginal](hyp:hτ), [the perturbed nuisance measure](hyp:hActual), and [the anchor nuisance measure](hyp:hBase), then [the perturbed and anchor nuisance representatives agree almost everywhere under the comparison measure](goal). -/
lemma anchorInvariantPath_ae
    (ν : ProbabilityMeasure ((Z₁ × Z₂) × W) → Measure (Z₁ × Z₂))
    (η : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (ν P))
    (value : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
    (h : AnchorInvariantPath μ₁ μ₂ μW M model Phat Qhat phat qhat ν η value d ct)
    (t : ℝ) (ht : |t| ≤ ct)
    (τ : Measure (Z₁ × Z₂))
    (hτ : τ ≪ (trainingMarginal Phat : Measure (Z₁ × Z₂)))
    (hActual : τ ≪ ν (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t))
    (hBase : τ ≪ ν Phat) :
    (η (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ d.2) t) : Z₁ × Z₂ → ℝ) =ᵐ[τ]
      (η Phat Qhat : Z₁ × Z₂ → ℝ) := by
  obtain ⟨p0,q0,e,v,_hp,_hq,_hg,_hk,hAll⟩ := h.1
  have hAt := hAll t ht
  have hZero := hAll 0 (by simpa only [abs_zero] using (abs_nonneg t).trans ht)
  dsimp only at hAt hZero
  have hp0 : Definitions.affineDensity p0 e.1 0 = p0 := by
    funext x; simp only [Definitions.affineDensity,zero_mul,add_zero]
  have hq0 : Definitions.affineDensity q0 e.2 0 = q0 := by
    funext x; simp only [Definitions.affineDensity,zero_mul,add_zero]
  have hSame : Definitions.selectedAlpha value
      (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t) =ᵐ[
        (trainingMarginal Phat : Measure (Z₁ × Z₂))]
      Definitions.selectedAlpha value p0 q0 := by
    have htVersion := hAt.2.1
    rw [hAt.2.2.1] at htVersion
    have h0Version := hZero.2.1
    rw [hp0,hq0] at h0Version
    exact selectedVersions_ae_eq (v 0) _ _ htVersion h0Version
  have hA := (selectedVersion_ae_eq _ _ hAt.2.2.2).symm.filter_mono hActual.ae_le
  have hPzero : signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) 0 = Phat :=
    Case1GapComponents.signedPathLaw_time_zero _ _
  have hQzero : signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ d.2) 0 = Qhat :=
    Case1GapComponents.signedPathLaw_time_zero _ _
  have hBaseVersion : Assumptions.IsSelectedL2Version (ν Phat) (η Phat Qhat)
      (Definitions.selectedAlpha value p0 q0) := by
    have transport (R : ProbabilityMeasure ((Z₁ × Z₂) × W))
        (S : ProbabilityMeasure (Z₁ × Z₂)) (hR : R = Phat) (hS : S = Qhat)
        (hV : Assumptions.IsSelectedL2Version (ν R) (η R S)
          (Definitions.selectedAlpha value p0 q0)) :
        Assumptions.IsSelectedL2Version (ν Phat) (η Phat Qhat)
          (Definitions.selectedAlpha value p0 q0) := by
      subst R; subst S; exact hV
    exact transport _ _ hPzero hQzero (by simpa only [hp0,hq0] using hZero.2.2.2)
  have hB := selectedVersion_ae_eq _ _ hBaseVersion
  exact hA.trans ((hSame.filter_mono hτ.ae_le).trans (hB.filter_mono hBase.ae_le))

/-- If [the new time cap does not exceed the original cap](hyp:hb) and [the nuisance path has compatible anchor invariance on the original interval](hyp:h), then [the same path has compatible anchor invariance on the smaller interval](goal). -/
lemma anchorInvariantPath_mono
    (ν : ProbabilityMeasure ((Z₁ × Z₂) × W) → Measure (Z₁ × Z₂))
    (η : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (ν P))
    (value : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ct b : ℝ) (hb : b ≤ ct)
    (h : AnchorInvariantPath μ₁ μ₂ μW M model Phat Qhat phat qhat ν η value d ct) :
    AnchorInvariantPath μ₁ μ₂ μW M model Phat Qhat phat qhat ν η value d b := by
  obtain ⟨p0,q0,e,v,hp,hq,hg,hk,hAll⟩ := h.1
  refine ⟨⟨p0,q0,e,v,hp,hq,hg,hk,fun t ht => hAll t (ht.trans hb)⟩,?_⟩
  intro rmod hMod
  obtain ⟨p1,q1,e1,v1,hFrame,hModFrame⟩ := h.2 rmod hMod
  obtain ⟨hp1,hq1,hg1,hk1,hOriginal⟩ := hFrame
  exact ⟨p1,q1,e1,v1,
    ⟨hp1,hq1,hg1,hk1,fun t ht => hOriginal t (ht.trans hb)⟩,hModFrame⟩

variable
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      Lp ℝ 2 (μ₁.prod μ₂)) -- @realizes \gamma(reference L2 carrier)
    (αPop : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) -- @realizes \alpha(population L2 carrier)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d₀ e₀ : RawDirection (Z₁ × Z₂) W) (ct : ℝ)

/-- If [the product reference measure is absolutely continuous with respect to the anchor training marginal](hyp:hμν) and [both nuisance directions have compatible source anchor invariance](hyp:h), then [the reference regression class and the auxiliary representatives satisfy population-law invariance on the same closed time interval](goal). -/
lemma sourceAnchorInvariantDirections_to_population
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (hμν : μ₁.prod μ₂ ≪ (trainingMarginal Phat : Measure (Z₁ × Z₂)))
    (h : SourceAnchorInvariantDirections μ₁ μ₂ μW M model Phat Qhat phat qhat
      γC αPop valueγ valueα d₀ e₀ ct) :
    PopulationLawInvariantDirections μ₁ μ₂ μW Phat Qhat γC αPop d₀ e₀ ct := by
  intro t ht
  constructor
  · apply Lp.ext
    exact anchorInvariantPath_ae μ₁ μ₂ μW M model Phat Qhat phat qhat
      (fun _ => μ₁.prod μ₂) (fun P _ => γC P) (fun z p _q => valueγ z p)
      d₀ ct h.1 t ht (μ₁.prod μ₂) hμν (Measure.AbsolutelyContinuous.refl _) (Measure.AbsolutelyContinuous.refl _)
  · let P := signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ e₀.1) t
    let Q := signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ e₀.2) t
    obtain ⟨p0,q0,e,v,_hp,_hq,_hg,_hk,hAll⟩ := h.2.1
    have hAt := hAll t ht
    have hm := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P
      (Definitions.affineDensity p0 e.1 t) hAt.1.2.1
    have hPμ : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hm.2.2]
      exact withDensity_absolutelyContinuous _ _
    exact anchorInvariantPath_ae μ₁ μ₂ μW M model Phat Qhat phat qhat
      (fun R => (trainingMarginal R : Measure (Z₁ × Z₂))) αPop valueα e₀ ct
      h.2 t ht (trainingMarginal P : Measure (Z₁ × Z₂))
      (hPμ.trans hμν) (Measure.AbsolutelyContinuous.refl _) (hPμ.trans hμν)

/-- If [a new time cap is no larger than the original cap](hyp:hb) and [the regression and auxiliary directions have compatible source anchor invariance at the original cap](hyp:h), then [the same directions have compatible source anchor invariance at the new cap](goal). -/
lemma sourceAnchorInvariantDirections_mono
    (b : ℝ) (hb : b ≤ ct)
    (h : SourceAnchorInvariantDirections μ₁ μ₂ μW M model Phat Qhat phat qhat
      γC αPop valueγ valueα d₀ e₀ ct) :
    SourceAnchorInvariantDirections μ₁ μ₂ μW M model Phat Qhat phat qhat
      γC αPop valueγ valueα d₀ e₀ b := by
  exact ⟨anchorInvariantPath_mono μ₁ μ₂ μW M model Phat Qhat phat qhat
    _ _ _ d₀ ct b hb h.1,
    anchorInvariantPath_mono μ₁ μ₂ μW M model Phat Qhat phat qhat
    _ _ _ e₀ ct b hb h.2⟩

end SourceAnchor

end Papers.GeneralFunctional.PopulationModelRestriction


namespace Papers.GeneralFunctional.PhysicalSource
open MeasureTheory
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [a covariate reference measure](hyp:μZ), [a model of law pairs](hyp:model), [reference regression classes](hyp:γC), [population auxiliary classes](hyp:αPop), [raw regression functions](hyp:γRaw), and [raw auxiliary functions](hyp:αRaw), [the nuisance-version condition](goal) requires at every admitted law pair [the raw regression to represent its reference square-integrable class](step:1) and [the raw auxiliary to represent its square-integrable class under the actual training marginal](step:2). -/
def NuisanceVersions
    (μZ : Measure (Z₁ × Z₂))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 μZ)
    (αPop : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ) : Prop :=
  ∀ P Q, (P,Q) ∈ model →
    Assumptions.IsSelectedL2Version μZ (γC P) (γRaw P) ∧
    Assumptions.IsSelectedL2Version (trainingMarginal P : Measure (Z₁ × Z₂))
      (αPop P Q) (αRaw P Q)

/-- For [reference measures](hyp:μ₁,μ₂,μW), [anchor training and target laws](hyp:P,Q), [raw regression and auxiliary families](hyp:γRaw,αRaw), [their perturbation directions](hyp:d₀,e₀), and [a time cap](hyp:ct), [physical anchor invariance](goal) requires [the regression curve along its direction to remain equal to the anchor regression in the anchor square-integrable space](step:1) and [the auxiliary curve along its direction to remain equal to the anchor auxiliary in that same space](step:2), throughout the closed time interval. -/
-- @node: ass:invariant-directions
def SourceAnchorInvariantDirections
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ) -- @realizes \gamma(given law-indexed function)
    (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ) -- @realizes \alpha(given law-indexed function)
    (d₀ e₀ : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  DirectAnchorInvariance.CurveInvariant (trainingMarginal P : Measure (Z₁ × Z₂))
    (γRaw P) (fun t => γRaw
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) t)) ct ∧
  DirectAnchorInvariance.CurveInvariant (trainingMarginal P : Measure (Z₁ × Z₂))
    (αRaw P Q) (fun t => αRaw
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e₀.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e₀.2) t)) ct

/-- If [the new time cap does not exceed the original cap](hyp:hb) and [the raw regression and auxiliary families are invariant in the anchor square-integrable space on the original interval](hyp:h), then [those same families remain invariant in that space on the smaller interval](goal). -/
lemma sourceAnchorInvariantDirections_mono
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (d₀ e₀ : RawDirection (Z₁ × Z₂) W) (ct b : ℝ) (hb : b ≤ ct)
    (h : SourceAnchorInvariantDirections μ₁ μ₂ μW P Q γRaw αRaw d₀ e₀ ct) :
    SourceAnchorInvariantDirections μ₁ μ₂ μW P Q γRaw αRaw d₀ e₀ b := by
  exact ⟨⟨h.1.1,fun t ht => h.1.2 t (ht.trans hb)⟩,
    ⟨h.2.1,fun t ht => h.2.2 t (ht.trans hb)⟩⟩
end Papers.GeneralFunctional.PhysicalSource

