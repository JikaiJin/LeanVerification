module

public import Papers.GeneralFunctional.SuppliedEqdQuantileComponents

public import Papers.GeneralFunctional.Helpers.ExampleReadings
public import Papers.GeneralFunctional.ApplicationDensityComponents
public import Papers.GeneralFunctional.EqdAnchorComponents
public import Papers.GeneralFunctional.EqdImplicitComponents

/-!
# Anchor representatives and genuine conditional quantile derivatives
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


variable {X : Type*} [MeasurableSpace X]

/-- Assume [the reference measure `μX`](hyp:μX); [the probability law `P`](hyp:P); [the real parameters `l u CX CY₁ CY₂`](hyp:l,u,CX,CY₁,CY₂). Then [Select an application density representing the anchor when available in the class of smooth EQD presentations with half the three derivative budgets, the required density differentiability and mixed derivatives, and the original pointwise density bounds l and u on every physical section; if no such density exists, use the real Radon–Nikodym derivative of the law under the triple reference](goal). -/
noncomputable def eqdAnchorDensity (μX : Measure X)
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (l u CX CY₁ CY₂ : ℝ) :=
  applicationDensity ((μX.prod intervalReference).prod intervalReference)
    (fun p => EqdSmoothDomain l u (CX / 2) (CY₁ / 2) (CY₂ / 2) p ∧
      Assumptions.EqdDensityDifferentiability p ∧
      Assumptions.EqdDensityMixedDerivatives p ∧
      ∀ x t y, t ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        l ≤ p ((x, t), y) ∧ p ((x, t), y) ≤ u) P

set_option linter.unusedVariables false in
/-- With [`p` representing the density of `P` relative to `((μX.prod intervalReference).prod intervalReference)`](hyp:hp); [first and second within-differentiability of physical treatment sections and first within-differentiability of physical outcome sections for `p`](hyp:hc); [positive lower and upper constants bounding the joint density almost everywhere under the product interval reference for `μX p l u`](hyp:hb); [positive budgets bounding the first treatment, first outcome and second outcome within-derivatives almost everywhere for `μX p CX CY₁ CY₂`](hyp:hd); [joint continuity and uniform bounds for treatment orders zero and one and outcome orders zero through three, with the specified successive within-derivative identities for `p`](hyp:hmixed), [Source anchor atoms produce the measurable regular presentation used in
all the pointwise statements below](goal). -/
lemma eqdAnchorDensity_represents (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P
      (eqdAnchorDensity μX P l u CX CY₁ CY₂) := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  exact ApplicationDensityComponents.application_density_represents _ _ P p hp

/-- Assume [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [positive lower and upper density bounds holding almost everywhere under the triple reference (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb), and [positive treatment and first two outcome derivative budgets bounding their actual within-derivatives almost everywhere (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [The original anchor atoms yield a selected regular presentation with the same law](goal).

The conclusion in notation is `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; EqdSmoothDomain l u (CX / 2) (CY₁ / 2) (CY₂ / 2) pa ∧ Assumptions.EqdDensityDifferentiability pa ∧ Assumptions.EqdDensityMixedDerivatives pa ∧ ∀ (x : X) (t y : ℝ), t ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → l ≤ pa ((x, t), y) ∧ pa ((x, t), y) ≤ u`. -/
lemma eqdAnchorDensity_regular (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    EqdSmoothDomain l u (CX / 2) (CY₁ / 2) (CY₂ / 2) pa ∧
      Assumptions.EqdDensityDifferentiability pa ∧ Assumptions.EqdDensityMixedDerivatives pa ∧
      ∀ x t y, t ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        l ≤ pa ((x,t),y) ∧ pa ((x,t),y) ≤ u := by
  classical
  let μ := (μX.prod intervalReference).prod intervalReference
  let R := fun p : (X × ℝ) × ℝ → ℝ => EqdSmoothDomain l u (CX / 2) (CY₁ / 2) (CY₂ / 2) p ∧
    Assumptions.EqdDensityDifferentiability p ∧ Assumptions.EqdDensityMixedDerivatives p ∧
    ∀ x t y, t ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → l ≤ p ((x,t),y) ∧ p ((x,t),y) ≤ u
  obtain ⟨p',hp',hreg⟩ := EqdAnchorComponents.regular_anchor_exists μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hex : ∃ p', RepresentsDensity μ P p' ∧ R p' := ⟨p',hp',hreg⟩
  change R (applicationDensity μ R P)
  rw [applicationDensity,dif_pos hex]
  exact (Classical.choose_spec hex).2

-- keep: Currently unused saved-checkpoint/API compatibility endpoint eqdAnchorDensity_readings in EQDQuantile; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the numerical bounds `0 < q ∧ q < 1`](hyp:hq); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`)](hyp:hp); [the EQD density differentiability requirements (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc); [the EQD density lower and upper bounds (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb); [the EQD density derivative bounds (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd); [existence, continuity, and bounds of the EQD mixed density derivatives (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [The selected anchor satisfies the pointwise presentation readings and
normalized-root reading](goal). These facts follow from the source anchor atoms.

In notation: `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; Assumptions.Bk8 pa l u ∧ Assumptions.Bk9 pa l u ∧ Assumptions.NewPin61 pa q ∧ Assumptions.EqdMixedSectionContinuity pa`. -/
lemma eqdAnchorDensity_readings (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    Assumptions.Bk8 pa l u ∧ Assumptions.Bk9 pa l u ∧
      Assumptions.NewPin61 pa q ∧ Assumptions.EqdMixedSectionContinuity pa := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  refine ⟨hB,hB,?_,EqdAnchorComponents.mixed_continuity pa hmpa⟩
  intro x t ht
  have hf := (hs x).2.1 t ht
  have hpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < pa ((x,t),y) :=
    fun y hy => hb.1.trans_le (hB x t y ht hy).1
  simpa only [eqdQuantileRaw,eqdMarginal] using EqdAnchorComponents.positive_density_quantile_root hf.continuousOn hpos q hq


/-- Assume [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [positive lower and upper density bounds holding almost everywhere under the triple reference (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb), and [positive treatment and first two outcome derivative budgets bounding their actual within-derivatives almost everywhere (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hm). Then [The original anchor data supplies a physical presentation of the same law with the same original derivative budgets](goal).

The conclusion in notation is `∃ p', RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p' ∧ Assumptions.EqdDensityDifferentiability p' ∧ Assumptions.EqdDensityMixedDerivatives p' ∧ Assumptions.Bk8 p' l u ∧ EqdSmoothDomain l u (CX / 2) (CY₁ / 2) (CY₂ / 2) p' ∧ Assumptions.EqdDensityDerivativeBudgets μX p' CX CY₁ CY₂`. -/
lemma eqdPhysicalPresentation_exists {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hm : Assumptions.EqdDensityMixedDerivatives p) :
    ∃ p' : (X × ℝ) × ℝ → ℝ,
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p' ∧
      Assumptions.EqdDensityDifferentiability p' ∧
      Assumptions.EqdDensityMixedDerivatives p' ∧ Assumptions.Bk8 p' l u ∧
      EqdSmoothDomain l u (CX/2) (CY₁/2) (CY₂/2) p' ∧
      Assumptions.EqdDensityDerivativeBudgets μX p' CX CY₁ CY₂ := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  have hpA := eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hm
  obtain ⟨hs,hcA,hmA,hBox⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hm
  refine ⟨pa,hpA,hcA,hmA,hBox,hs,hd.1,hd.2.1,hd.2.2.1,?_⟩
  have hTime : ∀ᵐ t ∂intervalReference,t ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [intervalReference]
    exact ae_restrict_mem measurableSet_Icc
  have ht := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hTime
  have ht3 := (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := intervalReference)).ae ht
  have hy3 := (Measure.quasiMeasurePreserving_snd (μ := μX.prod intervalReference) (ν := intervalReference)).ae hTime
  filter_upwards [ht3,hy3] with o hT hY
  have hj := (hs o.1.1).2.2 o.1.2 hT o.2 hY
  have hX := hj.2.2.1
  have hY' := hj.2.2.2.1
  have hYY := hj.2.2.2.2
  simpa only [show 2*(CX/2)=CX by ring,show 2*(CY₁/2)=CY₁ by ring,show 2*(CY₂/2)=CY₂ by ring] using
    (show |derivWithin (fun t => pa ((o.1.1,t),o.2)) (Set.Icc 0 1) o.1.2| ≤ 2*(CX/2) ∧
      |derivWithin (fun y => pa (o.1,y)) (Set.Icc 0 1) o.2| ≤ 2*(CY₁/2) ∧
      |derivWithin (fun y => derivWithin (fun v => pa (o.1,v)) (Set.Icc 0 1) y) (Set.Icc 0 1) o.2| ≤ 2*(CY₂/2)
      from ⟨hX,hY',hYY⟩)


-- keep: Currently unused saved-checkpoint/API compatibility endpoint eqdCertifiedPresentation_exists in EQDQuantile; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`p` represents the density of `P` relative to `((μX.prod intervalReference).prod intervalReference)`](hyp:hp); [`p` has two genuine treatment derivatives and one genuine outcome derivative within the closed unit intervals](hyp:hc); [the positive constants `l u` bound `p` almost everywhere under the product reference based on `μX`](hyp:hb); [the positive budgets `CX CY₁ CY₂` bound the treatment, first outcome, and second outcome derivatives of `p` almost everywhere under the reference based on `μX`](hyp:hd); [`p` has the specified mixed treatment orders zero to one and outcome orders zero to three, with continuous uniformly bounded mixed sections and the required genuine within derivatives](hyp:hm). Then [One chosen certified presentation preserves the original nuisance class for every fixed quantile level. No pointwise equality of arbitrary versions is asserted](goal). -/
lemma eqdCertifiedPresentation_exists {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hm : Assumptions.EqdDensityMixedDerivatives p) :
    ∃ p' : (X × ℝ) × ℝ → ℝ,
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p' ∧
      Assumptions.EqdDensityDifferentiability p' ∧ Assumptions.EqdDensityMixedDerivatives p' ∧
      Assumptions.Bk8 p' l u ∧ EqdSmoothDomain l u (CX/2) (CY₁/2) (CY₂/2) p' ∧
      Assumptions.EqdDensityDerivativeBudgets μX p' CX CY₁ CY₂ ∧
      ∀ q : ℝ,eqdQuantileRaw p q =ᵐ[μX.prod intervalReference] eqdQuantileRaw p' q := by
  obtain ⟨pr,hpr,hcr,hmr,hbr,hsr,hdr⟩ := eqdPhysicalPresentation_exists μX P p l u CX CY₁ CY₂ hp hc hb hd hm
  refine ⟨pr,hpr,hcr,hmr,hbr,hsr,hdr,?_⟩
  intro q
  exact SuppliedEqdQuantileComponents.same_law_quantile_class μX P p pr q hp hpr

variable (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)

include hq hp hc hb hd hmixed
/-- [Bounds hold at every coordinate of the single regular anchor version](goal). -/
lemma EqdGammaBoundRegularAnchor :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      l * q / (2 * u) ≤ eqdQuantileRaw pa q (x, t) ∧
        eqdQuantileRaw pa q (x, t) ≤ 1 - l * (1 - q) / (2 * u) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  dsimp only
  intro x t ht
  simpa only [eqdQuantileRaw,eqdMarginal] using EqdAnchorComponents.positive_density_quantile_bounds
    ((hs x).2.1 t ht).continuousOn l u hb.1 hb.2.1 (fun y hy => hB x t y ht hy) q hq

/-- [Existence, the exact quotient and its bound, including the one-sided
boundary derivatives](goal). Derivative existence is an output here. -/
lemma EqdGammaX1DerivativeRegularAnchor :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      let yq := eqdQuantileRaw pa q (x, t)
      let dg := -(∫ y in (0 : ℝ)..yq,
        derivWithin (fun s => pa ((x, s), y)) (Set.Icc 0 1) t) / pa ((x, t), yq) +
        q * (∫ y in (0 : ℝ)..1,
          derivWithin (fun s => pa ((x, s), y)) (Set.Icc 0 1) t) / pa ((x, t), yq)
      HasDerivWithinAt (fun s => eqdQuantileRaw pa q (x, s)) dg (Set.Icc 0 1) t ∧
        |dg| ≤ 2 * CX / l := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  dsimp only
  intro x t ht
  let f : ℝ × ℝ → ℝ := fun z => pa ((x,z.1),z.2)
  have hf : ContinuousOn f ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (EqdAnchorComponents.mixed_basic_continuity pa hmpa x).1
  have hDx : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun v => f (v,y)) (Set.Icc 0 1) s| ≤ CX := by
    intro s hst y hy
    dsimp only [f]
    have hh := ((hs x).2.2 s hst y hy).2.2.1
    simpa only [show 2 * (CX / 2) = CX by ring] using hh
  have hh := EqdImplicitComponents.density_quantile_derivative f hf (hs x).1 l CX hb.1 hd.1.le
    (fun s hst y hy => (hB x s y hst hy).1) hDx q hq
  have H := hh t ht
  let A := ∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), derivWithin (fun s => pa ((x,s),y)) (Set.Icc 0 1) t
  let B := ∫ y in (0 : ℝ)..1, derivWithin (fun s => pa ((x,s),y)) (Set.Icc 0 1) t
  let D := pa ((x,t),eqdQuantileRaw pa q (x,t))
  change HasDerivWithinAt (fun s => eqdQuantileRaw pa q (x,s)) ((q * B - A) / D) (Set.Icc 0 1) t ∧
    |(q * B - A) / D| ≤ 2 * CX / l at H
  have hAlg : (q * B - A) / D = -A / D + q * B / D := by ring
  rw [hAlg] at H
  exact H

-- keep: Currently unused saved-checkpoint/API compatibility endpoint eqdGammaX1Derivative_reading in EQDQuantile; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedSectionVars false in
/-- Assume [positivity `0 < q ∧ q < 1`](hyp:hq), and [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [twice within-differentiable treatment sections and once within-differentiable outcome sections at all physical points (`Assumptions.EqdDensityDifferentiability p`)](hyp:hc), and [positive lower and upper density bounds holding almost everywhere under the triple reference (`Assumptions.EqdDensityBounds μX p l u`)](hyp:hb), and [positive treatment and first two outcome derivative budgets bounding their actual within-derivatives almost everywhere (`Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`)](hyp:hd), and [existence of outcome derivatives through order three and treatment derivatives of those sections, with joint physical-section continuity and uniform bounds for treatment order below two and outcome order below four (`Assumptions.EqdDensityMixedDerivatives p`)](hyp:hmixed). Then [The same implicit derivative has its ordinary interior interpretation.
Its endpoint values are the right and left derivatives on the closed interval](goal).

The conclusion in notation is `have pa := eqdAnchorDensity μX P l u CX CY₁ CY₂; Assumptions.NewPin62 (eqdQuantileRaw pa q) fun z => derivWithin (fun t => eqdQuantileRaw pa q (z.1, t)) (Set.Icc 0 1) z.2`. -/
lemma eqdGammaX1Derivative_reading (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    Assumptions.NewPin62 (eqdQuantileRaw pa q)
      (fun z => derivWithin (fun t => eqdQuantileRaw pa q (z.1, t)) (Set.Icc 0 1) z.2) := by
  dsimp only
  intro x t ht
  have H := EqdGammaX1DerivativeRegularAnchor μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x t ht
  have hvalue := H.1.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  refine ⟨?_,?_⟩
  · dsimp only
    rw [hvalue]
    exact H.1
  · intro htin
    dsimp only
    rw [hvalue]
    exact H.1.hasDerivAt (Icc_mem_nhds htin.1 htin.2)

-- @node: lem:eqd-gamma-bound
-- Retain the original probability-reference context for the supplied physical version.
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- With [lower and upper pointwise bounds on the chosen density over every physical treatment-outcome square, including exceptional covariate fibres for `p l u`](hyp:hPointwise), [The boundary bound concerns the same supplied density with its explicit physical presentation certificate](goal). -/
lemma EqdGammaBound (hPointwise : Assumptions.Bk8 p l u) :
    ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      l * q / (2 * u) ≤ eqdQuantileRaw p q (x, t) ∧
        eqdQuantileRaw p q (x, t) ≤ 1 - l * (1 - q) / (2 * u)  := by
  exact SuppliedEqdQuantileComponents.supplied_density_quantile_bound p l u q hb.1 hb.2.1 hq hc hPointwise

-- @node: lem:eqd-gamma-x1-derivative
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- Assume [the pointwise lower and upper density bounds throughout every physical treatment-outcome square (`Assumptions.Bk8 p l u`)](hyp:hPointwise), and [C1 treatment sections, C2 outcome sections, the density box [l/2,2u], and the doubled treatment and first two outcome derivative budgets at every physical point (`EqdSmoothDomain l u (CX/2) (CY₁/2) (CY₂/2) p`)](hyp:hJet). Then [The original formula and pointwise budget use the same supplied certified presentation in every term](goal).

The conclusion in notation is `have yq := eqdQuantileRaw p q (x, t); have dg := (-∫ (y : ℝ) in 0..yq, derivWithin (fun s => p ((x, s), y)) (Set.Icc 0 1) t) / p ((x, t), yq) + (q * ∫ (y : ℝ) in 0..1, derivWithin (fun s => p ((x, s), y)) (Set.Icc 0 1) t) / p ((x, t), yq); HasDerivWithinAt (fun s => eqdQuantileRaw p q (x, s)) dg (Set.Icc 0 1) t ∧ |dg| ≤ 2 * CX / l`. -/
lemma EqdGammaX1Derivative (hPointwise : Assumptions.Bk8 p l u)
    (hJet : EqdSmoothDomain l u (CX/2) (CY₁/2) (CY₂/2) p) :
    ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      let yq := eqdQuantileRaw p q (x, t)
      let dg := -(∫ y in (0 : ℝ)..yq,
        derivWithin (fun s => p ((x, s), y)) (Set.Icc 0 1) t) / p ((x, t), yq) +
        q * (∫ y in (0 : ℝ)..1,
          derivWithin (fun s => p ((x, s), y)) (Set.Icc 0 1) t) / p ((x, t), yq)
      HasDerivWithinAt (fun s => eqdQuantileRaw p q (x, s)) dg (Set.Icc 0 1) t ∧
        |dg| ≤ 2 * CX / l  := by
  exact SuppliedEqdQuantileComponents.supplied_certified_quantile_derivative_pointwise
    p l u CX CY₁ CY₂ q hb.1 hd.1 hq hmixed hPointwise hJet

end Papers.GeneralFunctional
