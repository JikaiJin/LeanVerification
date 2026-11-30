module

public import Papers.GeneralFunctional.Helpers.ExamplesModel
public import Papers.GeneralFunctional.Helpers.EQDModel
public import Papers.GeneralFunctional.WeakSmoothComponents

/-!
# Repeated readings on the same concrete objects
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


variable {X : Type*} [MeasurableSpace X]
namespace Assumptions
-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin37 in ExampleReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the reference measure `μX`](hyp:μX); [the function `p` of type `(X × ℝ) × Bool → ℝ`](hyp:p); [the real parameters `l u`](hyp:l,u). Then [The pinned APE anchor condition is exactly `ApeAnchorBounded μX p l u`](goal). -/
def Pin37 (μX : Measure X) (p : (X × ℝ) × Bool → ℝ) (l u : ℝ) : Prop :=
  ApeAnchorBounded μX p l u
-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin38 in ExampleReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the training law `P`](hyp:P), [the raw training density `p`](hyp:p), [the log-odds overlap margin `η`](hyp:η), define [the log-odds overlap predicate for the given law, raw density, and overlap margin](goal). -/
def Pin38 (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ) (η : ℝ) : Prop :=
  LodOverlap P p η
-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin39 in ExampleReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the reference measure `μX`](hyp:μX), and [the function `p` with type `(X × ℝ) × ℝ → ℝ`](hyp:p), and [the quantile level `q`](hyp:q), and [the function `w` with type `X × ℝ → ℝ`](hyp:w), [Require the raw EQD auxiliary to be nonzero on a set of positive covariate-dose reference measure](goal). -/
def Pin39 (μX : Measure X) (p : (X × ℝ) × ℝ → ℝ) (q : ℝ) (w : X × ℝ → ℝ) : Prop :=
  EqdAlphaNonzero μX p q w
-- @node: ass:pin-44
/-- For [the dimension `K`](hyp:K), [Require the unit-cube reference to admit the specified nondegeneracy structure with parameter K+1](goal). -/
def Pin44 (K : ℕ) : Prop := LodCovariateNondegeneracy K
-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin43 in ExampleReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the reference measure `μ`](hyp:μ), and [the function `f` with type `Fin k → E → ℝ`](hyp:f), and [the function `C` with type `Fin k → ℝ`](hyp:C), and [the scalar `pointwise`](hyp:pointwise), [Require the specified example derivative-slack property for the measure, function, budget, and pointwise flag](goal). -/
def Pin43 {E : Type*} [MeasurableSpace E] {k : ℕ} (μ : Measure E)
    (f : Fin k → E → ℝ) (C : Fin k → ℝ) (pointwise : Bool) : Prop :=
  ExamplesDerivativeSlack μ f C pointwise
-- @node: ass:pin-48
/-- For [the function `p` with input and output type `(X × ℝ) × ℝ → ℝ`](hyp:p); [the real parameter `q`](hyp:q), [At every covariate, the raw conditional quantile equals the infimum of outcome thresholds at which the normalized prefix CDF, extended by zero and one outside the unit interval, reaches q](goal). -/
def Pin48 (p : (X × ℝ) × ℝ → ℝ) (q : ℝ) : Prop :=
  ∀ z, eqdQuantileRaw p q z = sInf {y : ℝ |
    q ≤ (if y < 0 then 0 else if 1 < y then 1 else
      (∫ v in (0 : ℝ)..y, p (z, v)) / eqdMarginal p z)}
-- @node: ass:pin-46
/-- For [the covariate reference measure `μX`](hyp:μX), [the training law `P`](hyp:P), [the dose weight function `ω`](hyp:ω), [the designated target value `value`](hyp:value), define [equality of value with the actual WAD target of P at weight ω](goal). -/
def Pin46 (μX : Measure X) (P : ProbabilityMeasure ((X × ℝ) × Bool)) (ω : ℝ → ℝ) (value : ℝ)
  : Prop :=
  value = Definitions.WadTarget μX P ω
-- @node: ass:pin-47
/-- For [the reference measure `μX`](hyp:μX), and [the probability law `P`](hyp:P), and [the function `τ` with type `ℝ → ℝ`](hyp:τ), and [the scalar `value`](hyp:value), [Require the value to equal the APE target for the covariate reference, law, and policy](goal). -/
def Pin47 (μX : Measure X) (P : ProbabilityMeasure ((X × ℝ) × Bool)) (τ : ℝ → ℝ) (value : ℝ)
  : Prop :=
  value = Definitions.ApeTarget μX P τ
-- @node: ass:bk-8
/-- Assume [the function `p` of type `(X × ℝ) × ℝ → ℝ`](hyp:p); [the real parameters `l u`](hyp:l,u). Then [Pointwise bounds for the single chosen anchor presentation, including exceptional fibres. It represents the same anchor law separately](goal). -/
def Bk8 (p : (X × ℝ) × ℝ → ℝ) (l u : ℝ) : Prop :=
  ∀ x t y, t ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
    l ≤ p ((x, t), y) ∧ p ((x, t), y) ≤ u

-- @node: ass:bk-9
/-- For [the raw training density `p`](hyp:p), [the density lower bound `l` and the density upper bound `u`](hyp:l,u), define [the same pointwise physical-square density bounds as Bk8, namely l ≤ p ((x,t),y) ≤ u for every covariate and every dose and outcome in the closed unit interval](goal).

The same pointwise representative bounds in the implicit calculation. -/
def Bk9 (p : (X × ℝ) × ℝ → ℝ) (l u : ℝ) : Prop := Bk8 p l u

/-- For [the function `p` with type `(X × ℝ) × ℝ → ℝ`](hyp:p), and [the quantile level `q`](hyp:q), [Require the selected raw conditional quantile at every physical dose to be the unique interior point whose prefix density integral equals the quantile level times the outcome marginal](goal).

The chosen anchor quantile is the unique interior root of the normalized
conditional-density equation. No derivative conclusion is assumed here. -/
def NewPin61 (p : (X × ℝ) × ℝ → ℝ) (q : ℝ) : Prop :=
  ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
    let γ := eqdQuantileRaw p q (x, t)
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∫ y in (0 : ℝ)..γ, p ((x, t), y)) = q * eqdMarginal p (x, t) ∧
    ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      (∫ v in (0 : ℝ)..y, p ((x, t), v)) = q * eqdMarginal p (x, t) → y = γ

/-- For [the function `γ, dγ` with input and output type `X × ℝ → ℝ`](hyp:γ,dγ), [At each physical dose, dγ gives the within-derivative of the nuisance fibre; at each interior dose it also gives the ordinary derivative](goal). -/
-- @node: ass:pin-76
def NewPin62 (γ dγ : X × ℝ → ℝ) : Prop :=
  ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
    HasDerivWithinAt (fun s => γ (x, s)) (dγ (x, t)) (Set.Icc 0 1) t ∧
    (t ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt (fun s => γ (x, s)) (dγ (x, t)) t)

/-- Assume [the functions `phat h` of type `(X × ℝ) × ℝ → ℝ`](hyp:phat,h); [the real parameter `ct`](hyp:ct); [the function `rawPath` of type `ℝ → (X × ℝ) × ℝ → ℝ`](hyp:rawPath). Then [A raw presentation is selected to be the literal affine function. Its realization of the law and its statistical agreement are proved separately](goal). -/
def NewPin63 (phat h : (X × ℝ) × ℝ → ℝ) (ct : ℝ)
    (rawPath : ℝ → (X × ℝ) × ℝ → ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct → rawPath t = (fun o => phat o + t * h o)

-- @node: ass:pin-fix-cae60b6e
/-- For [the measure `μX` on `X`](hyp:μX); [the function `p` with input and output type `(X × ℝ) × ℝ → ℝ`](hyp:p); [the real parameter `CX, CY₁, CY₂`](hyp:CX,CY₁,CY₂), [Measurable weak treatment, first-outcome and second-outcome derivatives exist for the same density, and their absolute values are bounded almost everywhere by 2*CX, 2*CY₁ and 2*CY₂](goal). -/
def EqdCandidateWeakDerivatives (μX : Measure X)
    (p : (X × ℝ) × ℝ → ℝ) (CX CY₁ CY₂ : ℝ) : Prop :=
  ∃ dx dy dyy : (X × ℝ) × ℝ → ℝ,
    EqdWeakDerivatives μX p dx dy dyy ∧
    ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference,
      |dx o| ≤ 2 * CX ∧ |dy o| ≤ 2 * CY₁ ∧ |dyy o| ≤ 2 * CY₂

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin54 in ExampleReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a covariate reference](hyp:μX), [joint density presentation](hyp:p), [conditional quantile level](hyp:q), and [weight](hyp:w), [the raw EQD auxiliary must be nonzero on a set of positive covariate-dose product-reference measure](goal). -/
def Pin54 (μX : Measure X) (p : (X × ℝ) × ℝ → ℝ) (q : ℝ)
    (w : X × ℝ → ℝ) : Prop := EqdAlphaNonzero μX p q w

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin88 in ExampleReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a covariate reference](hyp:μX), [joint density presentation](hyp:p), and [treatment, first-outcome and second-outcome derivative budgets](hyp:CX,CY₁,CY₂), [there must exist three measurable weak derivative versions satisfying the treatment and successive outcome weak interval identities on the specified almost-everywhere fibres, with their absolute values bounded almost everywhere by twice the respective budgets](goal). Density lower and upper bounds are separate conditions. -/
def Pin88 (μX : Measure X) (p : (X × ℝ) × ℝ → ℝ)
    (CX CY₁ CY₂ : ℝ) : Prop := EqdCandidateWeakDerivatives μX p CX CY₁ CY₂

end Assumptions

/-- For [the measure `μ` on `E`](hyp:μ); [the function `regular` with input and output type `(E → ℝ) → Prop`](hyp:regular); [the function `phat` with input and output type `E → ℝ`](hyp:phat); [the real parameter `r, l, u`](hyp:r,l,u), [Form the class of probability laws admitting a density p that represents the law under μ, satisfies the regularity predicate, has essential density distance at most ofReal(r) from phat, and lies between l and u μ-almost everywhere](goal). -/
def applicationLawClass {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (regular : (E → ℝ) → Prop) (phat : E → ℝ) (r l u : ℝ) : Set (ProbabilityMeasure E) :=
  {P | ∃ p, RepresentsDensity μ P p ∧ regular p ∧
    densityDistance μ p phat ≤ ENNReal.ofReal r ∧ (∀ᵐ o ∂μ, l ≤ p o ∧ p o ≤ u)}

/-- For [the covariate reference measure `μX`](hyp:μX), [the anchor training law `Phat`](hyp:Phat), [the raw anchor density `phat`](hyp:phat), [the conditional quantile level `q`](hyp:q), [the covariate-and-dose weight function `w`](hyp:w), [the density-neighborhood radius `r` and the density lower bound `l` and the density upper bound `u` and the dose-derivative budget `CX` and the first outcome-derivative budget `CY₁` and the second outcome-derivative budget `CY₂`](hyp:r,l,u,CX,CY₁,CY₂), [the regression L2 error radius `εγ` and the auxiliary L2 error radius `εα`](hyp:εγ,εα), define [the full weak EQD local law class with the anchor density representation and the original conditional-quantile and weak-auxiliary L2 error constraints, both measured under each candidate training marginal](goal). -/
def eqdUncertaintyClass (μX : Measure X) (Phat : ProbabilityMeasure ((X × ℝ) × ℝ))
    (phat : (X × ℝ) × ℝ → ℝ) (q : ℝ) (w : X × ℝ → ℝ)
    (r l u CX CY₁ CY₂ : ℝ) (εγ εα : ℝ≥0) : Set (ProbabilityMeasure ((X × ℝ) × ℝ)) :=
  {P | RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat ∧
    P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdWeakDomain μX l u CX CY₁ CY₂) phat r (l / 2) (2 * u) ∧
    let p := applicationDensity ((μX.prod intervalReference).prod intervalReference)
      EqdContinuousSections P
    l2Error (trainingMarginal P : Measure (X × ℝ)) (eqdQuantileRaw phat q) (eqdQuantileRaw p q)
      ≤ εγ ∧
    l2Error (trainingMarginal P : Measure (X × ℝ))
      (eqdWeakAlphaRaw phat q w) (eqdWeakAlphaRaw p q w) ≤ εα}

/-- With [measurability of `p`](hyp:hp); [C1 treatment sections and C2 outcome sections with the displayed density and three derivative budgets for `l u CX CY₁ CY₂ p`](hyp:hsmooth), [Every measurable density in the stated smooth EQD domain belongs to the weak EQD domain with the same density bounds and treatment and first two outcome derivative budgets](goal). -/
lemma eqd_smooth_domain_subset_weak (μX : Measure X) (l u CX CY₁ CY₂ : ℝ)
    (p : (X × ℝ) × ℝ → ℝ) (hp : Measurable p)
    (hsmooth : EqdSmoothDomain l u CX CY₁ CY₂ p) : EqdWeakDomain μX l u CX CY₁ CY₂ p := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  let dx : (X × ℝ) × ℝ → ℝ := fun o =>
    weakIntervalDerivative (fun t => p ((o.1.1,t),o.2)) o.1.2
  let dy : (X × ℝ) × ℝ → ℝ := fun o => weakIntervalDerivative (fun y => p (o.1,y)) o.2
  let dyy : (X × ℝ) × ℝ → ℝ := fun o => weakIntervalDerivative (fun y => dy (o.1,y)) o.2
  have hdx : Measurable dx := by
    have hraw : Measurable (fun z : (X × ℝ) × ℝ => p ((z.1.1,z.2),z.1.2)) :=
      hp.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
    have hker : Measurable (fun z : (X × ℝ) × ℝ =>
        weakIntervalDerivative (fun t => p ((z.1.1,t),z.1.2)) z.2) :=
      WeakSmoothComponents.measurable_operator (f := fun z : (X × ℝ) × ℝ => p ((z.1.1,z.2),z.1.2)) hraw
    have hmap : Measurable (fun o : (X × ℝ) × ℝ => ((o.1.1,o.2),o.1.2)) :=
      (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
    simpa only [Function.comp_def, dx] using hker.comp hmap
  have hdy : Measurable dy := WeakSmoothComponents.measurable_operator (f := p) hp
  have hdyy : Measurable dyy := WeakSmoothComponents.measurable_operator (f := dy) hdy
  have hi : ∀ᵐ t ∂intervalReference, t ∈ Set.Ioo (0 : ℝ) 1 := by
    change ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), t ∈ Set.Ioo (0 : ℝ) 1
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hzt : ∀ᵐ z ∂μX.prod intervalReference, z.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hi
  refine ⟨dx,dy,dyy, ⟨hdx,hdy,hdyy,?_,?_⟩, ?_⟩
  · apply Filter.Eventually.of_forall
    intro x
    filter_upwards [hi] with y hy
    exact WeakSmoothComponents.c1_operator ((hsmooth x).1 y (Set.Ioo_subset_Icc_self hy))
  · filter_upwards [hzt] with z hz
    have h2 := (hsmooth z.1).2.1 z.2 (Set.Ioo_subset_Icc_self hz)
    exact ⟨WeakSmoothComponents.c1_operator (h2.of_le (by norm_num)), (WeakSmoothComponents.c2_operator h2).1⟩
  · have ht : ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference, o.1.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := intervalReference)).ae hzt
    have hy : ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference, o.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := μX.prod intervalReference) (ν := intervalReference)).ae hi
    filter_upwards [ht,hy] with o ht hy
    have h1 := (hsmooth o.1.1).1 o.2 (Set.Ioo_subset_Icc_self hy)
    have h2 := (hsmooth o.1.1).2.1 o.1.2 (Set.Ioo_subset_Icc_self ht)
    have hDt := ((h1.differentiableOn (by norm_num)) o.1.2 (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    have hDy := (((h2.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).differentiableOn (by norm_num)) o.2
      (Set.Ioo_subset_Icc_self hy)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
    have hxeq := WeakSmoothComponents.operator_at_interior h1.continuousOn.integrableOn_Icc ht hDt
    have hyeq := WeakSmoothComponents.operator_at_interior h2.continuousOn.integrableOn_Icc hy hDy
    have hyyeq := (WeakSmoothComponents.c2_operator h2).2 o.2 hy
    change l / 2 ≤ p o ∧ p o ≤ 2 * u ∧ |dx o| ≤ 2 * CX ∧ |dy o| ≤ 2 * CY₁ ∧ |dyy o| ≤ 2 * CY₂
    dsimp only [dx,dy,dyy]
    rw [hxeq,hyeq,hyyeq]
    exact (hsmooth o.1.1).2.2 o.1.2 (Set.Ioo_subset_Icc_self ht) o.2 (Set.Ioo_subset_Icc_self hy)

end Papers.GeneralFunctional
