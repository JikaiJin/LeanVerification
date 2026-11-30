module
public import Papers.GeneralFunctional.WadTargetHessianComponents
public import Papers.GeneralFunctional.DsFlatFeasibilityComponents
public import Papers.GeneralFunctional.DsRawDirectionComponents
public import Papers.GeneralFunctional.DsLiftedFeasibilityComponents
public import Papers.GeneralFunctional.DsMainDirectionComponents
public import Papers.GeneralFunctional.AttRateTransportComponents
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadNormalizedVersionDraft

/-- For [the good covariate set `s`](hyp:s), [the raw training density `p` and the raw anchor density `phat`](hyp:p,phat), [the observation evaluation point `o`](hyp:o), define [the function equal to p on covariates in s and to the raw anchor phat on all other covariates](goal).

Keeps the candidate on a measurable good set and uses the original raw anchor elsewhere. -/
noncomputable def normalize {X : Type*} (s : Set X)
    (p phat : (X × ℝ) × Bool → ℝ) (o : (X × ℝ) × Bool) : ℝ := by
  classical
  exact if o.1.1 ∈ s then p o else phat o

/-- With [measurability of the set `s`](hyp:hs); [measurability of `p`](hyp:hp); [measurability of `phat`](hyp:ha), [The function `(WadNormalizedVersionDraft.normalize s p phat)` is measurable](goal). -/
lemma normalize_measurable {X : Type*} [MeasurableSpace X]
    (s : Set X) (hs : MeasurableSet s) (p phat : (X × ℝ) × Bool → ℝ)
    (hp : Measurable p) (ha : Measurable phat) : Measurable (normalize s p phat) := by
  classical
  exact Measurable.ite (hs.preimage measurable_fst.fst) hp ha

/-- Assume [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ s`](hyp:hs). Then [Normalization preserves the raw density almost everywhere](goal).

The conclusion in notation is `WadNormalizedVersionDraft.normalize s p phat =ᵐ[continuousReference μX] p`. -/
lemma normalize_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (s : Set X) (hs : ∀ᵐ x ∂μX,x ∈ s) (p phat : (X × ℝ) × Bool → ℝ) :
    normalize s p phat =ᵐ[continuousReference μX] p := by
  classical
  let : SigmaFinite intervalReference := by unfold intervalReference;infer_instance
  have h := ((Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).comp
    (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := (Measure.count : Measure Bool)))).ae hs
  exact h.mono fun o ho => by
    change o.1.1 ∈ s at ho
    simp only [normalize,if_pos ho]

/-- Assume [`s` is measurable](hyp:hs); [for almost every `x ∂μX`, `x` belongs to `s`](hyp:hsAE); [`p` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`phat` is measurable](hyp:ha). Then [Fibre normalization represents the same candidate law](goal). -/
lemma normalize_represents {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (s : Set X) (hs : MeasurableSet s) (hsAE : ∀ᵐ x ∂μX,x ∈ s)
    (p phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (ha : Measurable phat) :
    RepresentsDensity (continuousReference μX) P (normalize s p phat) := by
  have heq := normalize_ae μX s hsAE p phat
  refine ⟨normalize_measurable s hs p phat hp.1 ha,?_,?_⟩
  · filter_upwards [heq,hp.2.1] with o ho hn
    rw [ho]
    exact hn
  · exact (withDensity_congr_ae (heq.mono fun _ h => congrArg ENNReal.ofReal h)).trans hp.2.2

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp); [measurability (`Measurable phat`)](hyp:ha); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, x ∈ G`](hyp:hG); [the quantified membership requirements `∀ x ∈ G, (fun dy => phat ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchor); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [Every smoothly representable law has an equivalent version smooth on the anchor's fixed good set and exactly anchored outside it](goal).

In notation: `∃ q, RepresentsDensity (continuousReference μX) P q ∧ q =ᵐ[continuousReference μX] p ∧ WadWeakDomain μX Cd q ∧ (∀ x ∈ G, (fun dy => q ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd) ∧ ∀ x ∉ G, ∀ (d : ℝ) (y : Bool), q ((x, d), y) = phat ((x, d), y)`. -/
lemma normalized_version_exists {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (p phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (ha : Measurable phat)
    (l u Cd : ℝ) (G : Set X) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    ∃ q : (X × ℝ) × Bool → ℝ,
      RepresentsDensity (continuousReference μX) P q ∧
      q =ᵐ[continuousReference μX] p ∧ WadWeakDomain μX Cd q ∧
      (∀ x ∈ G,(fun dy : ℝ × Bool => q ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) ∧
      ∀ x ∉ G,∀ d y,q ((x,d),y)=phat ((x,d),y) := by
  classical
  have hBoth : ∀ᵐ x ∂μX,x ∈ G ∧ (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd :=
    hG.and hSlice
  obtain ⟨s,hs,hsAE,hsub⟩ := EqdAnchorComponents.measurable_good_subset μX _ hBoth
  let q := normalize s p phat
  have hqMeas : Measurable q := normalize_measurable s hs p phat hp.1 ha
  have hqG : ∀ x ∈ G,(fun dy : ℝ × Bool => q ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd := by
    intro x hx
    by_cases hxs : x ∈ s
    · simpa only [q,normalize,if_pos hxs] using (hsub x hxs).2
    · simpa only [q,normalize,if_neg hxs] using hAnchor x hx
  have hqSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => q ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd :=
    hG.mono fun x hx => hqG x hx
  refine ⟨q,normalize_represents μX P s hs hsAE p phat hp ha,
    normalize_ae μX s hsAE p phat,
    WadSliceComponents.smooth_slices_weak_domain μX q hqMeas l u Cd hqSlice,hqG,?_⟩
  intro x hx d y
  have hxs : x ∉ s := fun h => hx (hsub x h).1
  simp only [q,normalize,if_neg hxs]


/-- Assume [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd). Then [The original anchor assumptions supply one measurable full-measure set for all subsequent candidate normalizations](goal).

The conclusion in notation is `∃ G, MeasurableSet G ∧ (∀ᵐ (x : X) ∂μX, x ∈ G) ∧ ∀ x ∈ G, (fun dy => phat ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`. -/
lemma original_anchor_good_set {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (phat : (X × ℝ) × Bool → ℝ) (l u Cd : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd) :
    ∃ G : Set X,MeasurableSet G ∧ (∀ᵐ x ∂μX,x ∈ G) ∧
      ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd :=
  EqdAnchorComponents.measurable_good_subset μX _
    (WadAnchorComponents.anchor_slice_class μX phat l u Cd hb hd)

/-- With [measurability of `phat`](hyp:ha); [for almost every `x` under `μX`, membership of `x` in `G`](hyp:hG); [for every `x ∈ G`, membership of `(fun dy => phat ((x, dy.1), dy.2))` in `wadSliceClass l u Cd`](hyp:hAnchor), [Normalizing representatives preserves exactly the laws admitting a smooth density version](goal). -/
lemma smooth_representable_iff_normalized {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (phat : (X × ℝ) × Bool → ℝ) (ha : Measurable phat)
    (l u Cd : ℝ) (G : Set X) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    (∃ p,RepresentsDensity (continuousReference μX) P p ∧
      ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) ↔
    (∃ q,RepresentsDensity (continuousReference μX) P q ∧ WadWeakDomain μX Cd q ∧
      (∀ x ∈ G,(fun dy : ℝ × Bool => q ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) ∧
      ∀ x ∉ G,∀ d y,q ((x,d),y)=phat ((x,d),y)) := by
  constructor
  · rintro ⟨p,hp,hSlice⟩
    obtain ⟨q,hq,_,hw,hqG,hOutside⟩ :=
      normalized_version_exists μX P p phat hp ha l u Cd G hG hAnchor hSlice
    exact ⟨q,hq,hw,hqG,hOutside⟩
  · rintro ⟨q,hq,_,hqG,_⟩
    exact ⟨q,hq,hG.mono fun x hx => hqG x hx⟩

end Papers.GeneralFunctional.WadNormalizedVersionDraft

namespace Papers.GeneralFunctional.WadNormalizedSelectorDraft
open WadNormalizedVersionDraft

/-- For [the reference measure `μX`](hyp:μX), and [the scalar inputs `l, u, Cd`](hyp:l,u,Cd), and [the set `G`](hyp:G), and [the function `phat, p` with type `(X × ℝ) × Bool → ℝ`](hyp:phat,p), [Require the weak WAD density domain, membership of every good covariate section in the bounded C1 slice class, and literal equality with the fixed anchor on every covariate outside G](goal).

A scratch presentation predicate aligns exceptional slices with one fixed raw anchor. -/
def normalizedDomain {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (l u Cd : ℝ) (G : Set X) (phat p : (X × ℝ) × Bool → ℝ) : Prop :=
  WadWeakDomain μX Cd p ∧
  (∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) ∧
  ∀ x ∉ G,∀ d y,p ((x,d),y)=phat ((x,d),y)

/-- For [the measure `μX` on `X`](hyp:μX); [the real parameter `l, u, Cd`](hyp:l,u,Cd); [the parameter `G` in `Set X`](hyp:G); [the probability law `Phat` on `((X × ℝ) × Bool)`](hyp:Phat); [the function `phat` with input and output type `(X × ℝ) × Bool → ℝ`](hyp:phat), [Apply the anchored application-density selector under the continuous-dose binary-outcome reference, using normalizedDomain with the specified bounds, good covariate set and fixed anchor density as its regularity predicate](goal). -/
noncomputable def normalizedSelector {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (l u Cd : ℝ) (G : Set X)
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) :=
  anchoredApplicationDensity (continuousReference μX) (normalizedDomain μX l u Cd G phat) Phat phat

variable {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (l u Cd : ℝ) (G : Set X)
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)

/-- Assume [`phat` is measurable](hyp:ha); [for almost every `x ∂μX`, `x` belongs to `G`](hyp:hG); [for every `x ∈ G`, `(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hAnchor). Then [Existence of a represented normalized-domain density is equivalent to existence of a represented density whose raw sections lie in the physical WAD slice class almost everywhere](goal). -/
lemma normalized_witness_iff (ha : Measurable phat)
    (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) :
    (∃ p,RepresentsDensity (continuousReference μX) P p ∧ normalizedDomain μX l u Cd G phat p) ↔
    (∃ p,RepresentsDensity (continuousReference μX) P p ∧
      ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :=
  (smooth_representable_iff_normalized μX P phat ha l u Cd G hG hAnchor).symm

/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hAnchor); [`p` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp). Then [The normalized selector represents the candidate law](goal). -/
lemma selector_represents
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) :
    RepresentsDensity (continuousReference μX) P (normalizedSelector μX l u Cd G Phat phat P) := by
  let : SigmaFinite intervalReference := by unfold intervalReference;infer_instance
  let : SigmaFinite (continuousReference μX) := by unfold continuousReference;infer_instance
  exact AteApplicationComponents.anchored_application_density_represents _ _ Phat phat hAnchor P p hp

/-- Assume [measurability of `phat`](hyp:ha), and [existence of one measurable dose-derivative version satisfying the weak interval derivative relation on almost every covariate fibre for each outcome and bounded in absolute value by twice the dose budget almost everywhere (`WadWeakDomain μX Cd phat`)](hyp:hWeak), and [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ G`](hyp:hG), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchor), and [the identity `∃ p,RepresentsDensity (continuousReference μX) P p ∧ ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hP). Then [The normalized density selector lies in the weak WAD domain, has the bounded C1 slice property on every covariate in G, and equals the anchor literally on all covariates outside G](goal).

The conclusion in notation is `WadNormalizedSelectorDraft.normalizedDomain μX l u Cd G phat (WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat P)`. -/
lemma selector_regular_on_smooth
    (ha : Measurable phat) (hWeak : WadWeakDomain μX Cd phat)
    (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (hP : ∃ p,RepresentsDensity (continuousReference μX) P p ∧
      ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    normalizedDomain μX l u Cd G phat (normalizedSelector μX l u Cd G Phat phat P) := by
  classical
  by_cases h : P=Phat
  · subst P
    simpa only [normalizedSelector,anchoredApplicationDensity,↓reduceIte] using
      (show normalizedDomain μX l u Cd G phat phat from ⟨hWeak,hAnchor,fun _ _ _ _ => rfl⟩)
  · have hex := (normalized_witness_iff μX l u Cd G phat ha hG hAnchor P).mpr hP
    simpa only [normalizedSelector,anchoredApplicationDensity,if_neg h,applicationDensity,dif_pos hex] using
      (Classical.choose_spec hex).2

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hRep); [the WAD weak dose-derivative domain with its declared derivative budget (`WadWeakDomain μX Cd phat`)](hyp:hWeak); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, x ∈ G`](hyp:hG); [the quantified membership requirements `∀ x ∈ G, (fun dy => phat ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchor); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp). Then [The normalized selected density has admissible smooth slices almost everywhere exactly when the candidate law admits some represented density with such slices](goal).

In notation: `(∀ᵐ (x : X) ∂μX, (fun dy => WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat P ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd) ↔ ∃ p, RepresentsDensity (continuousReference μX) P p ∧ ∀ᵐ (x : X) ∂μX, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`. -/
lemma selector_smooth_iff
    (hRep : RepresentsDensity (continuousReference μX) Phat phat)
    (hWeak : WadWeakDomain μX Cd phat) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) :
    (∀ᵐ x ∂μX,(fun dy : ℝ × Bool => normalizedSelector μX l u Cd G Phat phat P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) ↔
    (∃ p,RepresentsDensity (continuousReference μX) P p ∧
      ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) := by
  constructor
  · intro h
    exact ⟨_,selector_represents μX l u Cd G Phat phat hRep P p hp,h⟩
  · intro h
    have hReg := selector_regular_on_smooth μX l u Cd G Phat phat hRep.1 hWeak hG hAnchor P h
    exact hG.mono fun x hx => hReg.2.1 x hx

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hAnchor); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp). Then [The original and normalized selected candidate densities agree almost everywhere under the continuous reference](goal).

In notation: `anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat P =ᵐ[continuousReference μX] WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat P`. -/
lemma old_new_density_ae
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) :
    anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat P =ᵐ[continuousReference μX]
      normalizedSelector μX l u Cd G Phat phat P := by
  let : SigmaFinite intervalReference := by unfold intervalReference;infer_instance
  let : SigmaFinite (continuousReference μX) := by unfold continuousReference;infer_instance
  exact (AteApplicationComponents.anchored_application_density_ae _ _ Phat phat hAnchor P p hp).trans
    (AteApplicationComponents.anchored_application_density_ae _ _ Phat phat hAnchor P p hp).symm

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hAnchor), and [the density representation `RepresentsDensity (continuousReference μX) P p`](hyp:hp). Then [The original and normalized WAD density selectors give regression and auxiliary versions that agree almost everywhere under the covariate-dose reference, including arbitrary target-density arguments in the auxiliary comparison](goal).

The conclusion in notation is `have old := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat P; have new := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat P; Definitions.selectedGamma continuousGammaSlice old =ᵐ[μX.prod intervalReference] Definitions.selectedGamma continuousGammaSlice new ∧ Definitions.selectedAlpha (wadAlphaSlice ω) old q =ᵐ[μX.prod intervalReference] Definitions.selectedAlpha (wadAlphaSlice ω) new q'`. -/
lemma old_new_nuisances_ae
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (q q' : X × ℝ → ℝ) (ω : ℝ → ℝ) :
    let old := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat P
    let new := normalizedSelector μX l u Cd G Phat phat P
    Definitions.selectedGamma continuousGammaSlice old =ᵐ[μX.prod intervalReference]
      Definitions.selectedGamma continuousGammaSlice new ∧
    Definitions.selectedAlpha (wadAlphaSlice ω) old q =ᵐ[μX.prod intervalReference]
      Definitions.selectedAlpha (wadAlphaSlice ω) new q' := by
  exact WadOwnerComponents.nuisance_congr_ae μX _ _ q q' ω
    (old_new_density_ae μX l u Cd G Phat phat hAnchor P p hp)

omit [IsProbabilityMeasure μX] in
/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P p`](hyp:hp). Then [The actual training marginal is absolutely continuous with respect to the covariate-dose reference](goal).

The conclusion in notation is `(↑(trainingMarginal P)).AbsolutelyContinuous (μX.prod intervalReference)`. -/
lemma actual_marginal_ac (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (p : (X × ℝ) × Bool → ℝ) (hp : RepresentsDensity (continuousReference μX) P p) :
    (trainingMarginal P : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
  have hAC : (P : Measure ((X × ℝ) × Bool)) ≪ continuousReference μX := by
    rw [← hp.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact ((Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference)
    (ν := (Measure.count : Measure Bool))).mono_left hAC).absolutelyContinuous

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hAnchor), and [the density representation `RepresentsDensity (continuousReference μX) P p`](hyp:hp). Then [Replacing the original anchored WAD density selector by the normalized selector leaves both centered nuisance L2 errors under the actual candidate marginal exactly unchanged, including arbitrary target-density arguments in the auxiliary comparison](goal).

The conclusion in notation is `have old := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat P; have new := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat P; l2Error (↑(trainingMarginal P)) γcenter (Definitions.selectedGamma continuousGammaSlice old) = l2Error (↑(trainingMarginal P)) γcenter (Definitions.selectedGamma continuousGammaSlice new) ∧ l2Error (↑(trainingMarginal P)) αcenter (Definitions.selectedAlpha (wadAlphaSlice ω) old q) = l2Error (↑(trainingMarginal P)) αcenter (Definitions.selectedAlpha (wadAlphaSlice ω) new q')`. -/
lemma actual_marginal_error_eq
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (q q' : X × ℝ → ℝ) (ω : ℝ → ℝ) (γcenter αcenter : X × ℝ → ℝ) :
    let old := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat P
    let new := normalizedSelector μX l u Cd G Phat phat P
    l2Error (trainingMarginal P) γcenter (Definitions.selectedGamma continuousGammaSlice old) =
      l2Error (trainingMarginal P) γcenter (Definitions.selectedGamma continuousGammaSlice new) ∧
    l2Error (trainingMarginal P) αcenter (Definitions.selectedAlpha (wadAlphaSlice ω) old q) =
      l2Error (trainingMarginal P) αcenter (Definitions.selectedAlpha (wadAlphaSlice ω) new q') := by
  have hN := old_new_nuisances_ae μX l u Cd G Phat phat hAnchor P p hp q q' ω
  have hAC := actual_marginal_ac μX P p hp
  constructor
  · apply eLpNorm_congr_ae
    filter_upwards [hAC.ae_le hN.1] with z hz
    exact congrArg (fun a => γcenter z-a) hz
  · apply eLpNorm_congr_ae
    filter_upwards [hAC.ae_le hN.2] with z hz
    exact congrArg (fun a => αcenter z-a) hz


omit [IsProbabilityMeasure μX] in
/-- [The normalized density selector returns the fixed anchor density at the anchor law](goal). -/
lemma anchor_exact : normalizedSelector μX l u Cd G Phat phat Phat = phat := by
  simp only [normalizedSelector,anchoredApplicationDensity,↓reduceIte]

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hAnchor); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [the nonnegative real parameter `εγ`](hyp:εγ,εα). Then [The entire final weak-law fitted class is unchanged under the hypothetical selector, with every radius and estimator fit retained](goal).

In notation: `have old := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat; have new := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat; have model := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l / 2) (2 * u)); fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (old P)) (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (old P) (q Q)) γhat αhat εγ εα = fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (new P)) (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (new P) (q' Q)) γhat αhat εγ εα`. -/
lemma full_weak_fitted_class_eq
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (r : ℝ)
    (q q' : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ)
    (γhat αhat : X × ℝ → ℝ) (εγ εα : ℝ≥0) :
    let old := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let new := normalizedSelector μX l u Cd G Phat phat
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u))
    fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (old P))
      (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (old P) (q Q)) γhat αhat εγ εα =
    fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (new P))
      (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (new P) (q' Q)) γhat αhat εγ εα := by
  let old := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
  let new := normalizedSelector μX l u Cd G Phat phat
  let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u))
  change fittedUncertaintyClass model _ _ γhat αhat εγ εα = fittedUncertaintyClass model _ _ γhat αhat εγ εα
  ext PQ
  by_cases hM : PQ ∈ model
  · obtain ⟨p,hp,_⟩ := hM.1
    let : SigmaFinite intervalReference := by unfold intervalReference;infer_instance
    let : SigmaFinite (continuousReference μX) := by unfold continuousReference;infer_instance
    have hOldRep : RepresentsDensity (continuousReference μX) PQ.1 (old PQ.1) :=
      AteApplicationComponents.anchored_application_density_represents _ _ Phat phat hAnchor PQ.1 p hp
    have hNewRep : RepresentsDensity (continuousReference μX) PQ.1 (new PQ.1) :=
      selector_represents μX l u Cd G Phat phat hAnchor PQ.1 p hp
    have hOld := WadOwnerComponents.nuisance_measurable (old PQ.1) (q PQ.2) hOldRep.1 ω hω
    have hNew := WadOwnerComponents.nuisance_measurable (new PQ.1) (q' PQ.2) hNewRep.1 ω hω
    dsimp only [old] at hOld
    dsimp only [new] at hNew
    have hE := actual_marginal_error_eq μX l u Cd G Phat phat hAnchor PQ.1 p hp
      (q PQ.2) (q' PQ.2) ω γhat αhat
    change l2Error _ _ _ = l2Error _ _ _ ∧ l2Error _ _ _ = l2Error _ _ _ at hE
    simp only [fittedUncertaintyClass,Set.mem_ofPred_eq,hM,hOld.1,hOld.2,hNew.1,hNew.2,
      hE.1,hE.2]
  · simp only [fittedUncertaintyClass,Set.mem_ofPred_eq,hM,false_and]

end Papers.GeneralFunctional.WadNormalizedSelectorDraft

namespace Papers.GeneralFunctional.WadNormalizedAdmissibilityDraft
open WadNormalizedSelectorDraft
/-- For [the covariate reference measure `μX`](hyp:μX), [the density lower bound `l` and the density upper bound `u` and the dose-derivative budget `Cd`](hyp:l,u,Cd), [the normalization good set `G`](hyp:G), [the anchor training law `Phat`](hyp:Phat), [the raw anchor density `phat`](hyp:phat), [the density-neighborhood radius `r`](hyp:r), define [the no-shift model of original weak local laws whose normalized selected densities have admissible smooth WAD slices almost everywhere](goal). -/
noncomputable def normalizedModel {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (l u Cd : ℝ) (G : Set X)
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (r : ℝ) :=
  let p := normalizedSelector μX l u Cd G Phat phat
  noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u) |
    ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}

end Papers.GeneralFunctional.WadNormalizedAdmissibilityDraft
namespace Papers.GeneralFunctional.WadWeakRectangleDraft

/-- Assume [positivity of `l`](hyp:hl); [positivity of `r`](hyp:hr); [positivity of `Cd`](hyp:hCd); [positivity of `K`](hyp:hK). Then [The explicit minimum time cap is positive and simultaneously enforces both density-neighborhood caps and the dose-derivative budget](goal).

In notation: `have ct := min (min (l / 2) r / (4 * K)) (Cd / (4 * K)); 0 < ct ∧ ∀ (s t : ℝ), |s| ≤ ct → |t| ≤ ct → |s| ≤ min (l / 2) r / (4 * K) ∧ |t| ≤ min (l / 2) r / (4 * K) ∧ (|s| + |t|) * K ≤ Cd`. -/
lemma common_step (l r Cd K : ℝ) (hl : 0 < l) (hr : 0 < r) (hCd : 0 < Cd) (hK : 0 < K) :
    let ct := min (min (l/2) r/(4*K)) (Cd/(4*K))
    0 < ct ∧ ∀ s t : ℝ,|s| ≤ ct → |t| ≤ ct →
      |s| ≤ min (l/2) r/(4*K) ∧ |t| ≤ min (l/2) r/(4*K) ∧ (|s|+|t|)*K ≤ Cd := by
  dsimp only
  have hDen : 0 < 4*K := by positivity
  refine ⟨lt_min (div_pos (lt_min (by positivity) hr) hDen) (div_pos hCd hDen),?_⟩
  intro s t hs ht
  refine ⟨hs.trans (min_le_left _ _),ht.trans (min_le_left _ _),?_⟩
  have hs' := (le_div_iff₀ hDen).mp (hs.trans (min_le_right _ _))
  have ht' := (le_div_iff₀ hDen).mp (ht.trans (min_le_right _ _))
  nlinarith

/-- With [continuous differentiability of `p` on `(Icc 0 1)`](hyp:hp); [continuous differentiability of `g` on `(Icc 0 1)`](hyp:hg); [continuous differentiability of `h` on `(Icc 0 1)`](hyp:hh); [membership of `d` in `Icc 0 1`](hyp:hd), [The exact identity `derivWithin (fun v => p v + s * g v + t * h v) (Icc 0 1) d = derivWithin p (Icc 0 1) d + s * derivWithin g (Icc 0 1) d + t * derivWithin h (Icc 0 1) d` holds](goal). -/
lemma two_parameter_derivative (p g h : ℝ → ℝ) (hp : ContDiffOn ℝ 1 p (Set.Icc 0 1))
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 1)) (hh : ContDiffOn ℝ 1 h (Set.Icc 0 1))
    (s t d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (fun v => p v+s*g v+t*h v) (Set.Icc 0 1) d=
      derivWithin p (Set.Icc 0 1) d+s*derivWithin g (Set.Icc 0 1) d+t*derivWithin h (Set.Icc 0 1) d := by
  have hpD := hp.differentiableOn (by norm_num) d hd
  have hgD := hg.differentiableOn (by norm_num) d hd
  have hhD := hh.differentiableOn (by norm_num) d hd
  have hInner : derivWithin (fun v => p v+s*g v) (Set.Icc 0 1) d=
      derivWithin p (Set.Icc 0 1) d+s*derivWithin g (Set.Icc 0 1) d := by
    have hAdd := derivWithin_add hpD (hgD.const_mul s)
    rw [derivWithin_const_mul s hgD] at hAdd
    exact hAdd
  have hAdd := derivWithin_add (hpD.add (hgD.const_mul s)) (hhD.const_mul t)
  change derivWithin (fun v => p v+s*g v+t*h v) (Set.Icc 0 1) d=
    derivWithin (fun v => p v+s*g v) (Set.Icc 0 1) d+derivWithin (fun v => t*h v) (Set.Icc 0 1) d at hAdd
  rw [hInner,derivWithin_const_mul t hhD] at hAdd
  exact hAdd

/-- Assume [`l` is positive](hyp:hl); [`r` is positive](hyp:hr); [`K` is positive](hyp:hK); [for every `y`, `(fun d => p (d,y))` is C`1` on `(Set.Icc 0 1)` over `ℝ`](hyp:hpC); [for every `d ∈ Set.Icc (0 : ℝ) 1`, for every `y`, `l` is at most `p (d,y)` and `p (d,y)` is at most `u`](hyp:hpB); [for every `d ∈ Set.Icc (0 : ℝ) 1`, for every `y`, `|derivWithin (fun v => p (v,y)) (Set.Icc 0 1) d|` is at most `Cd`](hyp:hpD); [for every `y`, `(fun d => g (d,y))` is C`1` on `(Set.Icc 0 1)` over `ℝ` and for every `d ∈ Set.Icc (0 : ℝ) 1`, `|g (d,y)|` is at most `K` and `|derivWithin (fun v => g (v,y)) (Set.Icc 0 1) d|` is at most `K`](hyp:hg); [for every `y`, `(fun d => h (d,y))` is C`1` on `(Set.Icc 0 1)` over `ℝ` and for every `d ∈ Set.Icc (0 : ℝ) 1`, `|h (d,y)|` is at most `K` and `|derivWithin (fun v => h (v,y)) (Set.Icc 0 1) d|` is at most `K`](hyp:hh); [`|s|` is at most `min (l/2) r/(4*K)`](hyp:hs); [`|t|` is at most `min (l/2) r/(4*K)`](hyp:ht); [`(|s|+|t|)*K` is at most `Cd`](hyp:hBudget). Then [The two-parameter raw slice belongs to the physical WAD slice class](goal). -/
lemma two_parameter_slice (p g h : ℝ × Bool → ℝ) (l u r Cd K : ℝ)
    (hl : 0 < l) (hr : 0 < r) (hK : 0 < K)
    (hpC : ∀ y,ContDiffOn ℝ 1 (fun d => p (d,y)) (Set.Icc 0 1))
    (hpB : ∀ d ∈ Set.Icc (0 : ℝ) 1,∀ y,l ≤ p (d,y) ∧ p (d,y) ≤ u)
    (hpD : ∀ d ∈ Set.Icc (0 : ℝ) 1,∀ y,|derivWithin (fun v => p (v,y)) (Set.Icc 0 1) d| ≤ Cd)
    (hg : ∀ y,ContDiffOn ℝ 1 (fun d => g (d,y)) (Set.Icc 0 1) ∧
      ∀ d ∈ Set.Icc (0 : ℝ) 1,|g (d,y)| ≤ K ∧ |derivWithin (fun v => g (v,y)) (Set.Icc 0 1) d| ≤ K)
    (hh : ∀ y,ContDiffOn ℝ 1 (fun d => h (d,y)) (Set.Icc 0 1) ∧
      ∀ d ∈ Set.Icc (0 : ℝ) 1,|h (d,y)| ≤ K ∧ |derivWithin (fun v => h (v,y)) (Set.Icc 0 1) d| ≤ K)
    (s t : ℝ) (hs : |s| ≤ min (l/2) r/(4*K)) (ht : |t| ≤ min (l/2) r/(4*K))
    (hBudget : (|s|+|t|)*K ≤ Cd) :
    (fun dy => Definitions.twoParameterDensity p g h s t dy) ∈ wadSliceClass l u Cd := by
  refine ⟨fun y => ((hpC y).add (contDiffOn_const.mul (hg y).1)).add (contDiffOn_const.mul (hh y).1),?_⟩
  intro d hd y
  have hBox := AteDirectionFeasibilityComponents.two_parameter_density_box l u r K (p (d,y)) (g (d,y)) (h (d,y)) s t
    hl hr hK (hpB d hd y) ((hg y).2 d hd).1 ((hh y).2 d hd).1 hs ht
  refine ⟨hBox.1,hBox.2.1,?_⟩
  change |derivWithin (fun v => p (v,y)+s*g (v,y)+t*h (v,y)) (Set.Icc 0 1) d| ≤ 2*Cd
  rw [two_parameter_derivative _ _ _ (hpC y) (hg y).1 (hh y).1 s t d hd]
  have hS : |s*derivWithin (fun v => g (v,y)) (Set.Icc 0 1) d| ≤ |s| * K := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hg y).2 d hd).2 (abs_nonneg _)
  have hT : |t*derivWithin (fun v => h (v,y)) (Set.Icc 0 1) d| ≤ |t| * K := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hh y).2 d hd).2 (abs_nonneg _)
  have hSum := abs_add_le (derivWithin (fun v => p (v,y)) (Set.Icc 0 1) d+s*derivWithin (fun v => g (v,y)) (Set.Icc 0 1) d)
    (t*derivWithin (fun v => h (v,y)) (Set.Icc 0 1) d)
  have hInner := abs_add_le (derivWithin (fun v => p (v,y)) (Set.Icc 0 1) d) (s*derivWithin (fun v => g (v,y)) (Set.Icc 0 1) d)
  nlinarith [hpD d hd y]


/-- Assume [positivity `0 < r`](hyp:hr), and [positivity `0 < K`](hyp:hK), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX p l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative p Cd`)](hyp:hd), and [the pointwise continuous differentiability `∀ x : X,∀ y : Bool,ContDiffOn ℝ 1 (fun d => g ((x,d),y)) (Set.Icc 0 1) ∧ ∀ d ∈ Set.Icc (0 : ℝ) 1,|g ((x,d),y)| ≤ K ∧ |derivWithin (fun v => g ((x,v),y)) (Set.Icc 0 1) d| ≤ K`](hyp:hg), and [the pointwise continuous differentiability `∀ x : X,∀ y : Bool,ContDiffOn ℝ 1 (fun d => h ((x,d),y)) (Set.Icc 0 1) ∧ ∀ d ∈ Set.Icc (0 : ℝ) 1,|h ((x,d),y)| ≤ K ∧ |derivWithin (fun v => h ((x,v),y)) (Set.Icc 0 1) d| ≤ K`](hyp:hh), and [the quantitative bound `|s| ≤ min (min (l/2) r/(4*K)) (Cd/(4*K))`](hyp:hs), and [the quantitative bound `|t| ≤ min (min (l/2) r/(4*K)) (Cd/(4*K))`](hyp:ht). Then [The two-parameter raw density has the required WAD slice regularity on almost every covariate fibre](goal).

The conclusion in notation is `∀ᵐ (x : X) ∂μX, (fun dy => Definitions.twoParameterDensity p g h s t ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`. -/
lemma raw_rectangle_smooth {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p g h : (X × ℝ) × Bool → ℝ)
    (l u r Cd K : ℝ) (hr : 0 < r) (hK : 0 < K)
    (hb : Assumptions.WadAnchorDensityBounds μX p l u) (hd : Assumptions.WadAnchorDensityDerivative p Cd)
    (hg : ∀ x : X,∀ y : Bool,ContDiffOn ℝ 1 (fun d => g ((x,d),y)) (Set.Icc 0 1) ∧
      ∀ d ∈ Set.Icc (0 : ℝ) 1,|g ((x,d),y)| ≤ K ∧ |derivWithin (fun v => g ((x,v),y)) (Set.Icc 0 1) d| ≤ K)
    (hh : ∀ x : X,∀ y : Bool,ContDiffOn ℝ 1 (fun d => h ((x,d),y)) (Set.Icc 0 1) ∧
      ∀ d ∈ Set.Icc (0 : ℝ) 1,|h ((x,d),y)| ≤ K ∧ |derivWithin (fun v => h ((x,v),y)) (Set.Icc 0 1) d| ≤ K)
    (s t : ℝ)
    (hs : |s| ≤ min (min (l/2) r/(4*K)) (Cd/(4*K)))
    (ht : |t| ≤ min (min (l/2) r/(4*K)) (Cd/(4*K))) :
    ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => Definitions.twoParameterDensity p g h s t ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd := by
  have hStep := (common_step l r Cd K hb.1 hr hd.1 hK).2 s t hs ht
  filter_upwards [WadAnchorComponents.anchor_bounds_fibers μX p l u Cd hb hd] with x hx
  exact two_parameter_slice _ _ _ l u r Cd K hb.1 hr hK (fun y => (hd.2 x y).1) hx
    (fun d hdin y => (hd.2 x y).2 d hdin) (hg x) (hh x) s t hStep.1 hStep.2.1 hStep.2.2

/-- Assume [the equality `Q = trainingMarginal P`](hyp:hQ); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod intervalReference) Q q`)](hyp:hq); [measurability (`Measurable g`)](hyp:hgm); [absolute integrability (`Integrable g (continuousReference μX)`)](hyp:hgi); [measurability (`Measurable h`)](hyp:hhm); [absolute integrability (`Integrable h (continuousReference μX)`)](hyp:hhi); [measurability (`Measurable k`)](hyp:hkM); [absolute integrability (`Integrable k (μX.prod intervalReference)`)](hyp:hkI); [measurability (`Measurable j`)](hyp:hjM); [absolute integrability (`Integrable j (μX.prod intervalReference)`)](hyp:hjI); [the equality `((continuousReference μX).withDensityᵥ g).map Prod.fst = (μX.prod intervalReference).withDensityᵥ k`](hyp:hG); [the equality `((continuousReference μX).withDensityᵥ h).map Prod.fst = (μX.prod intervalReference).withDensityᵥ j`](hyp:hH); [the equality `((continuousReference μX).withDensityᵥ g) Set.univ = 0`](hyp:hg0); [the equality `((continuousReference μX).withDensityᵥ h) Set.univ = 0`](hyp:hh0); [positivity of `r`](hyp:hr); [positivity of `K`](hyp:hK); [the WAD anchor density lower and upper bounds (`Assumptions.WadAnchorDensityBounds μX p l u`)](hyp:hb); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative p Cd`)](hyp:hd); [the quantified bounds `∀ (x : X) (y : Bool), ContDiffOn ℝ 1 (fun d => g ((x, d), y)) (Set.Icc 0 1) ∧ ∀ d ∈ Set.Icc 0 1, |g ((x, d), y)| ≤ K ∧ |derivWithin (fun v => g ((x, v), y)) (Set.Icc 0 1) d| ≤ K`](hyp:hgD); [the quantified bounds `∀ (x : X) (y : Bool), ContDiffOn ℝ 1 (fun d => h ((x, d), y)) (Set.Icc 0 1) ∧ ∀ d ∈ Set.Icc 0 1, |h ((x, d), y)| ≤ K ∧ |derivWithin (fun v => h ((x, v), y)) (Set.Icc 0 1) d| ≤ K`](hyp:hhD); [the numerical bounds `|s| ≤ min (min (l / 2) r / (4 * K)) (Cd / (4 * K))`](hyp:hs); [the numerical bounds `|t| ≤ min (min (l / 2) r / (4 * K)) (Cd / (4 * K))`](hyp:ht). Then [Actual normalized probability endpoints retain BOTH signed paths,BOTH literal raw presentations,and the ORIGINAL FULL weak local law class](goal).

In notation: `∃ R S, (R, S) ∈ noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) p r (l / 2) (2 * u)) ∧ S = trainingMarginal R ∧ (↑R).toSignedMeasure = (↑P).toSignedMeasure + s • (continuousReference μX).withDensityᵥ g + t • (continuousReference μX).withDensityᵥ h ∧ (↑S).toSignedMeasure = (↑Q).toSignedMeasure + s • (μX.prod intervalReference).withDensityᵥ k + t • (μX.prod intervalReference).withDensityᵥ j ∧ RepresentsDensity (continuousReference μX) R (Definitions.twoParameterDensity p g h s t) ∧ RepresentsDensity (μX.prod intervalReference) S (Definitions.twoParameterDensity q k j s t) ∧ densityDistance (continuousReference μX) (Definitions.twoParameterDensity p g h s t) p ≤ ENNReal.ofReal r ∧ ∀ᵐ (x : X) ∂μX, (fun dy => Definitions.twoParameterDensity p g h s t ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`. -/
lemma weak_rectangle_endpoint {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ)) (hQ : Q=trainingMarginal P)
    (p g h : (X × ℝ) × Bool → ℝ) (q k j : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (hq : RepresentsDensity (μX.prod intervalReference) Q q)
    (hgm : Measurable g) (hgi : Integrable g (continuousReference μX))
    (hhm : Measurable h) (hhi : Integrable h (continuousReference μX))
    (hkM : Measurable k) (hkI : Integrable k (μX.prod intervalReference))
    (hjM : Measurable j) (hjI : Integrable j (μX.prod intervalReference))
    (hG : ((continuousReference μX).withDensityᵥ g).map Prod.fst=(μX.prod intervalReference).withDensityᵥ k)
    (hH : ((continuousReference μX).withDensityᵥ h).map Prod.fst=(μX.prod intervalReference).withDensityᵥ j)
    (hg0 : ((continuousReference μX).withDensityᵥ g) Set.univ=0)
    (hh0 : ((continuousReference μX).withDensityᵥ h) Set.univ=0)
    (l u r Cd K : ℝ) (hr : 0 < r) (hK : 0 < K)
    (hb : Assumptions.WadAnchorDensityBounds μX p l u) (hd : Assumptions.WadAnchorDensityDerivative p Cd)
    (hgD : ∀ x : X,∀ y : Bool,ContDiffOn ℝ 1 (fun d => g ((x,d),y)) (Set.Icc 0 1) ∧
      ∀ d ∈ Set.Icc (0 : ℝ) 1,|g ((x,d),y)| ≤ K ∧ |derivWithin (fun v => g ((x,v),y)) (Set.Icc 0 1) d| ≤ K)
    (hhD : ∀ x : X,∀ y : Bool,ContDiffOn ℝ 1 (fun d => h ((x,d),y)) (Set.Icc 0 1) ∧
      ∀ d ∈ Set.Icc (0 : ℝ) 1,|h ((x,d),y)| ≤ K ∧ |derivWithin (fun v => h ((x,v),y)) (Set.Icc 0 1) d| ≤ K)
    (s t : ℝ)
    (hs : |s| ≤ min (min (l/2) r/(4*K)) (Cd/(4*K)))
    (ht : |t| ≤ min (min (l/2) r/(4*K)) (Cd/(4*K))) :
    ∃ (R : ProbabilityMeasure ((X × ℝ) × Bool)) (S : ProbabilityMeasure (X × ℝ)),
      (R,S) ∈ noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) p r (l/2) (2*u)) ∧
      S=trainingMarginal R ∧
      (R : Measure ((X × ℝ) × Bool)).toSignedMeasure=(P : Measure ((X × ℝ) × Bool)).toSignedMeasure+
        s • (continuousReference μX).withDensityᵥ g+t • (continuousReference μX).withDensityᵥ h ∧
      (S : Measure (X × ℝ)).toSignedMeasure=(Q : Measure (X × ℝ)).toSignedMeasure+
        s • (μX.prod intervalReference).withDensityᵥ k+t • (μX.prod intervalReference).withDensityᵥ j ∧
      RepresentsDensity (continuousReference μX) R (Definitions.twoParameterDensity p g h s t) ∧
      RepresentsDensity (μX.prod intervalReference) S (Definitions.twoParameterDensity q k j s t) ∧
      densityDistance (continuousReference μX) (Definitions.twoParameterDensity p g h s t) p ≤ ENNReal.ofReal r ∧
      ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => Definitions.twoParameterDensity p g h s t ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hStep := (common_step l r Cd K hb.1 hr hd.1 hK).2 s t hs ht
  have hDose := ((Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).comp
    (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := (Measure.count : Measure Bool)))).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference,d ∈ Set.Icc (0 : ℝ) 1)
  have hgB : ∀ᵐ o ∂continuousReference μX,|g o| ≤ K := hDose.mono fun o ho => ((hgD o.1.1 o.2).2 o.1.2 ho).1
  have hhB : ∀ᵐ o ∂continuousReference μX,|h o| ≤ K := hDose.mono fun o ho => ((hhD o.1.1 o.2).2 o.1.2 ho).1
  obtain ⟨R,S,_hTrue,hS,hRPath,hSPath,hRepR,hRepS,hDist⟩ :=
    DsFlatFeasibilityComponents.no_shift_rectangle_endpoint (μX.prod intervalReference) P Q hQ p g h q k j hp hq
      hgm hgi hhm hhi hkM hkI hjM hjI hG hH hg0 hh0 l u r K hb.1 hr hK hb.2.2 hgB hhB s t hStep.1 hStep.2.1
  have hSmooth := raw_rectangle_smooth μX p g h l u r Cd K hr hK hb hd hgD hhD s t hs ht
  have hWeak := WadSliceComponents.smooth_slices_weak_domain μX _ hRepR.1 l u Cd hSmooth
  have hBox : ∀ᵐ o ∂continuousReference μX,l/2 ≤ Definitions.twoParameterDensity p g h s t o ∧
      Definitions.twoParameterDensity p g h s t o ≤ 2*u := by
    filter_upwards [hb.2.2,hgB,hhB] with o ho hgo hho
    have h := AteDirectionFeasibilityComponents.two_parameter_density_box l u r K (p o) (g o) (h o) s t
      hb.1 hr hK ho hgo hho hStep.1 hStep.2.1
    exact ⟨h.1,h.2.1⟩
  exact ⟨R,S,⟨⟨_,hRepR,hWeak,hDist,hBox⟩,hS⟩,hS,hRPath,hSPath,hRepR,hRepS,hDist,hSmooth⟩

end Papers.GeneralFunctional.WadWeakRectangleDraft

namespace Papers.GeneralFunctional.WadNormalizedRectangleDraft
open WadNormalizedSelectorDraft WadNormalizedAdmissibilityDraft WadWeakRectangleDraft
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat`)](hyp:hq); [positivity of `r`](hyp:hr); [positivity of `K`](hyp:hK); [the WAD anchor density lower and upper bounds (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hdAnchor); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, x ∈ G`](hyp:hG); [the quantified membership requirements `∀ x ∈ G, (fun dy => phat ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchor); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d`)](hyp:hdF); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) e`)](hyp:heF); [the equality `((continuousReference μX).withDensityᵥ d.1).map Prod.fst = (μX.prod intervalReference).withDensityᵥ d.2`](hyp:hdMarg); [the equality `((continuousReference μX).withDensityᵥ e.1).map Prod.fst = (μX.prod intervalReference).withDensityᵥ e.2`](hyp:heMarg); [zero total mass of both raw signed density directions (`RawCentered μX intervalReference Measure.count d`)](hyp:hdCenter); [zero total mass of both raw signed density directions (`RawCentered μX intervalReference Measure.count e`)](hyp:heCenter); [the quantified bounds `∀ (x : X) (y : Bool), ContDiffOn ℝ 1 (fun v => d.1 ((x, v), y)) (Set.Icc 0 1) ∧ ∀ v ∈ Set.Icc 0 1, |d.1 ((x, v), y)| ≤ K ∧ |derivWithin (fun w => d.1 ((x, w), y)) (Set.Icc 0 1) v| ≤ K`](hyp:hdDose); [the quantified bounds `∀ (x : X) (y : Bool), ContDiffOn ℝ 1 (fun v => e.1 ((x, v), y)) (Set.Icc 0 1) ∧ ∀ v ∈ Set.Icc 0 1, |e.1 ((x, v), y)| ≤ K ∧ |derivWithin (fun w => e.1 ((x, w), y)) (Set.Icc 0 1) v| ≤ K`](hyp:heDose). Then [A full original PresentedRectangle in the SAME normalized model,with actual laws and BOTH literal raw affine presentations](goal).

In notation: `have ct := min (min (l / 2) r / (4 * K)) (Cd / (4 * K)); 0 < ct ∧ PresentedRectangle μX intervalReference Measure.count (wadSliceClass l u Cd) (WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r) Phat (trainingMarginal Phat) phat qhat d e ct ct`. -/
lemma normalized_presented_rectangle {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat)
    (l u r Cd K : ℝ) (hr : 0 < r) (hK : 0 < K)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hdAnchor : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (d e : RawDirection (X × ℝ) Bool)
    (hdF : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d)
    (heF : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) e)
    (hdMarg : ((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2)
    (heMarg : ((continuousReference μX).withDensityᵥ e.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ e.2)
    (hdCenter : RawCentered μX intervalReference (Measure.count : Measure Bool) d)
    (heCenter : RawCentered μX intervalReference (Measure.count : Measure Bool) e)
    (hdDose : ∀ x : X,∀ y : Bool,ContDiffOn ℝ 1 (fun v => d.1 ((x,v),y)) (Set.Icc 0 1) ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1,|d.1 ((x,v),y)| ≤ K ∧ |derivWithin (fun w => d.1 ((x,w),y)) (Set.Icc 0 1) v| ≤ K)
    (heDose : ∀ x : X,∀ y : Bool,ContDiffOn ℝ 1 (fun v => e.1 ((x,v),y)) (Set.Icc 0 1) ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1,|e.1 ((x,v),y)| ≤ K ∧ |derivWithin (fun w => e.1 ((x,w),y)) (Set.Icc 0 1) v| ≤ K) :
    let ct := min (min (l/2) r/(4*K)) (Cd/(4*K))
    0 < ct ∧ PresentedRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd)
      (normalizedModel μX l u Cd G Phat phat r) Phat (trainingMarginal Phat) phat qhat d e ct ct := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  refine ⟨(common_step l r Cd K hb.1 hr hdAnchor.1 hK).1,?_⟩
  intro s t hs ht
  obtain ⟨R,S,hWeakLaw,hS,hRPath,hSPath,hRepR,hRepS,hDist,hSmooth⟩ :=
    weak_rectangle_endpoint μX Phat (trainingMarginal Phat) rfl phat d.1 e.1 qhat d.2 e.2 hp hq
      hdF.1 hdF.2.1 heF.1 heF.2.1 hdF.2.2.1 hdF.2.2.2.1 heF.2.2.1 heF.2.2.2.1
      hdMarg heMarg hdCenter.1 heCenter.1 l u r Cd K hr hK hb hdAnchor hdDose heDose s t hs ht
  have hAW := WadAnchorComponents.anchor_weak_domain μX phat hp.1 Cd hdAnchor
  have hReg := selector_regular_on_smooth μX l u Cd G Phat phat hp.1 hAW hG hAnchor R ⟨_,hRepR,hSmooth⟩
  have hMember : (R,S) ∈ normalizedModel μX l u Cd G Phat phat r :=
    ⟨⟨hWeakLaw.1,hG.mono fun x hx => hReg.2.1 x hx⟩,hS⟩
  have hPI := WadAnchorComponents.joint_slice_integrable μX R _ hRepR
  have hQI := (DensityPresentationComponents.represented_density_integrable _ S _ hRepS).prod_right_ae
  refine ⟨R,S,hRPath,hSPath,hMember,hRepR,hRepS,?_⟩
  filter_upwards [hSmooth,hPI,hQI] with x hx hiP hiQ
  exact ⟨hx,hiP,hiQ⟩
end Papers.GeneralFunctional.WadNormalizedRectangleDraft
namespace Papers.GeneralFunctional.WadRawGeometryDraft
open DsRawDirectionComponents

/-- For [the set `G`](hyp:G), and [the function `φ` with type `ℝ → ℝ`](hyp:φ), and [the object of type `X × ℝ` `z`](hyp:z), [Use the dose profile on covariates in G and zero on covariates outside G](goal). -/
noncomputable def maskedDose {X : Type*} (G : Set X) (φ : ℝ → ℝ) (z : X × ℝ) : ℝ := by
  classical
  exact if z.1 ∈ G then φ z.2 else 0

/-- For [the set `G`](hyp:G), and [the function `φ` with type `ℝ → ℝ`](hyp:φ), and [the function `p` with type `(X × ℝ) × Bool → ℝ`](hyp:p), and [the object of type `X × ℝ` `z`](hyp:z), [Divide the masked dose profile by the sum of the two outcome-cell densities](goal). -/
noncomputable def doseAmplitude {X : Type*} (G : Set X) (φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (z : X × ℝ) : ℝ :=
  maskedDose G φ z/(p (z,false)+p (z,true))

/-- For [the set `G`](hyp:G), and [the function `φ` with type `ℝ → ℝ`](hyp:φ), and [the function `p` with type `(X × ℝ) × Bool → ℝ`](hyp:p), [Construct the proportional raw direction from the density and normalized masked dose amplitude](goal). -/
noncomputable def proportionalDoseDirection {X : Type*} (G : Set X) (φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) : RawDirection (X × ℝ) Bool :=
  proportionalDirection p (doseAmplitude G φ p)

/-- For [the set `G`](hyp:G), and [the function `φ` with type `ℝ → ℝ`](hyp:φ), and [the function `p` with type `(X × ℝ) × Bool → ℝ`](hyp:p), [Construct the mean raw direction from the density and masked dose profile](goal). -/
noncomputable def meanDoseDirection {X : Type*} (G : Set X) (φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) : RawDirection (X × ℝ) Bool :=
  meanDirection p (maskedDose G φ)

/-- Assume [measurability of the set (`MeasurableSet G`)](hyp:hG); [measurability (`Measurable φ`)](hyp:hφ). Then [The masked dose function is measurable](goal).

In notation: `Measurable (WadRawGeometryDraft.maskedDose G φ)`. -/
lemma masked_measurable {X : Type*} [MeasurableSpace X] (G : Set X) (hG : MeasurableSet G)
    (φ : ℝ → ℝ) (hφ : Measurable φ) : Measurable (maskedDose G φ) := by
  classical
  exact Measurable.ite (hG.preimage measurable_fst) (hφ.comp measurable_snd) measurable_const

/-- Assume [measurability of the set (`MeasurableSet G`)](hyp:hG); [measurability (`Measurable φ`)](hyp:hφ); [measurability (`Measurable p`)](hyp:hp). Then [The dose amplitude is measurable](goal).

In notation: `Measurable (WadRawGeometryDraft.doseAmplitude G φ p)`. -/
lemma amplitude_measurable {X : Type*} [MeasurableSpace X] (G : Set X) (hG : MeasurableSet G)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p) :
    Measurable (doseAmplitude G φ p) :=
  (masked_measurable G hG φ hφ).div ((hp.comp (measurable_id.prodMk measurable_const)).add
    (hp.comp (measurable_id.prodMk measurable_const)))

/-- With [nonnegativity of `B`](hyp:hB); [for every `(d : ℝ)`, the bound `|φ d| ≤ B`](hyp:hφ), [The bound `|WadRawGeometryDraft.maskedDose G φ z| ≤ B` holds](goal). -/
lemma masked_bound {X : Type*} (G : Set X) (φ : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hφ : ∀ d,|φ d| ≤ B) : ∀ z,|maskedDose G φ z| ≤ B := by
  classical
  intro z
  by_cases hx : z.1 ∈ G
  · simpa only [maskedDose,if_pos hx] using hφ z.2
  · simpa only [maskedDose,if_neg hx,abs_zero] using hB

/-- Assume [`l` is positive](hyp:hl); [`B` is nonnegative](hyp:hB); [for every `d`, `|φ d|` is at most `B`](hyp:hφ); [`Function.support φ` is contained in `Set.Icc (0 : ℝ) 1`](hyp:hSupp); [for every `x ∈ G`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSlice). Then [The dose amplitude has absolute value at most `B / l`](goal). -/
lemma amplitude_bound {X : Type*} (G : Set X) (φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (l u Cd B : ℝ) (hl : 0 < l) (hB : 0 ≤ B)
    (hφ : ∀ d,|φ d| ≤ B) (hSupp : Function.support φ ⊆ Set.Icc (0 : ℝ) 1)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    ∀ z,|doseAmplitude G φ p z| ≤ B/l := by
  classical
  intro z
  by_cases hx : z.1 ∈ G
  · by_cases hz : φ z.2=0
    · simp only [doseAmplitude,maskedDose,if_pos hx,hz,zero_div,abs_zero]
      exact div_nonneg hB hl.le
    · have hdin := hSupp (Function.mem_support.mpr hz)
      have hMarg := WadSliceComponents.slice_marginal_bounds _ l u Cd (hSlice z.1 hx) z.2 hdin
      have hm : 0 < p (z,false)+p (z,true) := hl.trans_le hMarg.1
      simp only [doseAmplitude,maskedDose,if_pos hx,abs_div,abs_of_pos hm]
      apply (div_le_iff₀ hm).mpr
      calc
        |φ z.2| ≤ B := hφ z.2
        _ = (B/l)*l := by field_simp
        _ ≤ (B/l)*(p (z,false)+p (z,true)) := mul_le_mul_of_nonneg_left hMarg.1 (div_nonneg hB hl.le)
  · simp only [doseAmplitude,maskedDose,if_neg hx,zero_div,abs_zero]
    exact div_nonneg hB hl.le

/-- With [strict positivity of `l`](hyp:hl); [inclusion of `Function.support φ` in `Icc 0 1`](hyp:hSupp); [for every `x ∈ G`, membership of `(fun dy => p ((x, dy.1), dy.2))` in `wadSliceClass l u Cd`](hyp:hSlice), [The physical target component equals the masked dose test at EVERY real dose,including outside the density support](goal). -/
lemma proportional_target {X : Type*} (G : Set X) (φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (l u Cd : ℝ) (hl : 0 < l)
    (hSupp : Function.support φ ⊆ Set.Icc (0 : ℝ) 1)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    (proportionalDoseDirection G φ p).2=maskedDose G φ := by
  classical
  funext z
  by_cases hx : z.1 ∈ G
  · by_cases hz : φ z.2=0
    · simp [proportionalDoseDirection,proportionalDirection,doseAmplitude,maskedDose,hx,hz]
    · have hdin := hSupp (Function.mem_support.mpr hz)
      have hm := (hl.trans_le (WadSliceComponents.slice_marginal_bounds _ l u Cd (hSlice z.1 hx) z.2 hdin).1).ne'
      change (maskedDose G φ z/(p (z,false)+p (z,true)))*(p (z,false)+p (z,true))=maskedDose G φ z
      exact div_mul_cancel₀ _ hm
  · simp [proportionalDoseDirection,proportionalDirection,doseAmplitude,maskedDose,hx]

/-- Assume [the pointwise nonvanishing `∀ z,1+t*doseAmplitude G φ p z ≠ 0`](hyp:hScale). Then [The raw continuous-dose regression is unchanged as a function along the specified proportional-dose affine direction](goal).

The conclusion in notation is `rawGamma continuousGammaSlice (Definitions.affineDensity p (WadRawGeometryDraft.proportionalDoseDirection G φ p).1 t) (Definitions.affineDensity q (WadRawGeometryDraft.proportionalDoseDirection G φ p).2 t) = rawGamma continuousGammaSlice p q`. -/
lemma gamma_invariant {X : Type*} (G : Set X) (φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (t : ℝ)
    (hScale : ∀ z,1+t*doseAmplitude G φ p z ≠ 0) :
    rawGamma continuousGammaSlice (Definitions.affineDensity p (proportionalDoseDirection G φ p).1 t)
      (Definitions.affineDensity q (proportionalDoseDirection G φ p).2 t)=rawGamma continuousGammaSlice p q := by
  funext z
  exact binary_mean_proportional_invariant p (doseAmplitude G φ p) t z (hScale z)

/-- [The original WAD alpha is literally invariant at ALL covariates/doses because the WHOLE marginal function is unchanged](goal). -/
lemma alpha_invariant {X : Type*} (G : Set X) (φ ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (t : ℝ) :
    rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p (meanDoseDirection G φ p).1 t)
      (Definitions.affineDensity q (meanDoseDirection G φ p).2 t)=rawAlpha (wadAlphaSlice ω) p q := by
  funext z
  have hSum (v : ℝ) : Definitions.affineDensity p (meanDoseDirection G φ p).1 t ((z.1,v),false)+
      Definitions.affineDensity p (meanDoseDirection G φ p).1 t ((z.1,v),true)=p ((z.1,v),false)+p ((z.1,v),true) :=
    mean_marginal_curve p (maskedDose G φ) t (z.1,v)
  change -derivWithin ω (Set.Icc 0 1) z.2*(∫ v in (0 : ℝ)..1,
      Definitions.affineDensity p (meanDoseDirection G φ p).1 t ((z.1,v),false)+
      Definitions.affineDensity p (meanDoseDirection G φ p).1 t ((z.1,v),true)) /
      (Definitions.affineDensity p (meanDoseDirection G φ p).1 t (z,false)+
       Definitions.affineDensity p (meanDoseDirection G φ p).1 t (z,true))=_
  simp_rw [hSum]
  rfl

/-- Assume [measurability of the set (`MeasurableSet G`)](hyp:hG); [measurability (`Measurable φ`)](hyp:hφM); [measurability (`Measurable p`)](hyp:hpM); [positivity of `l`](hyp:hl); [nonnegativity of `B`](hyp:hB); [the quantified bounds `∀ (d : ℝ), |φ d| ≤ B`](hyp:hφ); [the set inclusion `Function.support φ ⊆ Set.Icc 0 1`](hyp:hSupp); [the quantified membership requirements `∀ x ∈ G, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice); [the almost-everywhere bounds `∀ᵐ (o : (X × ℝ) × Bool) ∂continuousReference μX, |p o| ≤ |u|`](hyp:hpB). Then [Both proportional-dose and mean-dose raw directions have finite reference density gauges](goal).

In notation: `have nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX); have nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference); FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK (WadRawGeometryDraft.proportionalDoseDirection G φ p) ∧ FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK (WadRawGeometryDraft.meanDoseDirection G φ p)`. -/
lemma directions_finite {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (G : Set X) (hG : MeasurableSet G)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (p : (X × ℝ) × Bool → ℝ) (hpM : Measurable p)
    (l u Cd B : ℝ) (hl : 0 < l) (hB : 0 ≤ B) (hφ : ∀ d,|φ d| ≤ B)
    (hSupp : Function.support φ ⊆ Set.Icc (0 : ℝ) 1)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (hpB : ∀ᵐ o ∂continuousReference μX,|p o| ≤ |u|) :
    let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
    let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
    FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK (proportionalDoseDirection G φ p) ∧
    FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK (meanDoseDirection G φ p) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hA := amplitude_bound G φ p l u Cd B hl hB hφ hSupp hSlice
  have hM := masked_bound G φ B hB hφ
  exact ⟨(directions_finite_gauge (μX.prod intervalReference) p (doseAmplitude G φ p) hpM
      (amplitude_measurable G hG φ hφM p hpM) |u| (B/l) (abs_nonneg _) (div_nonneg hB hl.le) hpB (ae_of_all _ hA)).1,
    (directions_finite_gauge (μX.prod intervalReference) p (maskedDose G φ) hpM
      (masked_measurable G hG φ hφM) |u| B (abs_nonneg _) hB hpB (ae_of_all _ hM)).2⟩


/-- Assume [positivity of `l`](hyp:hl); [nonnegativity of `B`](hyp:hB); [the quantified bounds `∀ (d : ℝ), |φ d| ≤ B`](hyp:hφ); [the set inclusion `Function.support φ ⊆ Set.Icc 0 1`](hyp:hSupp); [the quantified membership requirements `∀ x ∈ G, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [The proportional-dose and mean-dose directions have a common positive nuisance-invariance window](goal).

In notation: `∃ ct, 0 < ct ∧ Assumptions.InvariantDirections p q continuousGammaSlice (wadAlphaSlice ω) (WadRawGeometryDraft.proportionalDoseDirection G φ p) (WadRawGeometryDraft.meanDoseDirection G φ p) ct`. -/
lemma invariant_window {X : Type*} (G : Set X) (φ ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (l u Cd B : ℝ) (hl : 0 < l) (hB : 0 ≤ B) (hφ : ∀ d,|φ d| ≤ B)
    (hSupp : Function.support φ ⊆ Set.Icc (0 : ℝ) 1)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    ∃ ct : ℝ,0 < ct ∧ Assumptions.InvariantDirections p q continuousGammaSlice (wadAlphaSlice ω)
      (proportionalDoseDirection G φ p) (meanDoseDirection G φ p) ct := by
  let A := B/l
  let ct := 1/(2*(1+A))
  have hA : 0 ≤ A := div_nonneg hB hl.le
  have hDen : 0 < 2*(1+A) := by positivity
  have hct : 0 < ct := by dsimp only [ct];positivity
  have hCap : ct*A < 1 := by
    dsimp only [ct]
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_lt_one hDen).mpr (by linarith)
  refine ⟨ct,hct,?_⟩
  intro t ht
  constructor
  · have hScale : ∀ z,1+t*doseAmplitude G φ p z ≠ 0 := by
      intro z
      have hAmp := amplitude_bound G φ p l u Cd B hl hB hφ hSupp hSlice z
      have hAbs : |t*doseAmplitude G φ p z| < 1 := by
        rw [abs_mul]
        exact (mul_le_mul ht hAmp (abs_nonneg _) hct.le).trans_lt hCap
      intro hz
      linarith [neg_le_abs (t*doseAmplitude G φ p z)]
    intro z
    exact congrFun (gamma_invariant G φ p q t hScale) z
  · intro z
    exact congrFun (alpha_invariant G φ ω p q t) z

/-- [Covariate modulation of each WAD direction equals the corresponding direction formed from its modulated dose profile](goal).

In notation: `(modulateRaw ψ (WadRawGeometryDraft.proportionalDoseDirection G φ p) = DsRawDirectionComponents.proportionalDirection p fun z => ψ z.1 * WadRawGeometryDraft.doseAmplitude G φ p z) ∧ modulateRaw ψ (WadRawGeometryDraft.meanDoseDirection G φ p) = DsRawDirectionComponents.meanDirection p fun z => ψ z.1 * WadRawGeometryDraft.maskedDose G φ z`. -/
lemma modulation_identities {X : Type*} (G : Set X) (φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (ψ : X → ℝ) :
    modulateRaw ψ (proportionalDoseDirection G φ p)=proportionalDirection p (fun z => ψ z.1*doseAmplitude G φ p z) ∧
    modulateRaw ψ (meanDoseDirection G φ p)=meanDirection p (fun z => ψ z.1*maskedDose G φ z) := by
  constructor
  · apply Prod.ext
    · funext o
      change ψ o.1.1*(doseAmplitude G φ p o.1*p o)=(ψ o.1.1*doseAmplitude G φ p o.1)*p o
      ring
    · funext z
      change ψ z.1*(doseAmplitude G φ p z*(p (z,false)+p (z,true)))=(ψ z.1*doseAmplitude G φ p z)*(p (z,false)+p (z,true))
      ring
  · apply Prod.ext
    · funext o
      change ψ o.1.1*((if o.2 then (1 : ℝ) else -1)*maskedDose G φ o.1*(p (o.1,false)+p (o.1,true)))=
        (if o.2 then (1 : ℝ) else -1)*(ψ o.1.1*maskedDose G φ o.1)*(p (o.1,false)+p (o.1,true))
      ring
    · funext z
      change ψ z.1*0=0
      ring

/-- Assume [`ψ` is measurable](hyp:hψ); [for every `x`, `|ψ x|` is at most `C`](hyp:hBound); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference))`](hyp:hd). Then [Bounded measurable covariate modulation preserves finite raw-direction membership under the reference density gauges](goal). -/
lemma bounded_modulation_finite {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ψ : X → ℝ) (hψ : Measurable ψ)
    (C : ℝ) (hBound : ∀ x,|ψ x| ≤ C) (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d) :
    FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) (modulateRaw ψ d) := by
  let : SigmaFinite intervalReference := by unfold intervalReference;infer_instance
  let : SigmaFinite (continuousReference μX) := by unfold continuousReference;infer_instance
  have hC (x : X) : |ψ x| ≤ |C| := (hBound x).trans (le_abs_self C)
  have hmG : Measurable (fun o : (X × ℝ) × Bool => ψ o.1.1) := hψ.comp measurable_fst.fst
  have hmK : Measurable (fun z : X × ℝ => ψ z.1) := hψ.comp measurable_fst
  have hiG := hd.2.1.bdd_mul hmG.aestronglyMeasurable (ae_of_all _ fun o => by simpa only [Real.norm_eq_abs] using hC o.1.1)
  have hiK := hd.2.2.2.1.bdd_mul hmK.aestronglyMeasurable (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hC z.1)
  refine ⟨hmG.mul hd.1,hiG,hmK.mul hd.2.2.1,hiK,?_⟩
  have hG := ReferenceDirectionNormComponents.gauge_modulation (continuousReference μX) (fun o => ψ o.1.1) d.1 hmG hd.2.1 |C| (fun o => hC o.1.1)
  have hK := ReferenceDirectionNormComponents.gauge_modulation (μX.prod intervalReference) (fun z => ψ z.1) d.2 hmK hd.2.2.2.1 |C| (fun z => hC z.1)
  exact (add_le_add hG hK).trans_lt (by rw [← mul_add];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd.2.2.2.2)

/-- Assume [`G` is measurable](hyp:hG); [`φ` is measurable](hyp:hφM); [`B` is nonnegative](hyp:hB); [for every `d`, `|φ d|` is at most `B`](hyp:hφ); [`(∫ d in (0 : ℝ)..1,φ d)` equals `0`](hyp:hMean); [`ψ` is measurable](hyp:hψ); [for every `x`, `|ψ x|` is at most `C`](hyp:hC). Then [The outer-modulated masked-dose profile has zero reference integral](goal). -/
lemma masked_integral_zero {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (G : Set X) (hG : MeasurableSet G)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (B : ℝ) (hB : 0 ≤ B) (hφ : ∀ d,|φ d| ≤ B)
    (hMean : (∫ d in (0 : ℝ)..1,φ d)=0)
    (ψ : X → ℝ) (hψ : Measurable ψ) (C : ℝ) (hC : ∀ x,|ψ x| ≤ C) :
    (∫ z : X × ℝ,ψ z.1*maskedDose G φ z ∂μX.prod intervalReference)=0 := by
  classical
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hMeas := (hψ.comp measurable_fst).mul (masked_measurable G hG φ hφM)
  have hInt : Integrable (fun z : X × ℝ => ψ z.1*maskedDose G φ z) (μX.prod intervalReference) := by
    apply Integrable.of_bound hMeas.aestronglyMeasurable (|C| * B)
    exact ae_of_all _ fun z => by
      change |ψ z.1*maskedDose G φ z| ≤ |C| * B
      rw [abs_mul]
      exact mul_le_mul ((hC z.1).trans (le_abs_self C)) (masked_bound G φ B hB hφ z) (abs_nonneg _) (abs_nonneg _)
  have hRefMean : (∫ d,φ d ∂intervalReference)=0 := by rw [← WadCoefficientComponents.interval_integral_reference,hMean]
  rw [integral_prod _ hInt]
  have hInner (x : X) : (∫ d,ψ x*maskedDose G φ (x,d) ∂intervalReference)=0 := by
    by_cases hx : x ∈ G
    · simp only [maskedDose,if_pos hx]
      rw [integral_const_mul,hRefMean,mul_zero]
    · simp only [maskedDose,if_neg hx,mul_zero,integral_zero]
  have hFn : (fun x => ∫ d,ψ x*maskedDose G φ (x,d) ∂intervalReference)=(0 : X → ℝ) := funext hInner
  rw [hFn]
  change (∫ _x : X,(0 : ℝ) ∂μX)=0
  simp only [integral_zero]


/-- Assume [`G` is measurable](hyp:hG); [`φ` is measurable](hyp:hφM); [`p` is measurable](hyp:hpM); [`l` is positive](hyp:hl); [`B` is nonnegative](hyp:hB); [for every `d`, `|φ d|` is at most `B`](hyp:hφ); [`Function.support φ` is contained in `Set.Icc (0 : ℝ) 1`](hyp:hSupp); [for every `x ∈ G`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSlice); [for almost every `o ∂continuousReference μX`, `|p o|` is at most `|u|`](hyp:hpB); [`(∫ d in (0 : ℝ)..1,φ d)` equals `0`](hyp:hMean); [`ψ` is measurable](hyp:hψ); [for every `x`, `|ψ x|` is at most `C`](hyp:hC). Then [BOTH signed components are centered under EVERY bounded measurable covariate modulation;mean directions need no dose-mean assumption](goal). -/
lemma modulated_centering {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (G : Set X) (hG : MeasurableSet G)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (p : (X × ℝ) × Bool → ℝ) (hpM : Measurable p)
    (l u Cd B : ℝ) (hl : 0 < l) (hB : 0 ≤ B) (hφ : ∀ d,|φ d| ≤ B)
    (hSupp : Function.support φ ⊆ Set.Icc (0 : ℝ) 1)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (hpB : ∀ᵐ o ∂continuousReference μX,|p o| ≤ |u|)
    (hMean : (∫ d in (0 : ℝ)..1,φ d)=0)
    (ψ : X → ℝ) (hψ : Measurable ψ) (C : ℝ) (hC : ∀ x,|ψ x| ≤ C) :
    RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ (proportionalDoseDirection G φ p)) ∧
    RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ (meanDoseDirection G φ p)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  obtain ⟨hPF,hMF⟩ := directions_finite μX G hG φ hφM p hpM l u Cd B hl hB hφ hSupp hSlice hpB
  have hPMod := bounded_modulation_finite μX ψ hψ C hC _ hPF
  have hMMod := bounded_modulation_finite μX ψ hψ C hC _ hMF
  obtain ⟨hPEq,hMEq⟩ := modulation_identities G φ p ψ
  have hPI : Integrable (proportionalDirection p (fun z => ψ z.1*doseAmplitude G φ p z)).1 (continuousReference μX) := by
    rw [← hPEq]
    exact hPMod.2.1
  have hMI : Integrable (meanDirection p (fun z => ψ z.1*maskedDose G φ z)).1 (continuousReference μX) := by
    rw [← hMEq]
    exact hMMod.2.1
  have hTarget := proportional_target G φ p l u Cd hl hSupp hSlice
  have hIntegral := masked_integral_zero μX G hG φ hφM B hB hφ hMean ψ hψ C hC
  have hCenter : (∫ z : X × ℝ,(ψ z.1*doseAmplitude G φ p z)*(p (z,false)+p (z,true)) ∂μX.prod intervalReference)=0 := by
    calc
      _ = ∫ z : X × ℝ,ψ z.1*maskedDose G φ z ∂μX.prod intervalReference := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          have hz := congrFun hTarget z
          change doseAmplitude G φ p z*(p (z,false)+p (z,true))=maskedDose G φ z at hz
          change (ψ z.1*doseAmplitude G φ p z)*(p (z,false)+p (z,true))=ψ z.1*maskedDose G φ z
          rw [mul_assoc,hz]
      _ = 0 := hIntegral
  constructor
  · constructor
    · change ((continuousReference μX).withDensityᵥ (modulateRaw ψ (proportionalDoseDirection G φ p)).1) Set.univ=0
      rw [withDensityᵥ_apply hPMod.2.1 MeasurableSet.univ,Measure.restrict_univ,hPEq]
      exact (proportional_total_integral (μX.prod intervalReference) p _ hPI).trans hCenter
    · rw [withDensityᵥ_apply hPMod.2.2.2.1 MeasurableSet.univ,Measure.restrict_univ]
      change (∫ z : X × ℝ,ψ z.1*(proportionalDoseDirection G φ p).2 z ∂μX.prod intervalReference)=0
      rw [hTarget]
      exact hIntegral
  · constructor
    · change ((continuousReference μX).withDensityᵥ (modulateRaw ψ (meanDoseDirection G φ p)).1) Set.univ=0
      rw [withDensityᵥ_apply hMMod.2.1 MeasurableSet.univ,Measure.restrict_univ,hMEq]
      exact mean_total_integral (μX.prod intervalReference) p _ hMI
    · change ((μX.prod intervalReference).withDensityᵥ (fun z => ψ z.1*0)) Set.univ=0
      simp only [mul_zero]
      change ((μX.prod intervalReference).withDensityᵥ (0 : X × ℝ → ℝ)) Set.univ=0
      rw [withDensityᵥ_zero]
      rfl


/-- With [measurability of `ψ`](hyp:hψ); [for every `(x : X)`, the bound `|ψ x| ≤ C`](hyp:hC); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) (WadRawGeometryDraft.meanDoseDirection G φ p)`](hyp:hFinite), [Mean-type and parametric directions are centered under every bounded modulation without requiring a mean-zero dose test](goal). -/
lemma mean_modulated_centering {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (G : Set X) (φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (ψ : X → ℝ) (hψ : Measurable ψ) (C : ℝ) (hC : ∀ x,|ψ x| ≤ C)
    (hFinite : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) (meanDoseDirection G φ p)) :
    RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ (meanDoseDirection G φ p)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hF := bounded_modulation_finite μX ψ hψ C hC _ hFinite
  have hEq := (modulation_identities G φ p ψ).2
  have hI : Integrable (meanDirection p (fun z => ψ z.1*maskedDose G φ z)).1 (continuousReference μX) := by
    rw [← hEq]
    exact hF.2.1
  constructor
  · change ((continuousReference μX).withDensityᵥ (modulateRaw ψ (meanDoseDirection G φ p)).1) Set.univ=0
    rw [withDensityᵥ_apply hF.2.1 MeasurableSet.univ,Measure.restrict_univ,hEq]
    exact mean_total_integral (μX.prod intervalReference) p _ hI
  · change ((μX.prod intervalReference).withDensityᵥ (fun z => ψ z.1*0)) Set.univ=0
    simp only [mul_zero]
    change ((μX.prod intervalReference).withDensityᵥ (0 : X × ℝ → ℝ)) Set.univ=0
    rw [withDensityᵥ_zero]
    rfl


/-- With [positive lower and upper bounds containing the WAD anchor density almost everywhere for `μX p l u`](hyp:hb), [The conclusion gives for almost every `o` under `continuousReference μX`, the bound `|p o| ≤ |u|`](goal). -/
lemma anchor_reference_bound {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (p : (X × ℝ) × Bool → ℝ) (l u : ℝ) (hb : Assumptions.WadAnchorDensityBounds μX p l u) :
    ∀ᵐ o ∂continuousReference μX,|p o| ≤ |u| :=
  hb.2.2.mono fun o ho => by rw [abs_of_nonneg (hb.1.le.trans ho.1)];exact ho.2.trans (le_abs_self u)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint anchor_geometry in WadPresentationRepair; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [measurability of `p`](hyp:hpM), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX p l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative p Cd`)](hyp:hd), and [measurability of `φ`](hyp:hφM), and [measurability of `b`](hyp:hbM), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ d,|φ d| ≤ B`](hyp:hφ), and [the quantified bounds and implications `∀ d,|b d| ≤ B`](hyp:hbb), and [membership or inclusion `Function.support φ ⊆ Set.Icc (0 : ℝ) 1`](hyp:hSupp), and [membership or inclusion `Function.support b ⊆ Set.Icc (0 : ℝ) 1`](hyp:hbSupp), and [the identity `(∫ d in (0 : ℝ)..1,φ d)=0`](hyp:hMean). Then [At ONE source-derived good set,the three unique members of the manuscript tuple have finite exact gauges,literal invariance,and ALL bounded modulations centered](goal).

The conclusion in notation is `∃ G, MeasurableSet G ∧ (∀ᵐ (x : X) ∂μX, x ∈ G) ∧ (∀ x ∈ G, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd) ∧ ∃ ct, 0 < ct ∧ have nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX); have nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference); have d0 := WadRawGeometryDraft.proportionalDoseDirection G φ p; have d1 := WadRawGeometryDraft.meanDoseDirection G φ p; have dc := WadRawGeometryDraft.meanDoseDirection G b p; FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK d0 ∧ FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK d1 ∧ FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK dc ∧ Assumptions.InvariantDirections p q continuousGammaSlice (wadAlphaSlice ω) d0 d1 ct ∧ ∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ (x : X), |ψ x| ≤ C) → RawCentered μX intervalReference Measure.count (modulateRaw ψ d0) ∧ RawCentered μX intervalReference Measure.count (modulateRaw ψ d1) ∧ RawCentered μX intervalReference Measure.count (modulateRaw ψ dc)`. -/
lemma anchor_geometry {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hpM : Measurable p) (l u Cd : ℝ) (hb : Assumptions.WadAnchorDensityBounds μX p l u)
    (hd : Assumptions.WadAnchorDensityDerivative p Cd) (ω φ b : ℝ → ℝ)
    (hφM : Measurable φ) (hbM : Measurable b) (B : ℝ) (hB : 0 ≤ B)
    (hφ : ∀ d,|φ d| ≤ B) (hbb : ∀ d,|b d| ≤ B)
    (hSupp : Function.support φ ⊆ Set.Icc (0 : ℝ) 1) (hbSupp : Function.support b ⊆ Set.Icc (0 : ℝ) 1)
    (hMean : (∫ d in (0 : ℝ)..1,φ d)=0) :
    ∃ G : Set X,MeasurableSet G ∧ (∀ᵐ x ∂μX,x ∈ G) ∧
      (∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) ∧ ∃ ct : ℝ,0 < ct ∧
      let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
      let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
      let d0 := proportionalDoseDirection G φ p
      let d1 := meanDoseDirection G φ p
      let dc := meanDoseDirection G b p
      FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK d0 ∧
      FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK d1 ∧
      FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK dc ∧
      Assumptions.InvariantDirections p q continuousGammaSlice (wadAlphaSlice ω) d0 d1 ct ∧
      ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
        RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ d0) ∧
        RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ d1) ∧
        RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ dc) := by
  obtain ⟨G,hGM,hGAE,hSlice⟩ := EqdAnchorComponents.measurable_good_subset μX _
    (WadAnchorComponents.anchor_slice_class μX p l u Cd hb hd)
  have hpB := anchor_reference_bound μX p l u hb
  obtain ⟨hD0,hD1⟩ := directions_finite μX G hGM φ hφM p hpM l u Cd B hb.1 hB hφ hSupp hSlice hpB
  have hDC := (directions_finite μX G hGM b hbM p hpM l u Cd B hb.1 hB hbb hbSupp hSlice hpB).2
  obtain ⟨ct,hct,hInv⟩ := invariant_window G φ ω p q l u Cd B hb.1 hB hφ hSupp hSlice
  refine ⟨G,hGM,hGAE,hSlice,ct,hct,hD0,hD1,hDC,hInv,?_⟩
  intro ψ C hψ hBound
  obtain ⟨h0,h1⟩ := modulated_centering μX G hGM φ hφM p hpM l u Cd B hb.1 hB hφ hSupp hSlice hpB hMean ψ hψ C hBound
  exact ⟨h0,h1,mean_modulated_centering μX G b p ψ hψ C hBound hDC⟩

/-- Assume [`p` is measurable](hyp:hpM); [the positive lower and upper constants `l u` bound `p` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`G` is measurable](hyp:hGM); [for every `x ∈ G`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSlice); [`φ` is measurable](hyp:hφM); [`b` is measurable](hyp:hbM); [`B` is nonnegative](hyp:hB); [for every `d`, `|φ d|` is at most `B`](hyp:hφ); [for every `d`, `|b d|` is at most `B`](hyp:hbb); [`Function.support φ` is contained in `Set.Icc (0 : ℝ) 1`](hyp:hSupp); [`Function.support b` is contained in `Set.Icc (0 : ℝ) 1`](hyp:hbSupp); [`(∫ d in (0 : ℝ)..1,φ d)` equals `0`](hyp:hMean). Then [There is one positive window for the three finite proportional and mean raw directions, with the two designated nuisance invariances and zero total signed masses for every bounded measurable covariate modulation of all three directions](goal). -/
lemma geometry_on_good_set {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hpM : Measurable p) (l u Cd : ℝ) (hb : Assumptions.WadAnchorDensityBounds μX p l u)
    (G : Set X) (hGM : MeasurableSet G)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) (ω φ b : ℝ → ℝ)
    (hφM : Measurable φ) (hbM : Measurable b) (B : ℝ) (hB : 0 ≤ B)
    (hφ : ∀ d,|φ d| ≤ B) (hbb : ∀ d,|b d| ≤ B)
    (hSupp : Function.support φ ⊆ Set.Icc (0 : ℝ) 1) (hbSupp : Function.support b ⊆ Set.Icc (0 : ℝ) 1)
    (hMean : (∫ d in (0 : ℝ)..1,φ d)=0) :
    ∃ ct : ℝ,0 < ct ∧
      let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
      let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
      let d0 := proportionalDoseDirection G φ p
      let d1 := meanDoseDirection G φ p
      let dc := meanDoseDirection G b p
      FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK d0 ∧
      FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK d1 ∧
      FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK dc ∧
      Assumptions.InvariantDirections p q continuousGammaSlice (wadAlphaSlice ω) d0 d1 ct ∧
      ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
        RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ d0) ∧
        RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ d1) ∧
        RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ dc) := by
  have hpB := anchor_reference_bound μX p l u hb
  obtain ⟨hD0,hD1⟩ := directions_finite μX G hGM φ hφM p hpM l u Cd B hb.1 hB hφ hSupp hSlice hpB
  have hDC := (directions_finite μX G hGM b hbM p hpM l u Cd B hb.1 hB hbb hbSupp hSlice hpB).2
  obtain ⟨ct,hct,hInv⟩ := invariant_window G φ ω p q l u Cd B hb.1 hB hφ hSupp hSlice
  refine ⟨ct,hct,hD0,hD1,hDC,hInv,?_⟩
  intro ψ C hψ hBound
  obtain ⟨h0,h1⟩ := modulated_centering μX G hGM φ hφM p hpM l u Cd B hb.1 hB hφ hSupp hSlice hpB hMean ψ hψ C hBound
  exact ⟨h0,h1,mean_modulated_centering μX G b p ψ hψ C hBound hDC⟩


end Papers.GeneralFunctional.WadRawGeometryDraft
namespace Papers.GeneralFunctional.WadDoseDirectionRegularityDraft
open WadRawGeometryDraft

/-- Assume [positivity of `l`](hyp:hl); [the numerical bounds `l ≤ m`](hyp:hm); [nonnegativity of `K`](hyp:hK); [the numerical bounds `|v| ≤ K`](hyp:hv). Then [The absolute quotient is bounded by the numerator bound divided by the positive denominator bound](goal).

In notation: `|v / m| ≤ K / l`. -/
lemma abs_div_lower_bound (v m l K : ℝ) (hl : 0 < l) (hm : l ≤ m) (hK : 0 ≤ K) (hv : |v| ≤ K) :
    |v/m| ≤ K/l := by
  have hmp : 0 < m := hl.trans_le hm
  rw [abs_div,abs_of_pos hmp]
  apply (div_le_iff₀ hmp).mpr
  calc
    |v| ≤ K := hv
    _ = (K/l)*l := by field_simp
    _ ≤ (K/l)*m := mul_le_mul_of_nonneg_left hm (div_nonneg hK hl.le)

/-- With [strict positivity of `l`](hyp:hl); [membership of `h` in `wadSliceClass l u Cd`](hyp:hh), [The conclusion gives continuous differentiability of `(fun d => h (d, y) / (h (d, false) + h (d, true)))` on `(Icc 0 1)`](goal). -/
lemma cell_ratio_C1 (h : ℝ × Bool → ℝ) (l u Cd : ℝ) (hl : 0 < l)
    (hh : h ∈ wadSliceClass l u Cd) (y : Bool) :
    ContDiffOn ℝ 1 (fun d => h (d,y)/(h (d,false)+h (d,true))) (Set.Icc 0 1) := by
  exact (hh.1 y).div ((hh.1 false).add (hh.1 true)) (fun d hd =>
    (hl.trans_le (WadSliceComponents.slice_marginal_bounds h l u Cd hh d hd).1).ne')

/-- Assume [`l` is positive](hyp:hl); [`h` belongs to `wadSliceClass l u Cd`](hyp:hh); [`d` belongs to `Set.Icc 0 1`](hyp:hd). Then [Each binary cell ratio lies between zero and one](goal). -/
lemma cell_ratio_bounds (h : ℝ × Bool → ℝ) (l u Cd : ℝ) (hl : 0 < l)
    (hh : h ∈ wadSliceClass l u Cd) (d : ℝ) (hd : d ∈ Set.Icc 0 1) (y : Bool) :
    0 ≤ h (d,y)/(h (d,false)+h (d,true)) ∧ h (d,y)/(h (d,false)+h (d,true)) ≤ 1 := by
  have hf := hh.2 d hd false
  have ht := hh.2 d hd true
  have hm : 0 < h (d,false)+h (d,true) := hl.trans_le (WadSliceComponents.slice_marginal_bounds h l u Cd hh d hd).1
  have hy : 0 ≤ h (d,y) := by cases y <;> linarith
  have hys : h (d,y) ≤ h (d,false)+h (d,true) := by cases y <;> linarith
  exact ⟨div_nonneg hy hm.le,(div_le_one hm).mpr hys⟩

/-- Assume [positivity of `l`](hyp:hl); [membership `h ∈ wadSliceClass l u Cd`](hyp:hh); [membership `d ∈ Set.Icc 0 1`](hyp:hd). Then [Normalized binary-cell dose derivatives have a uniform bound without a covariate smoothness assumption](goal).

In notation: `|derivWithin (fun v => h (v, y) / (h (v, false) + h (v, true))) (Set.Icc 0 1) d| ≤ 6 * |Cd| / l`. -/
lemma cell_ratio_derivative_bound (h : ℝ × Bool → ℝ) (l u Cd : ℝ) (hl : 0 < l)
    (hh : h ∈ wadSliceClass l u Cd) (d : ℝ) (hd : d ∈ Set.Icc 0 1) (y : Bool) :
    |derivWithin (fun v => h (v,y)/(h (v,false)+h (v,true))) (Set.Icc 0 1) d| ≤ 6*|Cd|/l := by
  let m := h (d,false)+h (d,true)
  let df := derivWithin (fun v => h (v,y)) (Set.Icc 0 1) d
  let dm := derivWithin (fun v => h (v,false)) (Set.Icc 0 1) d+
    derivWithin (fun v => h (v,true)) (Set.Icc 0 1) d
  have hm : l ≤ m := (WadSliceComponents.slice_marginal_bounds h l u Cd hh d hd).1
  have hmp : m ≠ 0 := (hl.trans_le hm).ne'
  have hdy := (hh.1 y).differentiableOn (by norm_num) d hd
  have hdf := (hh.1 false).differentiableOn (by norm_num) d hd
  have hdt := (hh.1 true).differentiableOn (by norm_num) d hd
  have hForm : derivWithin (fun v => h (v,y)/(h (v,false)+h (v,true))) (Set.Icc 0 1) d=
      df/m-(h (d,y)/m)*(dm/m) := by
    have hDiv := derivWithin_div hdy (hdf.add hdt) hmp
    rw [derivWithin_add hdf hdt] at hDiv
    change derivWithin ((fun v => h (v,y))/((fun v => h (v,false))+(fun v => h (v,true)))) (Set.Icc 0 1) d=_
    rw [hDiv]
    change (df*m-h (d,y)*dm)/m^2=df/m-(h (d,y)/m)*(dm/m)
    field_simp
  have hDF : |df| ≤ 2*|Cd| := (hh.2 d hd y).2.2.trans (by linarith [le_abs_self Cd])
  have hDM : |dm| ≤ 4*|Cd| := by
    exact (abs_add_le _ _).trans (by linarith [(hh.2 d hd false).2.2,(hh.2 d hd true).2.2,le_abs_self Cd])
  have hRatio := cell_ratio_bounds h l u Cd hl hh d hd y
  have hR : |h (d,y)/m| ≤ 1 := by rw [abs_of_nonneg hRatio.1];exact hRatio.2
  have hD1 := abs_div_lower_bound df m l (2*|Cd|) hl hm (by positivity) hDF
  have hD2 := abs_div_lower_bound dm m l (4*|Cd|) hl hm (by positivity) hDM
  rw [hForm]
  calc
    _ ≤ |df/m|+|(h (d,y)/m)*(dm/m)| := abs_sub _ _
    _ = |df/m|+|h (d,y)/m| * |dm/m| := by rw [abs_mul]
    _ ≤ 2*|Cd|/l+1*(4*|Cd|/l) := add_le_add hD1 (mul_le_mul hR hD2 (abs_nonneg _) (by norm_num))
    _ = 6*|Cd|/l := by ring

/-- Assume [continuous differentiability to the indicated order (`ContDiff ℝ (↑⊤) φ`)](hyp:hC); [the quantified bounds `∀ (d : ℝ), |deriv φ d| ≤ B`](hyp:hD). Then [The global smooth test is continuously differentiable on the unit interval with the indicated derivative bound](goal).

In notation: `ContDiffOn ℝ 1 φ (Set.Icc 0 1) ∧ ∀ d ∈ Set.Icc 0 1, |derivWithin φ (Set.Icc 0 1) d| ≤ B`. -/
lemma global_test_interval_data (φ : ℝ → ℝ) (hC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (B : ℝ) (hD : ∀ d,|deriv φ d| ≤ B) :
    ContDiffOn ℝ 1 φ (Set.Icc (0 : ℝ) 1) ∧
    ∀ d ∈ Set.Icc (0 : ℝ) 1,|derivWithin φ (Set.Icc 0 1) d| ≤ B := by
  refine ⟨(hC.of_le (by simp)).contDiffOn,?_⟩
  intro d hd
  have hEq : derivWithin φ (Set.Icc 0 1) d=deriv φ d :=
    ((contDiff_infty_iff_deriv.mp hC).1 d).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one d hd)
  rw [hEq]
  exact hD d


/-- With [continuous differentiability of `φ` on `(Icc 0 1)`](hyp:hφ); [continuous differentiability of `r` on `(Icc 0 1)`](hyp:hr); [nonnegativity of `B`](hyp:hB); [for every `d ∈ Icc 0 1`, the bound `|φ d| ≤ B` and the bound `|derivWithin φ (Icc 0 1) d| ≤ B`](hyp:hV); [for every `d ∈ Icc 0 1`, the bound `|r d| ≤ R0` and the bound `|derivWithin r (Icc 0 1) d| ≤ R1`](hyp:hR), [The conclusion gives continuous differentiability of `(fun d => φ d * r d)` on `(Icc 0 1)` and for every `d ∈ Icc 0 1`, the bound `|φ d * r d| ≤ B * R0` and the bound `|derivWithin (fun v => φ v * r v) (Icc 0 1) d| ≤ B * (R0 + R1)`](goal). -/
lemma product_dose_data (φ r : ℝ → ℝ) (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 1))
    (hr : ContDiffOn ℝ 1 r (Set.Icc 0 1)) (B R0 R1 : ℝ) (hB : 0 ≤ B)
    (hV : ∀ d ∈ Set.Icc (0 : ℝ) 1,|φ d| ≤ B ∧ |derivWithin φ (Set.Icc 0 1) d| ≤ B)
    (hR : ∀ d ∈ Set.Icc (0 : ℝ) 1,|r d| ≤ R0 ∧ |derivWithin r (Set.Icc 0 1) d| ≤ R1) :
    ContDiffOn ℝ 1 (fun d => φ d*r d) (Set.Icc 0 1) ∧
    ∀ d ∈ Set.Icc (0 : ℝ) 1,|φ d*r d| ≤ B*R0 ∧
      |derivWithin (fun v => φ v*r v) (Set.Icc 0 1) d| ≤ B*(R0+R1) := by
  refine ⟨hφ.mul hr,?_⟩
  intro d hd
  have hφd := hφ.differentiableOn (by norm_num) d hd
  have hrd := hr.differentiableOn (by norm_num) d hd
  constructor
  · rw [abs_mul]
    exact mul_le_mul (hV d hd).1 (hR d hd).1 (abs_nonneg _) hB
  · have hDer := derivWithin_mul hφd hrd
    change derivWithin (fun v => φ v*r v) (Set.Icc 0 1) d=_ at hDer
    rw [hDer]
    calc
      _ ≤ |derivWithin φ (Set.Icc 0 1) d*r d|+|φ d*derivWithin r (Set.Icc 0 1) d| := abs_add_le _ _
      _ = |derivWithin φ (Set.Icc 0 1) d| * |r d|+|φ d| * |derivWithin r (Set.Icc 0 1) d| := by rw [abs_mul,abs_mul]
      _ ≤ B*R0+B*R1 := add_le_add (mul_le_mul (hV d hd).2 (hR d hd).1 (abs_nonneg _) hB)
        (mul_le_mul (hV d hd).1 (hR d hd).2 (abs_nonneg _) hB)
      _ = B*(R0+R1) := (mul_add _ _ _).symm

/-- Assume [positivity of `l`](hyp:hl); [membership `h ∈ wadSliceClass l u Cd`](hyp:hh). Then [The signed binary marginal is continuously differentiable on the dose interval and has the indicated value and derivative bounds](goal).

In notation: `ContDiffOn ℝ 1 (fun d => (if y = true then 1 else -1) * (h (d, false) + h (d, true))) (Set.Icc 0 1) ∧ ∀ d ∈ Set.Icc 0 1, |(if y = true then 1 else -1) * (h (d, false) + h (d, true))| ≤ 4 * |u| ∧ |derivWithin (fun v => (if y = true then 1 else -1) * (h (v, false) + h (v, true))) (Set.Icc 0 1) d| ≤ 4 * |Cd|`. -/
lemma signed_marginal_dose_data (h : ℝ × Bool → ℝ) (l u Cd : ℝ) (hl : 0 < l)
    (hh : h ∈ wadSliceClass l u Cd) (y : Bool) :
    ContDiffOn ℝ 1 (fun d => (if y then (1 : ℝ) else -1)*(h (d,false)+h (d,true))) (Set.Icc 0 1) ∧
    ∀ d ∈ Set.Icc (0 : ℝ) 1,|(if y then (1 : ℝ) else -1)*(h (d,false)+h (d,true))| ≤ 4*|u| ∧
      |derivWithin (fun v => (if y then (1 : ℝ) else -1)*(h (v,false)+h (v,true))) (Set.Icc 0 1) d| ≤ 4*|Cd| := by
  have hSum := (hh.1 false).add (hh.1 true)
  refine ⟨contDiffOn_const.mul hSum,?_⟩
  intro d hd
  have hSign : |(if y then (1 : ℝ) else -1)|=1 := by cases y <;> norm_num
  have hMarg := WadSliceComponents.slice_marginal_bounds h l u Cd hh d hd
  have hD := hSum.differentiableOn (by norm_num) d hd
  constructor
  · rw [abs_mul,hSign,one_mul,abs_of_nonneg (hl.le.trans hMarg.1)]
    exact hMarg.2.trans (by linarith [le_abs_self u])
  · have hAdd : derivWithin (fun v => h (v,false)+h (v,true)) (Set.Icc 0 1) d=
        derivWithin (fun v => h (v,false)) (Set.Icc 0 1) d+derivWithin (fun v => h (v,true)) (Set.Icc 0 1) d :=
      derivWithin_add ((hh.1 false).differentiableOn (by norm_num) d hd) ((hh.1 true).differentiableOn (by norm_num) d hd)
    rw [derivWithin_const_mul _ hD,hAdd,abs_mul,hSign,one_mul]
    exact (abs_add_le _ _).trans (by linarith [(hh.2 d hd false).2.2,(hh.2 d hd true).2.2,le_abs_self Cd])

/-- Assume [`x` belongs to `G`](hyp:hx). Then [On the good covariate set, the proportional direction has dose profile times the binary conditional cell probability, and the mean direction has signed dose profile times the binary marginal mass](goal). -/
lemma direction_fibers_on_good_set {X : Type*} (G : Set X) (φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (x : X) (hx : x ∈ G) (y : Bool) :
    (fun v => (proportionalDoseDirection G φ p).1 ((x,v),y))=
      (fun v => φ v*(p ((x,v),y)/(p ((x,v),false)+p ((x,v),true)))) ∧
    (fun v => (meanDoseDirection G φ p).1 ((x,v),y))=
      (fun v => φ v*((if y then (1 : ℝ) else -1)*(p ((x,v),false)+p ((x,v),true)))) := by
  classical
  constructor
  · funext v
    simp only [proportionalDoseDirection,DsRawDirectionComponents.proportionalDirection,doseAmplitude,maskedDose,if_pos hx]
    ring
  · funext v
    simp only [meanDoseDirection,DsRawDirectionComponents.meanDirection,maskedDose,if_pos hx]
    ring

/-- With [`x` lying outside `G`](hyp:hx), [The exact identity `(fun v => (WadRawGeometryDraft.proportionalDoseDirection G φ p).1 ((x, v), y)) = 0 ∧ (fun v => (WadRawGeometryDraft.meanDoseDirection G φ p).1 ((x, v), y)) = 0` holds](goal). -/
lemma direction_fibers_off_good_set {X : Type*} (G : Set X) (φ : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (x : X) (hx : x ∉ G) (y : Bool) :
    (fun v => (proportionalDoseDirection G φ p).1 ((x,v),y))=(0 : ℝ → ℝ) ∧
    (fun v => (meanDoseDirection G φ p).1 ((x,v),y))=(0 : ℝ → ℝ) := by
  classical
  constructor
  · funext v
    simp only [proportionalDoseDirection,DsRawDirectionComponents.proportionalDirection,doseAmplitude,maskedDose,if_neg hx,zero_div,zero_mul,Pi.zero_apply]
  · funext v
    simp only [meanDoseDirection,DsRawDirectionComponents.meanDirection,maskedDose,if_neg hx,mul_zero,zero_mul,Pi.zero_apply]


/-- Assume [the order of continuous differentiability specified by `ContDiffOn ℝ 1 φ (Set.Icc 0 1)`](hyp:hφ), and [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ d ∈ Set.Icc (0 : ℝ) 1,|φ d| ≤ B ∧ |derivWithin φ (Set.Icc 0 1) d| ≤ B`](hyp:hV), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [One explicit positive cap bounds BOTH raw joint directions and their dose derivatives at EVERY covariate,including exceptional fibres](goal).

The conclusion in notation is `have K := 1 + B + B * (1 + 6 * |Cd| / l) + 4 * B * (|u| + |Cd|); 0 < K ∧ ∀ (x : X) (y : Bool), ContDiffOn ℝ 1 (fun v => (WadRawGeometryDraft.proportionalDoseDirection G φ p).1 ((x, v), y)) (Set.Icc 0 1) ∧ ContDiffOn ℝ 1 (fun v => (WadRawGeometryDraft.meanDoseDirection G φ p).1 ((x, v), y)) (Set.Icc 0 1) ∧ ∀ d ∈ Set.Icc 0 1, |(WadRawGeometryDraft.proportionalDoseDirection G φ p).1 ((x, d), y)| ≤ K ∧ |derivWithin (fun v => (WadRawGeometryDraft.proportionalDoseDirection G φ p).1 ((x, v), y)) (Set.Icc 0 1) d| ≤ K ∧ |(WadRawGeometryDraft.meanDoseDirection G φ p).1 ((x, d), y)| ≤ K ∧ |derivWithin (fun v => (WadRawGeometryDraft.meanDoseDirection G φ p).1 ((x, v), y)) (Set.Icc 0 1) d| ≤ K`. -/
lemma direction_dose_data {X : Type*} (G : Set X) (p : (X × ℝ) × Bool → ℝ)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 1))
    (l u Cd B : ℝ) (hl : 0 < l) (hB : 0 ≤ B)
    (hV : ∀ d ∈ Set.Icc (0 : ℝ) 1,|φ d| ≤ B ∧ |derivWithin φ (Set.Icc 0 1) d| ≤ B)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    let K := 1+B+B*(1+6*|Cd|/l)+4*B*(|u|+|Cd|)
    0 < K ∧ ∀ x : X,∀ y : Bool,
      ContDiffOn ℝ 1 (fun v => (proportionalDoseDirection G φ p).1 ((x,v),y)) (Set.Icc 0 1) ∧
      ContDiffOn ℝ 1 (fun v => (meanDoseDirection G φ p).1 ((x,v),y)) (Set.Icc 0 1) ∧
      ∀ d ∈ Set.Icc (0 : ℝ) 1,
        |(proportionalDoseDirection G φ p).1 ((x,d),y)| ≤ K ∧
        |derivWithin (fun v => (proportionalDoseDirection G φ p).1 ((x,v),y)) (Set.Icc 0 1) d| ≤ K ∧
        |(meanDoseDirection G φ p).1 ((x,d),y)| ≤ K ∧
        |derivWithin (fun v => (meanDoseDirection G φ p).1 ((x,v),y)) (Set.Icc 0 1) d| ≤ K := by
  let R := 6*|Cd|/l
  let Pcap := B*(1+R)
  let Mcap := 4*B*(|u|+|Cd|)
  let K := 1+B+Pcap+Mcap
  change 0 < K ∧ _
  have hR : 0 ≤ R := by dsimp only [R];positivity
  have hP : 0 ≤ Pcap := by dsimp only [Pcap];positivity
  have hM : 0 ≤ Mcap := by dsimp only [Mcap];positivity
  have hK : 0 < K := by dsimp only [K];positivity
  have hKB : B ≤ K := by dsimp only [K];linarith
  have hKP : B*(1+R) ≤ K := by change Pcap ≤ K;dsimp only [K];linarith
  have hKM : B*(4*|u|+4*|Cd|) ≤ K := by
    have heq : B*(4*|u|+4*|Cd|)=Mcap := by dsimp only [Mcap];ring
    rw [heq]
    dsimp only [K]
    linarith
  have hKV : B*(4*|u|) ≤ K :=
    (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg Cd] : 4*|u| ≤ 4*|u|+4*|Cd|) hB).trans hKM
  refine ⟨hK,?_⟩
  intro x y
  by_cases hx : x ∈ G
  · let h : ℝ × Bool → ℝ := fun dy => p ((x,dy.1),dy.2)
    have hh := hSlice x hx
    have hRatioC := cell_ratio_C1 h l u Cd hl hh y
    have hRatioB : ∀ d ∈ Set.Icc (0 : ℝ) 1,|h (d,y)/(h (d,false)+h (d,true))| ≤ 1 ∧
        |derivWithin (fun v => h (v,y)/(h (v,false)+h (v,true))) (Set.Icc 0 1) d| ≤ R := by
      intro d hd
      have hr := cell_ratio_bounds h l u Cd hl hh d hd y
      exact ⟨by rw [abs_of_nonneg hr.1];exact hr.2,cell_ratio_derivative_bound h l u Cd hl hh d hd y⟩
    have hPD := product_dose_data φ _ hφ hRatioC B 1 R hB hV hRatioB
    obtain ⟨hMargC,hMargB⟩ := signed_marginal_dose_data h l u Cd hl hh y
    have hMD := product_dose_data φ _ hφ hMargC B (4*|u|) (4*|Cd|) hB hV hMargB
    obtain ⟨hPF,hMF⟩ := direction_fibers_on_good_set G φ p x hx y
    refine ⟨?_,?_,?_⟩
    · rw [hPF]
      exact hPD.1
    · rw [hMF]
      exact hMD.1
    · intro d hd
      have hpv := congrFun hPF d
      have hmv := congrFun hMF d
      rw [hpv,hmv,hPF,hMF]
      exact ⟨(hPD.2 d hd).1.trans (by simpa only [mul_one] using hKB),
        (hPD.2 d hd).2.trans hKP,(hMD.2 d hd).1.trans hKV,(hMD.2 d hd).2.trans hKM⟩
  · obtain ⟨hPF,hMF⟩ := direction_fibers_off_good_set G φ p x hx y
    refine ⟨?_,?_,?_⟩
    · rw [hPF]
      exact contDiffOn_const
    · rw [hMF]
      exact contDiffOn_const
    · intro d hd
      have hpv := congrFun hPF d
      have hmv := congrFun hMF d
      rw [hpv,hmv,hPF,hMF]
      change |(0 : ℝ)| ≤ K ∧ |derivWithin (fun _ : ℝ => (0 : ℝ)) (Set.Icc 0 1) d| ≤ K ∧
        |(0 : ℝ)| ≤ K ∧ |derivWithin (fun _ : ℝ => (0 : ℝ)) (Set.Icc 0 1) d| ≤ K
      simpa only [derivWithin_fun_const,Pi.zero_apply,abs_zero] using (show 0 ≤ K ∧ 0 ≤ K ∧ 0 ≤ K ∧ 0 ≤ K from ⟨hK.le,hK.le,hK.le,hK.le⟩)


/-- Assume [for every `x : X`, for every `y : Bool`, `(fun v => d.1 ((x,v),y))` is C`1` on `(Set.Icc 0 1)` over `ℝ` and for every `v ∈ Set.Icc (0 : ℝ) 1`, `|d.1 ((x,v),y)|` is at most `K` and `|derivWithin (fun w => d.1 ((x,w),y)) (Set.Icc 0 1) v|` is at most `K`](hyp:hData); [for every `x`, `|ψ x|` is at most `C`](hyp:hBound). Then [Dose-constant covariate multipliers preserve C1 sections and scale BOTH value and derivative caps by their absolute bound](goal). -/
lemma raw_modulation_dose_data {X : Type*} (d : RawDirection (X × ℝ) Bool) (K : ℝ)
    (hData : ∀ x : X,∀ y : Bool,
      ContDiffOn ℝ 1 (fun v => d.1 ((x,v),y)) (Set.Icc 0 1) ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1,|d.1 ((x,v),y)| ≤ K ∧
        |derivWithin (fun w => d.1 ((x,w),y)) (Set.Icc 0 1) v| ≤ K)
    (ψ : X → ℝ) (C : ℝ) (hBound : ∀ x,|ψ x| ≤ C) :
    ∀ x : X,∀ y : Bool,
      ContDiffOn ℝ 1 (fun v => (modulateRaw ψ d).1 ((x,v),y)) (Set.Icc 0 1) ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1,|(modulateRaw ψ d).1 ((x,v),y)| ≤ |C| * K ∧
        |derivWithin (fun w => (modulateRaw ψ d).1 ((x,w),y)) (Set.Icc 0 1) v| ≤ |C| * K := by
  intro x y
  have h := hData x y
  have hModC : ContDiffOn ℝ 1 (fun v => (modulateRaw ψ d).1 ((x,v),y)) (Set.Icc 0 1) := by
    change ContDiffOn ℝ 1 (fun v => ψ x*d.1 ((x,v),y)) (Set.Icc 0 1)
    exact (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => ψ x) (Set.Icc 0 1)).mul h.1
  refine ⟨hModC,?_⟩
  intro v hv
  have hψ : |ψ x| ≤ |C| := (hBound x).trans (le_abs_self C)
  constructor
  · change |ψ x*d.1 ((x,v),y)| ≤ |C| * K
    rw [abs_mul]
    exact mul_le_mul hψ (h.2 v hv).1 (abs_nonneg _) (abs_nonneg _)
  · change |derivWithin (fun w => ψ x*d.1 ((x,w),y)) (Set.Icc 0 1) v| ≤ |C| * K
    rw [derivWithin_const_mul _ (h.1.differentiableOn (by norm_num) v hv),abs_mul]
    exact mul_le_mul hψ (h.2 v hv).2 (abs_nonneg _) (abs_nonneg _)

/-- Assume [the order of continuous differentiability specified by `ContDiffOn ℝ 1 φ (Set.Icc 0 1)`](hyp:hφ), and [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ d ∈ Set.Icc (0 : ℝ) 1,|φ d| ≤ B ∧ |derivWithin φ (Set.Icc 0 1) d| ≤ B`](hyp:hV), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [The SAME explicit cap works for both source direction types and ALL bounded covariate modulations](goal).

The conclusion in notation is `have K := 1 + B + B * (1 + 6 * |Cd| / l) + 4 * B * (|u| + |Cd|); 0 < K ∧ ∀ (ψ : X → ℝ) (C : ℝ), (∀ (x : X), |ψ x| ≤ C) → ∀ (x : X) (y : Bool), ContDiffOn ℝ 1 (fun v => (modulateRaw ψ (WadRawGeometryDraft.proportionalDoseDirection G φ p)).1 ((x, v), y)) (Set.Icc 0 1) ∧ ContDiffOn ℝ 1 (fun v => (modulateRaw ψ (WadRawGeometryDraft.meanDoseDirection G φ p)).1 ((x, v), y)) (Set.Icc 0 1) ∧ ∀ d ∈ Set.Icc 0 1, |(modulateRaw ψ (WadRawGeometryDraft.proportionalDoseDirection G φ p)).1 ((x, d), y)| ≤ |C| * K ∧ |derivWithin (fun v => (modulateRaw ψ (WadRawGeometryDraft.proportionalDoseDirection G φ p)).1 ((x, v), y)) (Set.Icc 0 1) d| ≤ |C| * K ∧ |(modulateRaw ψ (WadRawGeometryDraft.meanDoseDirection G φ p)).1 ((x, d), y)| ≤ |C| * K ∧ |derivWithin (fun v => (modulateRaw ψ (WadRawGeometryDraft.meanDoseDirection G φ p)).1 ((x, v), y)) (Set.Icc 0 1) d| ≤ |C| * K`. -/
lemma modulated_directions_dose_data {X : Type*} (G : Set X) (p : (X × ℝ) × Bool → ℝ)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 1))
    (l u Cd B : ℝ) (hl : 0 < l) (hB : 0 ≤ B)
    (hV : ∀ d ∈ Set.Icc (0 : ℝ) 1,|φ d| ≤ B ∧ |derivWithin φ (Set.Icc 0 1) d| ≤ B)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    let K := 1+B+B*(1+6*|Cd|/l)+4*B*(|u|+|Cd|)
    0 < K ∧ ∀ (ψ : X → ℝ) (C : ℝ),(∀ x,|ψ x| ≤ C) → ∀ x : X,∀ y : Bool,
      ContDiffOn ℝ 1 (fun v => (modulateRaw ψ (proportionalDoseDirection G φ p)).1 ((x,v),y)) (Set.Icc 0 1) ∧
      ContDiffOn ℝ 1 (fun v => (modulateRaw ψ (meanDoseDirection G φ p)).1 ((x,v),y)) (Set.Icc 0 1) ∧
      ∀ d ∈ Set.Icc (0 : ℝ) 1,
        |(modulateRaw ψ (proportionalDoseDirection G φ p)).1 ((x,d),y)| ≤ |C| * K ∧
        |derivWithin (fun v => (modulateRaw ψ (proportionalDoseDirection G φ p)).1 ((x,v),y)) (Set.Icc 0 1) d| ≤ |C| * K ∧
        |(modulateRaw ψ (meanDoseDirection G φ p)).1 ((x,d),y)| ≤ |C| * K ∧
        |derivWithin (fun v => (modulateRaw ψ (meanDoseDirection G φ p)).1 ((x,v),y)) (Set.Icc 0 1) d| ≤ |C| * K := by
  have hData := direction_dose_data G p φ hφ l u Cd B hl hB hV hSlice
  refine ⟨hData.1,?_⟩
  intro ψ C hBound
  have hP := raw_modulation_dose_data (proportionalDoseDirection G φ p) _ (fun x y =>
    ⟨(hData.2 x y).1,fun v hv => ⟨((hData.2 x y).2.2 v hv).1,((hData.2 x y).2.2 v hv).2.1⟩⟩) ψ C hBound
  have hM := raw_modulation_dose_data (meanDoseDirection G φ p) _ (fun x y =>
    ⟨(hData.2 x y).2.1,fun v hv => ⟨((hData.2 x y).2.2 v hv).2.2.1,((hData.2 x y).2.2 v hv).2.2.2⟩⟩) ψ C hBound
  intro x y
  exact ⟨(hP x y).1,(hM x y).1,fun v hv =>
    ⟨((hP x y).2 v hv).1,((hP x y).2 v hv).2,((hM x y).2 v hv).1,((hM x y).2 v hv).2⟩⟩


/-- Assume [the order of continuous differentiability specified by `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b`](hyp:hbC), and [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B`](hyp:hBB), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [ONE explicit cap controls all three unique source tuple members from the SAME C-infinity bump,including EVERY bounded X modulation](goal).

The conclusion in notation is `have K := 1 + B + B * (1 + 6 * |Cd| / l) + 4 * B * (|u| + |Cd|); 0 < K ∧ ∀ d ∈ {WadRawGeometryDraft.proportionalDoseDirection G (deriv b) p, WadRawGeometryDraft.meanDoseDirection G (deriv b) p, WadRawGeometryDraft.meanDoseDirection G b p}, ∀ (ψ : X → ℝ) (C : ℝ), (∀ (x : X), |ψ x| ≤ C) → ∀ (x : X) (y : Bool), ContDiffOn ℝ 1 (fun v => (modulateRaw ψ d).1 ((x, v), y)) (Set.Icc 0 1) ∧ ∀ v ∈ Set.Icc 0 1, |(modulateRaw ψ d).1 ((x, v), y)| ≤ |C| * K ∧ |derivWithin (fun w => (modulateRaw ψ d).1 ((x, w), y)) (Set.Icc 0 1) v| ≤ |C| * K`. -/
lemma bump_tuple_dose_data {X : Type*} (G : Set X) (p : (X × ℝ) × Bool → ℝ)
    (b : ℝ → ℝ) (hbC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (l u Cd B : ℝ) (hl : 0 < l) (hB : 0 ≤ B)
    (hBB : ∀ v,|b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    let K := 1+B+B*(1+6*|Cd|/l)+4*B*(|u|+|Cd|)
    0 < K ∧ ∀ d ∈ ({proportionalDoseDirection G (deriv b) p,meanDoseDirection G (deriv b) p,meanDoseDirection G b p} : Set (RawDirection (X × ℝ) Bool)),
      ∀ (ψ : X → ℝ) (C : ℝ),(∀ x,|ψ x| ≤ C) → ∀ x : X,∀ y : Bool,
        ContDiffOn ℝ 1 (fun v => (modulateRaw ψ d).1 ((x,v),y)) (Set.Icc 0 1) ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1,|(modulateRaw ψ d).1 ((x,v),y)| ≤ |C| * K ∧
          |derivWithin (fun w => (modulateRaw ψ d).1 ((x,w),y)) (Set.Icc 0 1) v| ≤ |C| * K := by
  have hPhiC := (contDiff_infty_iff_deriv.mp hbC).2
  obtain ⟨hbOn,hbD⟩ := global_test_interval_data b hbC B (fun v => (hBB v).2.1)
  obtain ⟨hPhiOn,hPhiD⟩ := global_test_interval_data (deriv b) hPhiC B (fun v => (hBB v).2.2)
  have hDB := modulated_directions_dose_data G p b hbOn l u Cd B hl hB
    (fun v hv => ⟨(hBB v).1,hbD v hv⟩) hSlice
  have hDP := modulated_directions_dose_data G p (deriv b) hPhiOn l u Cd B hl hB
    (fun v hv => ⟨(hBB v).2.1,hPhiD v hv⟩) hSlice
  refine ⟨hDP.1,?_⟩
  intro d hd ψ C hBound x y
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl
  · have h := hDP.2 ψ C hBound x y
    exact ⟨h.1,fun v hv => ⟨(h.2.2 v hv).1,(h.2.2 v hv).2.1⟩⟩
  · have h := hDP.2 ψ C hBound x y
    exact ⟨h.2.1,fun v hv => ⟨(h.2.2 v hv).2.2.1,(h.2.2 v hv).2.2.2⟩⟩
  · have h := hDB.2 ψ C hBound x y
    exact ⟨h.2.1,fun v hv => ⟨(h.2.2 v hv).2.2.1,(h.2.2 v hv).2.2.2⟩⟩

end Papers.GeneralFunctional.WadDoseDirectionRegularityDraft

namespace Papers.GeneralFunctional.WadTupleFeasibilityDraft
open WadNormalizedSelectorDraft WadNormalizedAdmissibilityDraft WadNormalizedRectangleDraft
open WadRawGeometryDraft WadDoseDirectionRegularityDraft

/-- Assume [integrability expressed by `Integrable d.1 (continuousReference μX)`](hyp:hI), and [the quantified identities and implications `∀ z, (∫ y : Bool,d.1 (z,y) ∂Measure.count)=d.2 z`](hyp:hSum). Then [The marginal of the training signed density equals the target signed density measure](goal).

The conclusion in notation is `((continuousReference μX).withDensityᵥ d.1).map Prod.fst = (μX.prod intervalReference).withDensityᵥ d.2`. -/
lemma signed_marginal_of_outcome_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (d : RawDirection (X × ℝ) Bool)
    (hI : Integrable d.1 (continuousReference μX))
    (hSum : ∀ z, (∫ y : Bool,d.1 (z,y) ∂Measure.count)=d.2 z) :
    ((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2 := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  change (((μX.prod intervalReference).prod (Measure.count : Measure Bool)).withDensityᵥ d.1).map Prod.fst=_
  rw [NoShiftComponents.density_marginal (μX.prod intervalReference) (Measure.count : Measure Bool) _ hI]
  congr 1
  exact funext hSum

/-- Assume [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|φ v| ≤ B`](hyp:hφ), and [membership or inclusion `Function.support φ ⊆ Set.Icc (0 : ℝ) 1`](hyp:hSupp), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [The displayed common cap K is at least B and bounds the target-density component of each of the three specified raw directions at every covariate-dose point](goal).

The conclusion in notation is `have K := 1 + B + B * (1 + 6 * |Cd| / l) + 4 * B * (|u| + |Cd|); B ≤ K ∧ ∀ d ∈ {WadRawGeometryDraft.proportionalDoseDirection G φ p, WadRawGeometryDraft.meanDoseDirection G φ p, WadRawGeometryDraft.meanDoseDirection G b p}, ∀ (z : X × ℝ), |d.2 z| ≤ K`. -/
lemma target_component_bounds {X : Type*} (G : Set X) (p : (X × ℝ) × Bool → ℝ) (φ b : ℝ → ℝ)
    (l u Cd B : ℝ) (hl : 0 < l) (hB : 0 ≤ B) (hφ : ∀ v,|φ v| ≤ B)
    (hSupp : Function.support φ ⊆ Set.Icc (0 : ℝ) 1)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    let K := 1+B+B*(1+6*|Cd|/l)+4*B*(|u|+|Cd|)
    B ≤ K ∧ ∀ d ∈ ({proportionalDoseDirection G φ p,meanDoseDirection G φ p,meanDoseDirection G b p} : Set (RawDirection (X × ℝ) Bool)),
      ∀ z,|d.2 z| ≤ K := by
  dsimp only
  have hP : 0 ≤ B*(1+6*|Cd|/l) := by positivity
  have hM : 0 ≤ 4*B*(|u|+|Cd|) := by positivity
  have hCap : B ≤ 1+B+B*(1+6*|Cd|/l)+4*B*(|u|+|Cd|) := by linarith
  refine ⟨hCap,?_⟩
  intro d hd z
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl
  · rw [proportional_target G φ p l u Cd hl hSupp hSlice]
    exact (masked_bound G φ B hB hφ z).trans hCap
  · exact (show |(0 : ℝ)| ≤ B from by simpa only [abs_zero] using hB).trans hCap
  · exact (show |(0 : ℝ)| ≤ B from by simpa only [abs_zero] using hB).trans hCap

/-- Assume [positivity of `r`](hyp:hr); [positivity of `K`](hyp:hK); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, |k z| ≤ K`](hyp:hk); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, |j z| ≤ K`](hyp:hj); [the numerical bounds `|s| ≤ r / (4 * K)`](hyp:hs); [the numerical bounds `|t| ≤ r / (4 * K)`](hyp:ht). Then [Raw target density distance needs only bounds on the direction companions,with NO positivity or pointwise marginal equality of q](goal).

In notation: `densityDistance μ (Definitions.twoParameterDensity q k j s t) q ≤ ENNReal.ofReal r`. -/
lemma two_parameter_distance {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (q k j : Z → ℝ)
    (r K : ℝ) (hr : 0 < r) (hK : 0 < K)
    (hk : ∀ᵐ z ∂μ,|k z| ≤ K) (hj : ∀ᵐ z ∂μ,|j z| ≤ K)
    (s t : ℝ) (hs : |s| ≤ r/(4*K)) (ht : |t| ≤ r/(4*K)) :
    densityDistance μ (Definitions.twoParameterDensity q k j s t) q ≤ ENNReal.ofReal r := by
  apply AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound
  have hDen : 0 < 4*K := by positivity
  have hsM := (le_div_iff₀ hDen).mp hs
  have htM := (le_div_iff₀ hDen).mp ht
  filter_upwards [hk,hj] with z hzk hzj
  have hS : |s*k z| ≤ |s| * K := by rw [abs_mul];exact mul_le_mul_of_nonneg_left hzk (abs_nonneg _)
  have hT : |t*j z| ≤ |t| * K := by rw [abs_mul];exact mul_le_mul_of_nonneg_left hzj (abs_nonneg _)
  have hEq : Definitions.twoParameterDensity q k j s t z-q z=s*k z+t*j z := by unfold Definitions.twoParameterDensity;ring
  rw [hEq]
  nlinarith [abs_add_le (s*k z) (t*j z)]

/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`qhat` represents the density of `(trainingMarginal Phat)` relative to `(μX.prod intervalReference)`](hyp:hq); [`r` is positive](hyp:hr); [the positive lower and upper constants `l u` bound `phat` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`phat` has C1 dose sections with absolute derivative bounded by the positive constant `Cd`](hyp:hd); [`G` is measurable](hyp:hGM); [for almost every `x ∂μX`, `x` belongs to `G`](hyp:hG); [for every `x ∈ G`, `(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hAnchor); [`b` is C`((⊤ : ℕ∞) : WithTop ℕ∞)` over `ℝ`](hyp:hbC); [`tsupport b` is contained in `Set.Ioo (0 : ℝ) 1`](hyp:hbSupp); [`B` is nonnegative](hyp:hB); [for every `v`, `|b v|` is at most `B` and `|deriv b v|` is at most `B` and `|deriv (deriv b) v|` is at most `B`](hyp:hBB); [`(∫ v in (0 : ℝ)..1,deriv b v)` equals `0`](hyp:hMean). Then [ONE positive window BEFORE ALL pairs and unit-bounded modulations proves the full original TwoStepFeasibility and literal invariance for the SAME source tuple](goal). -/
lemma tuple_rectangles {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat)
    (l u r Cd : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω b : ℝ → ℝ) (hbC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (hbSupp : tsupport b ⊆ Set.Ioo (0 : ℝ) 1)
    (B : ℝ) (hB : 0 ≤ B) (hBB : ∀ v,|b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B)
    (hMean : (∫ v in (0 : ℝ)..1,deriv b v)=0) :
    ∃ ct : ℝ,0 < ct ∧
      let d0 := proportionalDoseDirection G (deriv b) phat
      let d1 := meanDoseDirection G (deriv b) phat
      let dc := meanDoseDirection G b phat
      let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1,dc}
      let model := normalizedModel μX l u Cd G Phat phat r
      let pSel := normalizedSelector μX l u Cd G Phat phat
      let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
      let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
      let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
      Assumptions.InvariantDirections phat qhat continuousGammaSlice (wadAlphaSlice ω) d0 d1 ct ∧
      (∀ d ∈ T,∀ e ∈ T,∀ ψ : X → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
        PresentedRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
          Phat (trainingMarginal Phat) phat qhat (modulateRaw ψ d) (modulateRaw ψ e) ct ct) ∧
      Assumptions.TwoStepFeasibility μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
        Phat (trainingMarginal Phat) phat qhat d0 d1 d1 d0 ct ∧
      (∀ d ∈ T,Assumptions.Z1ModulationPath μX intervalReference (Measure.count : Measure Bool) model Phat (trainingMarginal Phat) d.1 d.2) ∧
      Assumptions.MainModulation μX intervalReference (Measure.count : Measure Bool) model Phat (trainingMarginal Phat) d0 d1 d1 d0 dc ∧
      (∀ d ∈ T,Definitions.JointPerturbation (continuousReference μX) (μX.prod intervalReference) pSel qSel model Phat (trainingMarginal Phat)
        ((continuousReference μX).withDensityᵥ d.1) ((μX.prod intervalReference).withDensityᵥ d.2)) ∧
      Assumptions.MainDirectionsAt μX intervalReference (Measure.count : Measure Bool) model Phat (trainingMarginal Phat)
        pSel qSel nG nK d0 d1 d1 d0 ct := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let d0 := proportionalDoseDirection G (deriv b) phat
  let d1 := meanDoseDirection G (deriv b) phat
  let dc := meanDoseDirection G b phat
  let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1,dc}
  let K := 1+B+B*(1+6*|Cd|/l)+4*B*(|u|+|Cd|)
  let ctR := min (min (l/2) r/(4*K)) (Cd/(4*K))
  have hPhiC := (contDiff_infty_iff_deriv.mp hbC).2
  have hPhiSupp : Function.support (deriv b) ⊆ Set.Icc (0 : ℝ) 1 :=
    support_deriv_subset.trans (hbSupp.trans Set.Ioo_subset_Icc_self)
  have hbSupport : Function.support b ⊆ Set.Icc (0 : ℝ) 1 :=
    fun v hv => Set.Ioo_subset_Icc_self (hbSupp (subset_closure hv))
  obtain ⟨ctI,hctI,hF0,hF1,hFc,hInv,hCenters⟩ := geometry_on_good_set μX phat qhat hp.1 l u Cd hb G hGM hAnchor ω (deriv b) b
    hPhiC.continuous.measurable hbC.continuous.measurable B hB (fun v => (hBB v).2.1) (fun v => (hBB v).1) hPhiSupp hbSupport hMean
  have hDose := bump_tuple_dose_data G phat b hbC l u Cd B hb.1 hB hBB hAnchor
  have hK : 0 < K := hDose.1
  have hctR : 0 < ctR := (WadWeakRectangleDraft.common_step l r Cd K hb.1 hr hd.1 hK).1
  have hFAll : ∀ d ∈ T,FiniteRawDirection (continuousReference μX) (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d := by
    intro d hdT
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hdT
    rcases hdT with rfl | rfl | rfl
    · exact hF0
    · exact hF1
    · exact hFc
  have hMargAll : ∀ d ∈ T,((continuousReference μX).withDensityᵥ d.1).map Prod.fst=(μX.prod intervalReference).withDensityᵥ d.2 := by
    intro d hdT
    have hDF := hFAll d hdT
    apply signed_marginal_of_outcome_integral μX d hDF.2.1
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hdT
    rcases hdT with rfl | rfl | rfl
    · exact (DsRawDirectionComponents.direction_marginal_densities phat (doseAmplitude G (deriv b) phat)).1
    · exact (DsRawDirectionComponents.direction_marginal_densities phat (maskedDose G (deriv b))).2
    · exact (DsRawDirectionComponents.direction_marginal_densities phat (maskedDose G b)).2
  have hCenterAll : ∀ d ∈ T,∀ ψ : X → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
      RawCentered μX intervalReference (Measure.count : Measure Bool) (modulateRaw ψ d) := by
    intro d hdT ψ hψ hBound
    have hC := hCenters ψ 1 hψ hBound
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hdT
    rcases hdT with rfl | rfl | rfl
    · exact hC.1
    · exact hC.2.1
    · exact hC.2.2
  let ct := min ctR ctI
  have hRects : ∀ d ∈ T,∀ e ∈ T,∀ ψ : X → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
      PresentedRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd)
        (normalizedModel μX l u Cd G Phat phat r) Phat (trainingMarginal Phat) phat qhat
        (modulateRaw ψ d) (modulateRaw ψ e) ct ct := by
    intro d hdT e heT ψ hψ hBound
    have hFd := hFAll d hdT
    have hFe := hFAll e heT
    have hFdM := bounded_modulation_finite μX ψ hψ 1 hBound d hFd
    have hFeM := bounded_modulation_finite μX ψ hψ 1 hBound e hFe
    have hMd := DsFlatFeasibilityComponents.signed_covariate_modulation (μX.prod intervalReference) d.1 d.2 (fun z => ψ z.1)
      hFd.2.1 hFd.2.2.2.1 (hMargAll d hdT) hFdM.2.1
    have hMe := DsFlatFeasibilityComponents.signed_covariate_modulation (μX.prod intervalReference) e.1 e.2 (fun z => ψ z.1)
      hFe.2.1 hFe.2.2.2.1 (hMargAll e heT) hFeM.2.1
    have hDd := hDose.2 d hdT ψ 1 hBound
    have hDe := hDose.2 e heT ψ 1 hBound
    simp only [abs_one,one_mul] at hDd hDe
    have hRect := (normalized_presented_rectangle μX Phat phat qhat hp hq l u r Cd K hr hK hb hd G hG hAnchor
      (modulateRaw ψ d) (modulateRaw ψ e) hFdM hFeM hMd hMe (hCenterAll d hdT ψ hψ hBound) (hCenterAll e heT ψ hψ hBound) hDd hDe).2
    intro s t hs ht
    exact hRect s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  have hct : 0 < ct := lt_min hctR hctI
  have hZ1 : ∀ d ∈ T,Assumptions.Z1ModulationPath μX intervalReference (Measure.count : Measure Bool)
      (normalizedModel μX l u Cd G Phat phat r) Phat (trainingMarginal Phat) d.1 d.2 := by
    intro d hdT
    refine ⟨ct,hct,?_⟩
    intro ψ hψ hBound
    dsimp only
    intro _ _ t ht
    obtain ⟨R,S,hRP,hSP,hAd⟩ := hRects d hdT d hdT ψ hψ hBound t 0 ht (by simpa only [abs_zero] using hct.le)
    exact ⟨R,S,by simpa only [zero_smul,add_zero,modulateRaw] using hRP,
      by simpa only [zero_smul,add_zero,modulateRaw] using hSP,hAd.1⟩
  have hMainMod : Assumptions.MainModulation μX intervalReference (Measure.count : Measure Bool)
      (normalizedModel μX l u Cd G Phat phat r) Phat (trainingMarginal Phat) d0 d1 d1 d0 dc := by
    intro d hdT
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hdT
    rcases hdT with rfl | rfl | rfl | rfl | rfl <;> apply hZ1 _ <;> simp [T]
  let pSel := normalizedSelector μX l u Cd G Phat phat
  let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let model := normalizedModel μX l u Cd G Phat phat r
  let : IsFiniteMeasure (continuousReference μX) := by unfold continuousReference;infer_instance
  have hPAll : ∀ R S,(R,S) ∈ model → RepresentsDensity (continuousReference μX) R (pSel R) := by
    intro R S hRS
    obtain ⟨p0,hp0,_⟩ := hRS.1.1
    exact selector_represents μX l u Cd G Phat phat hp R p0 hp0
  have hQAll : ∀ R S,(R,S) ∈ model → RepresentsDensity (μX.prod intervalReference) S (qSel S) := by
    intro R S hRS
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference) (Measure.count : Measure Bool) R (pSel R) (hPAll R S hRS)
    change RepresentsDensity (μX.prod intervalReference) S (applicationDensity (μX.prod intervalReference) (fun _ => True) S)
    rw [show S=trainingMarginal R from hRS.2]
    exact ApplicationDensityComponents.application_density_represents _ _ _ _ hMarg
  have hPBase : RepresentsDensity (continuousReference μX) Phat (pSel Phat) :=
    selector_represents μX l u Cd G Phat phat hp Phat phat hp
  have hQBase : RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) (qSel (trainingMarginal Phat)) :=
    ApplicationDensityComponents.application_density_represents _ _ _ _ hq
  have hTargets := target_component_bounds G phat (deriv b) b l u Cd B hb.1 hB (fun v => (hBB v).2.1) hPhiSupp hAnchor
  have hctBound : ct ≤ r/(4*K) := by
    calc
      ct ≤ ctR := min_le_left _ _
      _ ≤ min (l/2) r/(4*K) := min_le_left _ _
      _ ≤ r/(4*K) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  have hDoseAE := ((Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).comp
    (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := (Measure.count : Measure Bool)))).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ v ∂intervalReference,v ∈ Set.Icc (0 : ℝ) 1)
  have hJVAll : ∀ d ∈ T,Definitions.JointPerturbation (continuousReference μX) (μX.prod intervalReference) pSel qSel model Phat (trainingMarginal Phat)
      ((continuousReference μX).withDensityᵥ d.1) ((μX.prod intervalReference).withDensityᵥ d.2) := by
    intro d hdT
    have hOne : modulateRaw (fun _ : X => (1 : ℝ)) d=d := by
      apply Prod.ext <;> funext z <;> simp only [modulateRaw,one_mul]
    have hDOne := hDose.2 d hdT (fun _ => 1) 1 (fun _ => by norm_num)
    rw [hOne] at hDOne
    simp only [abs_one,one_mul] at hDOne
    have hJB : ∀ᵐ o ∂continuousReference μX,|d.1 o| ≤ K :=
      hDoseAE.mono fun o ho => ((hDOne o.1.1 o.2).2 o.1.2 ho).1
    have hTB : ∀ᵐ z ∂μX.prod intervalReference,|d.2 z| ≤ K := ae_of_all _ (hTargets.2 d hdT)
    have hRectOne : PresentedRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
        Phat (trainingMarginal Phat) phat qhat d d ct ct := by
      simpa only [hOne] using hRects d hdT d hdT (fun _ => 1) measurable_const (fun _ => by norm_num)
    have hDist : ∀ t : ℝ,|t| ≤ ct →
        densityDistance (continuousReference μX) (Definitions.twoParameterDensity phat d.1 d.1 t 0) phat ≤ ENNReal.ofReal r ∧
        densityDistance (μX.prod intervalReference) (Definitions.twoParameterDensity qhat d.2 d.2 t 0) qhat ≤ ENNReal.ofReal r := by
      intro t ht
      have htB := ht.trans hctBound
      have hZero : |(0 : ℝ)| ≤ r/(4*K) := by rw [abs_zero];positivity
      exact ⟨two_parameter_distance _ phat d.1 d.1 r K hr hK hJB hJB t 0 htB hZero,
        two_parameter_distance _ qhat d.2 d.2 r K hr hK hTB hTB t 0 htB hZero⟩
    have hPath := DsLiftedFeasibilityComponents.joint_path_of_rectangle μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model Phat (trainingMarginal Phat) pSel qSel phat qhat hp hq hPBase hQBase hPAll hQAll d ct r hct hRectOne hDist
    have hCentered := hCenterAll d hdT (fun _ => 1) measurable_const (fun _ => by norm_num)
    rw [hOne] at hCentered
    exact ⟨AteRawDirectionComponents.finite_gauge_direction_mass_density _ _ d (hFAll d hdT) hCentered.1 hCentered.2,hPath⟩
  have hMainDir : Assumptions.MainDirectionsAt μX intervalReference (Measure.count : Measure Bool) model Phat (trainingMarginal Phat)
      pSel qSel (ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)) d0 d1 d1 d0 ct := by
    refine ⟨hct,?_⟩
    intro d hdT
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hdT
    rcases hdT with rfl | rfl | rfl | rfl
    all_goals exact ⟨hFAll _ (by simp [T]),hJVAll _ (by simp [T])⟩
  refine ⟨ct,hct,?_,hRects,?_,hZ1,hMainMod,hJVAll,hMainDir⟩
  · intro t ht
    exact hInv t (ht.trans (min_le_right _ _))
  · intro ψ hψ hBound
    constructor
    · intro _ _
      exact hRects d0 (by simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff,true_or]) d1 (by simp [T]) ψ hψ hBound
    · intro _ _
      exact hRects d1 (by simp [T]) d0 (by simp [T]) ψ hψ hBound

end Papers.GeneralFunctional.WadTupleFeasibilityDraft


namespace Papers.GeneralFunctional.WadNormalizedAdmissibilityDraft
open WadNormalizedSelectorDraft
/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`(P,Q)` belongs to `normalizedModel μX l u Cd G Phat phat r`](hyp:hPQ). Then [The normalized candidate density represents its law, belongs to the full weak WAD domain, stays within reference density distance `r` of the anchor, and lies almost everywhere between `l/2` and `2*u`](goal). -/
lemma candidate_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (G : Set X)
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (r : ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (hPQ : (P,Q) ∈ normalizedModel μX l u Cd G Phat phat r) :
    let p := normalizedSelector μX l u Cd G Phat phat P
    RepresentsDensity (continuousReference μX) P p ∧ WadWeakDomain μX Cd p ∧
      densityDistance (continuousReference μX) p phat ≤ ENNReal.ofReal r ∧
      (∀ᵐ o ∂continuousReference μX,l/2 ≤ p o ∧ p o ≤ 2*u) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let : SigmaFinite (continuousReference μX) := by unfold continuousReference;infer_instance
  obtain ⟨p0,hp0,_,hDist,hBounds⟩ := hPQ.1.1
  let p := normalizedSelector μX l u Cd G Phat phat P
  have hRep : RepresentsDensity (continuousReference μX) P p := selector_represents μX l u Cd G Phat phat hp P p0 hp0
  have heq : p =ᵐ[continuousReference μX] p0 :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ P p hRep).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ P p0 hp0)
  refine ⟨hRep,WadSliceComponents.smooth_slices_weak_domain μX p hRep.1 l u Cd hPQ.1.2,?_,?_⟩
  · exact (eLpNorm_congr_ae (heq.mono fun o ho => congrArg (fun a => a-phat o) ho)).trans_le hDist
  · filter_upwards [heq,hBounds] with o ho hb
    change l/2 ≤ p o ∧ p o ≤ 2*u
    rw [ho]
    exact hb

/-- With [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [membership of `(P, Q)` in `WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r`](hyp:hPQ), [The conclusion gives membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX intervalReference Measure.count (wadSliceClass l u Cd) (WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r) P Q (WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat P) (applicationDensity (μX.prod intervalReference) (fun x => True) Q)`](goal). -/
lemma candidate_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (G : Set X)
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (r : ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (hPQ : (P,Q) ∈ normalizedModel μX l u Cd G Phat phat r) :
    Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd)
      (normalizedModel μX l u Cd G Phat phat r) P Q
      (normalizedSelector μX l u Cd G Phat phat P)
      (applicationDensity (μX.prod intervalReference) (fun _ => True) Q) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hRep := (candidate_data μX l u Cd G Phat phat hp r P Q hPQ).1
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True) Q
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference) (Measure.count : Measure Bool) P _ hRep
  have hQRep : RepresentsDensity (μX.prod intervalReference) Q q := by
    have hQ : Q=trainingMarginal P := hPQ.2
    dsimp only [q]
    rw [hQ]
    exact ApplicationDensityComponents.application_density_represents _ _ _ _ hMarg
  have hPI := WadAnchorComponents.joint_slice_integrable μX P _ hRep
  have hQI := (DensityPresentationComponents.represented_density_integrable _ Q q hQRep).prod_right_ae
  refine ⟨hPQ,hRep,hQRep,?_⟩
  filter_upwards [hPQ.1.2,hPI,hQI] with x hM hPInt hQInt
  exact ⟨hM,hPInt,hQInt⟩

/-- Assume [`l` is positive](hyp:hl); [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω). Then [The normalized WAD model has the integrable raw slice representation, and its actual statistical target agrees with the framework target for every model-law pair](goal). -/
lemma target_representation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (G : Set X)
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (r : ℝ)
    (ω : ℝ → ℝ) (hω : WadWeight ω) :
    let p := normalizedSelector μX l u Cd G Phat phat
    let model := normalizedModel μX l u Cd G Phat phat r
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model (wadLinearMap ω) γ (WadPhysicalSliceComponents.wadTargetSlice ω) ∧
    ∀ PQ ∈ model,Definitions.WadTarget μX PQ.1 ω=Definitions.CsTargetFunctional (wadLinearMap ω) γ PQ.1 PQ.2 := by
  dsimp only
  have hAll := candidate_admissible μX l u Cd G Phat phat hp r
  refine ⟨WadPhysicalSliceComponents.target_slice_representation μX l u Cd hl ω hω _ _ _ (fun PQ hPQ => hAll PQ.1 PQ.2 hPQ),?_⟩
  intro PQ hPQ
  have hData := candidate_data μX l u Cd G Phat phat hp r PQ.1 PQ.2 hPQ
  exact (WadTargetComponents.actual_target_raw_agreement μX PQ.1 PQ.2 _ hData.1 l u Cd hl
    hData.2.2.2 hData.2.1 hPQ.1.2 ω hω hPQ.2).2.2


end Papers.GeneralFunctional.WadNormalizedAdmissibilityDraft

namespace Papers.GeneralFunctional.WadWeightWindowDraft

/-- Assume [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω). Then [The WAD weight is positive at some interior dose](goal).

In notation: `∃ t ∈ Set.Ioo 0 1, 0 < ω t`. -/
lemma positive_weight_point (ω : ℝ → ℝ) (hω : WadWeight ω) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,0 < ω t := by
  by_contra hn
  push Not at hn
  have hz : ∀ t ∈ Set.Icc (0 : ℝ) 1,ω t=0 := by
    intro t ht
    by_cases ht0 : t=0
    · simpa only [ht0] using hω.2.2.1
    by_cases ht1 : t=1
    · simpa only [ht1] using hω.2.2.2
    have htin : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩
    exact le_antisymm (hn t htin) (hω.2.1.2.1 t ht)
  have hi : (∫ t in (0 : ℝ)..1,ω t)=∫ t in (0 : ℝ)..1,(0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hz t (by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)
  rw [hω.2.1.2.2,intervalIntegral.integral_zero] at hi
  norm_num at hi

/-- Assume [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω). Then [The weight derivative is positive at some point in the open unit interval](goal). -/
lemma positive_weight_derivative_point (ω : ℝ → ℝ) (hω : WadWeight ω) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,0 < derivWithin ω (Set.Icc 0 1) c := by
  obtain ⟨t,ht,hw⟩ := positive_weight_point ω hω
  have hCont : ContinuousOn ω (Set.Icc (0 : ℝ) t) := hω.1.continuousOn.mono (Set.Icc_subset_Icc le_rfl ht.2.le)
  have hDiff : DifferentiableOn ℝ ω (Set.Ioo (0 : ℝ) t) :=
    (hω.1.differentiableOn (by norm_num)).mono (fun x hx => ⟨hx.1.le,(hx.2.trans ht.2).le⟩)
  obtain ⟨c,hc,hSlope⟩ := exists_deriv_eq_slope ω ht.1 hCont hDiff
  have hc1 : c < 1 := hc.2.trans ht.2
  refine ⟨c,⟨hc.1,hc1⟩,?_⟩
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc1),hSlope,hω.2.2.1,sub_zero,sub_zero]
  exact div_pos hw ht.1

/-- With [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω), [Original interval-only weight smoothness gives a closed interior window with a strictly positive derivative lower bound](goal). -/
lemma positive_derivative_window (ω : ℝ → ℝ) (hω : WadWeight ω) :
    ∃ a b ε : ℝ,0 < a ∧ a < b ∧ b < 1 ∧ 0 < ε ∧
      ∀ d ∈ Set.Icc a b,ε ≤ derivWithin ω (Set.Icc 0 1) d := by
  obtain ⟨c,hc,hPos⟩ := positive_weight_derivative_point ω hω
  let df := derivWithin ω (Set.Icc 0 1)
  have hC : ContinuousAt df c :=
    (((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hω.1).2 c ⟨hc.1.le,hc.2.le⟩).continuousAt
      (Icc_mem_nhds hc.1 hc.2)
  have hE : ∀ᶠ d in 𝓝 c,df c/2 < df d := hC.eventually (lt_mem_nhds (show df c/2 < df c by change 0 < df c at hPos;linarith))
  have hWindow : {d : ℝ | d ∈ Set.Ioo 0 1 ∧ df c/2 < df d} ∈ 𝓝 c :=
    Filter.inter_mem (Ioo_mem_nhds hc.1 hc.2) hE
  obtain ⟨a0,b0,hc0,hSub0⟩ := mem_nhds_iff_exists_Ioo_subset.mp hWindow
  let a := (a0+c)/2
  let b := (c+b0)/2
  have hab : a < b := by dsimp only [a,b];linarith [hc0.1,hc0.2]
  have hSub : Set.Icc a b ⊆ {d : ℝ | d ∈ Set.Ioo 0 1 ∧ df c/2 < df d} := by
    intro d hd
    apply hSub0
    dsimp only [a,b] at hd
    constructor <;> linarith [hd.1,hd.2,hc0.1,hc0.2]
  refine ⟨a,b,df c/2,?_,hab,?_,by change 0 < df c at hPos;linarith,?_⟩
  · exact (hSub (Set.left_mem_Icc.mpr hab.le)).1.1
  · exact (hSub (Set.right_mem_Icc.mpr hab.le)).1.2
  · intro d hd
    exact (hSub hd).2.le

/-- Assume [the quantitative bound `a < b`](hyp:hab). Then [An explicit Mathlib C-infinity bump is compactly supported strictly inside any nonempty dose interval](goal).

The conclusion in notation is `∃ f, ContDiff ℝ (↑⊤) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo a b ∧ (∀ (d : ℝ), 0 ≤ f d) ∧ f ((a + b) / 2) = 1`. -/
lemma interior_bump (a b : ℝ) (hab : a < b) :
    ∃ f : ℝ → ℝ,ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Set.Ioo a b ∧ (∀ d,0 ≤ f d) ∧ f ((a+b)/2)=1 := by
  let c := (a+b)/2
  let F : ContDiffBump c := ⟨(b-a)/8,(b-a)/4,by linarith,by linarith⟩
  refine ⟨F,F.contDiff,F.hasCompactSupport,?_,fun d => F.nonneg,?_⟩
  · rw [F.tsupport_eq]
    intro d hd
    have hDist : |d-c| ≤ (b-a)/4 := by simpa only [Metric.mem_closedBall,Real.dist_eq,F] using hd
    have hh := abs_le.mp hDist
    dsimp only [c] at hh
    constructor <;> linarith [hh.1,hh.2]
  · exact F.one_of_mem_closedBall (by change dist c c ≤ F.rIn;simp only [dist_self];exact F.rIn_pos.le)


/-- With [strict positivity of `a`](hyp:ha); [the strict bound `a < b`](hyp:hab); [the strict bound `b < 1`](hyp:hb); [continuous differentiability to order `(↑⊤)` of `f`](hyp:hC); [compact support of `f`](hyp:hK); [inclusion of `tsupport f` in `Ioo a b`](hyp:hs); [the equality `f ((a + b) / 2) = 1`](hyp:hCenter), [The conclusion gives continuous differentiability to order `(↑⊤)` of `(deriv f)` and compact support of `(deriv f)` and inclusion of `Function.support (deriv f)` in `Ioo a b` and the equality `∫ (d : ℝ) in 0..1, deriv f d = 0` and existence of `c ∈ Ioo a b` such that strict positivity of `deriv f c`](goal). -/
lemma bump_derivative_data (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (f : ℝ → ℝ) (hC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hK : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioo a b) (hCenter : f ((a+b)/2)=1) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) ∧ HasCompactSupport (deriv f) ∧
    Function.support (deriv f) ⊆ Set.Ioo a b ∧ (∫ d in (0 : ℝ)..1,deriv f d)=0 ∧
    ∃ c ∈ Set.Ioo a b,0 < deriv f c := by
  have hDiff := (contDiff_infty_iff_deriv.mp hC).1
  have hDer := (contDiff_infty_iff_deriv.mp hC).2
  have h0 : f 0=0 := by
    by_contra hn
    have hmem := hs (subset_closure (Function.mem_support.mpr hn))
    linarith [hmem.1]
  have h1 : f 1=0 := by
    by_contra hn
    have hmem := hs (subset_closure (Function.mem_support.mpr hn))
    linarith [hmem.2]
  have hSupport : Function.support (deriv f) ⊆ Set.Ioo a b := support_deriv_subset.trans hs
  refine ⟨hDer,hK.deriv,hSupport,?_,?_⟩
  · rw [intervalIntegral.integral_deriv_eq_sub (fun d _ => hDiff d) (hDer.continuous.intervalIntegrable 0 1),h1,h0,sub_self]
  · have hcPos : (0 : ℝ) < (a+b)/2 := by linarith
    obtain ⟨c,hc,hSlope⟩ := exists_deriv_eq_slope f hcPos hC.continuous.continuousOn hDiff.differentiableOn
    have hPos : 0 < deriv f c := by rw [hSlope,hCenter,h0,sub_zero,sub_zero];exact div_pos zero_lt_one hcPos
    exact ⟨c,hSupport (Function.mem_support.mpr hPos.ne'),hPos⟩

/-- Assume [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [positivity `0 < a`](hyp:ha), and [the quantitative bound `b < 1`](hyp:hb), and [positivity `0 < ε`](hyp:hε), and [the quantified bounds and implications `∀ d ∈ Set.Icc a b,ε ≤ derivWithin ω (Set.Icc 0 1) d`](hyp:hW), and [continuity expressed by `Continuous f`](hyp:hf), and [the quantified bounds and implications `∀ d,0 ≤ f d`](hyp:hNonneg), and [membership or inclusion `Function.support f ⊆ Set.Ioo a b`](hyp:hs), and [the quantitative bound `∃ c,0 < f c`](hyp:hPos). Then [Any nonnegative continuous test supported in the positive derivative window has positive weighted integral when nonzero somewhere](goal).

The conclusion in notation is `0 < ∫ (d : ℝ) in 0..1, derivWithin ω (Set.Icc 0 1) d * f d`. -/
lemma positive_weighted_integral (ω : ℝ → ℝ) (hω : WadWeight ω)
    (a b ε : ℝ) (ha : 0 < a) (hb : b < 1) (hε : 0 < ε)
    (hW : ∀ d ∈ Set.Icc a b,ε ≤ derivWithin ω (Set.Icc 0 1) d)
    (f : ℝ → ℝ) (hf : Continuous f) (hNonneg : ∀ d,0 ≤ f d)
    (hs : Function.support f ⊆ Set.Ioo a b) (hPos : ∃ c,0 < f c) :
    0 < ∫ d in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) d*f d := by
  have hD := ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hω.1).2
  have hProd := hD.mul hf.continuousOn
  have hNN (d : ℝ) : 0 ≤ derivWithin ω (Set.Icc 0 1) d*f d := by
    by_cases hz : f d=0
    · rw [hz,mul_zero]
    · exact mul_nonneg ((hε.le).trans (hW d (Set.Ioo_subset_Icc_self (hs (Function.mem_support.mpr hz))))) (hNonneg d)
  have hSome : ∃ c ∈ Set.Icc (0 : ℝ) 1,0 < derivWithin ω (Set.Icc 0 1) c*f c := by
    obtain ⟨c,hc⟩ := hPos
    have hcin := hs (Function.mem_support.mpr hc.ne')
    refine ⟨c,⟨by linarith [hcin.1],by linarith [hcin.2]⟩,?_⟩
    exact mul_pos (hε.trans_le (hW c ⟨hcin.1.le,hcin.2.le⟩)) hc
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1) (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc 0 1)) hProd
    (fun d _ => hNN d) hSome
  simpa only [intervalIntegral.integral_zero,Pi.mul_apply] using h


/-- Assume [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω). Then [Original WAD weights admit the source C-infinity dose bump and mean-zero derivative with BOTH strictly positive signed integrals](goal).

In notation: `∃ a b ε f, 0 < a ∧ a < b ∧ b < 1 ∧ 0 < ε ∧ (∀ d ∈ Set.Icc a b, ε ≤ derivWithin ω (Set.Icc 0 1) d) ∧ ContDiff ℝ (↑⊤) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo a b ∧ (∀ (d : ℝ), 0 ≤ f d) ∧ f ((a + b) / 2) = 1 ∧ ContDiff ℝ (↑⊤) (deriv f) ∧ HasCompactSupport (deriv f) ∧ Function.support (deriv f) ⊆ Set.Ioo a b ∧ ∫ (d : ℝ) in 0..1, deriv f d = 0 ∧ (∃ c ∈ Set.Ioo a b, 0 < deriv f c) ∧ 0 < ∫ (d : ℝ) in 0..1, derivWithin ω (Set.Icc 0 1) d * deriv f d ^ 2 ∧ 0 < ∫ (d : ℝ) in 0..1, derivWithin ω (Set.Icc 0 1) d * f d`. -/
lemma dose_witness (ω : ℝ → ℝ) (hω : WadWeight ω) :
    ∃ a b ε : ℝ,∃ f : ℝ → ℝ,
      0 < a ∧ a < b ∧ b < 1 ∧ 0 < ε ∧
      (∀ d ∈ Set.Icc a b,ε ≤ derivWithin ω (Set.Icc 0 1) d) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Set.Ioo a b ∧ (∀ d,0 ≤ f d) ∧ f ((a+b)/2)=1 ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) ∧ HasCompactSupport (deriv f) ∧
      Function.support (deriv f) ⊆ Set.Ioo a b ∧ (∫ d in (0 : ℝ)..1,deriv f d)=0 ∧
      (∃ c ∈ Set.Ioo a b,0 < deriv f c) ∧
      (0 < ∫ d in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) d*(deriv f d)^2) ∧
      0 < ∫ d in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) d*f d := by
  obtain ⟨a,b,ε,ha,hab,hb,hε,hW⟩ := positive_derivative_window ω hω
  obtain ⟨f,hC,hK,hs,hNN,hCenter⟩ := interior_bump a b hab
  obtain ⟨hDer,hKDer,hSDer,hMean,hDerPos⟩ := bump_derivative_data a b ha hab hb f hC hK hs hCenter
  refine ⟨a,b,ε,f,ha,hab,hb,hε,hW,hC,hK,hs,hNN,hCenter,hDer,hKDer,hSDer,hMean,hDerPos,?_,?_⟩
  · apply positive_weighted_integral ω hω a b ε ha hb hε hW (fun d => (deriv f d)^2)
      (hDer.continuous.pow 2) (fun d => sq_nonneg _)
    · intro d hd
      have hn : deriv f d ≠ 0 := by
        intro hz
        exact (Function.mem_support.mp hd) (by rw [hz];norm_num)
      exact hSDer (Function.mem_support.mpr hn)
    · obtain ⟨c,_,hc⟩ := hDerPos
      exact ⟨c,sq_pos_of_pos hc⟩
  · apply positive_weighted_integral ω hω a b ε ha hb hε hW f hC.continuous hNN
    · exact fun d hd => hs (subset_closure hd)
    · exact ⟨(a+b)/2,by rw [hCenter];norm_num⟩


/-- Assume [`f` is C`((⊤ : ℕ∞) : WithTop ℕ∞)` over `ℝ`](hyp:hC); [`f` has compact support](hyp:hK). Then [Compact C-infinity dose bumps and their first two derivatives have one finite positive global bound](goal). -/
lemma bump_uniform_bounds (f : ℝ → ℝ) (hC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hK : HasCompactSupport f) :
    ∃ B : ℝ,0 < B ∧ ∀ d,|f d| ≤ B ∧ |deriv f d| ≤ B ∧ |deriv (deriv f) d| ≤ B := by
  have hD := (contDiff_infty_iff_deriv.mp hC).2
  have hDD := (contDiff_infty_iff_deriv.mp hD).2
  obtain ⟨C0,h0⟩ := hK.exists_bound_of_continuous hC.continuous
  obtain ⟨C1,h1⟩ := hK.deriv.exists_bound_of_continuous hD.continuous
  obtain ⟨C2,h2⟩ := hK.deriv.deriv.exists_bound_of_continuous hDD.continuous
  refine ⟨1+|C0|+|C1|+|C2|,by positivity,?_⟩
  intro d
  have hb0 : |f d| ≤ C0 := by simpa only [Real.norm_eq_abs] using h0 d
  have hb1 : |deriv f d| ≤ C1 := by simpa only [Real.norm_eq_abs] using h1 d
  have hb2 : |deriv (deriv f) d| ≤ C2 := by simpa only [Real.norm_eq_abs] using h2 d
  exact ⟨by linarith [le_abs_self C0,abs_nonneg C1,abs_nonneg C2],
    by linarith [le_abs_self C1,abs_nonneg C0,abs_nonneg C2],
    by linarith [le_abs_self C2,abs_nonneg C0,abs_nonneg C1]⟩

end Papers.GeneralFunctional.WadWeightWindowDraft

namespace Papers.GeneralFunctional.WadActualCurvatureDraft
open WadNormalizedSelectorDraft WadNormalizedAdmissibilityDraft WadRawGeometryDraft
open WadDoseDirectionRegularityDraft WadTupleFeasibilityDraft

/-- With [strict positivity of `r`](hyp:hr); [strict positivity of `K`](hyp:hK); [strict positivity of `ct`](hyp:hct); [the bound `ct ≤ r / (4 * K)`](hyp:hCap); [for almost every `o` under `continuousReference μX`, the bound `|d.1 o| ≤ K`](hyp:hdJ); [for almost every `o` under `continuousReference μX`, the bound `|e.1 o| ≤ K`](hyp:heJ); [for almost every `z` under `μX.prod intervalReference`, the bound `|d.2 z| ≤ K`](hyp:hdT); [for almost every `z` under `μX.prod intervalReference`, the bound `|e.2 z| ≤ K`](hyp:heT); [actual probability-law pairs realizing the signed affine sums and admissible literal two-direction density presentations throughout the specified closed rectangle for `μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q d e ct ct`](hyp:hRect), [The conclusion gives a positive presented rectangle whose two density distances remain within the anchor neighborhood for `μX intervalReference Measure.count (wadSliceClass l u Cd) model p q r P Q p q d e`](goal). -/
lemma regular_rectangle_from_presented {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (l u Cd r K ct : ℝ) (hr : 0 < r) (hK : 0 < K) (hct : 0 < ct) (hCap : ct ≤ r/(4*K))
    (d e : RawDirection (X × ℝ) Bool)
    (hdJ : ∀ᵐ o ∂continuousReference μX,|d.1 o| ≤ K) (heJ : ∀ᵐ o ∂continuousReference μX,|e.1 o| ≤ K)
    (hdT : ∀ᵐ z ∂μX.prod intervalReference,|d.2 z| ≤ K) (heT : ∀ᵐ z ∂μX.prod intervalReference,|e.2 z| ≤ K)
    (hRect : PresentedRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q d e ct ct) :
    RegularRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model p q r P Q p q d e := by
  refine ⟨ct,ct,hct,hct,hRect,?_⟩
  intro s t hs ht
  exact ⟨two_parameter_distance _ p d.1 e.1 r K hr hK hdJ heJ s t (hs.trans hCap) (ht.trans hCap),
    two_parameter_distance _ q d.2 e.2 r K hr hK hdT heT s t (hs.trans hCap) (ht.trans hCap)⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat`](hyp:hq), and [positivity `0 < r`](hyp:hr), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [measurability of the set `G`](hyp:hGM), and [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ G`](hyp:hG), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchor), and [the order of continuous differentiability specified by `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b`](hyp:hbC), and [membership or inclusion `tsupport b ⊆ Set.Ioo (0 : ℝ) 1`](hyp:hbSupp), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B`](hyp:hBB), and [the identity `(∫ v in (0 : ℝ)..1,deriv b v)=0`](hyp:hMean). Then [The anchor is a regular base of the normalized WAD model, every member of the three-element tuple of proportional and mean directions is local, and every ordered pair of tuple members admits a regular rectangle](goal).

The conclusion in notation is `have d0 := WadRawGeometryDraft.proportionalDoseDirection G (deriv b) phat; have d1 := WadRawGeometryDraft.meanDoseDirection G (deriv b) phat; have dc := WadRawGeometryDraft.meanDoseDirection G b phat; have T := {d0, d1, dc}; have model := WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r; have nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX); have nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference); RegularBase μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat r Phat (trainingMarginal Phat) phat qhat ∧ (∀ d ∈ T, LocalDirection μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat nG nK r Phat (trainingMarginal Phat) phat qhat d) ∧ ∀ d ∈ T, ∀ e ∈ T, RegularRectangle μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat r Phat (trainingMarginal Phat) phat qhat d e`. -/
lemma tuple_regular_domains {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat)
    (l u r Cd : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω b : ℝ → ℝ) (hbC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (hbSupp : tsupport b ⊆ Set.Ioo (0 : ℝ) 1)
    (B : ℝ) (hB : 0 ≤ B) (hBB : ∀ v,|b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B)
    (hMean : (∫ v in (0 : ℝ)..1,deriv b v)=0) :
    let d0 := proportionalDoseDirection G (deriv b) phat
    let d1 := meanDoseDirection G (deriv b) phat
    let dc := meanDoseDirection G b phat
    let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1,dc}
    let model := normalizedModel μX l u Cd G Phat phat r
    let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
    let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
    RegularBase μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat r
      Phat (trainingMarginal Phat) phat qhat ∧
    (∀ d ∈ T,LocalDirection μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat nG nK r
      Phat (trainingMarginal Phat) phat qhat d) ∧
    ∀ d ∈ T,∀ e ∈ T,RegularRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat r
      Phat (trainingMarginal Phat) phat qhat d e := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let d0 := proportionalDoseDirection G (deriv b) phat
  let d1 := meanDoseDirection G (deriv b) phat
  let dc := meanDoseDirection G b phat
  let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1,dc}
  let model := normalizedModel μX l u Cd G Phat phat r
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
  let K := 1+B+B*(1+6*|Cd|/l)+4*B*(|u|+|Cd|)
  obtain ⟨ct0,hct0,_hInv,hRects,_hTwoStep,_hZ1,_hMod,_hJV,_hMain⟩ :=
    tuple_rectangles μX Phat phat qhat hp hq l u r Cd hr hb hd G hGM hG hAnchor ω b hbC hbSupp B hB hBB hMean
  have hPhiC := (contDiff_infty_iff_deriv.mp hbC).2
  have hPhiSupp : Function.support (deriv b) ⊆ Set.Icc (0 : ℝ) 1 := support_deriv_subset.trans (hbSupp.trans Set.Ioo_subset_Icc_self)
  have hbSupport : Function.support b ⊆ Set.Icc (0 : ℝ) 1 := fun v hv => Set.Ioo_subset_Icc_self (hbSupp (subset_closure hv))
  have hpB := anchor_reference_bound μX phat l u hb
  obtain ⟨hF0,hF1⟩ := directions_finite μX G hGM (deriv b) hPhiC.continuous.measurable phat hp.1 l u Cd B hb.1 hB
    (fun v => (hBB v).2.1) hPhiSupp hAnchor hpB
  have hFc := (directions_finite μX G hGM b hbC.continuous.measurable phat hp.1 l u Cd B hb.1 hB
    (fun v => (hBB v).1) hbSupport hAnchor hpB).2
  have hFAll : ∀ d ∈ T,FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) nG nK d := by
    intro d hdT
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hdT
    rcases hdT with rfl | rfl | rfl
    · exact hF0
    · exact hF1
    · exact hFc
  have hDose := bump_tuple_dose_data G phat b hbC l u Cd B hb.1 hB hBB hAnchor
  have hK : 0 < K := hDose.1
  let ct := min ct0 (r/(4*K))
  have hct : 0 < ct := lt_min hct0 (by positivity)
  have hTargets := target_component_bounds G phat (deriv b) b l u Cd B hb.1 hB (fun v => (hBB v).2.1) hPhiSupp hAnchor
  have hDoseAE := ((Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).comp
    (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := (Measure.count : Measure Bool)))).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ v ∂intervalReference,v ∈ Set.Icc (0 : ℝ) 1)
  have hJB : ∀ d ∈ T,∀ᵐ o ∂continuousReference μX,|d.1 o| ≤ K := by
    intro d hdT
    have hOne : modulateRaw (fun _ : X => (1 : ℝ)) d=d := by apply Prod.ext <;> funext z <;> simp only [modulateRaw,one_mul]
    have hDOne := hDose.2 d hdT (fun _ => 1) 1 (fun _ => by norm_num)
    rw [hOne] at hDOne
    simp only [abs_one,one_mul] at hDOne
    exact hDoseAE.mono fun o ho => ((hDOne o.1.1 o.2).2 o.1.2 ho).1
  have hTB : ∀ d ∈ T,∀ᵐ z ∂μX.prod intervalReference,|d.2 z| ≤ K := fun d hdT => ae_of_all _ (hTargets.2 d hdT)
  have hRegular : ∀ d ∈ T,∀ e ∈ T,RegularRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat r
      Phat (trainingMarginal Phat) phat qhat d e := by
    intro d hdT e heT
    have hOne (a : RawDirection (X × ℝ) Bool) : modulateRaw (fun _ : X => (1 : ℝ)) a=a := by
      apply Prod.ext <;> funext z <;> simp only [modulateRaw,one_mul]
    have hR := hRects d hdT e heT (fun _ => 1) measurable_const (fun _ => by norm_num)
    rw [hOne d,hOne e] at hR
    have hSmall : PresentedRectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
        Phat (trainingMarginal Phat) phat qhat d e ct ct := by
      intro s t hs ht
      exact hR s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
    exact regular_rectangle_from_presented μX Phat (trainingMarginal Phat) phat qhat model l u Cd r K ct hr hK hct
      (min_le_right _ _) d e (hJB d hdT) (hJB e heT) (hTB d hdT) (hTB e heT) hSmall
  have hLocal : ∀ d ∈ T,LocalDirection μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model phat qhat nG nK r
      Phat (trainingMarginal Phat) phat qhat d := by
    intro d hdT
    exact (Case1GapComponents.regular_rectangle_local_directions μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd)
      model Phat (trainingMarginal Phat) phat phat qhat qhat nG nK d d r (hFAll d hdT) (hFAll d hdT) (hRegular d hdT d hdT)).1
  have hD0 := hLocal d0 (by simp [T])
  obtain ⟨a,ha,hSegment⟩ := hD0.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μX intervalReference (Measure.count : Measure Bool)
    (wadSliceClass l u Cd) model Phat (trainingMarginal Phat) phat phat qhat qhat d0 r a ha.le hSegment
  exact ⟨hBase,hLocal,hRegular⟩


/-- Assume [`l` is positive](hyp:hl); [`Function.support φ` is contained in `Set.Icc (0 : ℝ) 1`](hyp:hSupp); [for every `x ∈ G`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSlice); [`(∫ v in (0 : ℝ)..1,φ v)` equals `0`](hyp:hMean). Then [Each of the three specified WAD directions has zero target-density mass at every covariate](goal). -/
lemma direction_target_masses {X : Type*} (G : Set X) (φ b : ℝ → ℝ) (p : (X × ℝ) × Bool → ℝ)
    (l u Cd : ℝ) (hl : 0 < l) (hSupp : Function.support φ ⊆ Set.Icc (0 : ℝ) 1)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (hMean : (∫ v in (0 : ℝ)..1,φ v)=0) :
    (∀ x,WadTargetCoefficientComponents.targetMass (proportionalDoseDirection G φ p).2 x=0) ∧
    (∀ x,WadTargetCoefficientComponents.targetMass (meanDoseDirection G φ p).2 x=0) ∧
    ∀ x,WadTargetCoefficientComponents.targetMass (meanDoseDirection G b p).2 x=0 := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [proportional_target G φ p l u Cd hl hSupp hSlice]
    unfold WadTargetCoefficientComponents.targetMass
    by_cases hx : x ∈ G
    · simp only [maskedDose,if_pos hx]
      rw [← WadCoefficientComponents.interval_integral_reference,hMean]
    · simp only [maskedDose,if_neg hx,integral_zero]
  · intro x
    change (∫ _v : ℝ,(0 : ℝ) ∂intervalReference)=0
    exact integral_zero _ _
  · intro x
    change (∫ _v : ℝ,(0 : ℝ) ∂intervalReference)=0
    exact integral_zero _ _

/-- [The physical WAD mixed target integrand is symmetric in its two directions](goal). -/
lemma mixed_integrand_symmetric {X : Type*} (ω : ℝ → ℝ) (p : (X × ℝ) × Bool → ℝ)
    (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool) (z : X × ℝ) :
    WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d e z=
      WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q e d z := by
  unfold WadHessianIntegralComponents.wadTargetMixedIntegrand
  ring

/-- Assume [positivity of `l`](hyp:hl); [the set inclusion `Function.support φ ⊆ Set.Icc 0 1`](hyp:hSupp); [the quantified membership requirements `∀ x ∈ G, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice); [the equality `∫ (v : ℝ) in 0..1, φ v = 0`](hyp:hMean). Then [Both ordered physical mixed integrands simplify to the SAME signed expression only after both target-direction masses vanish](goal).

In notation: `have d0 := WadRawGeometryDraft.proportionalDoseDirection G φ p; have d1 := WadRawGeometryDraft.meanDoseDirection G φ p; have F := derivWithin ω (Set.Icc 0 1) z.2 * WadTargetCoefficientComponents.targetMass q z.1 * WadRawGeometryDraft.maskedDose G φ z ^ 2 / (p (z, false) + p (z, true)); WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d0 d1 z = F ∧ WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d1 d0 z = F`. -/
lemma source_mixed_integrand {X : Type*} (G : Set X) (φ ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (l u Cd : ℝ) (hl : 0 < l)
    (hSupp : Function.support φ ⊆ Set.Icc (0 : ℝ) 1)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (hMean : (∫ v in (0 : ℝ)..1,φ v)=0) (z : X × ℝ) :
    let d0 := proportionalDoseDirection G φ p
    let d1 := meanDoseDirection G φ p
    let F := derivWithin ω (Set.Icc 0 1) z.2*WadTargetCoefficientComponents.targetMass q z.1*
      (maskedDose G φ z)^2/(p (z,false)+p (z,true))
    WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d0 d1 z=F ∧
    WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d1 d0 z=F := by
  let d0 := proportionalDoseDirection G φ p
  let d1 := meanDoseDirection G φ p
  let m := p (z,false)+p (z,true)
  obtain ⟨hM0,hM1,_⟩ := direction_target_masses G φ φ p l u Cd hl hSupp hSlice hMean
  have hD0 : WadCoefficientComponents.denominatorMap d0 z=maskedDose G φ z := by
    change doseAmplitude G φ p z*p (z,false)+doseAmplitude G φ p z*p (z,true)=maskedDose G φ z
    rw [← mul_add]
    exact congrFun (proportional_target G φ p l u Cd hl hSupp hSlice) z
  have hD1 : WadCoefficientComponents.denominatorMap d1 z=0 := by
    change (-1)*maskedDose G φ z*(p (z,false)+p (z,true))+(1 : ℝ)*maskedDose G φ z*(p (z,false)+p (z,true))=0
    ring
  have hN1 : WadCoefficientComponents.gammaNumerator d1 z=maskedDose G φ z*m := by
    change (1 : ℝ)*maskedDose G φ z*(p (z,false)+p (z,true))=maskedDose G φ z*m
    rw [one_mul]
  have hBaseD : WadCoefficientComponents.denominatorMap (p,q) z=m := rfl
  have hMass0 : WadTargetCoefficientComponents.targetMass d0.2 z.1=0 := hM0 z.1
  have hMass1 : WadTargetCoefficientComponents.targetMass d1.2 z.1=0 := hM1 z.1
  have hF : WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d0 d1 z=
      derivWithin ω (Set.Icc 0 1) z.2*WadTargetCoefficientComponents.targetMass q z.1*(maskedDose G φ z)^2/m := by
    simp only [WadHessianIntegralComponents.wadTargetMixedIntegrand,hMass0,hMass1,hD0,hD1,hN1,hBaseD,
      mul_zero,zero_mul,zero_add,sub_zero,zero_sub]
    by_cases hm : m=0
    · simp [hm]
    · field_simp [hm]
  exact ⟨hF,(mixed_integrand_symmetric ω p q d1 d0 z).trans hF⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat`](hyp:hq), and [positivity `0 < r`](hyp:hr), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [measurability of the set `G`](hyp:hGM), and [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ G`](hyp:hG), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchor), and [the order of continuous differentiability specified by `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b`](hyp:hbC), and [membership or inclusion `tsupport b ⊆ Set.Ioo (0 : ℝ) 1`](hyp:hbSupp), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B`](hyp:hBB), and [the identity `(∫ v in (0 : ℝ)..1,deriv b v)=0`](hyp:hMean), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω). Then [For every ordered pair in the specified three-direction WAD tuple, the actual mixed target integrand is integrable and its integral equals the actual mixed target derivative; for each tuple member, the actual first target derivative equals the covariate integral of its first target-slice derivative](goal).

The conclusion in notation is `have d0 := WadRawGeometryDraft.proportionalDoseDirection G (deriv b) phat; have d1 := WadRawGeometryDraft.meanDoseDirection G (deriv b) phat; have dc := WadRawGeometryDraft.meanDoseDirection G b phat; have T := {d0, d1, dc}; have χ := fun P _Q => Definitions.WadTarget μX P ω; (∀ d ∈ T, ∀ e ∈ T, Integrable (WadHessianIntegralComponents.wadTargetMixedIntegrand ω phat qhat d e) (μX.prod intervalReference) ∧ targetSecondRaw μX intervalReference Measure.count Phat (trainingMarginal Phat) χ d e = ∫ (z : X × ℝ), WadHessianIntegralComponents.wadTargetMixedIntegrand ω phat qhat d e z ∂μX.prod intervalReference) ∧ ∀ d ∈ T, targetFirstRaw μX intervalReference Measure.count Phat (trainingMarginal Phat) χ d = ∫ (x : X), sliceTargetFirst (WadPhysicalSliceComponents.wadTargetSlice ω) phat qhat d x ∂μX`. -/
lemma actual_statistical_derivative_integrals {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat)
    (l u r Cd : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω b : ℝ → ℝ) (hbC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (hbSupp : tsupport b ⊆ Set.Ioo (0 : ℝ) 1)
    (B : ℝ) (hB : 0 ≤ B) (hBB : ∀ v,|b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B)
    (hMean : (∫ v in (0 : ℝ)..1,deriv b v)=0) (hω : WadWeight ω) :
    let d0 := proportionalDoseDirection G (deriv b) phat
    let d1 := meanDoseDirection G (deriv b) phat
    let dc := meanDoseDirection G b phat
    let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1,dc}
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    (∀ d ∈ T,∀ e ∈ T,
      Integrable (WadHessianIntegralComponents.wadTargetMixedIntegrand ω phat qhat d e) (μX.prod intervalReference) ∧
      targetSecondRaw μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ d e=
        ∫ z,WadHessianIntegralComponents.wadTargetMixedIntegrand ω phat qhat d e z ∂μX.prod intervalReference) ∧
    ∀ d ∈ T,targetFirstRaw μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ d=
      ∫ x,sliceTargetFirst (WadPhysicalSliceComponents.wadTargetSlice ω) phat qhat d x ∂μX := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let : SigmaFinite (continuousReference μX) := by unfold continuousReference;infer_instance
  let d0 := proportionalDoseDirection G (deriv b) phat
  let d1 := meanDoseDirection G (deriv b) phat
  let dc := meanDoseDirection G b phat
  let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1,dc}
  let model := normalizedModel μX l u Cd G Phat phat r
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (normalizedSelector μX l u Cd G Phat phat P)
  let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  have hNG : IsDirectionNorm (continuousReference μX) nG := ReferenceDirectionNormComponents.gauge_isDirectionNorm _
  have hNK : IsDirectionNorm (μX.prod intervalReference) nK := ReferenceDirectionNormComponents.gauge_isDirectionNorm _
  obtain ⟨hBase,hLocal,hRegular⟩ := tuple_regular_domains μX Phat phat qhat hp hq l u r Cd hr hb hd G hGM hG hAnchor ω b hbC hbSupp B hB hBB hMean
  have hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1 := by intro PQ hPQ;exact hPQ.2
  have hTarget := WadNormalizedAdmissibilityDraft.target_representation μX l u Cd hb.1 G Phat phat hp r ω hω
  have hRep : Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
      (wadLinearMap ω) γ (WadPhysicalSliceComponents.wadTargetSlice ω) := hTarget.1
  have hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=Definitions.CsTargetFunctional (wadLinearMap ω) γ PQ.1 PQ.2 := hTarget.2
  have hDom := WadTargetRegularityComponents.slice_differentiation_under_integral μX l u Cd hb.1 ω hω model phat qhat nG nK hNG hNK r hNoShift
  constructor
  · intro d hdT e heT
    have hI := WadHessianIntegralComponents.target_second_integral μX l u Cd hb.1 ω hω model hNoShift phat qhat nG nK hNG hNK r γ hRep
      Phat (trainingMarginal Phat) phat qhat hBase d e (hLocal d hdT) (hLocal e heT) (hRegular d hdT e heT)
    have hAct := DsTargetHessianComponents.target_second_congr_on_rectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
      phat qhat r χ (Definitions.CsTargetFunctional (wadLinearMap ω) γ) hEq Phat (trainingMarginal Phat) phat qhat d e (hRegular d hdT e heT)
    exact ⟨hI.1,hAct.trans hI.2⟩
  · intro d hdT
    have hI := Case1GapComponents.target_first_as_slice_integral μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
      phat qhat nG nK r (wadLinearMap ω) γ (WadPhysicalSliceComponents.wadTargetSlice ω) hRep hDom
      Phat (trainingMarginal Phat) phat qhat d d hBase (hLocal d hdT) (hLocal d hdT) (hRegular d hdT d hdT)
    have hAct := DsMainDirectionComponents.target_first_congr_on_rectangle μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
      phat qhat r χ (Definitions.CsTargetFunctional (wadLinearMap ω) γ) hEq Phat (trainingMarginal Phat) phat qhat d d (hRegular d hdT d hdT)
    exact hAct.trans hI


/-- Assume [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ G`](hyp:hG), and [positivity `0 < l`](hyp:hl), and [positivity `0 < u`](hyp:hu), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice), and [the almost-everywhere bounds `∀ᵐ x ∂μX,l ≤ WadTargetCoefficientComponents.targetMass q x`](hyp:hMass), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [continuity expressed by `Continuous φ`](hyp:hφ), and [the quantified bounds and implications `∀ v ∈ Set.Icc (0 : ℝ) 1,0 ≤ derivWithin ω (Set.Icc 0 1) v*(φ v)^2`](hyp:hNN), and [positivity `0 < ∫ v in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) v*(φ v)^2`](hyp:hDosePos), and [integrability expressed by `Integrable (fun z : X × ℝ => derivWithin ω (Set.Icc 0 1) z.2*WadTargetCoefficientComponents.targetMass q z.1* (maskedDose G φ z)^2/(p (z,false)+p (z,true))) (μX.prod intervalReference)`](hyp:hI). Then [The physical target mass remains in the integrand;its positive lower bound and the dose-marginal upper bound transfer the signed dose moment to positive mixed curvature](goal).

The conclusion in notation is `0 < ∫ (z : X × ℝ), derivWithin ω (Set.Icc 0 1) z.2 * WadTargetCoefficientComponents.targetMass q z.1 * WadRawGeometryDraft.maskedDose G φ z ^ 2 / (p (z, false) + p (z, true)) ∂μX.prod intervalReference`. -/
lemma positive_physical_mixed_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (G : Set X) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (l u Cd : ℝ) (hl : 0 < l) (hu : 0 < u)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (hMass : ∀ᵐ x ∂μX,l ≤ WadTargetCoefficientComponents.targetMass q x)
    (ω φ : ℝ → ℝ) (hω : WadWeight ω) (hφ : Continuous φ)
    (hNN : ∀ v ∈ Set.Icc (0 : ℝ) 1,0 ≤ derivWithin ω (Set.Icc 0 1) v*(φ v)^2)
    (hDosePos : 0 < ∫ v in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) v*(φ v)^2)
    (hI : Integrable (fun z : X × ℝ => derivWithin ω (Set.Icc 0 1) z.2*WadTargetCoefficientComponents.targetMass q z.1*
      (maskedDose G φ z)^2/(p (z,false)+p (z,true))) (μX.prod intervalReference)) :
    0 < ∫ z : X × ℝ,derivWithin ω (Set.Icc 0 1) z.2*WadTargetCoefficientComponents.targetMass q z.1*
      (maskedDose G φ z)^2/(p (z,false)+p (z,true)) ∂μX.prod intervalReference := by
  classical
  let : IsProbabilityMeasure intervalReference := ⟨by simp [intervalReference,Real.volume_Icc]⟩
  let w : ℝ → ℝ := fun v => derivWithin ω (Set.Icc 0 1) v*(φ v)^2
  let C := l/(4*u)
  have hC : 0 < C := by dsimp only [C];positivity
  have hWCont : ContinuousOn w (Set.Icc (0 : ℝ) 1) :=
    ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hω.1).2.mul (hφ.pow 2).continuousOn
  have hWI : Integrable w intervalReference := hWCont.integrableOn_Icc
  have hCompI := hWI.comp_snd μX
  have hLowI := hCompI.const_mul C
  have hGX := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hG
  have hMX := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hMass
  have hDose := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ v ∂intervalReference,v ∈ Set.Icc (0 : ℝ) 1)
  have hLower : ∀ᵐ z ∂μX.prod intervalReference,C*w z.2 ≤
      derivWithin ω (Set.Icc 0 1) z.2*WadTargetCoefficientComponents.targetMass q z.1*(maskedDose G φ z)^2/(p (z,false)+p (z,true)) := by
    filter_upwards [hGX,hMX,hDose] with z hx hm hd
    have hMarg := WadSliceComponents.slice_marginal_bounds _ l u Cd (hSlice z.1 hx) z.2 hd
    have hMP : 0 < p (z,false)+p (z,true) := hl.trans_le hMarg.1
    have hRatio : C ≤ WadTargetCoefficientComponents.targetMass q z.1/(p (z,false)+p (z,true)) := by
      apply (le_div_iff₀ hMP).mpr
      calc
        C*(p (z,false)+p (z,true)) ≤ C*(4*u) := mul_le_mul_of_nonneg_left hMarg.2 hC.le
        _ = l := by dsimp only [C];field_simp
        _ ≤ WadTargetCoefficientComponents.targetMass q z.1 := hm
    have hMul := mul_le_mul_of_nonneg_right hRatio (hNN z.2 hd)
    simp only [maskedDose,if_pos hx]
    dsimp only [w] at hMul ⊢
    exact hMul.trans_eq (by ring)
  have hMono := integral_mono_ae hLowI hI hLower
  have hBaseIntegral : (∫ z : X × ℝ,C*w z.2 ∂μX.prod intervalReference)=C*(∫ v,w v ∂intervalReference) := by
    rw [integral_const_mul,integral_prod _ hCompI]
    simp
  have hWPos : 0 < ∫ v,w v ∂intervalReference := by
    rw [← WadCoefficientComponents.interval_integral_reference]
    exact hDosePos
  calc
    0 < C*(∫ v,w v ∂intervalReference) := mul_pos hC hWPos
    _ = ∫ z : X × ℝ,C*w z.2 ∂μX.prod intervalReference := hBaseIntegral.symm
    _ ≤ _ := hMono

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat`)](hyp:hq); [positivity of `r`](hyp:hr); [the WAD anchor density lower and upper bounds (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd); [measurability of the set (`MeasurableSet G`)](hyp:hGM); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, x ∈ G`](hyp:hG); [the quantified membership requirements `∀ x ∈ G, (fun dy => phat ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchor); [continuous differentiability to the indicated order (`ContDiff ℝ (↑⊤) b`)](hyp:hbC); [the set inclusion `tsupport b ⊆ Set.Ioo 0 1`](hyp:hbSupp); [nonnegativity of `B`](hyp:hB); [the quantified bounds `∀ (v : ℝ), |b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B`](hyp:hBB); [the equality `∫ (v : ℝ) in 0..1, deriv b v = 0`](hyp:hMean); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [the quantified bounds `∀ v ∈ Set.Icc 0 1, 0 ≤ derivWithin ω (Set.Icc 0 1) v * deriv b v ^ 2`](hyp:hNN); [positivity of `∫ (v : ℝ) in 0..1, derivWithin ω (Set.Icc 0 1) v * deriv b v ^ 2`](hyp:hDosePos). Then [Both actual WAD target mixed curvatures are strictly positive and therefore satisfy the required nonzero mixed-curvature predicate](goal).

In notation: `have d0 := WadRawGeometryDraft.proportionalDoseDirection G (deriv b) phat; have d1 := WadRawGeometryDraft.meanDoseDirection G (deriv b) phat; have χ := fun P _Q => Definitions.WadTarget μX P ω; 0 < targetSecondRaw μX intervalReference Measure.count Phat (trainingMarginal Phat) χ d0 d1 ∧ 0 < targetSecondRaw μX intervalReference Measure.count Phat (trainingMarginal Phat) χ d1 d0 ∧ Assumptions.MixedCurvatureNonzero μX intervalReference Measure.count Phat (trainingMarginal Phat) χ d0 d1 d1 d0`. -/
lemma actual_mixed_curvatures_positive {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat)
    (l u r Cd : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω b : ℝ → ℝ) (hbC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (hbSupp : tsupport b ⊆ Set.Ioo (0 : ℝ) 1)
    (B : ℝ) (hB : 0 ≤ B) (hBB : ∀ v,|b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B)
    (hMean : (∫ v in (0 : ℝ)..1,deriv b v)=0) (hω : WadWeight ω)
    (hNN : ∀ v ∈ Set.Icc (0 : ℝ) 1,0 ≤ derivWithin ω (Set.Icc 0 1) v*(deriv b v)^2)
    (hDosePos : 0 < ∫ v in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) v*(deriv b v)^2) :
    let d0 := proportionalDoseDirection G (deriv b) phat
    let d1 := meanDoseDirection G (deriv b) phat
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    (0 < targetSecondRaw μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ d0 d1) ∧
    (0 < targetSecondRaw μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ d1 d0) ∧
    Assumptions.MixedCurvatureNonzero μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ d0 d1 d1 d0 := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let d0 := proportionalDoseDirection G (deriv b) phat
  let d1 := meanDoseDirection G (deriv b) phat
  let dc := meanDoseDirection G b phat
  let T : Set (RawDirection (X × ℝ) Bool) := {d0,d1,dc}
  let model := normalizedModel μX l u Cd G Phat phat r
  let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  let F : X × ℝ → ℝ := fun z => derivWithin ω (Set.Icc 0 1) z.2*WadTargetCoefficientComponents.targetMass qhat z.1*
    (maskedDose G (deriv b) z)^2/(phat (z,false)+phat (z,true))
  have hActual := actual_statistical_derivative_integrals μX Phat phat qhat hp hq l u r Cd hr hb hd G hGM hG hAnchor ω b hbC hbSupp B hB hBB hMean hω
  have hPhiC := (contDiff_infty_iff_deriv.mp hbC).2
  have hSupp : Function.support (deriv b) ⊆ Set.Icc (0 : ℝ) 1 := support_deriv_subset.trans (hbSupp.trans Set.Ioo_subset_Icc_self)
  have hExpr (z : X × ℝ) := source_mixed_integrand G (deriv b) ω phat qhat l u Cd hb.1 hSupp hAnchor hMean z
  have h01 := hActual.1 d0 (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inl rfl)
    d1 (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inr (Or.inl rfl))
  have h10 := hActual.1 d1 (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inr (Or.inl rfl))
    d0 (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inl rfl)
  have hFI : Integrable F (μX.prod intervalReference) := h01.1.congr (ae_of_all _ fun z => (hExpr z).1)
  obtain ⟨hBase,_⟩ := tuple_regular_domains μX Phat phat qhat hp hq l u r Cd hr hb hd G hGM hG hAnchor ω b hbC hbSupp B hB hBB hMean
  have hMass := WadTargetCoefficientComponents.target_mass_bounds μX l u Cd model Phat (trainingMarginal Phat) phat qhat hBase.1 rfl
  have hPos : 0 < ∫ z,F z ∂μX.prod intervalReference := positive_physical_mixed_integral μX G hG phat qhat l u Cd hb.1
    hb.2.1 hAnchor (hMass.mono fun _ hx => hx.1) ω (deriv b) hω hPhiC.continuous hNN hDosePos hFI
  have hEq01 : targetSecondRaw μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ d0 d1=
      ∫ z,F z ∂μX.prod intervalReference := h01.2.trans (integral_congr_ae (ae_of_all _ fun z => (hExpr z).1))
  have hEq10 : targetSecondRaw μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ d1 d0=
      ∫ z,F z ∂μX.prod intervalReference := h10.2.trans (integral_congr_ae (ae_of_all _ fun z => (hExpr z).2))
  have hP01 : 0 < targetSecondRaw μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ d0 d1 := by rw [hEq01];exact hPos
  have hP10 : 0 < targetSecondRaw μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ d1 d0 := by rw [hEq10];exact hPos
  exact ⟨hP01,hP10,hP01.ne',hP10.ne'⟩


/-- Assume [`ε` is positive](hyp:hε); [for every `v ∈ Set.Icc a b`, `ε` is at most `derivWithin ω (Set.Icc 0 1) v`](hyp:hW); [`Function.support φ` is contained in `Set.Ioo a b`](hyp:hSupp). Then [The weight derivative times the squared profile is nonnegative](goal). -/
lemma signed_square_nonnegative (ω φ : ℝ → ℝ) (a b ε : ℝ) (hε : 0 < ε)
    (hW : ∀ v ∈ Set.Icc a b,ε ≤ derivWithin ω (Set.Icc 0 1) v)
    (hSupp : Function.support φ ⊆ Set.Ioo a b) :
    ∀ v : ℝ,0 ≤ derivWithin ω (Set.Icc 0 1) v*(φ v)^2 := by
  intro v
  by_cases hz : φ v=0
  · rw [hz,zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero]
  · exact mul_nonneg ((hε.le).trans (hW v (Set.Ioo_subset_Icc_self (hSupp (Function.mem_support.mpr hz))))) (sq_nonneg _)


/-- With [strict positivity of `l`](hyp:hl); [inclusion of `Function.support b` in `Icc 0 1`](hyp:hSupp); [for every `x ∈ G`, membership of `(fun dy => p ((x, dy.1), dy.2))` in `wadSliceClass l u Cd`](hyp:hSlice), [The exact identity `binaryMean (Definitions.affineDensity p (WadRawGeometryDraft.meanDoseDirection G b p).1 t) z = binaryMean p z + t * WadRawGeometryDraft.maskedDose G b z` holds](goal). -/
lemma mean_gamma_curve {X : Type*} (G : Set X) (b : ℝ → ℝ) (p : (X × ℝ) × Bool → ℝ)
    (l u Cd : ℝ) (hl : 0 < l) (hSupp : Function.support b ⊆ Set.Icc (0 : ℝ) 1)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (t : ℝ) (z : X × ℝ) :
    binaryMean (Definitions.affineDensity p (meanDoseDirection G b p).1 t) z=
      binaryMean p z+t*maskedDose G b z := by
  classical
  by_cases hz : maskedDose G b z=0
  · have hTrue : Definitions.affineDensity p (meanDoseDirection G b p).1 t (z,true)=p (z,true) := by
      simp [Definitions.affineDensity,meanDoseDirection,DsRawDirectionComponents.meanDirection,hz]
    have hFalse : Definitions.affineDensity p (meanDoseDirection G b p).1 t (z,false)=p (z,false) := by
      simp [Definitions.affineDensity,meanDoseDirection,DsRawDirectionComponents.meanDirection,hz]
    unfold binaryMean
    rw [hTrue,hFalse,hz,mul_zero,add_zero]
  · have hx : z.1 ∈ G := by
      by_contra hn
      exact hz (by simp [maskedDose,hn])
    have hb0 : b z.2 ≠ 0 := by
      intro hn
      exact hz (by simp [maskedDose,hx,hn])
    have hdin := hSupp (Function.mem_support.mpr hb0)
    have hm := (hl.trans_le (WadSliceComponents.slice_marginal_bounds _ l u Cd (hSlice z.1 hx) z.2 hdin).1).ne'
    exact DsRawDirectionComponents.binary_mean_mean_curve p (maskedDose G b) t z hm

open Classical in
/-- Assume [positivity of `l`](hyp:hl); [the set inclusion `Function.support b ⊆ Set.Icc 0 1`](hyp:hSupp); [the quantified membership requirements `∀ x ∈ G, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice); [continuous differentiability to the indicated order on the indicated set (`ContDiffOn ℝ 1 b (Set.Icc 0 1)`)](hyp:hbC); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω). Then [The physical raw target slice has the exact parametric derivative,retaining arbitrary raw target-density versions](goal).

In notation: `sliceTargetFirst (WadPhysicalSliceComponents.wadTargetSlice ω) p q (WadRawGeometryDraft.meanDoseDirection G b p) x = WadTargetCoefficientComponents.targetMass q x * if x ∈ G then ∫ (v : ℝ) in 0..1, -derivWithin ω (Set.Icc 0 1) v * b v else 0`. -/
lemma parametric_slice_first {X : Type*} (G : Set X) (b ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (l u Cd : ℝ) (hl : 0 < l)
    (hSupp : Function.support b ⊆ Set.Icc (0 : ℝ) 1)
    (hSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (hbC : ContDiffOn ℝ 1 b (Set.Icc 0 1)) (hω : WadWeight ω) (x : X) :
    sliceTargetFirst (WadPhysicalSliceComponents.wadTargetSlice ω) p q (meanDoseDirection G b p) x=
      WadTargetCoefficientComponents.targetMass q x *
        (if x ∈ G then ∫ v in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) v*b v else 0) := by
  classical
  by_cases hx : x ∈ G
  · let M := WadTargetCoefficientComponents.targetMass q x
    let I := ∫ v in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) v*binaryMean p (x,v)
    let J := ∫ v in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) v*b v
    let dc := meanDoseDirection G b p
    let F : ℝ → ℝ := fun t => WadPhysicalSliceComponents.wadTargetSlice ω x
      (Definitions.ConditionalDensitySlices (Definitions.affineDensity p dc.1 t) (Definitions.affineDensity q dc.2 t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.affineDensity p dc.1 t) (Definitions.affineDensity q dc.2 t) x).2
    have hD := ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hω.1).2
    have hGammaC : ContinuousOn (fun v => binaryMean p (x,v)) (Set.Icc (0 : ℝ) 1) :=
      (WadSliceComponents.gamma_slice_c1 x _ l u Cd hl (hSlice x hx)).continuousOn
    have hGI : IntervalIntegrable (fun v => -derivWithin ω (Set.Icc 0 1) v*binaryMean p (x,v)) volume 0 1 := (hD.neg.mul hGammaC).intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
    have hBI : IntervalIntegrable (fun v => -derivWithin ω (Set.Icc 0 1) v*b v) volume 0 1 := (hD.neg.mul hbC.continuousOn).intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
    have hCurve : F=(fun t : ℝ => M*(I+t*J)) := by
      funext t
      have hQFun : (fun v => Definitions.affineDensity q dc.2 t (x,v))=(fun v => q (x,v)) := by
        funext v
        change q (x,v)+t*0=q (x,v)
        ring
      change (∫ v,Definitions.affineDensity q dc.2 t (x,v) ∂intervalReference)*
        (∫ v in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) v*binaryMean (Definitions.affineDensity p dc.1 t) (x,v))=M*(I+t*J)
      rw [hQFun]
      change M*(∫ v in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) v*binaryMean (Definitions.affineDensity p dc.1 t) (x,v))=M*(I+t*J)
      congr 1
      have hFn : (fun v => -derivWithin ω (Set.Icc 0 1) v*binaryMean (Definitions.affineDensity p dc.1 t) (x,v))=
          (fun v => -derivWithin ω (Set.Icc 0 1) v*binaryMean p (x,v)+t*(-derivWithin ω (Set.Icc 0 1) v*b v)) := by
        funext v
        rw [mean_gamma_curve G b p l u Cd hl hSupp hSlice t (x,v)]
        simp only [maskedDose,if_pos hx]
        ring
      rw [hFn,intervalIntegral.integral_add hGI (hBI.const_mul t),intervalIntegral.integral_const_mul]
    simp only [if_pos hx]
    change deriv F 0=M*J
    rw [hCurve]
    have hDer : HasDerivAt (fun t : ℝ => M*(I+t*J)) (M*J) 0 := by
      simpa only [zero_add,one_mul,Pi.add_apply,Function.id_def] using (((hasDerivAt_const (0 : ℝ) I).add ((hasDerivAt_id (0 : ℝ)).mul_const J)).const_mul M)
    exact hDer.deriv
  · simp [sliceTargetFirst,WadPhysicalSliceComponents.wadTargetSlice,Definitions.ConditionalDensitySlices,
      Definitions.affineDensity,meanDoseDirection,DsRawDirectionComponents.meanDirection,maskedDose,hx]

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat`](hyp:hq), and [positivity `0 < r`](hyp:hr), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [measurability of the set `G`](hyp:hGM), and [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ G`](hyp:hG), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchor), and [the order of continuous differentiability specified by `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b`](hyp:hbC), and [membership or inclusion `tsupport b ⊆ Set.Ioo (0 : ℝ) 1`](hyp:hbSupp), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B`](hyp:hBB), and [the identity `(∫ v in (0 : ℝ)..1,deriv b v)=0`](hyp:hMean), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [positivity `0 < ∫ v in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) v*b v`](hyp:hDoseFirstPos). Then [For the masked mean-dose direction generated by b, the actual first WAD target derivative is minus the integral of ω′b, is strictly negative, and the same direction is a finite feasible parametric direction for the normalized model with the reference density gauges](goal).

The conclusion in notation is `have dc := WadRawGeometryDraft.meanDoseDirection G b phat; have model := WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r; have pSel := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat; have qSel := applicationDensity (μX.prod intervalReference) fun x => True; have nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX); have nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference); have χ := fun P _Q => Definitions.WadTarget μX P ω; targetFirstRaw μX intervalReference Measure.count Phat (trainingMarginal Phat) χ dc = -∫ (v : ℝ) in 0..1, derivWithin ω (Set.Icc 0 1) v * b v ∧ targetFirstRaw μX intervalReference Measure.count Phat (trainingMarginal Phat) χ dc < 0 ∧ Assumptions.ParametricDirectionAt μX intervalReference Measure.count model Phat (trainingMarginal Phat) pSel qSel nG nK χ dc`. -/
lemma actual_parametric_first_negative {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat)
    (l u r Cd : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω b : ℝ → ℝ) (hbC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (hbSupp : tsupport b ⊆ Set.Ioo (0 : ℝ) 1)
    (B : ℝ) (hB : 0 ≤ B) (hBB : ∀ v,|b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B)
    (hMean : (∫ v in (0 : ℝ)..1,deriv b v)=0) (hω : WadWeight ω)
    (hDoseFirstPos : 0 < ∫ v in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) v*b v) :
    let dc := meanDoseDirection G b phat
    let model := normalizedModel μX l u Cd G Phat phat r
    let pSel := normalizedSelector μX l u Cd G Phat phat
    let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
    let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    targetFirstRaw μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ dc=
      -(∫ v in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) v*b v) ∧
    (targetFirstRaw μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ dc < 0) ∧
    Assumptions.ParametricDirectionAt μX intervalReference (Measure.count : Measure Bool) model Phat (trainingMarginal Phat)
      pSel qSel nG nK χ dc := by
  classical
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let dc := meanDoseDirection G b phat
  let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  let J := ∫ v in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) v*b v
  have hbSupport : Function.support b ⊆ Set.Icc (0 : ℝ) 1 := fun v hv => Set.Ioo_subset_Icc_self (hbSupp (subset_closure hv))
  have hbOn : ContDiffOn ℝ 1 b (Set.Icc 0 1) := (hbC.of_le (by simp)).contDiffOn
  have hActual := actual_statistical_derivative_integrals μX Phat phat qhat hp hq l u r Cd hr hb hd G hGM hG hAnchor ω b hbC hbSupp B hB hBB hMean hω
  have hFirst := hActual.2 dc (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inr (Or.inr rfl))
  have hSlice (x : X) := parametric_slice_first G b ω phat qhat l u Cd hb.1 hbSupport hAnchor hbOn hω x
  have hPoint : (fun x => sliceTargetFirst (WadPhysicalSliceComponents.wadTargetSlice ω) phat qhat dc x)=ᵐ[μX]
      (fun x => WadTargetCoefficientComponents.targetMass qhat x*J) := by
    filter_upwards [hG] with x hx
    exact (show sliceTargetFirst (WadPhysicalSliceComponents.wadTargetSlice ω) phat qhat dc x=
      WadTargetCoefficientComponents.targetMass qhat x*J from by simpa only [if_pos hx] using hSlice x)
  have hqI := DensityPresentationComponents.represented_density_integrable (μX.prod intervalReference) (trainingMarginal Phat) qhat hq
  have hMassIntegral : (∫ x,WadTargetCoefficientComponents.targetMass qhat x ∂μX)=1 := by
    change (∫ x,∫ v,qhat (x,v) ∂intervalReference ∂μX)=1
    rw [← integral_prod _ hqI]
    exact GeneralUpperBiasComponents.represented_density_mass _ _ _ hq
  have hFirstJ : targetFirstRaw μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ dc=J := by
    calc
      _ = ∫ x,sliceTargetFirst (WadPhysicalSliceComponents.wadTargetSlice ω) phat qhat dc x ∂μX := hFirst
      _ = ∫ x,WadTargetCoefficientComponents.targetMass qhat x*J ∂μX := integral_congr_ae hPoint
      _ = (∫ x,WadTargetCoefficientComponents.targetMass qhat x ∂μX)*J := integral_mul_const _ _
      _ = J := by rw [hMassIntegral,one_mul]
  have hJ : J= -(∫ v in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) v*b v) := by
    dsimp only [J]
    simp only [neg_mul,intervalIntegral.integral_neg]
  have hFirstEq := hFirstJ.trans hJ
  have hNeg : targetFirstRaw μX intervalReference (Measure.count : Measure Bool) Phat (trainingMarginal Phat) χ dc < 0 := by
    rw [hFirstEq]
    linarith
  have hFinite := (directions_finite μX G hGM b hbC.continuous.measurable phat hp.1 l u Cd B hb.1 hB
    (fun v => (hBB v).1) hbSupport hAnchor (anchor_reference_bound μX phat l u hb)).2
  obtain ⟨_ct,_hct,_hInv,_hRect,_hTwo,_hZ1,_hMod,hJV,_hMain⟩ :=
    tuple_rectangles μX Phat phat qhat hp hq l u r Cd hr hb hd G hGM hG hAnchor ω b hbC hbSupp B hB hBB hMean
  have hJVD := hJV dc (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inr (Or.inr rfl))
  exact ⟨hFirstEq,hNeg,hFinite,hJVD,hNeg.ne⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat`](hyp:hq), and [positivity `0 < r`](hyp:hr), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [measurability of the set `G`](hyp:hGM), and [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ G`](hyp:hG), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchor), and [the order of continuous differentiability specified by `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b`](hyp:hbC), and [membership or inclusion `tsupport b ⊆ Set.Ioo (0 : ℝ) 1`](hyp:hbSupp), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B`](hyp:hBB), and [the identity `(∫ v in (0 : ℝ)..1,deriv b v)=0`](hyp:hMean), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the quantified bounds and implications `∀ v ∈ Set.Icc (0 : ℝ) 1,0 ≤ derivWithin ω (Set.Icc 0 1) v*(deriv b v)^2`](hyp:hNN), and [positivity `0 < ∫ v in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) v*(deriv b v)^2`](hyp:hDosePos), and [positivity `0 < ∫ v in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) v*b v`](hyp:hDoseFirstPos). Then [The normalized WAD model with its normalized selector and reference-density gauges admits one shared tuple of feasible finite directions with the specified raw-nuisance invariance, nonzero target curvatures, a nonzero first target derivative, and bounded centered modulation; the quadratic flag is false](goal).

The conclusion in notation is `have model := WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r; have pSel := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat; have qSel := applicationDensity (μX.prod intervalReference) fun x => True; have nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX); have nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference); have χ := fun P _Q => Definitions.WadTarget μX P ω; Assumptions.MainDirectionsWith μX intervalReference Measure.count (wadSliceClass l u Cd) model Phat (trainingMarginal Phat) pSel qSel phat qhat nG nK χ continuousGammaSlice (wadAlphaSlice ω) true false`. -/
lemma main_for_dose_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat)
    (l u r Cd : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω b : ℝ → ℝ) (hbC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (hbSupp : tsupport b ⊆ Set.Ioo (0 : ℝ) 1)
    (B : ℝ) (hB : 0 ≤ B) (hBB : ∀ v,|b v| ≤ B ∧ |deriv b v| ≤ B ∧ |deriv (deriv b) v| ≤ B)
    (hMean : (∫ v in (0 : ℝ)..1,deriv b v)=0) (hω : WadWeight ω)
    (hNN : ∀ v ∈ Set.Icc (0 : ℝ) 1,0 ≤ derivWithin ω (Set.Icc 0 1) v*(deriv b v)^2)
    (hDosePos : 0 < ∫ v in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) v*(deriv b v)^2)
    (hDoseFirstPos : 0 < ∫ v in (0 : ℝ)..1,derivWithin ω (Set.Icc 0 1) v*b v) :
    let model := normalizedModel μX l u Cd G Phat phat r
    let pSel := normalizedSelector μX l u Cd G Phat phat
    let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
    let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    Assumptions.MainDirectionsWith μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
      Phat (trainingMarginal Phat) pSel qSel phat qhat nG nK χ continuousGammaSlice (wadAlphaSlice ω) true false := by
  let d0 := proportionalDoseDirection G (deriv b) phat
  let d1 := meanDoseDirection G (deriv b) phat
  let dc := meanDoseDirection G b phat
  obtain ⟨ct,_hct,hInv,_hRects,hTwo,_hZ1,hMod,_hJV,hMain⟩ :=
    tuple_rectangles μX Phat phat qhat hp hq l u r Cd hr hb hd G hGM hG hAnchor ω b hbC hbSupp B hB hBB hMean
  have hMix := (actual_mixed_curvatures_positive μX Phat phat qhat hp hq l u r Cd hr hb hd G hGM hG hAnchor ω b hbC hbSupp B hB hBB hMean hω hNN hDosePos).2.2
  have hParam := (actual_parametric_first_negative μX Phat phat qhat hp hq l u r Cd hr hb hd G hGM hG hAnchor ω b hbC hbSupp B hB hBB hMean hω hDoseFirstPos).2.2
  exact ⟨d0,d1,d1,d0,dc,ct,hMain,hInv,hTwo,hMix,hParam,fun _ => hMod,by intro hFalse;cases hFalse⟩

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat`)](hyp:hq); [positivity of `r`](hyp:hr); [the WAD anchor density lower and upper bounds (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd); [measurability of the set (`MeasurableSet G`)](hyp:hGM); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, x ∈ G`](hyp:hG); [the quantified membership requirements `∀ x ∈ G, (fun dy => phat ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchor); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω). Then [Original WAD source assumptions suffice for the COMPLETE main-direction predicate on the SAME proposed normalized model,with no extra dose-witness premise](goal).

In notation: `have model := WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r; have pSel := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat; have qSel := applicationDensity (μX.prod intervalReference) fun x => True; have nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX); have nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference); have χ := fun P _Q => Definitions.WadTarget μX P ω; Assumptions.MainDirectionsWith μX intervalReference Measure.count (wadSliceClass l u Cd) model Phat (trainingMarginal Phat) pSel qSel phat qhat nG nK χ continuousGammaSlice (wadAlphaSlice ω) true false`. -/
lemma full_normalized_main_directions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat)
    (l u r Cd : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) :
    let model := normalizedModel μX l u Cd G Phat phat r
    let pSel := normalizedSelector μX l u Cd G Phat phat
    let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
    let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    Assumptions.MainDirectionsWith μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
      Phat (trainingMarginal Phat) pSel qSel phat qhat nG nK χ continuousGammaSlice (wadAlphaSlice ω) true false := by
  obtain ⟨a,c,ε,b,ha,_hac,hc,hε,hW,hbC,hbK,hbSupp,_hbNN,_hCenter,_hPhiC,_hPhiK,hPhiSupp,hMean,_hPhiPos,hDosePos,hDoseFirstPos⟩ :=
    WadWeightWindowDraft.dose_witness ω hω
  obtain ⟨B,hB,hBB⟩ := WadWeightWindowDraft.bump_uniform_bounds b hbC hbK
  have hb01 : tsupport b ⊆ Set.Ioo (0 : ℝ) 1 := fun v hv => ⟨ha.trans (hbSupp hv).1,(hbSupp hv).2.trans hc⟩
  have hNN := signed_square_nonnegative ω (deriv b) a c ε hε hW hPhiSupp
  exact main_for_dose_data μX Phat phat qhat hp hq l u r Cd hr hb hd G hGM hG hAnchor ω b hbC hb01 B hB.le hBB hMean hω
    (fun v _ => hNN v) hDosePos hDoseFirstPos

end Papers.GeneralFunctional.WadActualCurvatureDraft
namespace Papers.GeneralFunctional.WadCommonDomainDraft

/-- For [the good covariate set `G`](hyp:G), [the dose weight function `ω`](hyp:ω), [the exceptional-fibre anchor function `anchor`](hyp:anchor), define [the function domain requiring interval integrability of minus the weight derivative times each good fibre and one common scalar multiple of the anchor on all exceptional fibres](goal).

Good fibres are integrable; exceptional fibres share one scalar anchor direction. -/
def fiberDomain {X : Type*} (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ) : Set (X × ℝ → ℝ) :=
  {h | (∀ x ∈ G,IntervalIntegrable (fun v => -derivWithin ω (Set.Icc 0 1) v*h (x,v)) volume 0 1) ∧
    ∃ a : ℝ,∀ x ∉ G,∀ v,h (x,v)=a*anchor (x,v)}

/-- For [the reference measure `μX`](hyp:μX), and [the set `G`](hyp:G), and [the function `ω` with type `ℝ → ℝ`](hyp:ω), and [the function `anchor` with type `X × ℝ → ℝ`](hyp:anchor), [Define the jointly measurable reference-square-integrable functions that also belong to the specified fibre domain](goal).

Adds joint measurability and reference L2 membership to the fibre conditions. -/
def commonDomain {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ) : Set (X × ℝ → ℝ) :=
  {h | Measurable h ∧ MemLp h 2 (μX.prod intervalReference) ∧ h ∈ fiberDomain G ω anchor}

/-- [The zero function belongs to the fibre WAD test domain](goal). -/
lemma fiber_zero {X : Type*} (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ) :
    (0 : X × ℝ → ℝ) ∈ fiberDomain G ω anchor := by
  refine ⟨?_,0,?_⟩
  · intro x hx
    simpa only [Pi.zero_apply,mul_zero] using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 1)
  · intro x hx v
    simp only [Pi.zero_apply,zero_mul]

/-- Assume [membership or inclusion `f ∈ fiberDomain G ω anchor`](hyp:hf), and [membership or inclusion `g ∈ fiberDomain G ω anchor`](hyp:hg). Then [The fibre domain is closed under addition](goal).

The conclusion in notation is `f + g ∈ WadCommonDomainDraft.fiberDomain G ω anchor`. -/
lemma fiber_add {X : Type*} (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ)
    (f g : X × ℝ → ℝ) (hf : f ∈ fiberDomain G ω anchor) (hg : g ∈ fiberDomain G ω anchor) :
    f+g ∈ fiberDomain G ω anchor := by
  refine ⟨?_,?_⟩
  · intro x hx
    simpa only [Pi.add_apply,mul_add] using (hf.1 x hx).add (hg.1 x hx)
  · obtain ⟨a,ha⟩ := hf.2
    obtain ⟨b,hb⟩ := hg.2
    refine ⟨a+b,?_⟩
    intro x hx v
    simp only [Pi.add_apply,ha x hx v,hb x hx v,add_mul]

/-- With [membership of `f` in `WadCommonDomainDraft.fiberDomain G ω anchor`](hyp:hf), [The conclusion gives membership of `a • f` in `WadCommonDomainDraft.fiberDomain G ω anchor`](goal). -/
lemma fiber_smul {X : Type*} (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ)
    (a : ℝ) (f : X × ℝ → ℝ) (hf : f ∈ fiberDomain G ω anchor) :
    a • f ∈ fiberDomain G ω anchor := by
  refine ⟨?_,?_⟩
  · intro x hx
    convert (hf.1 x hx).const_mul a using 1
    ext v
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  · obtain ⟨b,hb⟩ := hf.2
    refine ⟨a*b,?_⟩
    intro x hx v
    simp only [Pi.smul_apply,smul_eq_mul,hb x hx v,mul_assoc]

/-- Assume [the pointwise identities or nonvanishing requirements `∀ (v : ℝ), f (z.1, v) = a * anchor (z.1, v)`](hyp:h). Then [Scalar homogeneity holds even when the anchor fibre integral is undefined and defaults to zero](goal).

In notation: `wadLinearMap ω z f = a * wadLinearMap ω z anchor`. -/
lemma map_scalar_fiber {X : Type*} (ω : ℝ → ℝ) (anchor f : X × ℝ → ℝ)
    (z : X × ℝ) (a : ℝ) (h : ∀ v,f (z.1,v)=a*anchor (z.1,v)) :
    wadLinearMap ω z f=a*wadLinearMap ω z anchor := by
  have heq : (fun v => -derivWithin ω (Set.Icc 0 1) v*f (z.1,v))=
      (fun v => a*(-derivWithin ω (Set.Icc 0 1) v*anchor (z.1,v))) := by
    ext v
    rw [h v]
    ring
  unfold wadLinearMap
  rw [heq,intervalIntegral.integral_const_mul]

/-- [The WAD linear map commutes with real scalar multiplication](goal).

The conclusion in notation is `wadLinearMap ω z (a • f) = a * wadLinearMap ω z f`. -/
lemma map_smul {X : Type*} (ω : ℝ → ℝ) (z : X × ℝ) (a : ℝ) (f : X × ℝ → ℝ) :
    wadLinearMap ω z (a • f)=a*wadLinearMap ω z f :=
  map_scalar_fiber ω f (a • f) z a (fun _ => rfl)

/-- [Exact all-covariate linearity](goal) uses integral addition only on integrable good fibres. -/
lemma fiber_linear_on {X : Type*} (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ) (z : X × ℝ) :
    LinearOnDomain (fiberDomain G ω anchor) (wadLinearMap ω z) := by
  constructor
  · intro f hf g hg _hfg
    by_cases hx : z.1 ∈ G
    · change (∫ v in (0 : ℝ)..1,-derivWithin ω (Set.Icc 0 1) v*(f (z.1,v)+g (z.1,v)))=_
      simp_rw [mul_add]
      exact intervalIntegral.integral_add (hf.1 z.1 hx) (hg.1 z.1 hx)
    · obtain ⟨a,ha⟩ := hf.2
      obtain ⟨b,hb⟩ := hg.2
      have hab : ∀ v,(f+g) (z.1,v)=(a+b)*anchor (z.1,v) := by
        intro v
        simp only [Pi.add_apply,ha z.1 hx v,hb z.1 hx v,add_mul]
      rw [map_scalar_fiber ω anchor (f+g) z (a+b) hab,
        map_scalar_fiber ω anchor f z a (ha z.1 hx),map_scalar_fiber ω anchor g z b (hb z.1 hx)]
      ring
  · intro a f _hf _haf
    exact map_smul ω z a f

/-- [The zero function belongs to the common WAD test domain](goal). -/
lemma common_zero {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ) :
    (0 : X × ℝ → ℝ) ∈ commonDomain μX G ω anchor :=
  ⟨measurable_zero,MemLp.zero,fiber_zero G ω anchor⟩

/-- With [membership of `f` in `WadCommonDomainDraft.commonDomain μX G ω anchor`](hyp:hf); [membership of `g` in `WadCommonDomainDraft.commonDomain μX G ω anchor`](hyp:hg), [The conclusion gives membership of `f + g` in `WadCommonDomainDraft.commonDomain μX G ω anchor`](goal). -/
lemma common_add {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ)
    (f g : X × ℝ → ℝ) (hf : f ∈ commonDomain μX G ω anchor) (hg : g ∈ commonDomain μX G ω anchor) :
    f+g ∈ commonDomain μX G ω anchor :=
  ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,fiber_add G ω anchor f g hf.2.2 hg.2.2⟩

/-- Assume [membership or inclusion `f ∈ commonDomain μX G ω anchor`](hyp:hf). Then [The common domain is closed under real scalar multiplication](goal).

The conclusion in notation is `a • f ∈ WadCommonDomainDraft.commonDomain μX G ω anchor`. -/
lemma common_smul {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ)
    (a : ℝ) (f : X × ℝ → ℝ) (hf : f ∈ commonDomain μX G ω anchor) :
    a • f ∈ commonDomain μX G ω anchor :=
  ⟨hf.1.const_smul a,hf.2.1.const_smul a,fiber_smul G ω anchor a f hf.2.2⟩

/-- [The WAD linear map is linear on the common function domain](goal).

In notation: `LinearOnDomain (WadCommonDomainDraft.commonDomain μX G ω anchor) (wadLinearMap ω z)`. -/
lemma common_linear_on {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ) (z : X × ℝ) :
    LinearOnDomain (commonDomain μX G ω anchor) (wadLinearMap ω z) := by
  have h := fiber_linear_on G ω anchor z
  exact ⟨fun f hf g hg hfg => h.1 f hf.2.2 g hg.2.2 hfg.2.2,
    fun a f hf haf => h.2 a f hf.2.2 haf.2.2⟩


/-- Assume [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [`f` is measurable](hyp:hm); [`f` belongs to L`2` under `(μX.prod intervalReference)`](hyp:hf). Then [Reference L2 functions have integrable weighted dose fibres almost everywhere](goal). -/
lemma weighted_fibers_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ) (hω : WadWeight ω)
    (f : X × ℝ → ℝ) (hm : Measurable f) (hf : MemLp f 2 (μX.prod intervalReference)) :
    ∀ᵐ x ∂μX,IntervalIntegrable (fun v => -derivWithin ω (Set.Icc 0 1) v*f (x,v)) volume 0 1 := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  obtain ⟨B,hB,hBound⟩ := WadTargetComponents.weight_derivative_bound ω hω
  have hMeas := ((WadTargetComponents.weight_derivative_measurable ω hω).comp measurable_snd).neg.mul hm
  have hInt : Integrable f (μX.prod intervalReference) := MemLp.integrable (by norm_num) hf
  have hWeighted : Integrable (fun z : X × ℝ => -derivWithin ω (Set.Icc 0 1) z.2*f z) (μX.prod intervalReference) := by
    apply Integrable.mono' (hInt.norm.const_mul B) hMeas.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖-derivWithin ω (Set.Icc 0 1) z.2*f z‖ ≤ B*‖f z‖
      rw [norm_mul,Real.norm_eq_abs,abs_neg]
      exact mul_le_mul_of_nonneg_right (hBound z.2) (norm_nonneg _)
  have hFib := ((integrable_prod_iff hMeas.aestronglyMeasurable).mp hWeighted).1
  filter_upwards [hFib] with x hx
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hx

/-- With [for almost every `x` under `μX`, membership of `x` in `G`](hyp:hG); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω); [measurability of `f`](hyp:hm); [square integrability of `f` under `(μX.prod intervalReference)`](hyp:hf), [Every reference L2 class has a version in the proposed common domain, using zero on its exceptional fibres](goal). -/
lemma common_version_exists {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (hG : ∀ᵐ x ∂μX,x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (anchor f : X × ℝ → ℝ) (hm : Measurable f) (hf : MemLp f 2 (μX.prod intervalReference)) :
    ∃ g ∈ commonDomain μX G ω anchor,g =ᵐ[μX.prod intervalReference] f := by
  classical
  let : SigmaFinite intervalReference := by unfold intervalReference;infer_instance
  have hGood := hG.and (weighted_fibers_ae μX ω hω f hm hf)
  obtain ⟨s,hs,hsAE,hsub⟩ := EqdAnchorComponents.measurable_good_subset μX _ hGood
  let g : X × ℝ → ℝ := fun z => if z.1 ∈ s then f z else 0
  have hgm : Measurable g := Measurable.ite (hs.preimage measurable_fst) hm measurable_const
  have heq : g =ᵐ[μX.prod intervalReference] f := by
    have hx := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hsAE
    exact hx.mono fun z hz => by simp only [g,if_pos hz]
  refine ⟨g,⟨hgm,(memLp_congr_ae heq).mpr hf,?_,0,?_⟩,heq⟩
  · intro x hx
    by_cases hxs : x ∈ s
    · simpa only [g,if_pos hxs] using (hsub x hxs).2
    · simpa only [g,if_neg hxs,mul_zero] using
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 1)
  · intro x hx v
    have hxs : x ∉ s := fun h => hx (hsub x h).1
    simp only [g,if_neg hxs,zero_mul]

/-- Assume [for almost every `x ∂μX`, `x` belongs to `G`](hyp:hG); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [the extended nonnegative parameters `C D`](hyp:C,D); [`C` differs from `⊤`](hyp:hC); [`D` differs from `⊤`](hyp:hD); [`(trainingMarginal P : Measure (X × ℝ))` is at most `C • (μX.prod intervalReference)`](hyp:hUpper); [`μX.prod intervalReference` is at most `D • (trainingMarginal P : Measure (X × ℝ))`](hyp:hLower). Then [The same domain embeds densely in each actual training L2 space under the original two-sided measure domination](goal). -/
lemma common_dense {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (hG : ∀ᵐ x ∂μX,x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (anchor : X × ℝ → ℝ) (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (C D : ℝ≥0∞) (hC : C ≠ ⊤) (hD : D ≠ ⊤)
    (hUpper : (trainingMarginal P : Measure (X × ℝ)) ≤ C • (μX.prod intervalReference))
    (hLower : μX.prod intervalReference ≤ D • (trainingMarginal P : Measure (X × ℝ))) :
    Assumptions.IsDenseFunctionDomain P (commonDomain μX G ω anchor) := by
  refine ⟨common_zero μX G ω anchor,(fun f hf g hg => common_add μX G ω anchor f g hf hg),common_smul μX G ω anchor,?_,?_⟩
  · intro f hf
    exact ⟨hf.1,hf.2.1.of_measure_le_smul hC hUpper⟩
  · have hAll : {v : PopulationL2 P | ∃ f ∈ commonDomain μX G ω anchor,
        ∃ hf : MemLp f 2 (trainingMarginal P : Measure (X × ℝ)),hf.toLp f=v}=univ := by
      ext v
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      have hv := Lp.memLp v
      have hRef := hv.of_measure_le_smul hD hLower
      obtain ⟨g,hg,heq⟩ := common_version_exists μX G hG ω hω anchor (v : X × ℝ → ℝ)
        (Lp.stronglyMeasurable v).measurable hRef
      have hAC := Measure.absolutelyContinuous_of_le_smul hUpper
      have heqP : g =ᵐ[(trainingMarginal P : Measure (X × ℝ))] (v : X × ℝ → ℝ) := hAC.ae_le heq
      have hgP := (memLp_congr_ae heqP).mpr hv
      refine ⟨g,hg,hgP,?_⟩
      exact ((hgP.toLp_eq_toLp_iff hv).mpr heqP).trans (Lp.toLp_coeFn v hv)
    rw [hAll]
    exact dense_univ


/-- With [for almost every `x` under `μX`, membership of `x` in `G`](hyp:hG); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω); [measurability of `p`](hyp:hp); [strict positivity of `l`](hyp:hl); [for every `x ∈ G`, membership of `(fun dy => p ((x, dy.1), dy.2))` in `wadSliceClass l u Cd`](hyp:hSmooth); [for every `x ∉ G`, for every `(v : ℝ) (y : Bool)`, the equality `p ((x, v), y) = phat ((x, v), y)`](hyp:hOutside), [One common domain contains every smooth-on-G regression whose exceptional slices retain the same raw anchor](goal). -/
lemma normalized_regression_member {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (hG : ∀ᵐ x ∂μX,x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (p phat : (X × ℝ) × Bool → ℝ) (hp : Measurable p)
    (l u Cd : ℝ) (hl : 0 < l)
    (hSmooth : ∀ x ∈ G,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (hOutside : ∀ x ∉ G,∀ v y,p ((x,v),y)=phat ((x,v),y)) :
    Definitions.selectedGamma continuousGammaSlice p ∈
      commonDomain μX G ω (Definitions.selectedGamma continuousGammaSlice phat) := by
  have hAE := hG.mono fun x hx => hSmooth x hx
  have hMeas := WadTargetComponents.regression_measurable p hp
  have hLp := (WadOwnerComponents.nuisance_memLp μX p (fun _ => 0) hp l u Cd hl ω hω hAE).1
  refine ⟨hMeas,hLp,?_,1,?_⟩
  · intro x hx
    have hW := ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hω.1).2
    have hGamma := (WadSliceComponents.gamma_slice_c1 x _ l u Cd hl (hSmooth x hx)).continuousOn
    exact (hW.neg.mul hGamma).intervalIntegrable_of_Icc (by norm_num)
  · intro x hx v
    change p ((x,v),true)/(p ((x,v),false)+p ((x,v),true))=
      1*(phat ((x,v),true)/(phat ((x,v),false)+phat ((x,v),true)))
    rw [hOutside x hx v true,hOutside x hx v false,one_mul]

end Papers.GeneralFunctional.WadCommonDomainDraft

namespace Papers.GeneralFunctional.WadPopulationRieszDraft
open WadCommonDomainDraft

/-- Assume [the almost-everywhere identities `∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [The candidate marginal density lies between l and 4|u| almost everywhere](goal).

The conclusion in notation is `∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, l ≤ marginalDensity Measure.count p z ∧ marginalDensity Measure.count p z ≤ 4 * |u|`. -/
lemma candidate_marginal_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × Bool → ℝ)
    (l u Cd : ℝ)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    ∀ᵐ z ∂μX.prod intervalReference,
      l ≤ marginalDensity (Measure.count : Measure Bool) p z ∧
      marginalDensity (Measure.count : Measure Bool) p z ≤ 4*|u| := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hx := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hSlice
  have hd := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference,d ∈ Set.Icc (0 : ℝ) 1)
  filter_upwards [hx,hd] with z hz hdin
  rw [WadTargetComponents.binary_marginal_formula]
  have hb := WadSliceComponents.slice_marginal_bounds _ l u Cd hz z.2 hdin
  exact ⟨hb.1,hb.2.trans (by linarith [le_abs_self u])⟩

/-- With [`p` representing the density of `P` relative to `(continuousReference μX)`](hyp:hp); [strict positivity of `l`](hyp:hl); [for almost every `x` under `μX`, membership of `(fun dy => p ((x, dy.1), dy.2))` in `wadSliceClass l u Cd`](hyp:hSlice), [The conclusion gives the bound `↑(trainingMarginal P) ≤ ENNReal.ofReal (4 * |u|) • μX.prod intervalReference` and existence of `D` such that finiteness of `D` and the bound `μX.prod intervalReference ≤ D • ↑(trainingMarginal P)`](goal). -/
lemma candidate_measure_domination {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (l u Cd : ℝ) (hl : 0 < l)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    (trainingMarginal P : Measure (X × ℝ)) ≤ ENNReal.ofReal (4*|u|) • (μX.prod intervalReference) ∧
    ∃ D : ℝ≥0∞,D ≠ ⊤ ∧ μX.prod intervalReference ≤ D • (trainingMarginal P : Measure (X × ℝ)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hRep := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference)
    (Measure.count : Measure Bool) P p hp
  have hb := candidate_marginal_bounds μX p l u Cd hSlice
  exact ⟨TargetDifferentialComponents.measure_domination_of_density_upper _ _ _ hRep (4*|u|)
    (hb.mono fun _ h => h.2),AteRieszComponents.reference_domination_of_density_lower _ _ _ hRep l hl
      (hb.mono fun _ h => h.1)⟩

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp); [positivity of `l`](hyp:hl); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, x ∈ G`](hyp:hG); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω). Then [The original candidate assumptions supply the measure bounds needed by the proposed common domain](goal).

In notation: `Assumptions.IsDenseFunctionDomain P (WadCommonDomainDraft.commonDomain μX G ω anchor)`. -/
lemma candidate_common_dense {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (l u Cd : ℝ) (hl : 0 < l)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (G : Set X) (hG : ∀ᵐ x ∂μX,x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω) (anchor : X × ℝ → ℝ) :
    Assumptions.IsDenseFunctionDomain P (commonDomain μX G ω anchor) := by
  obtain ⟨hUpper,D,hD,hLower⟩ := candidate_measure_domination μX P p hp l u Cd hl hSlice
  exact common_dense μX G hG ω hω anchor P _ D ENNReal.ofReal_ne_top hD hUpper hLower

/-- Assume [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [`f` is measurable](hyp:hm); [`f` belongs to L`2` under `(μX.prod intervalReference)`](hyp:hf). Then [The weight-derivative product with the test function is integrable under the covariate-dose reference](goal). -/
lemma weighted_joint_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (ω : ℝ → ℝ) (hω : WadWeight ω)
    (f : X × ℝ → ℝ) (hm : Measurable f) (hf : MemLp f 2 (μX.prod intervalReference)) :
    Integrable (fun z : X × ℝ => -derivWithin ω (Set.Icc 0 1) z.2*f z) (μX.prod intervalReference) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  obtain ⟨B,hB,hBound⟩ := WadTargetComponents.weight_derivative_bound ω hω
  have hMeas := ((WadTargetComponents.weight_derivative_measurable ω hω).comp measurable_snd).neg.mul hm
  have hInt : Integrable f (μX.prod intervalReference) := hf.integrable (by norm_num)
  apply Integrable.mono' (hInt.norm.const_mul B) hMeas.aestronglyMeasurable
  exact ae_of_all _ fun z => by
    change ‖-derivWithin ω (Set.Icc 0 1) z.2*f z‖ ≤ B*‖f z‖
    rw [norm_mul,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul_of_nonneg_right (hBound z.2) (norm_nonneg _)

/-- Assume [measurability of `m`](hyp:hm), and [integrability expressed by `Integrable g (μX.prod intervalReference)`](hyp:hgI), and [the almost-everywhere bounds `∀ᵐ z ∂μX.prod intervalReference,‖m z‖ ≤ B`](hyp:hmB), and [the almost-everywhere bounds `∀ᵐ x ∂μX,‖∫ d,m (x,d) ∂intervalReference‖ ≤ B`](hyp:hMassB). Then [A generic physical density is retained on both sides of the nonlocal pairing](goal).

The conclusion in notation is `Integrable (fun z => (∫ (d : ℝ), m (z.1, d) ∂intervalReference) * g z) (μX.prod intervalReference) ∧ Integrable (fun z => m z * ∫ (v : ℝ), g (z.1, v) ∂intervalReference) (μX.prod intervalReference) ∧ ∫ (z : X × ℝ), (∫ (d : ℝ), m (z.1, d) ∂intervalReference) * g z ∂μX.prod intervalReference = ∫ (z : X × ℝ), m z * ∫ (v : ℝ), g (z.1, v) ∂intervalReference ∂μX.prod intervalReference`. -/
lemma physical_weighted_fubini {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (m g : X × ℝ → ℝ) (hm : Measurable m)
    (hgI : Integrable g (μX.prod intervalReference)) (B : ℝ)
    (hmB : ∀ᵐ z ∂μX.prod intervalReference,‖m z‖ ≤ B)
    (hMassB : ∀ᵐ x ∂μX,‖∫ d,m (x,d) ∂intervalReference‖ ≤ B) :
    Integrable (fun z : X × ℝ => (∫ d,m (z.1,d) ∂intervalReference)*g z) (μX.prod intervalReference) ∧
    Integrable (fun z : X × ℝ => m z*(∫ v,g (z.1,v) ∂intervalReference)) (μX.prod intervalReference) ∧
    (∫ z : X × ℝ,(∫ d,m (z.1,d) ∂intervalReference)*g z ∂μX.prod intervalReference)=
      ∫ z : X × ℝ,m z*(∫ v,g (z.1,v) ∂intervalReference) ∂μX.prod intervalReference := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  have hmMass : StronglyMeasurable (fun x => ∫ d,m (x,d) ∂intervalReference) :=
    hm.stronglyMeasurable.integral_prod_right'
  have hLift := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hMassB
  have hLeft : Integrable (fun z : X × ℝ => (∫ d,m (z.1,d) ∂intervalReference)*g z) (μX.prod intervalReference) :=
    hgI.bdd_mul (hmMass.measurable.comp measurable_fst).aestronglyMeasurable hLift
  have hRight : Integrable (fun z : X × ℝ => m z*(∫ v,g (z.1,v) ∂intervalReference)) (μX.prod intervalReference) := by
    exact (hgI.integral_prod_left.comp_fst intervalReference).bdd_mul hm.aestronglyMeasurable hmB
  refine ⟨hLeft,hRight,?_⟩
  rw [integral_prod _ hLeft,integral_prod _ hRight]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (∫ d,(∫ v,m (x,v) ∂intervalReference)*g (x,d) ∂intervalReference)=
      ∫ d,m (x,d)*(∫ v,g (x,v) ∂intervalReference) ∂intervalReference
    rw [integral_const_mul,integral_mul_const]


/-- Assume [`p` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [for almost every `x ∂μX`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSlice). Then [Both original nuisance functions belong to L2 under the ACTUAL candidate training marginal](goal). -/
lemma candidate_nuisance_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (q : X × ℝ → ℝ)
    (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    MemLp (Definitions.selectedGamma continuousGammaSlice p) 2 (trainingMarginal P : Measure (X × ℝ)) ∧
    MemLp (Definitions.selectedAlpha (wadAlphaSlice ω) p q) 2 (trainingMarginal P : Measure (X × ℝ)) := by
  have hRef := WadOwnerComponents.nuisance_memLp μX p q hp.1 l u Cd hl ω hω hSlice
  have hUpper := (candidate_measure_domination μX P p hp l u Cd hl hSlice).1
  exact ⟨hRef.1.of_measure_le_smul ENNReal.ofReal_ne_top hUpper,
    hRef.2.of_measure_le_smul ENNReal.ofReal_ne_top hUpper⟩

/-- With [`p` representing the density of `P` relative to `(continuousReference μX)`](hyp:hp); [strict positivity of `l`](hyp:hl); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω); [for almost every `x` under `μX`, membership of `(fun dy => p ((x, dy.1), dy.2))` in `wadSliceClass l u Cd`](hyp:hSlice); [measurability of `h`](hyp:hm); [square integrability of `h` under `(μX.prod intervalReference)`](hyp:hLp), [The ACTUAL WAD representer pairs with every reference L2 function after absolute Fubini, retaining the physical covariate mass](goal). -/
lemma population_riesz_pairing {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (q : X × ℝ → ℝ)
    (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (h : X × ℝ → ℝ) (hm : Measurable h) (hLp : MemLp h 2 (μX.prod intervalReference)) :
    Integrable (fun z => wadLinearMap ω z h) (trainingMarginal P : Measure (X × ℝ)) ∧
    Integrable (fun z => h z*Definitions.selectedAlpha (wadAlphaSlice ω) p q z) (trainingMarginal P : Measure (X × ℝ)) ∧
    (∫ z,wadLinearMap ω z h ∂(trainingMarginal P : Measure (X × ℝ)))=
      ∫ z,h z*Definitions.selectedAlpha (wadAlphaSlice ω) p q z ∂(trainingMarginal P : Measure (X × ℝ)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let m := marginalDensity (Measure.count : Measure Bool) p
  let g : X × ℝ → ℝ := fun z => -derivWithin ω (Set.Icc 0 1) z.2*h z
  have hMRep : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) m :=
    GeneralUpperBiasComponents.marginal_represents _ _ P p hp
  have hb := candidate_marginal_bounds μX p l u Cd hSlice
  have hMB : ∀ᵐ z ∂μX.prod intervalReference,‖m z‖ ≤ 4*|u| := hb.mono fun z hz => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hl.le.trans hz.1)]
    exact hz.2
  have hMassEq (x : X) : (∫ d,m (x,d) ∂intervalReference)=
      ∫ d in (0 : ℝ)..1,p ((x,d),false)+p ((x,d),true) := by
    simp only [m,WadTargetComponents.binary_marginal_formula]
    exact (WadCoefficientComponents.interval_integral_reference _).symm
  have hMassB : ∀ᵐ x ∂μX,‖∫ d,m (x,d) ∂intervalReference‖ ≤ 4*|u| := by
    filter_upwards [hSlice] with x hx
    have hh := WadSliceComponents.slice_marginal_integral_bounds _ l u Cd hx
    rw [hMassEq,Real.norm_eq_abs,abs_of_nonneg (hl.le.trans hh.1)]
    exact hh.2.trans (by linarith [le_abs_self u])
  have hGI : Integrable g (μX.prod intervalReference) := weighted_joint_integrable μX ω hω h hm hLp
  obtain ⟨hLI,hRI,hF⟩ := physical_weighted_fubini μX m g hMRep.1 hGI (4*|u|) hMB hMassB
  have hAlpha (z : X × ℝ) : Definitions.selectedAlpha (wadAlphaSlice ω) p q z=
      -derivWithin ω (Set.Icc 0 1) z.2*(∫ d,m (z.1,d) ∂intervalReference)/m z := by
    rw [hMassEq]
    simp only [m,WadTargetComponents.binary_marginal_formula]
    rfl
  have hPairEq : (fun z => (h z*Definitions.selectedAlpha (wadAlphaSlice ω) p q z)*m z)=ᵐ[μX.prod intervalReference]
      (fun z : X × ℝ => (∫ d,m (z.1,d) ∂intervalReference)*g z) := by
    filter_upwards [hb] with z hz
    have hPos : m z ≠ 0 := (hl.trans_le hz.1).ne'
    rw [hAlpha]
    dsimp only [g]
    field_simp [hPos]
  have hMap (z : X × ℝ) : wadLinearMap ω z h=∫ v,g (z.1,v) ∂intervalReference :=
    WadCoefficientComponents.interval_integral_reference _
  have hMapEq : (fun z => wadLinearMap ω z h*m z)=
      (fun z : X × ℝ => m z*(∫ v,g (z.1,v) ∂intervalReference)) := by
    funext z
    rw [hMap,mul_comm]
  refine ⟨(GeneralUpperBiasComponents.represented_integrable_iff _ _ m _ hMRep).mpr ?_,
    (GeneralUpperBiasComponents.represented_integrable_iff _ _ m _ hMRep).mpr ((integrable_congr hPairEq).mpr hLI),?_⟩
  · rw [hMapEq]
    exact hRI
  · rw [GeneralUpperBiasComponents.represented_integral _ _ m _ hMRep,
      GeneralUpperBiasComponents.represented_integral _ _ m _ hMRep,hMapEq]
    exact hF.symm.trans (integral_congr_ae hPairEq).symm


/-- Assume [positivity of `l`](hyp:hl); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, x ∈ G`](hyp:hG); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [every model density representing its law, having admissible WAD slices on the good set, and agreeing with the anchor off that set (`∀ PQ ∈ model, RepresentsDensity (continuousReference μX) PQ.1 (p PQ.1) ∧ (∀ x ∈ G, (fun dy => p PQ.1 ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd) ∧ (∀ x ∉ G, ∀ (v : ℝ) (y : Bool), p PQ.1 ((x, v), y) = phat ((x, v), y)) ∧ PQ.2 = trainingMarginal PQ.1`)](hyp:hAll). Then [Complete original Riesz predicate on any normalized smooth coupled model, with the actual score derivative and actual fixed representer](goal).

In notation: `have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q); have νρ := fun P => conditionalScoreDerivative Measure.count (p P) binaryMeanScore (γ P); have νm := fun P Q z => -α P Q z * νρ P z; Assumptions.LinearRieszObjects Measure.count model p γ α νm νρ (wadLinearMap ω) binaryMeanScore (WadCommonDomainDraft.commonDomain μX G ω (Definitions.selectedGamma continuousGammaSlice phat))`. -/
lemma normalized_linear_riesz_objects {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l)
    (G : Set X) (hG : ∀ᵐ x ∂μX,x ∈ G) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (phat : (X × ℝ) × Bool → ℝ)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (p : ProbabilityMeasure ((X × ℝ) × Bool) → (X × ℝ) × Bool → ℝ)
    (q : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ)
    (hAll : ∀ PQ ∈ model,RepresentsDensity (continuousReference μX) PQ.1 (p PQ.1) ∧
      (∀ x ∈ G,(fun dy : ℝ × Bool => p PQ.1 ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) ∧
      (∀ x ∉ G,∀ v y,p PQ.1 ((x,v),y)=phat ((x,v),y)) ∧ PQ.2=trainingMarginal PQ.1) :
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.LinearRieszObjects (Measure.count : Measure Bool) model p γ α νm νρ
      (wadLinearMap ω) binaryMeanScore (commonDomain μX G ω (Definitions.selectedGamma continuousGammaSlice phat)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
  let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
  let νm := fun P Q z => -α P Q z*νρ P z
  intro PQ hPQ
  obtain ⟨hRep,hSmooth,hOutside,hQ⟩ := hAll PQ hPQ
  have hSlice := hG.mono fun x hx => hSmooth x hx
  have hDense := candidate_common_dense μX PQ.1 (p PQ.1) hRep l u Cd hl hSlice G hG ω hω (Definitions.selectedGamma continuousGammaSlice phat)
  have hGamma := normalized_regression_member μX G hG ω hω (p PQ.1) phat hRep.1 l u Cd hl hSmooth hOutside
  have hDer := WadTargetComponents.population_score_derivatives (μX.prod intervalReference) PQ.1 (p PQ.1) hRep (γ PQ.1)
  have hNZ : ∀ᵐ z ∂(trainingMarginal PQ.1 : Measure (X × ℝ)),νρ PQ.1 z ≠ 0 :=
    hDer.mono fun z hz => by change conditionalScoreDerivative _ _ _ _ z ≠ 0;rw [hz.1];norm_num
  have hWAE : νm PQ.1 PQ.2 =ᵐ[(trainingMarginal PQ.1 : Measure (X × ℝ))] α PQ.1 PQ.2 := by
    filter_upwards [hDer] with z hz
    change -α PQ.1 PQ.2 z*νρ PQ.1 z=α PQ.1 PQ.2 z
    have hz' : νρ PQ.1 z= -1 := hz.1
    rw [hz']
    ring
  have hAlpha := (candidate_nuisance_memLp μX PQ.1 (p PQ.1) hRep (q PQ.2) l u Cd hl ω hω hSlice).2
  have hW := hAlpha.ae_eq hWAE.symm
  obtain ⟨L,hPair⟩ := AteRieszComponents.population_pairing_dual PQ.1 (νm PQ.1 PQ.2) hW
  refine ⟨hDense,hGamma,common_linear_on μX G ω _,
    WadTargetComponents.score_derivative_measurable (p PQ.1) hRep.1 (γ PQ.1),hNZ,EventuallyEq.rfl,?_,hW,L,hPair,?_⟩
  · filter_upwards [hNZ] with z hz
    change α PQ.1 PQ.2 z= -(-α PQ.1 PQ.2 z*νρ PQ.1 z)/νρ PQ.1 z
    field_simp [hz]
  · intro h hh
    have hPop := (hDense.2.2.2.1 h hh).2
    have hI := population_riesz_pairing μX PQ.1 (p PQ.1) hRep (q PQ.2) l u Cd hl ω hω hSlice h hh.1 hh.2.1
    refine ⟨hPop,?_⟩
    rw [hPair]
    calc
      (∫ z,(hPop.toLp h : X × ℝ → ℝ) z*νm PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × ℝ)))=
          ∫ z,h z*νm PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × ℝ)) := by
        apply integral_congr_ae
        filter_upwards [hPop.coeFn_toLp] with z hz
        rw [hz]
      _ = ∫ z,h z*α PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × ℝ)) := by
        apply integral_congr_ae
        exact hWAE.mono fun z hz => congrArg (fun a => h z*a) hz
      _ = ∫ z,wadLinearMap ω z h ∂(trainingMarginal PQ.1 : Measure (X × ℝ)) := hI.2.2.symm
      _ = ∫ z,wadLinearMap ω z h ∂(PQ.2 : Measure (X × ℝ)) := by rw [hQ]

end Papers.GeneralFunctional.WadPopulationRieszDraft

namespace Papers.GeneralFunctional.WadOrderedExpectationsDraft
open WadCommonDomainDraft WadPopulationRieszDraft

/-- Assume [measurability of `g`](hyp:hg). Then [The binary mean score of a measurable regression is measurable](goal).

The conclusion in notation is `Measurable fun o => binaryMeanScore o (g o.1)`. -/
lemma score_measurable {Z : Type*} [MeasurableSpace Z]
    (g : Z → ℝ) (hg : Measurable g) : Measurable (fun o : Z × Bool => binaryMeanScore o (g o.1)) := by
  have hY : Measurable (fun y : Bool => if y then (1 : ℝ) else 0) := measurable_of_countable _
  exact (hY.comp measurable_snd).sub (hg.comp measurable_fst)

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) P p`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the almost-everywhere identities `∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [The binary mean score evaluated at the selected regression is integrable under the candidate law](goal).

The conclusion in notation is `Integrable (fun o => binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice p o.1)) ↑P`. -/
lemma candidate_score_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (hSlice : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    Integrable (fun o => binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice p o.1)) (P : Measure ((X × ℝ) × Bool)) := by
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  have hN := WadOwnerComponents.nuisance_measurable p (fun _ => 0) hp.1 ω hω
  have hBounds := (WadOwnerComponents.nuisance_bounds μX p (fun _ => 0) l u Cd B hl hB.le ω hWeight hSlice).1
  have hUpper := (candidate_measure_domination μX P p hp l u Cd hl hSlice).1
  have hAC := Measure.absolutelyContinuous_of_le_smul hUpper
  have hPull := ae_of_ae_map measurable_fst.aemeasurable (hBounds.filter_mono hAC.ae_le)
  apply Integrable.of_bound (score_measurable _ hN.1).aestronglyMeasurable 2
  filter_upwards [hPull] with o ho
  change |(if o.2 then (1 : ℝ) else 0)-Definitions.selectedGamma continuousGammaSlice p o.1| ≤ 2
  have hY : |(if o.2 then (1 : ℝ) else 0)| ≤ 1 := by cases o.2 <;> norm_num
  exact (abs_sub _ _).trans (by linarith)

/-- Assume [`p` represents the density of `P` relative to `(continuousReference μX)`](hyp:hp); [`r` represents the density of `R` relative to `(continuousReference μX)`](hyp:hr); [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [for almost every `x ∂μX`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hP); [for almost every `x ∂μX`, `(fun dy : ℝ × Bool => r ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hR). Then [The second candidate's auxiliary is integrated under the FIRST actual law, using shared reference bounds rather than its own population bound](goal). -/
lemma ordered_mixed_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P R : ProbabilityMeasure ((X × ℝ) × Bool)) (p r : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) (hr : RepresentsDensity (continuousReference μX) R r)
    (q : X × ℝ → ℝ) (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (hP : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (hR : ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => r ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    Integrable (fun o => Definitions.selectedAlpha (wadAlphaSlice ω) r q o.1 *
      (binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice r o.1)-
       binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice p o.1))) (P : Measure ((X × ℝ) × Bool)) := by
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  have hNP := WadOwnerComponents.nuisance_measurable p q hp.1 ω hω
  have hNR := WadOwnerComponents.nuisance_measurable r q hr.1 ω hω
  have hBP := WadOwnerComponents.nuisance_bounds μX p q l u Cd B hl hB.le ω hWeight hP
  have hBR := WadOwnerComponents.nuisance_bounds μX r q l u Cd B hl hB.le ω hWeight hR
  have hUpper := (candidate_measure_domination μX P p hp l u Cd hl hP).1
  have hAC := Measure.absolutelyContinuous_of_le_smul hUpper
  have hPullA := ae_of_ae_map measurable_fst.aemeasurable (hBR.2.filter_mono hAC.ae_le)
  have hPullP := ae_of_ae_map measurable_fst.aemeasurable (hBP.1.filter_mono hAC.ae_le)
  have hPullR := ae_of_ae_map measurable_fst.aemeasurable (hBR.1.filter_mono hAC.ae_le)
  have hMeas := (hNR.2.comp measurable_fst).mul ((score_measurable _ hNR.1).sub (score_measurable _ hNP.1))
  apply Integrable.of_bound hMeas.aestronglyMeasurable ((B*(4*u)/l)*2)
  filter_upwards [hPullA,hPullP,hPullR] with o ha hp hr
  change |Definitions.selectedAlpha (wadAlphaSlice ω) r q o.1 *
    (binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice r o.1)-
     binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice p o.1))| ≤ (B*(4*u)/l)*2
  have hDiffEq : binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice r o.1)-
      binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice p o.1)=
      Definitions.selectedGamma continuousGammaSlice p o.1-Definitions.selectedGamma continuousGammaSlice r o.1 := by
    unfold binaryMeanScore
    ring
  have hDiff : |binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice r o.1)-
      binaryMeanScore o (Definitions.selectedGamma continuousGammaSlice p o.1)| ≤ 2 := by
    rw [hDiffEq]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul]
  exact mul_le_mul ha hDiff (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- With [strict positivity of `l`](hyp:hl); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω); [for every `PQ ∈ model`, `(p PQ.1)` representing the density of `PQ.1` relative to `(continuousReference μX)` and for almost every `x` under `μX`, membership of `(fun dy => p PQ.1 ((x, dy.1), dy.2))` in `wadSliceClass l u Cd` and the equality `PQ.2 = trainingMarginal PQ.1`](hyp:hAll), [All original domain,score and ordered mixed integrands are absolutely integrable for ANY smooth coupled model and the actual score-derived weight](goal). -/
lemma expectations_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l)
    (G : Set X) (ω : ℝ → ℝ) (hω : WadWeight ω) (anchor : X × ℝ → ℝ)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (p : ProbabilityMeasure ((X × ℝ) × Bool) → (X × ℝ) × Bool → ℝ)
    (q : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ)
    (hAll : ∀ PQ ∈ model,RepresentsDensity (continuousReference μX) PQ.1 (p PQ.1) ∧
      (∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p PQ.1 ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) ∧
      PQ.2=trainingMarginal PQ.1) :
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.ExpectationsIntegrable model γ α νm (wadLinearMap ω) binaryMeanScore (commonDomain μX G ω anchor) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
  let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
  let νm := fun P Q z => -α P Q z*νρ P z
  intro PQ hPQ
  obtain ⟨hRep,hSlice,hQ⟩ := hAll PQ hPQ
  have hDer := WadTargetComponents.population_score_derivatives (μX.prod intervalReference) PQ.1 (p PQ.1) hRep (γ PQ.1)
  have hWAE : α PQ.1 PQ.2 =ᵐ[(trainingMarginal PQ.1 : Measure (X × ℝ))] νm PQ.1 PQ.2 := by
    filter_upwards [hDer] with z hz
    change α PQ.1 PQ.2 z= -α PQ.1 PQ.2 z*νρ PQ.1 z
    have hz' : νρ PQ.1 z= -1 := hz.1
    rw [hz']
    ring
  refine ⟨?_,candidate_score_integrable μX PQ.1 (p PQ.1) hRep l u Cd hl ω hω hSlice,?_⟩
  · intro h hh
    have hI := population_riesz_pairing μX PQ.1 (p PQ.1) hRep (q PQ.2) l u Cd hl ω hω hSlice h hh.1 hh.2.1
    refine ⟨?_,hI.2.1.congr (hWAE.mono fun z hz => congrArg (fun a => h z*a) hz)⟩
    rw [hQ]
    exact hI.1
  · intro RS hRS
    obtain ⟨hRepR,hSliceR,_⟩ := hAll RS hRS
    exact ordered_mixed_integrable μX PQ.1 RS.1 (p PQ.1) (p RS.1) hRep hRepR (q RS.2) l u Cd hl ω hω hSlice hSliceR

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [the WAD anchor density lower and upper bounds (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω). Then [Complete original expectation predicate on the UNCHANGED original WAD selected-smooth noShift model,for the stated common domain](goal). -/
lemma original_model_expectations_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (ω : ℝ → ℝ) (hω : WadWeight ω) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
    let model := noShiftLocalModel smooth
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.ExpectationsIntegrable model γ α νm (wadLinearMap ω) binaryMeanScore
      (commonDomain μX G ω (Definitions.selectedGamma continuousGammaSlice phat)) := by
  dsimp only
  apply expectations_integrable μX l u Cd hb.1 G ω hω _
  intro PQ hPQ
  have hWeak := WadAnchorComponents.anchor_weak_domain μX phat hp.1 Cd hd
  have hSelected := WadAnchorComponents.selected_candidate μX Phat phat hp Cd hWeak r l u PQ.1 hPQ.1.1
  exact ⟨hSelected.1,hPQ.1.2,hPQ.2⟩

end Papers.GeneralFunctional.WadOrderedExpectationsDraft

namespace Papers.GeneralFunctional.WadNormalizedAdmissibilityDraft
open WadNormalizedSelectorDraft
/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd). Then [The anchor law and its training marginal belong to the normalized model](goal).

The conclusion in notation is `(Phat, trainingMarginal Phat) ∈ WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r`. -/
lemma anchor_member {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (G : Set X)
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (r : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd) :
    (Phat,trainingMarginal Phat) ∈ normalizedModel μX l u Cd G Phat phat r := by
  refine ⟨⟨WadAnchorComponents.anchor_in_laws μX Phat phat hp l u Cd r hb hd,?_⟩,rfl⟩
  simpa only [anchor_exact] using WadAnchorComponents.anchor_slice_class μX phat l u Cd hb hd

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [the WAD anchor density lower and upper bounds (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd). Then [The original anchor laws with the normalized selected density and actual selected target density form an admissible presentation in the normalized model](goal).

In notation: `Assumptions.AdmissiblePresentation μX intervalReference Measure.count (wadSliceClass l u Cd) (WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r) Phat (trainingMarginal Phat) (WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat Phat) (applicationDensity (μX.prod intervalReference) (fun x => True) (trainingMarginal Phat))`. -/
lemma anchor_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (G : Set X)
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (r : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd) :
    Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd)
      (normalizedModel μX l u Cd G Phat phat r) Phat (trainingMarginal Phat)
      (normalizedSelector μX l u Cd G Phat phat Phat)
      (applicationDensity (μX.prod intervalReference) (fun _ => True) (trainingMarginal Phat)) :=
  candidate_admissible μX l u Cd G Phat phat hp r Phat (trainingMarginal Phat)
    (anchor_member μX l u Cd G Phat phat hp r hb hd)

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω). Then [On the normalized WAD model, every admissible raw presentation supplies the selected global and fibre L2 nuisance versions, the statistical selections are measurable, and the global nuisance classes agree with the fixed fibre L2 slice maps almost everywhere in the covariate](goal).

The conclusion in notation is `have p := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat; have q := applicationDensity (μX.prod intervalReference) fun x => True; have model := WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r; have γC := fun P => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedGamma continuousGammaSlice (p P)); have αC := fun P Q => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)); have Γγ := fun x h => selectedFunctionClass intervalReference (continuousGammaSlice x h); have Γα := fun x h k => selectedFunctionClass intervalReference (wadAlphaSlice ω x h k); Assumptions.BkOwner1 μX intervalReference Measure.count (wadSliceClass l u Cd) model γC αC Γγ Γα continuousGammaSlice (wadAlphaSlice ω) p q ∧ Assumptions.ConditionalSliceDependence μX intervalReference Measure.count (wadSliceClass l u Cd) model γC αC Γγ Γα continuousGammaSlice (wadAlphaSlice ω)`. -/
lemma owner_and_slice {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (G : Set X)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (ω : ℝ → ℝ) (hω : WadWeight ω) :
    let p := normalizedSelector μX l u Cd G Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := normalizedModel μX l u Cd G Phat phat r
    let γC := fun P => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedGamma continuousGammaSlice (p P))
    let αC := fun P Q => selectedFunctionClass (μX.prod intervalReference) (Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q))
    let Γγ := fun x h => selectedFunctionClass intervalReference (continuousGammaSlice x h)
    let Γα := fun x h k => selectedFunctionClass intervalReference (wadAlphaSlice ω x h k)
    Assumptions.BkOwner1 μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model γC αC Γγ Γα continuousGammaSlice (wadAlphaSlice ω) p q ∧
    Assumptions.ConditionalSliceDependence μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model γC αC Γγ Γα continuousGammaSlice (wadAlphaSlice ω) := by
  dsimp only
  have hAll := candidate_admissible μX l u Cd G Phat phat hp r
  have hOwner := WadOwnerComponents.owner μX l u Cd hb.1 ω hω _ _ _ (fun PQ hPQ => hAll PQ.1 PQ.2 hPQ)
  exact ⟨hOwner,WadOwnerComponents.slice_dependence_of_owner μX (Measure.count : Measure Bool) _ _ _ _ _ _ _ _ hOwner⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [There are positive constants L1,L2 with min(L1,L2) at least floor such that, for every model radius, regularity radius and path cap, the normalized WAD selector satisfies nuisance raw C2 regularity, first and mixed derivative bounds, quadratic Taylor remainder bounds, and first-derivative variation bounds](goal).

The conclusion in notation is `have p := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat; have q := applicationDensity (μX.prod intervalReference) fun x => True; ∃ L1 L2, 0 < L1 ∧ 0 < L2 ∧ floor ≤ min L1 L2 ∧ ∀ (rModel r ct : ℝ), have model := WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat rModel; Assumptions.NuisanceTwiceDifferentiable μX intervalReference Measure.count (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK r continuousGammaSlice (wadAlphaSlice ω) ∧ Assumptions.NuisanceDerivativesBounded μX intervalReference Measure.count (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK r continuousGammaSlice (wadAlphaSlice ω) L1 L2 ∧ Assumptions.NuisanceTaylorRemainders μX intervalReference Measure.count (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK r ct continuousGammaSlice (wadAlphaSlice ω) L2 ∧ Assumptions.FirstDerivativeChanges μX intervalReference Measure.count (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK r ct continuousGammaSlice (wadAlphaSlice ω) L1`. -/
lemma normalized_uniform_nuisance_regularity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd : ℝ) (hl : 0 < l) (G : Set X)
    (ω : ℝ → ℝ) (hω : WadWeight ω)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) (floor : ℝ) :
    let p := normalizedSelector μX l u Cd G Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    ∃ L1 L2 : ℝ,0 < L1 ∧ 0 < L2 ∧ floor ≤ min L1 L2 ∧ ∀ rModel r ct : ℝ,
      let model := normalizedModel μX l u Cd G Phat phat rModel
      Assumptions.NuisanceTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK r continuousGammaSlice (wadAlphaSlice ω) ∧
      Assumptions.NuisanceDerivativesBounded μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK r continuousGammaSlice (wadAlphaSlice ω) L1 L2 ∧
      Assumptions.NuisanceTaylorRemainders μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK r ct continuousGammaSlice (wadAlphaSlice ω) L2 ∧
      Assumptions.FirstDerivativeChanges μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK r ct continuousGammaSlice (wadAlphaSlice ω) L1 := by
  dsimp only
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  let C := 1+4*|u| * (1+B)
  let F1 := 8*C*(1+B)/l^2
  let F2 := 32*C*(1+B)^2/l^3
  let Fdelta := 4*(1+B)^2*(2/l^2+2*C^2/l^4)
  let L1 := 1+|floor|+F1+Fdelta
  let L2 := 1+|floor|+F2
  have hC : 0 < C := by dsimp only [C];positivity
  have hF1 : 0 ≤ F1 := by dsimp only [F1];positivity
  have hF2 : 0 ≤ F2 := by dsimp only [F2];positivity
  have hFd : 0 ≤ Fdelta := by dsimp only [Fdelta];positivity
  refine ⟨L1,L2,by dsimp only [L1];positivity,by dsimp only [L2];positivity,
    le_min (by dsimp only [L1];linarith [le_abs_self floor]) (by dsimp only [L2];linarith [le_abs_self floor]),?_⟩
  intro rModel r ct
  have hAnchor : RepresentsDensity (continuousReference μX) Phat
      (normalizedSelector μX l u Cd G Phat phat Phat) := by
    simpa only [anchor_exact] using hp
  let model := normalizedModel μX l u Cd G Phat phat rModel
  have h := WadUniformNuisanceComponents.uniform_nuisance_regularity μX l u Cd hl ω hω B hB.le hWeight model Phat _
    (applicationDensity (μX.prod intervalReference) (fun _ => True) (trainingMarginal Phat)) hAnchor normG normK hG hK floor
  exact h.2.2.2 r ct

end Papers.GeneralFunctional.WadNormalizedAdmissibilityDraft
namespace Papers.GeneralFunctional.WadNormalizedTargetRegularitiesDraft
open WadNormalizedSelectorDraft WadNormalizedAdmissibilityDraft
/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [the positive lower and upper constants `l u` bound `phat` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK). Then [The normalized WAD model admits dominated slice differentiation, and both its slice-integral target and actual statistical target have the stated first and mixed second derivatives on their original feasible local directions and rectangles](goal). -/
lemma normalized_slice_and_actual_target_C2 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd rModel rReg : ℝ) (G : Set X)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (ω : ℝ → ℝ) (hω : WadWeight ω)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let p := normalizedSelector μX l u Cd G Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := normalizedModel μX l u Cd G Phat phat rModel
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let χIntegral := Definitions.CsTargetFunctional (wadLinearMap ω) γ
    let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    Assumptions.SliceDifferentiationUnderIntegral μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg (WadPhysicalSliceComponents.wadTargetSlice ω) ∧
    Assumptions.TargetTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK χIntegral rReg ∧
    Assumptions.TargetTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK χActual rReg := by
  dsimp only
  let p := normalizedSelector μX l u Cd G Phat phat
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let model := normalizedModel μX l u Cd G Phat phat rModel
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
  let χIntegral := Definitions.CsTargetFunctional (wadLinearMap ω) γ
  let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  have hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1 := by intro PQ hPQ;exact hPQ.2
  have hDom := WadTargetRegularityComponents.slice_differentiation_under_integral μX l u Cd hb.1 ω hω model (p Phat) (q (trainingMarginal Phat)) normG normK hG hK rReg hNoShift
  have hRep := (target_representation μX l u Cd hb.1 G Phat phat hp rModel ω hω).1
  have hC2 := TargetSliceRegularityComponents.target_C2_from_slice_hypotheses μX intervalReference
    (Measure.count : Measure Bool) (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg
    (wadLinearMap ω) γ (WadPhysicalSliceComponents.wadTargetSlice ω) hRep hDom
  have hEq : ∀ PQ ∈ model,χActual PQ.1 PQ.2=χIntegral PQ.1 PQ.2 :=
    (target_representation μX l u Cd hb.1 G Phat phat hp rModel ω hω).2
  exact ⟨hDom,hC2,DsTargetRegularityComponents.target_C2_congr_on_model μX intervalReference
    (Measure.count : Measure Bool) (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg χActual χIntegral hEq hC2⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [There are positive Hessian magnitude and variation constants independent of the model radius, regularity radius and path cap, for which the actual fixed weak WAD target satisfies both target Hessian bounds on the normalized model](goal).

The conclusion in notation is `∃ Lchi2 Lchi3, 0 < Lchi2 ∧ 0 < Lchi3 ∧ ∀ (rModel rReg ct : ℝ), have pSelected := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat; have qSelected := applicationDensity (μX.prod intervalReference) fun x => True; have model := WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat rModel; have χActual := fun P _Q => Definitions.WadTarget μX P ω; Assumptions.TargetHessianBounds μX intervalReference Measure.count (wadSliceClass l u Cd) model (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK χActual rReg ct Lchi2 Lchi3`. -/
lemma normalized_actual_target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd : ℝ) (G : Set X)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (ω : ℝ → ℝ) (hω : WadWeight ω)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    ∃ Lchi2 Lchi3 : ℝ,0 < Lchi2 ∧ 0 < Lchi3 ∧ ∀ rModel rReg ct : ℝ,
      let pSelected := normalizedSelector μX l u Cd G Phat phat
      let qSelected := applicationDensity (μX.prod intervalReference) (fun _ => True)
      let model := normalizedModel μX l u Cd G Phat phat rModel
      let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
      Assumptions.TargetHessianBounds μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK χActual rReg ct Lchi2 Lchi3 := by
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  let C := 1+4*|u| * (1+B)
  let K := 2*(1+B)
  let H2 := (4*C/l^2+4*C^2/l^3)*K^2
  let H3 := (2*(2/l^2+2*C^2/l^4)+4*C/l^3+C*(2/l^3+6*C^3/l^6+4*C/l^4))*K^3
  have hl : 0 < l := hb.1
  have hC : 0 ≤ C := by dsimp only [C];positivity
  have hKnonneg : 0 ≤ K := by dsimp only [K];positivity
  have hH2 : 0 ≤ H2 := by dsimp only [H2];positivity
  have hH3 : 0 ≤ H3 := by dsimp only [H3];positivity
  refine ⟨1+H2,1+H3,by positivity,by positivity,?_⟩
  intro rModel rReg ct
  dsimp only
  let pSelected := normalizedSelector μX l u Cd G Phat phat
  let qSelected := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let model := normalizedModel μX l u Cd G Phat phat rModel
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (pSelected P)
  let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  have hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1 := by intro PQ hPQ;exact hPQ.2
  have hRep := (target_representation μX l u Cd hl G Phat phat hp rModel ω hω).1
  have hEq : ∀ PQ ∈ model,χActual PQ.1 PQ.2=Definitions.CsTargetFunctional (wadLinearMap ω) γ PQ.1 PQ.2 :=
    (target_representation μX l u Cd hl G Phat phat hp rModel ω hω).2
  exact WadTargetHessianComponents.target_hessian_bounds μX l u Cd hl ω hω B hB.le hWeight model hNoShift γ hRep χActual hEq
    (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK hG hK rReg ct


/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [There is one positive tuple L1,L2,Lchi2,Lchi3 with min(L1,L2) at least floor such that, for every model radius, regularity radius and path cap, the normalized WAD model satisfies nuisance raw C2 regularity, first and mixed derivative bounds, quadratic remainders, first-derivative changes, differentiation of the slice integrals, target first and mixed differentiability, and Hessian magnitude and variation bounds The positive regularity-neighborhood clause also holds whenever the regularity radius and path cap are positive](goal).

One constant tuple proves all seven original analytic regularity predicates on the SAME normalized model before all independent radii and windows. -/
lemma normalized_shared_regularities {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (G : Set X)
    (ω : ℝ → ℝ) (hω : WadWeight ω)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) (floor : ℝ) :
    ∃ L1 L2 Lchi2 Lchi3 : ℝ,0 < L1 ∧ 0 < L2 ∧ 0 < Lchi2 ∧ 0 < Lchi3 ∧ floor ≤ min L1 L2 ∧
    ∀ rModel rReg ct : ℝ,
      let p := normalizedSelector μX l u Cd G Phat phat
      let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
      let model := normalizedModel μX l u Cd G Phat phat rModel
      let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
      Assumptions.NuisanceTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg continuousGammaSlice (wadAlphaSlice ω) ∧
      Assumptions.NuisanceDerivativesBounded μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg continuousGammaSlice (wadAlphaSlice ω) L1 L2 ∧
      Assumptions.NuisanceTaylorRemainders μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg ct continuousGammaSlice (wadAlphaSlice ω) L2 ∧
      Assumptions.FirstDerivativeChanges μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK rReg ct continuousGammaSlice (wadAlphaSlice ω) L1 ∧
      Assumptions.SliceDifferentiationUnderIntegral μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg (WadPhysicalSliceComponents.wadTargetSlice ω) ∧
      Assumptions.TargetTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK χ rReg ∧
      Assumptions.TargetHessianBounds μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK χ rReg ct Lchi2 Lchi3 ∧
      (0 < rReg → 0 < ct → Assumptions.RegularityNeighborhood rReg ct L1 L2 Lchi2 Lchi3) := by
  obtain ⟨L1,L2,hL1,hL2,hFloor,hN⟩ := normalized_uniform_nuisance_regularity μX Phat phat hp l u Cd hb.1 G ω hω normG normK hG hK floor
  obtain ⟨Lchi2,Lchi3,hChi2,hChi3,hH⟩ := normalized_actual_target_hessian_bounds μX Phat phat hp l u Cd G hb ω hω normG normK hG hK
  refine ⟨L1,L2,Lchi2,Lchi3,hL1,hL2,hChi2,hChi3,hFloor,?_⟩
  intro rModel rReg ct
  obtain ⟨hNuC2,hNuBound,hTaylor,hChange⟩ := hN rModel rReg ct
  obtain ⟨hDDI,_hIntegralC2,hActualC2⟩ := normalized_slice_and_actual_target_C2 μX Phat phat hp l u Cd rModel rReg G hb ω hω normG normK hG hK
  refine ⟨hNuC2,hNuBound,hTaylor,hChange,hDDI,hActualC2,hH rModel rReg ct,?_⟩
  intro hr hc
  exact ⟨hr,hc,hL1,hL2,hChi2,hChi3⟩

end Papers.GeneralFunctional.WadNormalizedTargetRegularitiesDraft
namespace Papers.GeneralFunctional.WadFrameworkPrimitivesDraft

/-- [The WAD density slice class is convex](goal).

In notation: `Convex ℝ (wadSliceClass l u Cd)`. -/
lemma slice_convex (l u Cd : ℝ) : Convex ℝ (wadSliceClass l u Cd) := by
  intro f hf g hg a b ha hb hab
  refine ⟨?_,?_⟩
  · intro y
    change ContDiffOn ℝ 1 (fun d => a*f (d,y)+b*g (d,y)) (Set.Icc 0 1)
    exact (contDiffOn_const.mul (hf.1 y)).add (contDiffOn_const.mul (hg.1 y))
  · intro d hd y
    have hdf := (hf.1 y).differentiableOn (by norm_num) d hd
    have hdg := (hg.1 y).differentiableOn (by norm_num) d hd
    have hDer : derivWithin (fun v => (a • f+b • g) (v,y)) (Set.Icc 0 1) d=
        a*derivWithin (fun v => f (v,y)) (Set.Icc 0 1) d+
        b*derivWithin (fun v => g (v,y)) (Set.Icc 0 1) d := by
      change derivWithin (fun v => a*f (v,y)+b*g (v,y)) (Set.Icc 0 1) d=_
      have hAdd := derivWithin_add (hdf.const_mul a) (hdg.const_mul b)
      rw [derivWithin_const_mul a hdf,derivWithin_const_mul b hdg] at hAdd
      exact hAdd
    have hL : a*(l/2)+b*(l/2)=l/2 := by rw [← add_mul,hab,one_mul]
    have hU : a*(2*u)+b*(2*u)=2*u := by rw [← add_mul,hab,one_mul]
    have hC : a*(2*Cd)+b*(2*Cd)=2*Cd := by rw [← add_mul,hab,one_mul]
    have hF := hf.2 d hd y
    have hG := hg.2 d hd y
    refine ⟨?_,?_,?_⟩
    · change l/2 ≤ a*f (d,y)+b*g (d,y)
      linarith [mul_le_mul_of_nonneg_left hF.1 ha,mul_le_mul_of_nonneg_left hG.1 hb]
    · change a*f (d,y)+b*g (d,y) ≤ 2*u
      linarith [mul_le_mul_of_nonneg_left hF.2.1 ha,mul_le_mul_of_nonneg_left hG.2.1 hb]
    · rw [hDer]
      calc
        _ ≤ |a*derivWithin (fun v => f (v,y)) (Set.Icc 0 1) d|+
            |b*derivWithin (fun v => g (v,y)) (Set.Icc 0 1) d| := abs_add_le _ _
        _ = a*|derivWithin (fun v => f (v,y)) (Set.Icc 0 1) d|+
            b*|derivWithin (fun v => g (v,y)) (Set.Icc 0 1) d| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
        _ ≤ a*(2*Cd)+b*(2*Cd) := add_le_add (mul_le_mul_of_nonneg_left hF.2.2 ha) (mul_le_mul_of_nonneg_left hG.2.2 hb)
        _ = 2*Cd := hC

/-- Assume [membership or inclusion `h ∈ wadSliceClass l u Cd`](hyp:hh). Then [Integrability uses only interval continuity; arbitrary off-interval raw values need not be measurable](goal).

The conclusion in notation is `Integrable h (intervalReference.prod Measure.count)`. -/
lemma slice_integrable (l u Cd : ℝ) (h : ℝ × Bool → ℝ) (hh : h ∈ wadSliceClass l u Cd) :
    Integrable h (intervalReference.prod (Measure.count : Measure Bool)) := by
  classical
  let : SigmaFinite intervalReference := by unfold intervalReference;infer_instance
  let S := Set.Icc (0 : ℝ) 1
  let ht := S.piecewise (fun d => h (d,true)) (fun _ => 0)
  let hf := S.piecewise (fun d => h (d,false)) (fun _ => 0)
  have htm : Measurable ht := (hh.1 true).continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  have hfm : Measurable hf := (hh.1 false).continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  let k : ℝ × Bool → ℝ := fun z => if z.2=true then ht z.1 else hf z.1
  have hkm : Measurable k := Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (htm.comp measurable_fst) (hfm.comp measurable_fst)
  have hDose := (Measure.quasiMeasurePreserving_fst (μ := intervalReference) (ν := (Measure.count : Measure Bool))).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ d ∂intervalReference,d ∈ S)
  have heq : k =ᵐ[intervalReference.prod (Measure.count : Measure Bool)] h := by
    filter_upwards [hDose] with z hz
    rcases z with ⟨d,y⟩
    change d ∈ S at hz
    cases y <;> simp [k,ht,hf,Set.piecewise,hz]
  have hAE := hkm.aestronglyMeasurable.congr heq
  apply (integrable_prod_iff' hAE).mpr
  constructor
  · exact ae_of_all _ fun y => (hh.1 y).continuousOn.integrableOn_Icc
  · exact Integrable.of_finite

/-- [The physical WAD slice class is convex and consists of integrable functions](goal). -/
lemma slice_class_convex (l u Cd : ℝ) :
    Assumptions.SliceClassConvex intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) :=
  ⟨slice_convex l u Cd,fun h hh => slice_integrable l u Cd h hh⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint direction_norm_witnesses in WadPresentationRepair; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [There exist training and target direction gauges that are direction norms and whose values on every bounded measurable covariate modulation of an integrable density are bounded by the modulation cap times the original gauge](goal).

The conclusion in notation is `∃ normG normK, IsDirectionNorm (continuousReference μX) normG ∧ IsDirectionNorm (μX.prod intervalReference) normK ∧ (∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ (z : X), |ψ z| ≤ C) → ∀ (g : (X × ℝ) × Bool → ℝ), Integrable g (continuousReference μX) → normG ((continuousReference μX).withDensityᵥ fun o => ψ o.1.1 * g o) ≤ ENNReal.ofReal C * normG ((continuousReference μX).withDensityᵥ g)) ∧ ∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ (z : X), |ψ z| ≤ C) → ∀ (k : X × ℝ → ℝ), Integrable k (μX.prod intervalReference) → normK ((μX.prod intervalReference).withDensityᵥ fun z => ψ z.1 * k z) ≤ ENNReal.ofReal C * normK ((μX.prod intervalReference).withDensityᵥ k)`. -/
lemma direction_norm_witnesses {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] :
    ∃ normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞,
    ∃ normK : SignedMeasure (X × ℝ) → ℝ≥0∞,
      IsDirectionNorm (continuousReference μX) normG ∧ IsDirectionNorm (μX.prod intervalReference) normK ∧
      (∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
        ∀ g : (X × ℝ) × Bool → ℝ, Integrable g (continuousReference μX) →
          normG ((continuousReference μX).withDensityᵥ (fun o => ψ o.1.1*g o)) ≤ ENNReal.ofReal C*normG ((continuousReference μX).withDensityᵥ g)) ∧
      (∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
        ∀ k : X × ℝ → ℝ, Integrable k (μX.prod intervalReference) →
          normK ((μX.prod intervalReference).withDensityᵥ (fun z => ψ z.1*k z)) ≤ ENNReal.ofReal C*normK ((μX.prod intervalReference).withDensityᵥ k)) := by
  let : SigmaFinite intervalReference := by unfold intervalReference;infer_instance
  exact ReferenceDirectionNormComponents.direction_norm_and_modulation_witnesses μX intervalReference (Measure.count : Measure Bool)

/-- [The training and target reference-density gauges are direction norms, and each gauge of a covariate-modulated integrable density is at most the modulation absolute-value bound times its unmodulated gauge](goal).

The conclusion in notation is `have normG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX); have normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference); IsDirectionNorm (continuousReference μX) normG ∧ IsDirectionNorm (μX.prod intervalReference) normK ∧ (∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ (z : X), |ψ z| ≤ C) → ∀ (g : (X × ℝ) × Bool → ℝ), Integrable g (continuousReference μX) → normG ((continuousReference μX).withDensityᵥ fun o => ψ o.1.1 * g o) ≤ ENNReal.ofReal C * normG ((continuousReference μX).withDensityᵥ g)) ∧ ∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ (z : X), |ψ z| ≤ C) → ∀ (k : X × ℝ → ℝ), Integrable k (μX.prod intervalReference) → normK ((μX.prod intervalReference).withDensityᵥ fun z => ψ z.1 * k z) ≤ ENNReal.ofReal C * normK ((μX.prod intervalReference).withDensityᵥ k)`. -/
lemma direction_norm_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] :
    let normG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX);
    let normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference);
      IsDirectionNorm (continuousReference μX) normG ∧ IsDirectionNorm (μX.prod intervalReference) normK ∧
      (∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
        ∀ g : (X × ℝ) × Bool → ℝ, Integrable g (continuousReference μX) →
          normG ((continuousReference μX).withDensityᵥ (fun o => ψ o.1.1*g o)) ≤ ENNReal.ofReal C*normG ((continuousReference μX).withDensityᵥ g)) ∧
      (∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
        ∀ k : X × ℝ → ℝ, Integrable k (μX.prod intervalReference) →
          normK ((μX.prod intervalReference).withDensityᵥ (fun z => ψ z.1*k z)) ≤ ENNReal.ofReal C*normK ((μX.prod intervalReference).withDensityᵥ k)) := by
  let : SigmaFinite intervalReference := by unfold intervalReference;infer_instance
  let : SigmaFinite (continuousReference μX) := by unfold continuousReference;infer_instance
  dsimp only
  refine ⟨ReferenceDirectionNormComponents.gauge_isDirectionNorm _,ReferenceDirectionNormComponents.gauge_isDirectionNorm _,?_,?_⟩
  · intro ψ C hψ hC g hg
    exact ReferenceDirectionNormComponents.gauge_modulation (continuousReference μX) (fun o => ψ o.1.1) g
      (hψ.comp measurable_fst.fst) hg C (fun o => hC o.1.1)
  · intro ψ C hψ hC k hk
    exact ReferenceDirectionNormComponents.gauge_modulation (μX.prod intervalReference) (fun z => ψ z.1) k
      (hψ.comp measurable_fst) hk C (fun z => hC z.1)

end Papers.GeneralFunctional.WadFrameworkPrimitivesDraft

namespace Papers.GeneralFunctional.WadNormalizedFrameworkDraft
open WadNormalizedSelectorDraft WadNormalizedAdmissibilityDraft WadCommonDomainDraft
open WadPopulationRieszDraft WadNormalizedTargetRegularitiesDraft WadActualCurvatureDraft

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [positivity of `rModel`](hyp:hr); [the WAD anchor density lower and upper bounds (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd); [measurability of the set (`MeasurableSet G`)](hyp:hGM); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, x ∈ G`](hyp:hG); [the quantified membership requirements `∀ x ∈ G, (fun dy => phat ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchorSlice); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω). Then [ALL29 original framework conjuncts use ONE fixed G/domain/Phi/norm pair/constant tuple/main tuple on the SAME proposed model](goal).

In notation: `ApplicationFramework μX intervalReference Measure.count (wadSliceClass l u Cd) (WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat rModel) Phat (trainingMarginal Phat) (WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat) (applicationDensity (μX.prod intervalReference) fun x => True) continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore (fun P _Q => Definitions.WadTarget μX P ω) false floor`. -/
lemma normalized_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd rModel : ℝ) (hr : 0 < rModel)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchorSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (floor : ℝ) :
    ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd)
      (normalizedModel μX l u Cd G Phat phat rModel) Phat (trainingMarginal Phat)
      (normalizedSelector μX l u Cd G Phat phat) (applicationDensity (μX.prod intervalReference) (fun _ => True))
      continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore
      (fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω) false floor := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  let p := normalizedSelector μX l u Cd G Phat phat
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let qhat := q (trainingMarginal Phat)
  let model := normalizedModel μX l u Cd G Phat phat rModel
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge (continuousReference μX)
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference)
  let H := commonDomain μX G ω (Definitions.selectedGamma continuousGammaSlice phat)
  let Φ : X → (ℝ × Bool → ℝ) → (ℝ → ℝ) → ℝ := WadPhysicalSliceComponents.wadTargetSlice ω
  let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  have hSelf : p Phat=phat := anchor_exact μX l u Cd G Phat phat
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference) (Measure.count : Measure Bool) Phat phat hp
  have hq : RepresentsDensity (μX.prod intervalReference) (trainingMarginal Phat) qhat :=
    ApplicationDensityComponents.application_density_represents _ _ _ _ hMarg
  obtain ⟨hNG,hNK,hModG,hModK⟩ := WadFrameworkPrimitivesDraft.direction_norm_data μX
  have hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model PQ.1 PQ.2 (p PQ.1) (q PQ.2) :=
    fun PQ hPQ => candidate_admissible μX l u Cd G Phat phat hp rModel PQ.1 PQ.2 hPQ
  have hBaseAd := anchor_admissible μX l u Cd G Phat phat hp rModel hb hd
  have hOwner := owner_and_slice μX Phat phat hp l u Cd rModel G hb ω hω
  have hAnchorWeak := WadAnchorComponents.anchor_weak_domain μX phat hp.1 Cd hd
  have hAllNorm : ∀ PQ ∈ model,RepresentsDensity (continuousReference μX) PQ.1 (p PQ.1) ∧
      (∀ x ∈ G,(fun dy : ℝ × Bool => p PQ.1 ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) ∧
      (∀ x ∉ G,∀ v y,p PQ.1 ((x,v),y)=phat ((x,v),y)) ∧ PQ.2=trainingMarginal PQ.1 := by
    intro PQ hPQ
    have hAd := hAdAll PQ hPQ
    have hReg := selector_regular_on_smooth μX l u Cd G Phat phat hp.1 hAnchorWeak hG hAnchorSlice PQ.1
      ⟨p PQ.1,hAd.2.1,hPQ.1.2⟩
    exact ⟨hAd.2.1,hReg.2.1,hReg.2.2,hPQ.2⟩
  have hRiesz := normalized_linear_riesz_objects μX l u Cd hb.1 G hG ω hω phat model p q hAllNorm
  have hExpect := WadOrderedExpectationsDraft.expectations_integrable μX l u Cd hb.1 G ω hω
    (Definitions.selectedGamma continuousGammaSlice phat) model p q (fun PQ hPQ => ⟨(hAdAll PQ hPQ).2.1,hPQ.1.2,hPQ.2⟩)
  have hTarget := target_representation μX l u Cd hb.1 G Phat phat hp rModel ω hω
  obtain ⟨L1,L2,Lchi2,Lchi3,hL1,hL2,hChi2,hChi3,hFloor,hRegular⟩ :=
    normalized_shared_regularities μX Phat phat hp l u Cd hb G ω hω nG nK hNG hNK floor
  obtain ⟨d0,d1,e0,e1,dc,ct,hMain,hInv,hTwo,hMixed,hParam,hMod,hExtra⟩ :=
    full_normalized_main_directions μX Phat phat qhat hp hq l u rModel Cd hr hb hd G hGM hG hAnchorSlice ω hω
  obtain ⟨hNuC2,hNuBound,hTaylor,hChange,hDDI,hActualC2,hHessian,hNeigh⟩ := hRegular rModel 1 ct
  change ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model
    Phat (trainingMarginal Phat) p q continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore χ false floor
  dsimp only [ApplicationFramework]
  refine ⟨nG,nK,H,Φ,1,ct,L1,L2,Lchi2,Lchi3,d0,d1,e0,e1,dc,
    hNG,hNK,hModG,hModK,hBaseAd,WadFrameworkPrimitivesDraft.slice_class_convex l u Cd,
    hOwner.1,hOwner.2,hRiesz,hExpect,hTarget.1,hTarget.2,hDDI,hFloor,hNeigh (by norm_num) hMain.1,
    hNuC2,hNuBound,hTaylor,hChange,hActualC2,hHessian,hMain,?_,?_,hMixed,hParam,hMod rfl,hExtra,?_⟩
  · simpa only [hSelf] using hInv
  · simpa only [hSelf] using hTwo
  · intro RS hRS
    have hData := candidate_data μX l u Cd G Phat phat hp rModel RS.1 RS.2 hRS
    exact WadTargetComponents.raw_score_moment μX RS.1 (p RS.1) hData.1 l u hb.1 hData.2.2.2

end Papers.GeneralFunctional.WadNormalizedFrameworkDraft
namespace Papers.GeneralFunctional.TargetModelCongruenceDraft
/-- Assume [the quantified identities and implications `∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2`](hyp:hEq), and [positivity `0 < a`](hyp:ha), and [positivity `0 < b`](hyp:hb), and [probability-law realizations of the exact two-parameter signed sums with admissible literal raw density presentations throughout the closed rectangle (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d e a b`)](hyp:hPresented). Then [Targets agreeing on the presented two-parameter path have equal second raw derivatives](goal).

The conclusion in notation is `targetSecondRaw μ₁ μ₂ μW P Q χ d e = targetSecondRaw μ₁ μ₂ μW P Q ψ d e`. -/
lemma second_congr_on_presented {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d e : RawDirection (Z₁ × Z₂) W)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hPresented : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e a b) :
    targetSecondRaw μ₁ μ₂ μW P Q χ d e=targetSecondRaw μ₁ μ₂ μW P Q ψ d e := by
  have heq : (fun s => deriv (fun t => χ
      (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t)
      (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t)) 0) =ᶠ[𝓝 0]
    (fun s => deriv (fun t => ψ
      (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t)
      (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t)) 0) := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    have hAd := Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q d e a b s t hPresented
      (abs_lt.mpr hs).le (abs_lt.mpr ht).le
    exact hEq _ hAd.1
  exact heq.deriv_eq


/-- Assume [the quantified identities and implications `∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2`](hyp:hEq), and [a positive common local radius realizing both signed probability-law paths in the model with finite selected density distances (`Assumptions.JointDirectionLocalPath ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) pSel qSel model P Q (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2)`)](hyp:hPath). Then [Targets agreeing on the joint path have equal first raw derivatives along that direction](goal).

The conclusion in notation is `targetFirstRaw μ₁ μ₂ μW P Q χ d = targetFirstRaw μ₁ μ₂ μW P Q ψ d`. -/
lemma first_congr_on_joint_path {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pSel : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qSel : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W)
    (hPath : Assumptions.JointDirectionLocalPath ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) pSel qSel model P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2)) :
    targetFirstRaw μ₁ μ₂ μW P Q χ d=targetFirstRaw μ₁ μ₂ μW P Q ψ d := by
  obtain ⟨a,ha,hData⟩ := hPath
  have heq : (fun t => χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) =ᶠ[𝓝 0]
    (fun t => ψ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    obtain ⟨R,S,hR,hS,hMember,_hDistP,_hDistQ⟩ := hData t (abs_lt.mpr ht).le
    have hPR : R=signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t :=
      Case1FeasibilityComponents.probability_eq_of_signed _ _ (hR.trans (signedPathLaw_realizes P _ t ⟨R,hR⟩).symm)
    have hSQ : S=signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t :=
      Case1FeasibilityComponents.probability_eq_of_signed _ _ (hS.trans (signedPathLaw_realizes Q _ t ⟨S,hS⟩).symm)
    rw [← hPR,← hSQ]
    exact hEq (R,S) hMember
  exact heq.deriv_eq

/-- Assume [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [for every `PQ ∈ model`, `χ PQ.1 PQ.2` equals `ψ PQ.1 PQ.2`](hyp:hEq); [the target Hessian is bounded by the stated second-order constant times both direction sizes, and its variation along feasible paths by the stated third-order constant times absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK ψ r ct L2 L3`)](hyp:hBounds). Then [Agreement of the targets on the model transports the stated target-Hessian magnitude and variation bounds to `χ`](goal). -/
lemma hessian_bounds_congr {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (r ct L2 L3 : ℝ) (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (hBounds : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK ψ r ct L2 L3) :
    Assumptions.TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK χ r ct L2 L3 := by
  intro P Q p q hBase
  have h := hBounds P Q p q hBase
  constructor
  · intro d e hd he hRect
    rw [DsTargetHessianComponents.target_second_congr_on_rectangle μ₁ μ₂ μW M model phat qhat r χ ψ hEq P Q p q d e hRect]
    exact h.1 d e hd he hRect
  · intro d d0 d1 a t hPath hd0 hd1 hRect
    dsimp only
    intro hEndRect
    have hBaseEq := DsTargetHessianComponents.target_second_congr_on_rectangle μ₁ μ₂ μW M model phat qhat r χ ψ hEq P Q p q d0 d1 hRect
    have hEndEq := DsTargetHessianComponents.target_second_congr_on_rectangle μ₁ μ₂ μW M model phat qhat r χ ψ hEq
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) d0 d1 hEndRect
    rw [hEndEq,hBaseEq]
    exact h.2 d d0 d1 a t hPath hd0 hd1 hRect hEndRect

/-- Assume [the signed-measure norm functional `normG` of type `SignedMeasure ((Z₁ × Z₂) × W) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (Z₁ × Z₂) → ENNReal`](hyp:normK); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ model, χ PQ.1 PQ.2 = ψ PQ.1 PQ.2`](hyp:hEq); [a positive value of ct and finiteness plus joint-perturbation feasibility of each of the four main raw directions (`Assumptions.MainDirectionsAt μ₁ μ₂ μW model P Q pSel qSel normG normK d0 d1 e0 e1 ct`)](hyp:hAt); [feasible two-step modulated main-direction rectangles (`Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model P Q phat qhat d0 d1 e0 e1 ct`)](hyp:hTwo); [nonzero target mixed curvature in both specified direction orders (`Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW P Q ψ d0 d1 e0 e1`)](hyp:hCurv); [a finite feasible parametric direction with nonzero first target derivative (`Assumptions.ParametricDirectionAt μ₁ μ₂ μW model P Q pSel qSel normG normK ψ dc`)](hyp:hParam). Then [Agreement of two targets on the actual model transfers both the nonzero mixed-curvature and nonzero parametric-direction conditions](goal).

In notation: `Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW P Q χ d0 d1 e0 e1 ∧ Assumptions.ParametricDirectionAt μ₁ μ₂ μW model P Q pSel qSel normG normK χ dc`. -/
lemma main_target_atoms_congr {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pSel : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ) (qSel : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d0 d1 e0 e1 dc : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
    (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (hAt : Assumptions.MainDirectionsAt μ₁ μ₂ μW model P Q pSel qSel normG normK d0 d1 e0 e1 ct)
    (hTwo : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model P Q phat qhat d0 d1 e0 e1 ct)
    (hCurv : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW P Q ψ d0 d1 e0 e1)
    (hParam : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model P Q pSel qSel normG normK ψ dc) :
    Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW P Q χ d0 d1 e0 e1 ∧
    Assumptions.ParametricDirectionAt μ₁ μ₂ μW model P Q pSel qSel normG normK χ dc := by
  have hCenter : ∀ d ∈ ({d0,d1,e0,e1} : Set (RawDirection (Z₁ × Z₂) W)),RawCentered μ₁ μ₂ μW d := by
    intro d hd
    have hD := (hAt.2 d hd).2.density
    exact ⟨hD.1,hD.2.1⟩
  have hOne (d : RawDirection (Z₁ × Z₂) W) : modulateRaw (fun _ : Z₁ => (1 : ℝ)) d=d := by
    apply Prod.ext <;> funext z <;> simp only [modulateRaw,one_mul]
  have hRects := hTwo (fun _ => 1) measurable_const (fun _ => by norm_num)
  simp only [hOne] at hRects
  have hRectD := hRects.1 (hCenter d0 (by simp)) (hCenter d1 (by simp))
  have hRectE := hRects.2 (hCenter e0 (by simp)) (hCenter e1 (by simp))
  have hEqD := second_congr_on_presented μ₁ μ₂ μW M model χ ψ hEq P Q phat qhat d0 d1 ct ct hAt.1 hAt.1 hRectD
  have hEqE := second_congr_on_presented μ₁ μ₂ μW M model χ ψ hEq P Q phat qhat e0 e1 ct ct hAt.1 hAt.1 hRectE
  have hEqFirst := first_congr_on_joint_path μ₁ μ₂ μW model χ ψ hEq P Q pSel qSel dc hParam.2.1.path
  refine ⟨⟨?_,?_⟩,hParam.1,hParam.2.1,?_⟩
  · rw [hEqD]
    exact hCurv.1
  · rw [hEqE]
    exact hCurv.2
  · rw [hEqFirst]
    exact hParam.2.2

/-- Assume [the quantified identities and implications `∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2`](hyp:hEq), and [direction norms and modulation bounds, a common dense function domain, target-slice representation, positive regularity constants above the specified floor, selected-version ownership, Riesz and integrability identities, nuisance and target calculus, finite feasible invariant main directions with curvature and modulation, and the modelwise score moment, including the flag-dependent diagonal curvature (`ApplicationFramework μ₁ μ₂ μW M model P Q p q valueγ valueα m1 ρ ψ false floor`)](hyp:hFrame). Then [The application framework with quadratic flag false transfers to the specified target and nuisance versions on the same model, preserving direction gauges, common domain, ownership, Riesz and integrability identities, nuisance and target calculus, feasible invariant directions, curvature and score moments](goal).

The conclusion in notation is `ApplicationFramework μ₁ μ₂ μW M model P Q p q valueγ valueα m1 ρ χ false floor`. -/
lemma framework_false_congr_on_model {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ) (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ) (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (m1 : Z₁ × Z₂ → (Z₁ × Z₂ → ℝ) → ℝ) (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
    (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ) (floor : ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (hFrame : ApplicationFramework μ₁ μ₂ μW M model P Q p q valueγ valueα m1 ρ ψ false floor) :
    ApplicationFramework μ₁ μ₂ μW M model P Q p q valueγ valueα m1 ρ χ false floor := by
  obtain ⟨normG,normK,domain,Φ,r,ct,L1,L2,Lchi2,Lchi3,d0,d1,e0,e1,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,hChiEq,hDom,hFloor,hNeigh,
    hC2,hDeriv,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,_hPure,hScore⟩ := hFrame
  have hMain := main_target_atoms_congr μ₁ μ₂ μW M model P Q p q (p P) (q Q) normG normK d0 d1 e0 e1 dc ct χ ψ hEq hAt hTwo hCurv hParam
  have hTC2 := DsTargetRegularityComponents.target_C2_congr_on_model μ₁ μ₂ μW M model (p P) (q Q) normG normK r χ ψ hEq hTargetC2
  have hHess := hessian_bounds_congr μ₁ μ₂ μW M model (p P) (q Q) normG normK r ct Lchi2 Lchi3 χ ψ hEq hHessian
  refine ⟨normG,normK,domain,Φ,r,ct,L1,L2,Lchi2,Lchi3,d0,d1,e0,e1,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,?_,hDom,hFloor,hNeigh,
    hC2,hDeriv,hTaylor,hChange,hTC2,hHess,hAt,hInv,hTwo,hMain.1,hMain.2,hMod,?_,hScore⟩
  · intro RS hRS
    exact (hEq RS hRS).trans (hChiEq RS hRS)
  · intro hFalse
    cases hFalse

end Papers.GeneralFunctional.TargetModelCongruenceDraft

namespace Papers.GeneralFunctional.WadNormalizedRateDraft
open WadNormalizedFrameworkDraft WadNormalizedSelectorDraft WadNormalizedAdmissibilityDraft

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positivity `0 < r`](hyp:hr), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [measurability of the set `G`](hyp:hGM), and [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ G`](hyp:hG), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchor), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω). Then [The normalized WAD model, its selected nuisances, binary mean score and WAD moment map satisfy the application framework for the integral target, with the quadratic flag false and the specified floor](goal).

The conclusion in notation is `have p := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat; have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); ApplicationFramework μX intervalReference Measure.count (wadSliceClass l u Cd) (WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r) Phat (trainingMarginal Phat) p (applicationDensity (μX.prod intervalReference) fun x => True) continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore (Definitions.CsTargetFunctional (wadLinearMap ω) γ) false floor`. -/
lemma integral_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchor : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (floor : ℝ) :
    let p := normalizedSelector μX l u Cd G Phat phat
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd)
      (normalizedModel μX l u Cd G Phat phat r) Phat (trainingMarginal Phat) p
      (applicationDensity (μX.prod intervalReference) (fun _ => True))
      continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore
      (Definitions.CsTargetFunctional (wadLinearMap ω) γ) false floor := by
  have hFrame := normalized_framework μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchor ω hω floor
  have hEq := (target_representation μX l u Cd hb.1 G Phat phat hp r ω hω).2
  exact TargetModelCongruenceDraft.framework_false_congr_on_model μX intervalReference (Measure.count : Measure Bool)
    (wadSliceClass l u Cd) _ Phat (trainingMarginal Phat) _ _ continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore
    _ _ floor (fun PQ hPQ => (hEq PQ hPQ).symm) hFrame

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positivity `0 < r`](hyp:hr), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [measurability of the set `G`](hyp:hGM), and [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ G`](hyp:hG), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchorSlice), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.WadSlicingNondegeneracy μX`)](hyp:hNondeg), and [the confidence level strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ), and [positivity `0 < cmin`](hyp:hFloor). Then [The selected normalized WAD nuisances and their integral target satisfy the concrete lower-rate property on the normalized model, with quadratic flag false Explicitly, one positive C works for every pair of vanishing radii eventually bounded below by cmin/√n, with a sequence-dependent threshold after which the fitted-class minimax quantile risk is at least C(εγ(n)εα(n)+1/√n)](goal).

The conclusion in notation is `have p := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat; have q := applicationDensity (μX.prod intervalReference) fun x => True; have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q); have χ := Definitions.CsTargetFunctional (wadLinearMap ω) γ; ConcreteLowerRate χ γ α (WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r) Phat (trainingMarginal Phat) ξ cmin ⋯ false`. -/
lemma integral_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchorSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := normalizedSelector μX l u Cd G Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := Definitions.CsTargetFunctional (wadLinearMap ω) γ
    ConcreteLowerRate χ γ α (normalizedModel μX l u Cd G Phat phat r) Phat (trainingMarginal Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  let : IsProbabilityMeasure intervalReference := ⟨by simp [intervalReference,Real.volume_Icc]⟩
  let M := wadSliceClass l u Cd
  let ν := μX.prod intervalReference
  let μ := continuousReference μX
  let Qhat := trainingMarginal Phat
  let p := normalizedSelector μX l u Cd G Phat phat
  let q := applicationDensity ν (fun _ => True)
  let model := normalizedModel μX l u Cd G Phat phat r
  let coupling := fun R S => (R,S) ∈ model
  let γ := fun R => Definitions.selectedGamma continuousGammaSlice (p R)
  let α := fun R S => Definitions.selectedAlpha (wadAlphaSlice ω) (p R) (q S)
  let χ := Definitions.CsTargetFunctional (wadLinearMap ω) γ
  let νρ := fun R => conditionalScoreDerivative (Measure.count : Measure Bool) (p R) binaryMeanScore (γ R)
  let νm := fun R S z => -α R S z*νρ R z
  let γC := fun R => selectedFunctionClass ν (γ R)
  let αC := fun R S => selectedFunctionClass ν (α R S)
  let Γγ := fun (x : X) h => selectedFunctionClass intervalReference (continuousGammaSlice x h)
  let Γα := fun (x : X) h k => selectedFunctionClass intervalReference (wadAlphaSlice ω x h k)
  have hFrame := integral_framework μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω 0
  have hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := fun PQ hPQ => candidate_admissible μX l u Cd G Phat phat hp r PQ.1 PQ.2 hPQ
  have hModelEq : feasibleModel μX intervalReference (Measure.count : Measure Bool) M p q coupling=model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX intervalReference (Measure.count : Measure Bool) M model p q hAdAll
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L1,L2,Lchi2,Lchi3,d0,d1,e0,e1,dc,
    hNG,hNK,hModG,hModK,hBase,hConv,hOwner,hSlice,hRiesz,hInt,hRep,_hChiEq,hDom,_hFloorFrame,hNeigh,
    hC2,hDeriv,hTaylor,hChange,hTC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,hPure,hScore⟩ := hFrame
  have hDirections : Assumptions.MainDirectionsWith μX intervalReference (Measure.count : Measure Bool) M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ continuousGammaSlice (wadAlphaSlice ω) true false :=
    ⟨d0,d1,e0,e1,dc,ct,hAt,hInv,hTwo,hCurv,hParam,fun _ => hMod,hPure⟩
  have hSelf : p Phat=phat := anchor_exact μX l u Cd G Phat phat
  have hQBounds := WadTargetCoefficientComponents.target_density_bounds μX l u Cd model Phat Qhat (p Phat) (q Qhat) hBase rfl
  have hDensity : Assumptions.DensityBounded μ ν Phat Qhat (p Phat) (q Qhat) := by
    refine ⟨l/2,4*u,hBase.2.1,hBase.2.2.1,half_pos hb.1,(by obtain ⟨z,hz⟩ := hQBounds.exists;linarith [hz.1,hz.2,hb.1]),?_,?_⟩
    · rw [hSelf]
      exact hb.2.2.mono fun o ho => ⟨by linarith [ho.1,hb.1],by linarith [ho.2,hb.2.1]⟩
    · exact hQBounds.mono fun z hz => ⟨by linarith [hz.1,hb.1],hz.2⟩
  have hNontrivial : Assumptions.CondSpaceNontrivial μX := by
    simpa only [Assumptions.CondSpaceNontrivial,Definitions.NondegeneracyIndex] using Classical.choice hNondeg
  obtain ⟨_δ,_hδ,C,hC,hRate⟩ := MainMixedBias
    (μ₁ := μX) (μ₂ := intervalReference) (μW := (Measure.count : Measure Bool))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := (wadLinearMap ω)) (ρ := binaryMeanScore)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γC) (αClass := αC)
    (Γγ := Γγ) (Γα := Γα) (valueγ := continuousGammaSlice) (valueα := (wadAlphaSlice ω))
    (Φ := Φ) (r := rReg) (ct := ct) (L₁ := L1) (L₂ := L2) (Lχ₂ := Lchi2) (Lχ₃ := Lchi3)
    (cmin := cmin) (ξ := ξ)
    (h_anchor := by simpa only [hModelEq] using hBase)
    (h_normG := hNG) (h_normK := hNK) (h_normModG := hModG) (h_normModK := hModK)
    (h_density := hDensity) (h_nontrivial := hNontrivial) (h_convex := hConv)
    (h_slice := by simpa only [hModelEq] using hSlice)
    (h_riesz := by simpa only [hModelEq] using hRiesz)
    (h_integrable := by simpa only [hModelEq] using hInt)
    (h_representation := by simpa only [hModelEq] using hRep)
    (h_dominated := by simpa only [hModelEq] using hDom)
    (h_neighborhood := hNeigh)
    (h_nuisanceC2 := by simpa only [hModelEq] using hC2)
    (h_nuisanceBounds := by simpa only [hModelEq] using hDeriv)
    (h_remainder := by simpa only [hModelEq] using hTaylor)
    (h_change := by simpa only [hModelEq] using hChange)
    (h_targetC2 := by simpa only [hModelEq] using hTC2)
    (h_hessian := by simpa only [hModelEq] using hHessian)
    (h_directions := by simpa only [hModelEq] using hDirections)
    (h_owner := by simpa only [hModelEq] using hOwner)
    (h_quantile := hξ) (h_floorConstant := hFloor)
    (h_affine := AteApplicationComponents.binary_score_affine)
    (h_score := by simpa only [hModelEq] using hScore)
  change ConcreteLowerRate χ γ α model Phat Qhat ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  have hReg := AteConcreteApplicationComponents.example_regime_main_floor cmin εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hReg.1 hReg.2
  refine ⟨N,?_⟩
  intro n hn hN
  have hBound := hLarge n hn hN
  simp only [hModelEq] at hBound
  change ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+0+(Real.sqrt n)⁻¹)) ≤ _
  simpa only [add_zero,csRiskAt,dif_pos hN] using hBound


/-- Assume [positivity `0 < ξ ∧ ξ < 1`](hyp:hξ), and [the quantified identities and implications `∀ RS ∈ model,χ RS.1 RS.2=ψ RS.1 RS.2`](hyp:hEq), and [the specified eventual concrete minimax lower-rate inequality (`ConcreteLowerRate ψ γ α model P Q ξ cmin hξ quadratic`)](hyp:hRate). Then [The concrete lower-rate property transfers to the specified model and target-nuisance versions](goal).

The conclusion in notation is `ConcreteLowerRate χ γ α model P Q ξ cmin hξ quadratic`. -/
lemma concrete_rate_congr_on_model {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ) (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (ξ cmin : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (quadratic : Bool)
    (χ ψ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (hEq : ∀ RS ∈ model,χ RS.1 RS.2=ψ RS.1 RS.2)
    (hRate : ConcreteLowerRate ψ γ α model P Q ξ cmin hξ quadratic) :
    ConcreteLowerRate χ γ α model P Q ξ cmin hξ quadratic := by
  obtain ⟨C,hC,hLarge⟩ := hRate
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hN⟩ := hLarge εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hpos
  have h := hN n hn hpos
  have hRisk := AttRateTransportComponents.cs_minimax_congr_on_class χ ψ n hpos ξ hξ
    (fittedUncertaintyClass model γ α (γ P) (α P Q) (εγ n) (εα n)) (fun RS hRS => hEq RS hRS.1)
  simpa only [csRiskAt,dif_pos hpos,hRisk] using h

/-- Assume [membership or inclusion `small ⊆ large`](hyp:hSub), and [positivity `0 < ξ ∧ ξ < 1`](hyp:hξ), and [the specified eventual concrete minimax lower-rate inequality (`ConcreteLowerRate χ γ α small P Q ξ cmin hξ quadratic`)](hyp:hRate). Then [A concrete minimax lower-rate property on the smaller model remains valid on the larger model with the same target, nuisances, anchors, confidence level, tolerance floor and quadratic flag Thus the same positive rate constant works before every allowed radius pair, with its eventual threshold; the lower rate is the radius product plus the optional squared regression radius and the reciprocal square root of sample size](goal).

The conclusion in notation is `ConcreteLowerRate χ γ α large P Q ξ cmin hξ quadratic`. -/
lemma concrete_rate_mono_model {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (small large : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) (hSub : small ⊆ large)
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ) (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (ξ cmin : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (quadratic : Bool)
    (hRate : ConcreteLowerRate χ γ α small P Q ξ cmin hξ quadratic) :
    ConcreteLowerRate χ γ α large P Q ξ cmin hξ quadratic := by
  obtain ⟨C,hC,hLarge⟩ := hRate
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hN⟩ := hLarge εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hpos
  have h := hN n hn hpos
  have hFitSub := AttRateTransportComponents.fitted_class_mono_model small large hSub γ α (γ P) (α P Q) (εγ n) (εα n)
  have hRisk := MainRateComponents.cs_minimax_mono_class χ n hpos ξ hξ _ _ hFitSub
  simp only [csRiskAt,dif_pos hpos] at h ⊢
  exact h.trans hRisk

/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`r` is positive](hyp:hr); [the positive lower and upper constants `l u` bound `phat` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`phat` has C1 dose sections with absolute derivative bounded by the positive constant `Cd`](hyp:hd); [`G` is measurable](hyp:hGM); [for almost every `x ∂μX`, `x` belongs to `G`](hyp:hG); [for every `x ∈ G`, `(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hAnchorSlice); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [`μX` admits the specified ten-dimensional nondegenerate slicing object](hyp:hNondeg); [`ξ` lies strictly between one half and one](hyp:hξ); [`cmin` is positive](hyp:hFloor). Then [There is one positive constant such that every permitted pair of tolerance sequences eventually has actual WAD minimax quantile risk at least that constant times the tolerance product plus inverse square-root sample size, on the full weak no-shift local class with the normalized selector and anchor nuisance fits](goal). -/
lemma full_weak_actual_lower_rate_new_selector {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchorSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := normalizedSelector μX l u Cd G Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRate χ γ α
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  let p := normalizedSelector μX l u Cd G Phat phat
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
  let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  let model := normalizedModel μX l u Cd G Phat phat r
  let full := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u))
  have hIntegral := integral_lower_rate μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω hNondeg ξ cmin hξ hFloor
  have hEq := (target_representation μX l u Cd hb.1 G Phat phat hp r ω hω).2
  have hActual : ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false :=
    concrete_rate_congr_on_model model γ α Phat (trainingMarginal Phat) ξ cmin _ false χ
      (Definitions.CsTargetFunctional (wadLinearMap ω) γ) hEq hIntegral
  exact concrete_rate_mono_model model full (fun RS hRS => ⟨hRS.1.1,hRS.2⟩) χ γ α Phat (trainingMarginal Phat) ξ cmin _ false hActual

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [positivity of `r`](hyp:hr); [the WAD anchor density lower and upper bounds (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd); [measurability of the set (`MeasurableSet G`)](hyp:hGM); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, x ∈ G`](hyp:hG); [the quantified membership requirements `∀ x ∈ G, (fun dy => phat ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchorSlice); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [a nondegenerate covariate function family of order ten (`Assumptions.WadSlicingNondegeneracy μX`)](hyp:hNondeg); [the confidence level lying strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ); [positivity of `cmin`](hyp:hFloor). Then [The concrete nonquadratic minimax lower rate holds on the full original WAD weak local law class with its original selectors](goal). -/
lemma full_weak_original_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchorSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRate χ γ α
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  let pOld := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
  let pNew := normalizedSelector μX l u Cd G Phat phat
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let γOld := fun P => Definitions.selectedGamma continuousGammaSlice (pOld P)
  let γNew := fun P => Definitions.selectedGamma continuousGammaSlice (pNew P)
  let αOld := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (pOld P) (q Q)
  let αNew := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (pNew P) (q Q)
  let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  let full := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u))
  have hγAnchor : γOld Phat=γNew Phat := by simp [γOld,γNew,pOld,pNew,normalizedSelector,anchoredApplicationDensity]
  have hαAnchor : αOld Phat (trainingMarginal Phat)=αNew Phat (trainingMarginal Phat) := by
    simp [αOld,αNew,pOld,pNew,normalizedSelector,anchoredApplicationDensity]
  obtain ⟨C,hC,hLarge⟩ := full_weak_actual_lower_rate_new_selector μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω hNondeg ξ cmin hξ hFloor
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hN⟩ := hLarge εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hpos
  have h := hN n hn hpos
  have hClass : fittedUncertaintyClass full γOld αOld (γOld Phat) (αOld Phat (trainingMarginal Phat)) (εγ n) (εα n)=
      fittedUncertaintyClass full γNew αNew (γNew Phat) (αNew Phat (trainingMarginal Phat)) (εγ n) (εα n) := by
    have heq := WadNormalizedSelectorDraft.full_weak_fitted_class_eq μX l u Cd G Phat phat hp ω hω r q q
      (γOld Phat) (αOld Phat (trainingMarginal Phat)) (εγ n) (εα n)
    simpa only [hγAnchor,hαAnchor] using heq
  change ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+0+(Real.sqrt n)⁻¹)) ≤
    csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n
      (fittedUncertaintyClass full γOld αOld (γOld Phat) (αOld Phat (trainingMarginal Phat)) (εγ n) (εα n))
  rw [hClass]
  exact h

-- keep: Currently unused saved-checkpoint/API compatibility endpoint original_lower_rate_source_assumptions in WadPresentationRepair; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`r` is positive](hyp:hr); [the positive lower and upper constants `l u` bound `phat` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`phat` has C1 dose sections with absolute derivative bounded by the positive constant `Cd`](hyp:hd); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [`μX` admits the specified ten-dimensional nondegenerate slicing object](hyp:hNondeg); [`ξ` lies strictly between one half and one](hyp:hξ); [`cmin` is positive](hyp:hFloor). Then [There is one positive constant such that every permitted pair of tolerance sequences eventually has actual WAD minimax quantile risk at least that constant times the tolerance product plus inverse square-root sample size, on the full weak no-shift local class with the original anchored selector and anchor nuisance fits](goal). -/
lemma original_lower_rate_source_assumptions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRate χ γ α
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  obtain ⟨G,hGM,hG,hAnchorSlice⟩ := WadNormalizedVersionDraft.original_anchor_good_set μX phat l u Cd hb hd
  exact full_weak_original_lower_rate μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω hNondeg ξ cmin hξ hFloor

end Papers.GeneralFunctional.WadNormalizedRateDraft

namespace Papers.GeneralFunctional.WadPresentationProposal

/-- For [the covariate reference measure `μX`](hyp:μX), [the raw anchor density `phat`](hyp:phat), [the density lower bound `l` and the density upper bound `u` and the dose-derivative budget `Cd`](hyp:l,u,Cd), [the measurable good covariate set `G`](hyp:G), define [measurability and full covariate measure of G, together with admissible smooth WAD anchor slices at every covariate in G](goal).

A fixed measurable full-measure set where the original raw anchor has its declared smooth slices. -/
def GoodSetProperty {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (phat : (X × ℝ) × Bool → ℝ) (l u Cd : ℝ) (G : Set X) : Prop :=
  MeasurableSet G ∧ (∀ᵐ x ∂μX,x ∈ G) ∧
    ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd

/-- For [the measure `μX` on `X`](hyp:μX); [the function `phat` with input and output type `(X × ℝ) × Bool → ℝ`](hyp:phat); [the real parameter `l, u, Cd`](hyp:l,u,Cd), [Choose a measurable full-measure covariate set on which the raw anchor has the declared smooth WAD slices when such a set exists, and choose the whole covariate space otherwise](goal). -/
noncomputable def goodSet {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (phat : (X × ℝ) × Bool → ℝ) (l u Cd : ℝ) : Set X := by
  classical
  exact if h : ∃ G,GoodSetProperty μX phat l u Cd G then Classical.choose h else Set.univ

/-- For [the covariate reference measure `μX`](hyp:μX), [the density lower bound `l` and the density upper bound `u` and the dose-derivative budget `Cd`](hyp:l,u,Cd), [the anchor training law `Phat`](hyp:Phat), [the raw anchor density `phat`](hyp:phat), define [the normalized density selector on the chosen measurable full-measure anchor good set, preserving the raw anchor on its complement](goal).

Anchored density choice with coherent smooth representatives on the fixed good set and exact raw anchor outside it. -/
noncomputable def presentation {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (l u Cd : ℝ) (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) :=
  WadNormalizedSelectorDraft.normalizedSelector μX l u Cd (goodSet μX phat l u Cd) Phat phat

/-- Assume [the positive lower and upper constants `l u` bound `phat` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`phat` has C1 dose sections with absolute derivative bounded by the positive constant `Cd`](hyp:hd). Then [The chosen good set satisfies its declared measurability, full-measure, and anchor-section properties](goal). -/
lemma goodSet_spec {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (phat : (X × ℝ) × Bool → ℝ) (l u Cd : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd) :
    GoodSetProperty μX phat l u Cd (goodSet μX phat l u Cd) := by
  classical
  obtain ⟨G,hGM,hG,hAnchor⟩ := WadNormalizedVersionDraft.original_anchor_good_set μX phat l u Cd hb hd
  have hex : ∃ G,GoodSetProperty μX phat l u Cd G := ⟨G,hGM,hG,hAnchor⟩
  rw [goodSet,dif_pos hex]
  exact Classical.choose_spec hex

/-- [The selected presentation at the anchor law equals the anchor density](goal).

The conclusion in notation is `WadPresentationProposal.presentation μX l u Cd Phat phat Phat = phat`. -/
lemma presentation_anchor {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (l u Cd : ℝ) (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) :
    presentation μX l u Cd Phat phat Phat=phat :=
  WadNormalizedSelectorDraft.anchor_exact μX l u Cd (goodSet μX phat l u Cd) Phat phat

-- keep: Currently unused saved-checkpoint/API compatibility endpoint fitted_classes_unchanged in WadPresentationRepair; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the scalar inputs `εγ, εα`](hyp:εγ,εα). Then [Replacing the original anchored density selector by the proposed presentation leaves the fitted uncertainty class exactly unchanged for the stated law model, fitted nuisances and two error radii](goal).

The conclusion in notation is `have old := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat; have new := WadPresentationProposal.presentation μX l u Cd Phat phat; have model := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l / 2) (2 * u)); fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (old P)) (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (old P) (q Q)) γhat αhat εγ εα = fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (new P)) (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (new P) (q Q)) γhat αhat εγ εα`. -/
lemma fitted_classes_unchanged {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (l u Cd : ℝ) (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (r : ℝ) (q : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ)
    (γhat αhat : X × ℝ → ℝ) (εγ εα : ℝ≥0) :
    let old := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let new := presentation μX l u Cd Phat phat
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u))
    fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (old P))
      (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (old P) (q Q)) γhat αhat εγ εα =
    fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (new P))
      (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (new P) (q Q)) γhat αhat εγ εα :=
  WadNormalizedSelectorDraft.full_weak_fitted_class_eq μX l u Cd (goodSet μX phat l u Cd) Phat phat hp ω hω r q q γhat αhat εγ εα

-- keep: Currently unused saved-checkpoint/API compatibility endpoint smooth_membership_iff in WadPresentationRepair; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [the density representation `RepresentsDensity (continuousReference μX) P p`](hyp:hP). Then [The selected proposed WAD presentation has the bounded C1 slice property almost everywhere in the covariate exactly when the same law admits some represented density with that almost-everywhere slice property](goal).

The conclusion in notation is `(∀ᵐ (x : X) ∂μX, (fun dy => WadPresentationProposal.presentation μX l u Cd Phat phat P ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd) ↔ ∃ p, RepresentsDensity (continuousReference μX) P p ∧ ∀ᵐ (x : X) ∂μX, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`. -/
lemma smooth_membership_iff {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (l u Cd : ℝ) (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ) (hP : RepresentsDensity (continuousReference μX) P p) :
    (∀ᵐ x ∂μX,(fun dy : ℝ × Bool => presentation μX l u Cd Phat phat P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) ↔
    ∃ p,RepresentsDensity (continuousReference μX) P p ∧
      ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd := by
  have hG := goodSet_spec μX phat l u Cd hb hd
  exact WadNormalizedSelectorDraft.selector_smooth_iff μX l u Cd (goodSet μX phat l u Cd) Phat phat hp
    (WadAnchorComponents.anchor_weak_domain μX phat hp.1 Cd hd) hG.2.1 hG.2.2 P p hP

end Papers.GeneralFunctional.WadPresentationProposal

