module

public import Papers.GeneralFunctional.BumpedSliceL2ReviewProposal
public import Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal

/-!
# NormedBumpedSliceScopeReviewProposal

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

/-!
Fixed local finite-direction and regular-rectangle domains of the existing nuisance regularity predicates, with first and mixed-second formulas and actual-law transport.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical

namespace Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal

open BumpedSliceL2ReviewProposal BumpedSlicePublicScopeReviewProposal

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

section FixedDomain

variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
    ProbabilityMeasure (Z₁ × Z₂)))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
  (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- Then [the fixed direction domain is exactly the existing LocalDirection predicate, including finite T norm and a positive actual regular segment, with the original anchor density neighborhood](goal). The section fixes the product reference measures, slice class and model, anchor densities phat and qhat, direction norm functions, neighborhood cap r, base laws P and Q, and raw densities p and q. -/
def NormedDirections : Set (RawDirection (Z₁ × Z₂) W) :=
  {d | LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d}

/-- Then [the fixed pair relation is exactly the existing RegularRectangle predicate, preserving its positive actual presented rectangle and both density-distance neighborhood bounds](goal). The section fixes the product reference measures, slice class and model, anchor densities phat and qhat, direction norm functions, neighborhood cap r, base laws P and Q, and raw densities p and q. -/
def NormedPairs : RawDirection (Z₁ × Z₂) W →
    RawDirection (Z₁ × Z₂) W → Prop :=
  RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q

local notation "S" => NormedDirections μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
local notation "R" => NormedPairs μ₁ μ₂ μW M model phat qhat r P Q p q

/-- Fix [fixed raw slice-value map](hyp:Γ). Then [first-path regularity holds for every direction in the existing LocalDirection domain, and nuisanceFirst is linear there; no second derivative condition is added to this first-only predicate](goal). The section fixes the product reference measures, slice class and model, anchor densities phat and qhat, direction norm functions, neighborhood cap r, base laws P and Q, and raw densities p and q. -/
def NormedFullFirst
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  (∀ d ∈ S, FirstPathRegularity μ₁ μ₂ Γ p q d) ∧
    LinearOnDomain S (fun d => nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q d)

/-- Fix [fixed raw slice-value map](hyp:Γ). Then [the entire existing RawC2At condition holds on LocalDirection and RegularRectangle, including genuine L2 mixed derivatives and domain bilinearity](goal). The section fixes the product reference measures, slice class and model, anchor densities phat and qhat, direction norm functions, neighborhood cap r, base laws P and Q, and raw densities p and q. -/
def NormedFullSecond
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  RawC2At (μ₁.prod μ₂) (rawEta Γ) p q S R

/-- Fix [fixed raw slice-value map](hyp:Γ). Assume [local L2 membership, genuine first and ordered mixed derivatives, first linearity and mixed bilinearity on LocalDirection and RegularRectangle](hyp:hSecond). Then [the second-order predicate implies the first-only predicate on the same fixed finite-tangent domain](goal). The section fixes the product reference measures, slice class and model, anchor densities phat and qhat, direction norm functions, neighborhood cap r, base laws P and Q, and raw densities p and q. -/
lemma normedFirst_of_second
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hSecond : NormedFullSecond μ₁ μ₂ μW M model phat qhat
      normG normK r P Q p q Γ) :
    NormedFullFirst μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ :=
  ⟨hSecond.2.1,hSecond.2.2.2.1⟩

/-- Fix [regression slice-value map](hyp:valueγ), [auxiliary slice-value map](hyp:valueα). Assume [the existing L2 nuisance twice-differentiability, first linearity and mixed bilinearity at every regular base on its admitted finite-T domain](hyp:hStanding); [regular-base membership with the original density neighborhood](hyp:hBase). Then [both the first-only and full second-order fixed finite-tangent readings hold for gamma and alpha at this regular base, as consequences of the existing standing nuisance hypothesis](goal). The section fixes the product reference measures, slice class and model, anchor densities phat and qhat, direction norm functions, neighborhood cap r, base laws P and Q, and raw densities p and q. -/
lemma readings_of_nuisanceTwiceDifferentiable
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hStanding : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model
      phat qhat normG normK r valueγ valueα)
    (hBase : RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q) :
    (NormedFullFirst μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
        (fun z f _g => valueγ z f) ∧
      NormedFullSecond μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
        (fun z f _g => valueγ z f)) ∧
    (NormedFullFirst μ₁ μ₂ μW M model phat qhat normG normK r P Q p q valueα ∧
      NormedFullSecond μ₁ μ₂ μW M model phat qhat normG normK r P Q p q valueα) := by
  have hBoth := hStanding P Q p q hBase
  have hΓ : NormedFullSecond μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
      (fun z f _g => valueγ z f) := hBoth.1
  have hΑ : NormedFullSecond μ₁ μ₂ μW M model phat qhat normG normK r P Q p q valueα :=
    hBoth.2
  exact ⟨⟨normedFirst_of_second μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
      (fun z f _g => valueγ z f) hΓ,hΓ⟩,
    ⟨normedFirst_of_second μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
      valueα hΑ,hΑ⟩⟩

/-- Fix [fixed raw slice-value map](hyp:Γ), [number of paired cells](hyp:m), [paired measurable partition](hyp:B), [cell-sign choices](hyp:signs). Assume [local L2 membership, genuine first derivatives and first linearity for every existing LocalDirection](hyp:hFirst); [positivity of the cell count](hyp:hm); [measurable disjoint paired cells covering the first-coordinate space](hyp:hB). Then [every direction in the fixed LocalDirection domain has the paired-modulation presentation-L2 first derivative and almost-everywhere multiplier formula](goal). The section fixes the product reference measures, slice class and model, anchor densities phat and qhat, direction norm functions, neighborhood cap r, base laws P and Q, and raw densities p and q. -/
lemma normed_paired_first
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hFirst : NormedFullFirst μ₁ μ₂ μW M model phat qhat
      normG normK r P Q p q Γ)
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool) :
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    ∀ d ∈ S,
      HasDerivAt
        (fun t => presentationL2 (μ₁.prod μ₂)
          (rawEta Γ (Definitions.affineDensity p (modulateRaw ψ d).1 t)
            (Definitions.affineDensity q (modulateRaw ψ d).2 t)))
        (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)) 0 ∧
      l2First (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)
        =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1*l2First (μ₁.prod μ₂) (rawEta Γ) p q d z) := by
  dsimp only
  intro d hd
  exact finite_first_of_path μ₁ μ₂ Γ p q d (hFirst.1 d hd)
    (Definitions.GeneralPairedBump m hm B hB signs)
    (PairedBumpComponents.bump_measurable hm B hB signs)
    (paired_bump_finite_range m hm B hB signs)

/-- Fix [fixed raw slice-value map](hyp:Γ), [number of paired cells](hyp:m), [paired measurable partition](hyp:B), [cell-sign choices](hyp:signs). Assume [local L2 membership, genuine first and ordered mixed derivatives, first linearity and mixed bilinearity on LocalDirection and RegularRectangle](hyp:hSecond); [positivity of the cell count](hyp:hm); [measurable disjoint paired cells covering the first-coordinate space](hyp:hB). Then [every ordered pair in LocalDirection satisfying RegularRectangle has the genuine modulated inner-derivative curve, equality of the mixed L2 classes, and almost-everywhere squared-multiplier formula](goal). The section fixes the product reference measures, slice class and model, anchor densities phat and qhat, direction norm functions, neighborhood cap r, base laws P and Q, and raw densities p and q. -/
lemma normed_paired_second
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hSecond : NormedFullSecond μ₁ μ₂ μW M model phat qhat
      normG normK r P Q p q Γ)
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool) :
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    ∀ d₀ ∈ S, ∀ d₁ ∈ S, R d₀ d₁ →
      HasDerivAt
        (fun s => nuisanceFirst (μ₁.prod μ₂) (rawEta Γ)
          (Definitions.affineDensity p (modulateRaw ψ d₀).1 s)
          (Definitions.affineDensity q (modulateRaw ψ d₀).2 s)
          (modulateRaw ψ d₁))
        (nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d₀ d₁) 0 ∧
      nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q
        (modulateRaw ψ d₀) (modulateRaw ψ d₁) =
          nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d₀ d₁ ∧
      l2Second (μ₁.prod μ₂) (rawEta Γ) p q
        (modulateRaw ψ d₀) (modulateRaw ψ d₁)
        =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1 ^ 2*l2Second (μ₁.prod μ₂) (rawEta Γ) p q d₀ d₁ z) := by
  dsimp only
  intro d₀ hd₀ d₁ hd₁ hPair
  exact sign_second_on_admitted μ₁ μ₂ Γ p q S R hSecond
    (Definitions.GeneralPairedBump m hm B hB signs)
    (PairedBumpComponents.bump_measurable hm B hB signs)
    (PairedBumpComponents.bump_square_one hm B hB signs)
    d₀ d₁ hd₀ hd₁ hPair

variable (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (hVersion : ∀ A B f g,
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
    Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (ηClass A B) (rawEta Γ f g))

include hVersion in
/-- Fix [raw joint direction](hyp:d). Assume [d has measurable integrable raw components, finite total T norm and a positive actual regular segment whose densities stay admissible and in the anchor neighborhood](hyp:hd); [first-path L2 regularity for this particular direction](hyp:hFirst). The surrounding source premise supplies the existing selected L2-version certificate on every admissible presentation. Then [the particular actual law-indexed curve has derivative nuisanceFirst at zero, using only that direction's first-path regularity and its existing positive regular segment](goal). The section fixes the product reference measures, slice class and model, anchor densities phat and qhat, direction norm functions, neighborhood cap r, base laws P and Q, and raw densities p and q. -/
lemma law_first_of_local_direction
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d)
    (hFirst : FirstPathRegularity μ₁ μ₂ Γ p q d) :
    HasDerivAt (lawCurve μ₁ μ₂ μW P Q ηClass d)
      (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q d) 0 := by
  obtain ⟨a,ha,hRegularSegment⟩ := hd.2
  have hSeg : PresentedSegment μ₁ μ₂ μW M model P Q p q d a := by
    intro t ht
    obtain ⟨A,B,hA,hB,hReg⟩ := hRegularSegment t ht
    exact ⟨A,B,hA,hB,hReg.1⟩
  apply hFirst.2.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
  exact (segment_class_eq μ₁ μ₂ μW M model P Q p q Γ ηClass hVersion
    d a t hSeg (abs_lt.mpr ht).le).symm

include hVersion in
/-- Assume [local L2 membership, genuine first derivatives and first linearity for every existing LocalDirection](hyp:hFirst). The surrounding source premise supplies the existing selected L2-version certificate on every admissible presentation. Then [every direction in LocalDirection has the stated genuine actual-law L2 first derivative, without any regularity requirement on infinite-T directions](goal). The section fixes the product reference measures, slice class and model, anchor densities phat and qhat, direction norm functions, neighborhood cap r, base laws P and Q, and raw densities p and q. -/
lemma law_first_of_normed_reading
    (hFirst : NormedFullFirst μ₁ μ₂ μW M model phat qhat
      normG normK r P Q p q Γ) :
    ∀ d ∈ S, HasDerivAt (lawCurve μ₁ μ₂ μW P Q ηClass d)
      (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q d) 0 := by
  intro d hd
  exact law_first_of_local_direction μ₁ μ₂ μW M model phat qhat normG normK r
    P Q p q Γ ηClass hVersion d hd (hFirst.1 d hd)

include hVersion in
/-- Fix [outer raw joint direction](hyp:d₀), [inner raw joint direction](hyp:d₁). Assume [local L2 membership, genuine first and ordered mixed derivatives, first linearity and mixed bilinearity on LocalDirection and RegularRectangle](hyp:hSecond); [d₀ has measurable integrable raw components, finite total T norm and a positive actual regular segment whose densities stay admissible and in the anchor neighborhood](hyp:hd₀); [d₁ has measurable integrable raw components, finite total T norm and a positive actual regular segment whose densities stay admissible and in the anchor neighborhood](hyp:hd₁); [positive outer and inner radii on which actual laws realize this ordered pair's affine rectangle, its literal densities are admissible and both density distances stay in the anchor neighborhood](hyp:hPair). The surrounding source premise supplies the existing selected L2-version certificate on every admissible presentation. Then [on a positive outer neighborhood every actual inner law curve has the stated L2 derivative, and the outer derivative of those inner derivatives is nuisanceSecond, using this LocalDirection pair and its RegularRectangle](goal). The section fixes the product reference measures, slice class and model, anchor densities phat and qhat, direction norm functions, neighborhood cap r, base laws P and Q, and raw densities p and q. -/
lemma law_mixed_of_normed_reading
    (hSecond : NormedFullSecond μ₁ μ₂ μW M model phat qhat
      normG normK r P Q p q Γ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hd₀ : d₀ ∈ S) (hd₁ : d₁ ∈ S) (hPair : R d₀ d₁) :
    ∃ a : ℝ, 0 < a ∧
      (∀ s : ℝ, |s| < a →
        HasDerivAt (lawSurface μ₁ μ₂ μW P Q ηClass d₀ d₁ s)
          (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ)
            (Definitions.affineDensity p d₀.1 s)
            (Definitions.affineDensity q d₀.2 s) d₁) 0) ∧
      HasDerivAt
        (fun s => deriv (lawSurface μ₁ μ₂ μW P Q ηClass d₀ d₁ s) 0)
        (nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d₀ d₁) 0 := by
  have hPairCopy := hPair
  obtain ⟨a,b,ha,hb,hRect,_hDistances⟩ := hPair
  obtain ⟨⟨u,v,hu,hv,hRawRect⟩,hOuter⟩ :=
    hSecond.2.2.1 d₀ hd₀ d₁ hd₁ hPairCopy
  let c := min a u
  have hc : 0 < c := lt_min ha hu
  have hInner (s : ℝ) (hs : |s| < c) :
      HasDerivAt (lawSurface μ₁ μ₂ μW P Q ηClass d₀ d₁ s)
        (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ)
          (Definitions.affineDensity p d₀.1 s)
          (Definitions.affineDensity q d₀.2 s) d₁) 0 := by
    have hsRaw : |s| < u := hs.trans_le (min_le_right a u)
    have hRaw := (hRawRect s 0 hsRaw (by simpa using hv)).2
    apply hRaw.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact (rectangle_class_eq μ₁ μ₂ μW M model P Q p q Γ ηClass hVersion
      d₀ d₁ a b s t hRect
      (hs.le.trans (min_le_left a u)) (abs_lt.mpr ht).le).symm
  refine ⟨c,hc,hInner,?_⟩
  apply hOuter.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -c < (0 : ℝ) by linarith) hc] with s hs
  exact (hInner s (abs_lt.mpr hs)).deriv

end FixedDomain

end Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal

#print axioms Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal.NormedDirections
#print axioms Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal.NormedPairs
#print axioms Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal.NormedFullFirst
#print axioms Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal.NormedFullSecond
#print axioms Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal.normedFirst_of_second
#print axioms Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal.readings_of_nuisanceTwiceDifferentiable
#print axioms Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal.normed_paired_first
#print axioms Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal.normed_paired_second
#print axioms Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal.law_first_of_local_direction
#print axioms Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal.law_first_of_normed_reading
#print axioms Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal.law_mixed_of_normed_reading
