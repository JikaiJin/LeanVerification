module

public import Papers.GeneralFunctional.BumpedSliceL2ReviewProposal
public import Papers.GeneralFunctional.Case1GapComponents

/-!
# BumpedSlicePublicScopeReviewProposal

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

/-!
Fixed compatible feasible direction and pair domains, first-only and second-order statistical regularity, and actual-law derivative transport on positive neighborhoods.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical

namespace Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal

open BumpedSliceL2ReviewProposal

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

section Domain

variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
    ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
  (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- Fix [raw joint direction](hyp:d), [closed time-interval half-width a](hyp:a). Then [the segment predicate requires actual probability-law pairs at every signed time in the closed interval, with exact signed affine increments and admissible literal affine density presentations](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
def PresentedSegment
    (d : RawDirection (Z₁ × Z₂) W) (a : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ a →
    ∃ A : ProbabilityMeasure ((Z₁ × Z₂) × W),
    ∃ B : ProbabilityMeasure (Z₁ × Z₂),
      (A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ∧
      (B : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
        t • ((μ₁.prod μ₂).withDensityᵥ d.2) ∧
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B
        (Definitions.affineDensity p d.1 t)
        (Definitions.affineDensity q d.2 t)

/-- Then [the fixed compatible-feasible direction set consists of measurable integrable essentially bounded raw components admitting a positive presented segment; no finite T-norm condition is imposed](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
def CanonicalDirections : Set (RawDirection (Z₁ × Z₂) W) :=
  {d | (Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
          eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) < ⊤) ∧
       (Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂) ∧
          eLpNorm d.2 ⊤ (μ₁.prod μ₂) < ⊤) ∧
       ∃ a : ℝ, 0 < a ∧ PresentedSegment μ₁ μ₂ μW M model P Q p q d a}

/-- Fix [outer raw joint direction](hyp:d₀), [inner raw joint direction](hyp:d₁). Then [the fixed pair relation requires positive radii and an actual presented two-parameter rectangle; membership of each direction is checked separately by the full regularity predicate](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
def CanonicalPairs
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    PresentedRectangle μ₁ μ₂ μW M model P Q p q d₀ d₁ a b

/-- Fix [raw joint direction](hyp:d), [closed time-interval half-width a](hyp:a), [time parameter](hyp:t). Assume [for every u with |u| ≤ a, probability laws realize the two signed affine increments and have admissible literal affine density presentations in the model](hyp:hSeg); [the closed-interval restriction `|t| ≤ a`](hyp:ht). Then [the canonical selected signed-path laws have the stated admissible affine density presentation at the supplied time](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
lemma segment_actual_admissible
    (d : RawDirection (Z₁ × Z₂) W) (a t : ℝ)
    (hSeg : PresentedSegment μ₁ μ₂ μW M model P Q p q d a)
    (ht : |t| ≤ a) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
      (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) := by
  obtain ⟨A,B,hA,hB,hAd⟩ := hSeg t ht
  have hP := signedPathLaw_realizes P
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t ⟨A,hA⟩
  have hQ := signedPathLaw_realizes Q
    ((μ₁.prod μ₂).withDensityᵥ d.2) t ⟨B,hB⟩
  have hEqP := Case1FeasibilityComponents.probability_eq_of_signed
    _ _ (hP.trans hA.symm)
  have hEqQ := Case1FeasibilityComponents.probability_eq_of_signed
    _ _ (hQ.trans hB.symm)
  rw [hEqP,hEqQ]
  exact hAd

/-- Assume [membership of the anchor law pair in the model, density representation for p and q, and almost-everywhere admissibility and integrability of their slices](hyp:hAd). Then [the zero direction belongs to the fixed compatible-feasible domain at the admissible anchor, so the domain cannot be emptied by choosing an external admissibility predicate](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
lemma zero_mem_canonicalDirections
    (hAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q) :
    (0 : RawDirection (Z₁ × Z₂) W) ∈
      CanonicalDirections μ₁ μ₂ μW M model P Q p q := by
  refine ⟨⟨measurable_const,integrable_zero _ _ _,?_⟩,
    ⟨measurable_const,integrable_zero _ _ _,?_⟩,1,by norm_num,?_⟩
  · simp
  · simp
  · intro t _
    refine ⟨P,Q,?_,?_,?_⟩
    · simp
    · simp
    · have hp0 : Definitions.affineDensity p (0 : (Z₁ × Z₂) × W → ℝ) t = p := by
        funext x
        change p x + t * 0 = p x
        ring
      have hq0 : Definitions.affineDensity q (0 : Z₁ × Z₂ → ℝ) t = q := by
        funext z
        change q z + t * 0 = q z
        ring
      change Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity p (0 : (Z₁ × Z₂) × W → ℝ) t)
        (Definitions.affineDensity q (0 : Z₁ × Z₂ → ℝ) t)
      rw [hp0,hq0]
      exact hAd

end Domain

section Regularity

variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- Fix [raw joint direction](hyp:d). Then [the particular presentation path has L2 values on some positive neighborhood and a genuine derivative at zero equal to nuisanceFirst; no mixed or second differentiability is required](goal). The section fixes the covariate reference μ₁.prod μ₂, the raw slice-value map Γ and raw training and target densities p and q. -/
def FirstPathRegularity (d : RawDirection (Z₁ × Z₂) W) : Prop :=
  (∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| < a →
    MemLp (rawEta Γ (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t)) 2 (μ₁.prod μ₂)) ∧
  HasDerivAt
    (fun t => presentationL2 (μ₁.prod μ₂)
      (rawEta Γ (Definitions.affineDensity p d.1 t)
        (Definitions.affineDensity q d.2 t)))
    (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q d) 0

omit [MeasurableSpace W] in
/-- Fix [direction set S on which local L2 path regularity and first linearity are required](hyp:S), [relation R selecting ordered pairs on which local two-parameter L2 regularity and mixed derivatives are required](hyp:R), [raw joint direction](hyp:d). Assume [local L2 membership, genuine first and ordered mixed L2 derivatives, first linearity and mixed bilinearity on the supplied direction domain and pair relation](hyp:hC2); [membership of d in the direction domain used by the regularity premise](hyp:hd). Then [the raw nuisance curve in direction d has square-integrable values on a positive neighborhood of zero and a genuine L2 derivative at zero equal to nuisanceFirst](goal). The section fixes the covariate reference μ₁.prod μ₂, the raw slice-value map Γ and raw training and target densities p and q. -/
lemma firstPathRegularity_of_rawC2
    (S : Set (RawDirection (Z₁ × Z₂) W))
    (R : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → Prop)
    (hC2 : RawC2At (μ₁.prod μ₂) (rawEta Γ) p q S R)
    (d : RawDirection (Z₁ × Z₂) W) (hd : d ∈ S) :
    FirstPathRegularity μ₁ μ₂ Γ p q d := hC2.2.1 d hd

omit [MeasurableSpace W] in
/-- Fix [raw joint direction](hyp:d), [first-coordinate multiplier](hyp:ψ). Assume [first-path L2 regularity for this particular direction](hyp:hFirst); [measurability of the multiplier](hyp:hψ); [finiteness of the multiplier range](hyp:hRange). Then [the finite-range modulation has a genuine presentation-L2 first derivative and its derivative function is ψ times the original one almost everywhere, using only the supplied first-path regularity](goal). The section fixes the covariate reference μ₁.prod μ₂, the raw slice-value map Γ and raw training and target densities p and q. -/
lemma finite_first_of_path
    (d : RawDirection (Z₁ × Z₂) W)
    (hFirst : FirstPathRegularity μ₁ μ₂ Γ p q d)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ)
    (hRange : (Set.range ψ).Finite) :
    HasDerivAt
      (fun t => presentationL2 (μ₁.prod μ₂)
        (rawEta Γ
          (Definitions.affineDensity p (modulateRaw ψ d).1 t)
          (Definitions.affineDensity q (modulateRaw ψ d).2 t)))
      (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)) 0 ∧
    l2First (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)
      =ᵐ[μ₁.prod μ₂]
        (fun z => ψ z.1 * l2First (μ₁.prod μ₂) (rawEta Γ) p q d z) := by
  classical
  let μ := μ₁.prod μ₂
  let F : ℝ → Z₁ × Z₂ → ℝ := fun t =>
    rawEta Γ (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t)
  let H : ℝ → Z₁ × Z₂ → ℝ := fun t =>
    rawEta Γ (Definitions.affineDensity p (modulateRaw ψ d).1 t)
      (Definitions.affineDensity q (modulateRaw ψ d).2 t)
  let ψS : SimpleFunc Z₁ ℝ :=
    ⟨ψ, fun c => hψ (measurableSet_singleton c), hRange⟩
  let ψZ : SimpleFunc (Z₁ × Z₂) ℝ := ψS.comp Prod.fst measurable_fst
  obtain ⟨a,ha,hMem⟩ := hFirst.1
  have hMF : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (F t) 2 μ := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    exact hMem t (abs_lt.mpr ht)
  obtain ⟨_,v,hV,hAE⟩ := BumpFiniteModulationComponents.simple_time_path
    μ F (nuisanceFirst μ (rawEta Γ) p q d) hMF hFirst.2 ψZ
  have hCurve : (fun t => presentationL2 μ (H t)) =
      (fun t => presentationL2 μ (fun z => F (t*ψZ z) z)) := by
    funext t
    congr 1
    funext z
    exact modulated_alpha_path_eq Γ p d.1 q d.2 ψ t z
  have hDH : HasDerivAt (fun t => presentationL2 μ (H t)) v 0 := by
    rw [hCurve]
    exact hV
  have hValue : nuisanceFirst μ (rawEta Γ) p q (modulateRaw ψ d) = v := hDH.deriv
  refine ⟨?_,?_⟩
  · change HasDerivAt (fun t => presentationL2 μ (H t))
      (nuisanceFirst μ (rawEta Γ) p q (modulateRaw ψ d)) 0
    rw [hValue]
    exact hDH
  · change
      (nuisanceFirst μ (rawEta Γ) p q (modulateRaw ψ d) : Z₁ × Z₂ → ℝ)
        =ᵐ[μ] (fun z => ψ z.1 *
          (nuisanceFirst μ (rawEta Γ) p q d : Z₁ × Z₂ → ℝ) z)
    rw [hValue]
    exact hAE

end Regularity

section PublicReadings

variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
    ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
  (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)

/-- Then [first-path regularity holds for every direction in the fixed compatible-feasible domain and nuisanceFirst is linear on that domain; no second derivative premise is part of this predicate](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
def CanonicalFullFirst : Prop :=
  (∀ d ∈ CanonicalDirections μ₁ μ₂ μW M model P Q p q,
    FirstPathRegularity μ₁ μ₂ Γ p q d) ∧
  LinearOnDomain (CanonicalDirections μ₁ μ₂ μW M model P Q p q)
    (fun d => nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q d)

/-- Then [the full RawC2At condition holds on the fixed compatible-feasible direction domain and positive presented-rectangle relation, retaining first linearity and mixed bilinearity](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
def CanonicalFullSecond : Prop :=
  RawC2At (μ₁.prod μ₂) (rawEta Γ) p q
    (CanonicalDirections μ₁ μ₂ μW M model P Q p q)
    (CanonicalPairs μ₁ μ₂ μW M model P Q p q)

/-- Assume [local L2 membership, genuine first and ordered mixed derivatives, first linearity and mixed bilinearity on the fixed compatible-feasible domain and presented rectangles](hyp:hSecond). Then [the full second-order reading implies the first-only reading on the same fixed domain](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
lemma canonicalFullFirst_of_second
    (hSecond : CanonicalFullSecond μ₁ μ₂ μW M model P Q p q Γ) :
    CanonicalFullFirst μ₁ μ₂ μW M model P Q p q Γ :=
  ⟨hSecond.2.1,hSecond.2.2.2.1⟩

/-- Fix [number of paired cells](hyp:m), [paired measurable partition](hyp:B), [cell-sign choices](hyp:signs). Assume [local L2 membership, genuine first derivatives and first linearity for every direction in the fixed compatible-feasible domain](hyp:hFirst); [positivity of the cell count](hyp:hm); [measurable disjoint paired cells covering the first-coordinate space](hyp:hB). Then [every direction in the fixed compatible-feasible domain has the paired-modulation presentation-L2 first derivative and almost-everywhere multiplication formula, under the first-only reading](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
lemma canonical_paired_first
    (hFirst : CanonicalFullFirst μ₁ μ₂ μW M model P Q p q Γ)
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool) :
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    ∀ d ∈ CanonicalDirections μ₁ μ₂ μW M model P Q p q,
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

/-- Fix [number of paired cells](hyp:m), [paired measurable partition](hyp:B), [cell-sign choices](hyp:signs). Assume [local L2 membership, genuine first and ordered mixed derivatives, first linearity and mixed bilinearity on the fixed compatible-feasible domain and presented rectangles](hyp:hSecond); [positivity of the cell count](hyp:hm); [measurable disjoint paired cells covering the first-coordinate space](hyp:hB). Then [for every two directions in the fixed compatible-feasible domain with a positive presented rectangle, the paired modulated mixed L2 derivative class equals the original one](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
lemma canonical_paired_second
    (hSecond : CanonicalFullSecond μ₁ μ₂ μW M model P Q p q Γ)
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool) :
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    ∀ d₀ ∈ CanonicalDirections μ₁ μ₂ μW M model P Q p q,
    ∀ d₁ ∈ CanonicalDirections μ₁ μ₂ μW M model P Q p q,
      CanonicalPairs μ₁ μ₂ μW M model P Q p q d₀ d₁ →
      nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q
        (modulateRaw ψ d₀) (modulateRaw ψ d₁) =
          nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d₀ d₁ := by
  dsimp only
  intro d₀ hd₀ d₁ hd₁ hPair
  exact (sign_second_on_admitted μ₁ μ₂ Γ p q
    (CanonicalDirections μ₁ μ₂ μW M model P Q p q)
    (CanonicalPairs μ₁ μ₂ μW M model P Q p q) hSecond
    (Definitions.GeneralPairedBump m hm B hB signs)
    (PairedBumpComponents.bump_measurable hm B hB signs)
    (PairedBumpComponents.bump_square_one hm B hB signs)
    d₀ d₁ hd₀ hd₁ hPair).2.1

end PublicReadings

section LawTransport

variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
    ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
  (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))

-- This is precisely the existing all-presentation owner.raw projection for
-- alpha; use fun A B f g hAd => (hOwner A B f g hAd).2.1.
-- For gamma use the first projection and a q-free Gamma.
variable (hVersion : ∀ A B f g,
  Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
  Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (ηClass A B) (rawEta Γ f g))

/-- Fix [raw joint direction](hyp:d), [time parameter](hyp:t). Then [the L2-valued nuisance curve evaluates the actual statistical class at both selected signed-path laws; this construction by itself asserts neither path feasibility nor differentiability](goal). The section fixes the reference measures, base laws P and Q and the law-indexed L2 nuisance map ηClass. -/
noncomputable def lawCurve (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) :=
  ηClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
    (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)

/-- Fix [outer raw joint direction](hyp:d₀), [inner raw joint direction](hyp:d₁), [outer path parameter](hyp:s), [time parameter](hyp:t). Then [the L2-valued nuisance surface evaluates the statistical class at the two nested selected law paths in the indicated outer and inner direction order; feasibility and differentiability are separate statements](goal). The section fixes the reference measures, base laws P and Q and the law-indexed L2 nuisance map ηClass. -/
noncomputable def lawSurface
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (s t : ℝ) :=
  ηClass
    (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1)
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) s t)
    (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2)
      ((μ₁.prod μ₂).withDensityᵥ d₁.2) s t)

include hVersion in
/-- Fix [raw joint direction](hyp:d), [closed time-interval half-width a](hyp:a), [time parameter](hyp:t). Assume [for every u with |u| ≤ a, probability laws realize the two signed affine increments and have admissible literal affine density presentations in the model](hyp:hSeg); [the closed-interval restriction `|t| ≤ a`](hyp:ht). The surrounding source premise supplies the existing selected L2-version certificate on every admissible presentation. Then [throughout the supplied presented segment, the L2 class of the literal affine raw nuisance equals the actual law-indexed nuisance class; the equality follows from the owner certificate at the realized law presentation](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
lemma segment_class_eq
    (d : RawDirection (Z₁ × Z₂) W) (a t : ℝ)
    (hSeg : PresentedSegment μ₁ μ₂ μW M model P Q p q d a)
    (ht : |t| ≤ a) :
    presentationL2 (μ₁.prod μ₂)
      (rawEta Γ (Definitions.affineDensity p d.1 t)
        (Definitions.affineDensity q d.2 t)) =
      lawCurve μ₁ μ₂ μW P Q ηClass d t := by
  exact presentationL2_eq_class _ _ (hVersion _ _ _ _
    (segment_actual_admissible μ₁ μ₂ μW M model P Q p q d a t hSeg ht))

include hVersion in
/-- Fix [outer raw joint direction](hyp:d₀), [inner raw joint direction](hyp:d₁), [closed time-interval half-width a](hyp:a), [inner closed-rectangle half-width b](hyp:b), [outer path parameter](hyp:s), [time parameter](hyp:t). Assume [at every |s| ≤ a and |t| ≤ b, actual probability laws realize both signed affine sums and admit the literal two-parameter density presentations in the model](hyp:hRect); [the closed-interval restriction `|s| ≤ a`](hyp:hs); [the closed-interval restriction `|t| ≤ b`](hyp:ht). The surrounding source premise supplies the existing selected L2-version certificate on every admissible presentation. Then [at the supplied rectangle parameters, the L2 class of the literal two-parameter raw nuisance equals the actual nested law-indexed class, using the realized admissible rectangle and owner certificate](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
lemma rectangle_class_eq
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (a b s t : ℝ)
    (hRect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d₀ d₁ a b)
    (hs : |s| ≤ a) (ht : |t| ≤ b) :
    presentationL2 (μ₁.prod μ₂)
      (rawEta Γ (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
        (Definitions.twoParameterDensity q d₀.2 d₁.2 s t)) =
      lawSurface μ₁ μ₂ μW P Q ηClass d₀ d₁ s t := by
  exact presentationL2_eq_class _ _ (hVersion _ _ _ _
    (Case1GapComponents.rectangle_actual_admissible
      μ₁ μ₂ μW M model P Q p q d₀ d₁ a b s t hRect hs ht))

include hVersion in
/-- Fix [raw joint direction](hyp:d). Assume [local L2 membership, genuine first derivatives and first linearity for every direction in the fixed compatible-feasible domain](hyp:hFirst); [d has measurable integrable essentially bounded raw components and a positive actual presented segment](hyp:hd). The surrounding source premise supplies the existing selected L2-version certificate on every admissible presentation. Then [the actual law-indexed curve has derivative nuisanceFirst at zero, by transporting the particular raw derivative through a positive presented neighborhood](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
lemma law_first_of_canonical
    (hFirst : CanonicalFullFirst μ₁ μ₂ μW M model P Q p q Γ)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : d ∈ CanonicalDirections μ₁ μ₂ μW M model P Q p q) :
    HasDerivAt (lawCurve μ₁ μ₂ μW P Q ηClass d)
      (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q d) 0 := by
  obtain ⟨a,ha,hSeg⟩ := hd.2.2
  apply (hFirst.1 d hd).2.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
  exact (segment_class_eq μ₁ μ₂ μW M model P Q p q Γ ηClass hVersion
    d a t hSeg (abs_lt.mpr ht).le).symm

include hVersion in
/-- Fix [outer raw joint direction](hyp:d₀), [inner raw joint direction](hyp:d₁). Assume [local L2 membership, genuine first and ordered mixed derivatives, first linearity and mixed bilinearity on the fixed compatible-feasible domain and presented rectangles](hyp:hSecond); [d₀ has measurable integrable essentially bounded raw components and a positive actual presented segment](hyp:hd₀); [d₁ has measurable integrable essentially bounded raw components and a positive actual presented segment](hyp:hd₁); [existence of positive outer and inner radii on which actual probability laws realize this ordered pair's signed affine rectangle and its literal densities are admissible in the model](hyp:hPair). The surrounding source premise supplies the existing selected L2-version certificate on every admissible presentation. Then [there is a positive outer neighborhood on which every actual inner law curve has the stated genuine L2 derivative, and the derivative of that inner-derivative curve at zero is nuisanceSecond; inner transport throughout the neighborhood precedes outer differentiation](goal). The section fixes the product reference measures, slice class M, model, base laws P and Q and raw training and target densities p and q. -/
lemma law_mixed_of_canonical
    (hSecond : CanonicalFullSecond μ₁ μ₂ μW M model P Q p q Γ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hd₀ : d₀ ∈ CanonicalDirections μ₁ μ₂ μW M model P Q p q)
    (hd₁ : d₁ ∈ CanonicalDirections μ₁ μ₂ μW M model P Q p q)
    (hPair : CanonicalPairs μ₁ μ₂ μW M model P Q p q d₀ d₁) :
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
  obtain ⟨a,b,ha,hb,hRect⟩ := hPair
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

end LawTransport

/-!
Arbitrary-feasible Bump endpoint split: the exact existing usable sequence is
JointPerturbation.density -> bounded density witnesses -> uniqueness against
the supplied integrable densities -> original raw eLpNorm bounds -> existing
BumpPathComponents.modulated_joint_perturbation/full_modulated_endpoint_laws.
No finite T norm is needed for that sequence. In contrast, keep the already
verified finite-domain source_law_derivative_modulation unchanged.

Remaining public assembly target: combine canonical_paired_first/second with
derived compatible modulated segments/rectangles and the law transports above.
These proof fragments do not claim the frozen all-feasible standalone scope
follows from the finite-T standing regularity predicate. That implication needs
source clarification or a proof under the standalone derivative-existence
premise, without silently restricting the feasible domain.
-/

end Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal

#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.PresentedSegment
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.CanonicalDirections
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.CanonicalPairs
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.segment_actual_admissible
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.zero_mem_canonicalDirections
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.FirstPathRegularity
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.firstPathRegularity_of_rawC2
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.finite_first_of_path
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.CanonicalFullFirst
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.CanonicalFullSecond
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.canonicalFullFirst_of_second
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.canonical_paired_first
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.canonical_paired_second
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.lawCurve
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.lawSurface
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.segment_class_eq
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.rectangle_class_eq
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.law_first_of_canonical
#print axioms Papers.GeneralFunctional.BumpedSlicePublicScopeReviewProposal.law_mixed_of_canonical
