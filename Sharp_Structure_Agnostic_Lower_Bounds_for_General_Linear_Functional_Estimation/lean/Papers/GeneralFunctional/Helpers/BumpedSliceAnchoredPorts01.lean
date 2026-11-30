module
public import Papers.GeneralFunctional.Helpers.SourceBumpedSliceOwner
@[expose] public section
namespace Papers.GeneralFunctional.BumpedSliceAnchoredPorts
set_option autoImplicit false

section Port_SourceBumpedSlicePeano
open MeasureTheory Filter Set
open scoped ENNReal Topology
open scoped ENNReal NNReal Topology
open BumpedSliceL2ReviewProposal BumpedSlicePublicScopeReviewProposal
open NormedBumpedSliceScopeReviewProposal RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  -- @realizes \Gamma_\eta(fixed raw slice evaluator)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
open Papers.GeneralFunctional.SourcePeanoRepair
open SourcePeanoRepair SourcePeanoFollowup RawCommonVersionsProposal SupportScopeFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal
open LawCoveredPeanoSourceRepair DirectLawL2Transport BumpFiniteModulationComponents
local notation "S" => NormedDirections μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
local notation "R" => NormedPairs μ₁ μ₂ μW M model phat qhat r P Q p q

/-- Assume [convexity and integrability of the raw slice class](hyp:h_sliceClass), [global and fibre nuisance dependence on those slices](hyp:h_slice), [the auxiliary's almost-everywhere slice dependence](hyp:h_dependence), [the fixed-anchor common-presentation owner](hyp:h_owner), [the two direction gauges and their axioms](hyp:h_normG,h_normK), and [their bounds under bounded first-coordinate modulation](hyp:h_modG,h_modK). For [an essentially bounded measurable integrable first raw direction](hyp:hd₀) with [the original feasible perturbation property](hyp:h_perturbation) and [a positive number of paired measurable cells](hyp:hm,hcells), [the original raw modulation identities retain their full intervals, while scalar Peano coefficients and genuine first and second L2 derivative transports retain their respective conditional feasible-direction domains; the training-only regression and the auxiliary with target section fixed to zero retain their separate conditional conclusions](goal). -/
lemma SourceBumpedSlicePeano_anchored
    (h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ)
    (h_dependence : AEScopeSourcePredicatesDraft.SourceBumpedSliceDependenceAE
      μ₁ μ₂ μW M model ηClass Γ)
    (h_owner : BumpedSliceAnchoredOwnerProposal.LocalOwner μ₁ μ₂ μW M model γClass ηClass Γγ Γη
      valueγ Γ P Q ps qs)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_modG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →
        normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤
          ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_modK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →
        normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
          ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hd₀ : SupportScopeFollowup.BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d₀)
    (h_perturbation : Assumptions.BumpedSlicePerturbation
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q d₀)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    -- Common compatible versions exist on the full supplied intervals before signs or time.
    (∀ a : ℝ, 0 < a →
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
      LawSegment μ₁ μ₂ μW model P Q d₀ a →
      OriginalPathNuisanceVersions μ₁ μ₂ μW M model P Q p q d₀ a
        γClass ηClass valueγ Γ ∧
      (∀ rmod : ℝ,
        Assumptions.BumpModulationClosure μ₁ μ₂ μW ps qs model P Q d₀ rmod →
        JointOriginalModulationPresentation μ₁ μ₂ μW M model P Q p q d₀ a rmod ∧
        OriginalModulatedDensityRepresentations μ₁ μ₂ μW P Q p q d₀ rmod)) ∧
    ∀ signs : Fin m → Bool,
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    let path := fun (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) => rawEta Γ
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t);
    -- Literal identities and the three original, separately conditional claims.
    (∀ t z₁, Definitions.ConditionalDensitySlices
      (Definitions.affineDensity p (modulateRaw ψ d₀).1 t)
      (Definitions.affineDensity q (modulateRaw ψ d₀).2 t) z₁ =
      Definitions.ConditionalDensitySlices
        (Definitions.affineDensity p d₀.1 (t * ψ z₁))
        (Definitions.affineDensity q d₀.2 (t * ψ z₁)) z₁) ∧
    (Assumptions.BumpedSliceInvarianceSubcase Γ p q d₀ ct →
      Assumptions.BumpedSliceInvarianceSubcase Γ p q (modulateRaw ψ d₀) ct) ∧
    (Assumptions.BumpedSliceFirstDerivative Γ p q d₀ →
      ∀ z, rawFirst (rawEta Γ) p q (modulateRaw ψ d₀) z =
        ψ z.1 * rawFirst (rawEta Γ) p q d₀ z) ∧
    (Assumptions.BumpedSliceSecondDerivative Γ p q d₀ d₁ →
      ∀ z, rawSecond (rawEta Γ) p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) z =
        ψ z.1 ^ 2 * rawSecond (rawEta Γ) p q d₀ d₁ z) ∧
    -- Peano coefficients are witnesses, never totalized iterated derivatives.
    (SourceBumpedSliceSecondDerivativePeano μ₁ μ₂ μW M model phat qhat
      normG normK r P Q p q Γ →
      ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
        ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
          ScalarPeanoCoefficients S R (fun d t => path d t z) (rawEta Γ p q z) A B ∧
          (∀ A' B',
            ScalarPeanoCoefficients S R (fun d t => path d t z) (rawEta Γ p q z) A' B' →
            (∀ d ∈ S, A' d = A d) ∧
            (∀ d ∈ S, ∀ e ∈ S, R d e → B' d e = B d e)) ∧
          ∀ coefficientSigns : Fin m → Bool,
            let ψsign := Definitions.GeneralPairedBump m hm cells hcells coefficientSigns
            (∀ d ∈ S, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψsign →
              modulateRaw ψsign d ∈ S ∧
              HasDerivAt (fun t => path (modulateRaw ψsign d) t z) (ψsign z.1 * A d) 0 ∧
              A (modulateRaw ψsign d) = ψsign z.1 * A d) ∧
            (∀ d ∈ S, ∀ e ∈ S, R d e →
              SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψsign →
              modulateRaw ψsign d ∈ S ∧ modulateRaw ψsign e ∈ S ∧
              R (modulateRaw ψsign d) (modulateRaw ψsign e) ∧
              B (modulateRaw ψsign d) (modulateRaw ψsign e) = ψsign z.1 ^ 2 * B d e)) ∧
    -- Genuine first and mixed L2 claims retain exactly their original domains.
    (NormedFullFirst μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ →
      ∀ d ∈ S,
        HasDerivAt (fun t => presentationL2 (μ₁.prod μ₂) (path (modulateRaw ψ d) t))
          (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)) 0 ∧
        l2First (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d) =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1 * l2First (μ₁.prod μ₂) (rawEta Γ) p q d z) ∧
        (SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ →
          HasDerivAt (lawCurve μ₁ μ₂ μW P Q ηClass (modulateRaw ψ d))
            (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)) 0)) ∧
    (NormedFullSecond μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ →
      ∀ d ∈ S, ∀ e ∈ S, R d e →
        HasDerivAt
          (fun s => nuisanceFirst (μ₁.prod μ₂) (rawEta Γ)
            (Definitions.affineDensity p (modulateRaw ψ d).1 s)
            (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e))
          (nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d e) 0 ∧
        nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q
          (modulateRaw ψ d) (modulateRaw ψ e) =
            nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d e ∧
        l2Second (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d) (modulateRaw ψ e)
          =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 ^ 2 *
            l2Second (μ₁.prod μ₂) (rawEta Γ) p q d e z) ∧
        (SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ →
          ∃ a : ℝ, 0 < a ∧
            (∀ s : ℝ, |s| < a → HasDerivAt
              (lawSurface μ₁ μ₂ μW P Q ηClass (modulateRaw ψ d) (modulateRaw ψ e) s)
              (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ)
                (Definitions.affineDensity p (modulateRaw ψ d).1 s)
                (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e)) 0) ∧
            HasDerivAt (fun s => deriv
              (lawSurface μ₁ μ₂ μW P Q ηClass (modulateRaw ψ d) (modulateRaw ψ e) s) 0)
              (nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d e) 0)) ∧
    -- Full source comparison domain, with a constructed q-independent version.
    (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
      let ΓP := fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0);
      (∀ z f g, f ∈ M → Integrable g μ₂ → ΓP z f g =ᵐ[μ₂] Γ z f g) ∧
      (∀ t z, rawEta ΓP (Definitions.affineDensity p (modulateRaw ψ d₀).1 t) q z =
        rawEta ΓP (Definitions.affineDensity p d₀.1 (t * ψ z.1)) q z) ∧
      (Assumptions.BumpedSliceInvarianceSubcase ΓP p q d₀ ct →
        Assumptions.BumpedSliceInvarianceSubcase ΓP p q (modulateRaw ψ d₀) ct) ∧
      (Assumptions.BumpedSliceFirstDerivative ΓP p q d₀ →
        ∀ z, rawFirst (rawEta ΓP) p q (modulateRaw ψ d₀) z =
          ψ z.1 * rawFirst (rawEta ΓP) p q d₀ z) ∧
      (Assumptions.BumpedSliceSecondDerivative ΓP p q d₀ d₁ →
        ∀ z, rawSecond (rawEta ΓP) p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) z =
          ψ z.1 ^ 2 * rawSecond (rawEta ΓP) p q d₀ d₁ z) ∧
      (let pathP := fun (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) => rawEta ΓP
          (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t);
        (SourceBumpedSliceSecondDerivativePeano μ₁ μ₂ μW M model phat qhat
          normG normK r P Q p q ΓP →
          ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
            ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
              ScalarPeanoCoefficients S R (fun d t => pathP d t z) (rawEta ΓP p q z) A B ∧
              (∀ A' B',
                ScalarPeanoCoefficients S R (fun d t => pathP d t z) (rawEta ΓP p q z) A' B' →
                (∀ d ∈ S, A' d = A d) ∧
                (∀ d ∈ S, ∀ e ∈ S, R d e → B' d e = B d e)) ∧
              ∀ coefficientSigns : Fin m → Bool,
                let ψsign := Definitions.GeneralPairedBump m hm cells hcells coefficientSigns
                (∀ d ∈ S, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψsign →
                  modulateRaw ψsign d ∈ S ∧
                  HasDerivAt (fun t => pathP (modulateRaw ψsign d) t z) (ψsign z.1 * A d) 0 ∧
                  A (modulateRaw ψsign d) = ψsign z.1 * A d) ∧
                (∀ d ∈ S, ∀ e ∈ S, R d e →
                  SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψsign →
                  modulateRaw ψsign d ∈ S ∧ modulateRaw ψsign e ∈ S ∧
                  R (modulateRaw ψsign d) (modulateRaw ψsign e) ∧
                  B (modulateRaw ψsign d) (modulateRaw ψsign e) = ψsign z.1 ^ 2 * B d e)))) ∧
    -- The actual source regression uses the same owner's q-free selected version.
    (let ΓG := fun z f (_g : Z₂ → ℝ) => valueγ z f;
     let pathG := fun (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) => rawEta ΓG
       (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t);
     (∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
       Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass A) (rawEta ΓG f g)) ∧
     (∀ t z, rawEta ΓG (Definitions.affineDensity p (modulateRaw ψ d₀).1 t) q z =
       rawEta ΓG (Definitions.affineDensity p d₀.1 (t * ψ z.1)) q z) ∧
     (Assumptions.BumpedSliceInvarianceSubcase ΓG p q d₀ ct →
       Assumptions.BumpedSliceInvarianceSubcase ΓG p q (modulateRaw ψ d₀) ct) ∧
     (Assumptions.BumpedSliceFirstDerivative ΓG p q d₀ →
       ∀ z, rawFirst (rawEta ΓG) p q (modulateRaw ψ d₀) z =
         ψ z.1 * rawFirst (rawEta ΓG) p q d₀ z) ∧
     (Assumptions.BumpedSliceSecondDerivative ΓG p q d₀ d₁ →
       ∀ z, rawSecond (rawEta ΓG) p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) z =
         ψ z.1 ^ 2 * rawSecond (rawEta ΓG) p q d₀ d₁ z) ∧
     (SourceBumpedSliceSecondDerivativePeano μ₁ μ₂ μW M model phat qhat
       normG normK r P Q p q ΓG →
       ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
         ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
           ScalarPeanoCoefficients S R (fun d t => pathG d t z) (rawEta ΓG p q z) A B ∧
           (∀ A' B',
             ScalarPeanoCoefficients S R (fun d t => pathG d t z) (rawEta ΓG p q z) A' B' →
             (∀ d ∈ S, A' d = A d) ∧
             (∀ d ∈ S, ∀ e ∈ S, R d e → B' d e = B d e)) ∧
           ∀ coefficientSigns : Fin m → Bool,
             let ψsign := Definitions.GeneralPairedBump m hm cells hcells coefficientSigns
             (∀ d ∈ S, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψsign →
               modulateRaw ψsign d ∈ S ∧
               HasDerivAt (fun t => pathG (modulateRaw ψsign d) t z) (ψsign z.1 * A d) 0 ∧
               A (modulateRaw ψsign d) = ψsign z.1 * A d) ∧
             (∀ d ∈ S, ∀ e ∈ S, R d e →
               SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψsign →
               modulateRaw ψsign d ∈ S ∧ modulateRaw ψsign e ∈ S ∧
               R (modulateRaw ψsign d) (modulateRaw ψsign e) ∧
               B (modulateRaw ψsign d) (modulateRaw ψsign e) = ψsign z.1 ^ 2 * B d e)) ∧
     (NormedFullFirst μ₁ μ₂ μW M model phat qhat normG normK r P Q p q ΓG →
       ∀ d ∈ S,
         HasDerivAt (fun t => presentationL2 (μ₁.prod μ₂) (pathG (modulateRaw ψ d) t))
           (nuisanceFirst (μ₁.prod μ₂) (rawEta ΓG) p q (modulateRaw ψ d)) 0 ∧
         l2First (μ₁.prod μ₂) (rawEta ΓG) p q (modulateRaw ψ d) =ᵐ[μ₁.prod μ₂]
           (fun z => ψ z.1 * l2First (μ₁.prod μ₂) (rawEta ΓG) p q d z) ∧
         (SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ →
           HasDerivAt (lawCurve μ₁ μ₂ μW P Q (fun A _B => γClass A) (modulateRaw ψ d))
             (nuisanceFirst (μ₁.prod μ₂) (rawEta ΓG) p q (modulateRaw ψ d)) 0)) ∧
     (NormedFullSecond μ₁ μ₂ μW M model phat qhat normG normK r P Q p q ΓG →
       ∀ d ∈ S, ∀ e ∈ S, R d e →
         HasDerivAt
           (fun s => nuisanceFirst (μ₁.prod μ₂) (rawEta ΓG)
             (Definitions.affineDensity p (modulateRaw ψ d).1 s)
             (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e))
           (nuisanceSecond (μ₁.prod μ₂) (rawEta ΓG) p q d e) 0 ∧
         nuisanceSecond (μ₁.prod μ₂) (rawEta ΓG) p q
           (modulateRaw ψ d) (modulateRaw ψ e) =
             nuisanceSecond (μ₁.prod μ₂) (rawEta ΓG) p q d e ∧
         l2Second (μ₁.prod μ₂) (rawEta ΓG) p q (modulateRaw ψ d) (modulateRaw ψ e)
           =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 ^ 2 *
             l2Second (μ₁.prod μ₂) (rawEta ΓG) p q d e z) ∧
         (SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ →
           ∃ a : ℝ, 0 < a ∧
             (∀ s : ℝ, |s| < a → HasDerivAt
               (lawSurface μ₁ μ₂ μW P Q (fun A _B => γClass A)
                 (modulateRaw ψ d) (modulateRaw ψ e) s)
               (nuisanceFirst (μ₁.prod μ₂) (rawEta ΓG)
                 (Definitions.affineDensity p (modulateRaw ψ d).1 s)
                 (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e)) 0) ∧
             HasDerivAt (fun s => deriv
               (lawSurface μ₁ μ₂ μW P Q (fun A _B => γClass A)
                 (modulateRaw ψ d) (modulateRaw ψ e) s) 0)
               (nuisanceSecond (μ₁.prod μ₂) (rawEta ΓG) p q d e) 0))) := by
  classical
  have hRawData : Measurable d₀.1 ∧ Integrable d₀.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d₀.2 ∧ Integrable d₀.2 (μ₁.prod μ₂) :=
    ⟨h_perturbation.1,h_perturbation.2.1,h_perturbation.2.2.1,h_perturbation.2.2.2.1⟩
  -- Assemble the owner's raw certificate with the source's integrable slices
  -- and conditional fibre versions, retaining the same statistical L2 classes.
  have hVersions : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass ηClass Γγ Γη
      valueγ Γ := by
    intro A B f g hAd
    have hAdClass : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g := by
      refine ⟨hAd.1,hAd.2.1,hAd.2.2.1,?_⟩
      filter_upwards [hAd.2.2.2] with z hz
      exact ⟨hz.1,h_sliceClass.2 _ hz.1,hz.2.2⟩
    have hGlobal := h_owner.raw A B f g hAdClass
    refine ⟨hGlobal.1,hGlobal.2.1,?_⟩
    filter_upwards [h_slice A B f g hAdClass] with z hz
    exact ⟨hz.1,hz.2.1⟩
  have hVersion : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (ηClass A B) (rawEta Γ f g) := by
    intro A B f g hAd
    exact ⟨(h_dependence.1 A B f g hAd).1,(hVersions A B f g hAd).2.1.2⟩
  constructor
  · intro a ha hAd hLaw
    exact ⟨h_owner.original p q hAd.2.1 hAd.2.2.1 d₀ hd₀ a ha hLaw,
      fun rmod hMod => h_owner.modulation p q hAd.2.1 hAd.2.2.1
        d₀ hd₀ a rmod ha hLaw hMod⟩
  · intro signs
    dsimp only
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    have hOld := BumpedSlice Γ p q d₀ d₁ m hm cells hcells signs ct
    refine ⟨hOld.1,hOld.2.1,hOld.2.2.1,hOld.2.2.2,?_,?_,?_,?_,?_⟩
    · intro hPeano
      exact SourcePeanoFollowup.peano_sign_package μ₁ μ₂ μW M model phat qhat
        normG normK r P Q p q h_normG h_normK h_modG h_modK Γ hPeano m hm cells hcells
    · intro hFirst
      exact SourcePeanoFollowup.normed_first_sign_package μ₁ μ₂ μW M model phat qhat
        normG normK r P Q p q h_modG h_modK Γ ηClass hVersion m hm cells hcells signs hFirst
    · intro hSecond
      exact SourcePeanoFollowup.normed_second_sign_package μ₁ μ₂ μW M model phat qhat
        normG normK r P Q p q h_modG h_modK Γ ηClass hVersion m hm cells hcells signs hSecond
    · intro hPin
      let ΓP := fun (z : Z₁) (f : Z₂ × W → ℝ) (_g : Z₂ → ℝ) => Γ z f (fun _ => 0)
      have hOldP := BumpedSlice ΓP p q d₀ d₁ m hm cells hcells signs ct
      refine ⟨?_,?_,hOldP.2.1,hOldP.2.2.1,hOldP.2.2.2,?_⟩
      · intro z f g hf hg
        exact hPin z f (fun _ => 0) g ⟨hf,integrable_zero Z₂ ℝ μ₂⟩ ⟨hf,hg⟩
      · intro t z
        exact modulated_alpha_path_eq ΓP p d₀.1 q d₀.2 ψ t z
      · intro hPeano
        exact SourcePeanoFollowup.peano_sign_package μ₁ μ₂ μW M model phat qhat
          normG normK r P Q p q h_normG h_normK h_modG h_modK ΓP hPeano m hm cells hcells
    · let ΓG := fun (z : Z₁) (f : Z₂ × W → ℝ) (_g : Z₂ → ℝ) => valueγ z f
      have hVersionGamma : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
          Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass A) (rawEta ΓG f g) := by
        intro A B f g hAd
        change Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass A)
          (Definitions.selectedGamma valueγ f)
        exact (hVersions A B f g hAd).1
      have hOldG := BumpedSlice ΓG p q d₀ d₁ m hm cells hcells signs ct
      refine ⟨hVersionGamma,?_,hOldG.2.1,hOldG.2.2.1,hOldG.2.2.2,?_,?_,?_⟩
      · intro t z
        exact modulated_alpha_path_eq ΓG p d₀.1 q d₀.2 ψ t z
      · intro hPeano
        exact SourcePeanoFollowup.peano_sign_package μ₁ μ₂ μW M model phat qhat
          normG normK r P Q p q h_normG h_normK h_modG h_modK ΓG hPeano m hm cells hcells
      · intro hFirst
        exact SourcePeanoFollowup.normed_first_sign_package μ₁ μ₂ μW M model phat qhat
          normG normK r P Q p q h_modG h_modK ΓG (fun A _B => γClass A)
          hVersionGamma m hm cells hcells signs hFirst
      · intro hSecond
        exact SourcePeanoFollowup.normed_second_sign_package μ₁ μ₂ μW M model phat qhat
          normG normK r P Q p q h_modG h_modK ΓG (fun A _B => γClass A)
          hVersionGamma m hm cells hcells signs hSecond
end Port_SourceBumpedSlicePeano


section Port_SourceBumpedSliceFullFeasible
open MeasureTheory Filter Set
open scoped ENNReal Topology
open SourcePeanoRepair SourcePeanoFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
open Papers.GeneralFunctional.SupportScopeFollowup
open SourcePeanoRepair SourcePeanoFollowup RawCommonVersionsProposal SupportScopeFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal
open LawCoveredPeanoSourceRepair DirectLawL2Transport BumpFiniteModulationComponents

/-- Under [convex integrable slices](hyp:h_sliceClass), [global and fibre nuisance slice dependence](hyp:h_slice), [almost-everywhere auxiliary dependence](hyp:h_dependence), [the fixed-anchor compatible owner](hyp:h_owner), [the two direction gauges and their axioms](hyp:h_normG,h_normK), and [their bounded-modulation inequalities](hyp:h_modG,h_modK), let [the first raw direction be measurable, integrable and essentially bounded](hyp:hd₀) and [form an admitted original perturbation](hyp:h_perturbation). For [a positive paired measurable partition](hyp:hm,hcells), [the full raw identities and conditional Peano and L2 derivative claims hold on their original feasible domains for the auxiliary and regression, with the target-section-zero specialization available under its original independence convention](goal). -/
lemma SourceBumpedSliceFullFeasible_anchored
    (h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ)
    (h_dependence : AEScopeSourcePredicatesDraft.SourceBumpedSliceDependenceAE
      μ₁ μ₂ μW M model ηClass Γ)
    (h_owner : BumpedSliceAnchoredOwnerProposal.LocalOwner μ₁ μ₂ μW M model γClass ηClass Γγ Γη
      valueγ Γ P Q ps qs)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_modG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →
        normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤
          ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_modK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →
        normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
          ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hd₀ : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d₀)
    (h_perturbation : Assumptions.BumpedSlicePerturbation
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q d₀)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    (LegacyBumpedSliceConclusion (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model) (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass) (valueγ := valueγ) (Γ := Γ) (normG := normG) (normK := normK) (phat := phat) (qhat := qhat) (r := r) (P := P) (Q := Q) (p := phat) (q := qhat) d₀ d₁ m hm cells hcells ct) ∧
    (FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q phat qhat Γ d₀ d₁ m hm cells hcells ct) ∧
    (FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q phat qhat (fun z f (_g : Z₂ → ℝ) => valueγ z f) d₀ d₁ m hm cells hcells ct) ∧
    (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
      (FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q phat qhat (fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0)) d₀ d₁ m hm cells hcells ct)) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact Papers.GeneralFunctional.BumpedSliceAnchoredPorts.SourceBumpedSlicePeano_anchored (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model) (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass) (Γγ := Γγ) (Γη := Γη) (valueγ := valueγ) (Γ := Γ) (normG := normG) (normK := normK) (phat := phat) (qhat := qhat) (r := r) (P := P) (Q := Q) (p := phat) (q := qhat) (h_sliceClass := h_sliceClass) (h_slice := h_slice) (h_dependence := h_dependence) (h_owner := h_owner) (h_normG := h_normG) (h_normK := h_normK) (h_modG := h_modG) (h_modK := h_modK) (d₀ := d₀) (d₁ := d₁) (hd₀ := hd₀) (h_perturbation := h_perturbation) (m := m) (hm := hm) (cells := cells) (hcells := hcells) (ct := ct)
  · exact feasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q phat qhat Γ d₀ d₁ m hm cells hcells ct
  · exact feasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q phat qhat (fun z f (_g : Z₂ → ℝ) => valueγ z f)
      d₀ d₁ m hm cells hcells ct
  · intro _hPin
    exact feasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q phat qhat (fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0))
      d₀ d₁ m hm cells hcells ct
end Port_SourceBumpedSliceFullFeasible


section Port_naturalPairFrame_of_actual_law_rectangle
open MeasureTheory Filter Set
open scoped ENNReal Topology
open MeasureTheory
open scoped ENNReal
open scoped ENNReal Topology BigOperators
open SourcePeanoFollowup RawCommonVersionsProposal BumpedSlicePublicScopeReviewProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
open Papers.GeneralFunctional.SupportScopeFollowup
open SourcePeanoRepair SourcePeanoFollowup RawCommonVersionsProposal SupportScopeFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal
open LawCoveredPeanoSourceRepair DirectLawL2Transport BumpFiniteModulationComponents

/-- Assume [the raw slice class is convex](hyp:hM), [common compatible paths belong to the fixed-anchor owner](hyp:hOwner), [the anchor lies in the original model](hyp:hMember), and [the two raw anchor densities represent its laws](hyp:hp,hq). Given [two measurable integrable essentially bounded raw directions](hyp:hd,he), [positive rectangle radii](hyp:ha,hb), and [actual model laws on the whole supplied two-parameter rectangle](hyp:hLaw), [there is one common admissible raw anchor and two direction versions agreeing almost everywhere with the originals, with a positive compatible rectangle chosen before signs and time vary](goal). -/
lemma naturalPairFrame_of_actual_law_rectangle_anchored
    (hM : Convex ℝ M)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hOwner : BumpedSliceAnchoredOwnerProposal.LocalOwner μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ P Q ps qs)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hMember : (P,Q)∈model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (he : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hLaw : RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW model P Q d e a b) :
    Nonempty (NaturalCompatiblePairFrame μ₁ μ₂ μW M model P Q p q d e) := by
  classical
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  let ds : Fin 2 → RawDirection (Z₁ × Z₂) W := ![d,e]
  have hBounded (i : Fin 2) : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) (ds i) := by
    fin_cases i
    · exact hd
    · exact he
  have hSquare : RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW model P Q (ds 0) (ds 1) c c := by
    change RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW model P Q d e c c
    intro s t hs ht
    exact hLaw s t (hs.trans (min_le_left a b)) (ht.trans (min_le_right a b))
  have hAxis (i : Fin 2) : RawCommonVersionsProposal.LawSegment μ₁ μ₂ μW model P Q (ds i) c := by
    intro t ht
    fin_cases i
    · obtain ⟨A,B,hA,hB,hAB⟩ := hSquare t 0 ht (by simpa using hc.le)
      exact ⟨A,B,by simpa [ds] using hA,
        by simpa [ds] using hB,hAB⟩
    · obtain ⟨A,B,hA,hB,hAB⟩ := hSquare 0 t (by simpa using hc.le) ht
      exact ⟨A,B,by simpa [ds] using hA,
        by simpa [ds] using hB,hAB⟩
  have hVersions (i : Fin 2) : OriginalPathNuisanceVersions μ₁ μ₂ μW M model P Q p q
      (ds i) c γClass ηClass valueγ Γ := by
    exact hOwner.original p q hp hq (ds i) (hBounded i) c hc (hAxis i)
  choose pv qv ev _hpv _hqv _hevG _hevK hPaths using hVersions
  let fp := fun i => Definitions.affineDensity (pv i) (ev i).1 c
  let fm := fun i => Definitions.affineDensity (pv i) (ev i).1 (-c)
  let qp := fun i => Definitions.affineDensity (qv i) (ev i).2 c
  let qm := fun i => Definitions.affineDensity (qv i) (ev i).2 (-c)
  have hPosTime : |c|≤c := le_of_eq (abs_of_pos hc)
  have hNegTime : |-c|≤c := by simpa only [abs_neg] using hPosTime
  have hPlus (i) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (ds i).1) c)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (ds i).2) c) (fp i) (qp i) :=
    (hPaths i c hPosTime).1
  have hMinus (i) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (ds i).1) (-c))
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (ds i).2) (-c)) (fm i) (qm i) :=
    (hPaths i (-c) hNegTime).1
  have hpPlus (i) : fp i =ᵐ[((μ₁.prod μ₂).prod μW)] (fun x => p x+c*(ds i).1 x) := by
    exact represented_densities_ae _ _ _ _ (hPlus i).2.1 (hPaths i c hPosTime).2.1
  have hqPlus (i) : qp i =ᵐ[μ₁.prod μ₂] (fun x => q x+c*(ds i).2 x) := by
    exact represented_densities_ae _ _ _ _ (hPlus i).2.2.1 (hPaths i c hPosTime).2.2.1
  have hpMinus (i) : fm i =ᵐ[((μ₁.prod μ₂).prod μW)] (fun x => p x-c*(ds i).1 x) := by
    have h := represented_densities_ae _ _ _ _ (hMinus i).2.1 (hPaths i (-c) hNegTime).2.1
    have hf : Definitions.affineDensity p (ds i).1 (-c) = (fun x => p x-c*(ds i).1 x) := by
      funext x; simp [Definitions.affineDensity,sub_eq_add_neg]
    rw [hf] at h
    exact h
  have hqMinus (i) : qm i =ᵐ[μ₁.prod μ₂] (fun x => q x-c*(ds i).2 x) := by
    have h := represented_densities_ae _ _ _ _ (hMinus i).2.2.1 (hPaths i (-c) hNegTime).2.2.1
    have hf : Definitions.affineDensity q (ds i).2 (-c) = (fun x => q x-c*(ds i).2 x) := by
      funext x; simp [Definitions.affineDensity,sub_eq_add_neg]
    rw [hf] at h
    exact h
  exact naturalPairFrame_of_endpoints μ₁ μ₂ μW M model P Q p q hM hMember hp hq
    ds hBounded c hc hSquare fp fm qp qm hPlus hMinus hpPlus hpMinus hqPlus hqMinus
end Port_naturalPairFrame_of_actual_law_rectangle


section Port_SourceBumpedSliceAnyLawPair
open MeasureTheory Filter Set
open scoped ENNReal Topology
open MeasureTheory
open scoped ENNReal
open scoped ENNReal Topology BigOperators
open SourcePeanoRepair SourcePeanoFollowup RawCommonVersionsProposal BumpedSlicePublicScopeReviewProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
open Papers.GeneralFunctional.SupportScopeFollowup
open SourcePeanoRepair SourcePeanoFollowup RawCommonVersionsProposal SupportScopeFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal
open LawCoveredPeanoSourceRepair DirectLawL2Transport BumpFiniteModulationComponents

/-- Assume [convex integrable slices](hyp:h_sliceClass), [global and fibre nuisance dependence](hyp:h_slice), [almost-everywhere auxiliary dependence](hyp:h_dependence), [the fixed-anchor owner](hyp:h_owner), [direction gauges and their axioms](hyp:h_normG,h_normK), [bounded-modulation inequalities](hyp:h_modG,h_modK), [anchor model membership](hyp:hMember), and [valid raw anchor representations](hyp:hp,hq). For [two bounded measurable integrable directions](hyp:hd,he), [the original perturbation property](hyp:hPerturbation), [positive rectangle radii](hyp:ha,hb), [the complete actual-law rectangle](hyp:hLaw), and [a positive paired measurable partition](hyp:hm,hcells), [one compatible two-direction frame retains the raw identities and conditional Peano and derivative conclusions, including regression and conditional target-section-zero cases, while the original and common-frame modulation guards are equivalent for every multiplier](goal). -/
lemma SourceBumpedSliceAnyLawPair_anchored
    (h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ)
    (h_dependence : AEScopeSourcePredicatesDraft.SourceBumpedSliceDependenceAE
      μ₁ μ₂ μW M model ηClass Γ)
    (h_owner : BumpedSliceAnchoredOwnerProposal.LocalOwner μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ P Q ps qs)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_modG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (h_modK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hMember : (P,Q)∈model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (he : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e)
    (hPerturbation : Assumptions.BumpedSlicePerturbation
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q d)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hLaw : LawRectangle μ₁ μ₂ μW model P Q d e a b)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    ∃ F : NaturalCompatiblePairFrame μ₁ μ₂ μW M model P Q p q d e,
      LegacyBumpedSliceConclusion
        (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
        (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
        (valueγ := valueγ) (Γ := Γ) (normG := normG) (normK := normK)
        (phat := F.p0) (qhat := F.q0) (r := r) (P := P) (Q := Q) (p := F.p0) (q := F.q0)
        F.u F.v m hm cells hcells ct ∧
      FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ F.u F.v m hm cells hcells ct ∧
      FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
        (fun z f (_g : Z₂ → ℝ) => valueγ z f) F.u F.v m hm cells hcells ct ∧
      (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
          (fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0)) F.u F.v m hm cells hcells ct) ∧
      (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ ↔
        SourceBk4Natural μ₁ μ₂ μW model P Q F.u none ψ) ∧
      (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ ↔
        SourceBk4Natural μ₁ μ₂ μW model P Q F.u (some F.v) ψ) := by
  classical
  obtain ⟨F⟩ := Papers.GeneralFunctional.BumpedSliceAnchoredPorts.naturalPairFrame_of_actual_law_rectangle_anchored μ₁ μ₂ μW M model ps qs
    γClass ηClass Γγ Γη valueγ Γ h_sliceClass.1 P Q h_owner p q hMember hp hq d e hd he a b ha hb hLaw
  have hG : ((μ₁.prod μ₂).prod μW).withDensityᵥ F.u.1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 := WithDensityᵥEq.congr_ae F.uG_ae
  have hK : (μ₁.prod μ₂).withDensityᵥ F.u.2 =
      (μ₁.prod μ₂).withDensityᵥ d.2 := WithDensityᵥEq.congr_ae F.uK_ae
  have hPertF : Assumptions.BumpedSlicePerturbation
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q F.u := by
    refine ⟨F.u_admitted.1.1,F.u_admitted.1.2.1,
      F.u_admitted.2.1.1,F.u_admitted.2.1.2.1,?_⟩
    rw [hG,hK]
    exact hPerturbation.2.2.2.2
  have hAll := Papers.GeneralFunctional.BumpedSliceAnchoredPorts.SourceBumpedSliceFullFeasible_anchored
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
    (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
    (Γγ := Γγ) (Γη := Γη) (valueγ := valueγ) (Γ := Γ)
    (normG := normG) (normK := normK) (phat := F.p0) (qhat := F.q0) (r := r) (P := P) (Q := Q)
    h_sliceClass h_slice h_dependence h_owner h_normG h_normK h_modG h_modK
    F.u F.v ⟨F.u_admitted.1,F.u_admitted.2.1⟩ hPertF m hm cells hcells ct
  refine ⟨F,hAll.1,hAll.2.1,hAll.2.2.1,hAll.2.2.2,?_,?_⟩
  · intro ψ
    exact naturalBk4_first_congr_ae μ₁ μ₂ μW model P Q d F.u F.uG_ae F.uK_ae ψ
  · intro ψ
    exact naturalBk4_pair_congr_ae μ₁ μ₂ μW model P Q d e F.u F.v
      F.uG_ae F.uK_ae F.vG_ae F.vK_ae ψ
end Port_SourceBumpedSliceAnyLawPair

end Papers.GeneralFunctional.BumpedSliceAnchoredPorts
