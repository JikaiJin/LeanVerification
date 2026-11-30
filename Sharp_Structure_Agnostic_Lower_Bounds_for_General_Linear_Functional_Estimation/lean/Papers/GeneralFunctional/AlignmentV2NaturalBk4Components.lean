module

public import Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal
public import Papers.GeneralFunctional.Helpers.PresentationBridges
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum
public import Papers.GeneralFunctional.LawInvariantComponents
public import Papers.GeneralFunctional.Helpers.TargetRegularity
public import Papers.GeneralFunctional.Helpers.Representation
public import Papers.GeneralFunctional.ParametricPathComponents
public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.BumpPresentationComponents
public import Papers.GeneralFunctional.Helpers.Risk
public import Papers.GeneralFunctional.FixedKernelLowerSourceComponents
public import Papers.GeneralFunctional.AECase2RiskComponents
public import Papers.GeneralFunctional.AEScopeSourceComponents
public import Papers.GeneralFunctional.AlignmentV2NaturalMainComponents

/-!
# AlignmentV2NaturalBk4Components

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

section CheckedMainBase



section NaturalMainPart0



section CommonCase1Part2


open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal


section Reference
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat p0 : (Z₁ × Z₂) × W → ℝ) (qhat q0 : Z₁ × Z₂ → ℝ) (r : ℝ)
  (hp : p0 =ᵐ[((μ₁.prod μ₂).prod μW)] phat) (hq : q0 =ᵐ[μ₁.prod μ₂] qhat)

include hp hq




variable (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)









end Reference

end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part2

end NaturalMainPart0

end CheckedMainBase
section NaturalBk4SourcePart

/-! Append after NaturalLawDirections. Source Bk4 feasibility is law-level:
first-only mode has one segment; mixed mode has a two-direction rectangle.
Compatible raw families are constructed separately, not assumed here. -/
open MeasureTheory
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the training anchor law](hyp:P), [the target anchor law](hyp:Q), [the paired raw density direction](hyp:d), [the law-path radius](hyp:r). [Every time in the supplied interval has an actual model law pair with the exact training and target signed affine identities along the direction](goal). -/
def LawSegment
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) (r : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ r → ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
    ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
        (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 ∧
      (S : Measure (Z₁ × Z₂)).toSignedMeasure =
        (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • (μ₁.prod μ₂).withDensityᵥ d.2 ∧ (R,S) ∈ model

/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the training anchor law](hyp:P), [the target anchor law](hyp:Q), [the paired raw density direction](hyp:d), [the optional actual second direction](hyp:second), [the slicing multiplier family](hyp:ψ). [In first-only mode, some positive radius gives an actual-law segment for the modulated first direction; in mixed mode, some positive common radius gives a simultaneous actual-law rectangle for the two supplied modulated directions](goal). -/
-- @node: ass:bk-4
def SourceBk4Natural
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) (second : Option (RawDirection (Z₁ × Z₂) W))
    (ψ : Z₁ → ℝ) : Prop :=
  match second with
  | none => ∃ r : ℝ, 0 < r ∧ LawSegment μ₁ μ₂ μW model P Q (modulateRaw ψ d) r
  | some e => ∃ r : ℝ, 0 < r ∧ LawRectangle μ₁ μ₂ μW model P Q (modulateRaw ψ d) (modulateRaw ψ e) r r


/-- Use [the internal rectangle radius bounded by a/m](hyp:hb), [distinctness of the two selected direction indices](hyp:hij), [measurability of the slicing multipliers](hyp:hψm), [the absolute bound one on the slicing multipliers](hyp:hψb), [the actual signed model-law rectangles on the stated time box](hyp:hLawRect). [The same preconstructed common family gives an admissible raw rectangle at the supplied radius bounded by a/m, representing the supplied actual-law rectangle](goal). -/
lemma commonFinite_pair_presented_rectangle_at_radius
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (m : ℕ) (d : Fin m → RawDirection (Z₁ × Z₂) W) (a : ℝ)
    (C : CommonFiniteLawPresentation μ₁ μ₂ μW M ps qs coupling P Q m d a)
    (b : ℝ) (hb : b ≤ a / (m : ℝ))
    (i j : Fin m) (hij : i ≠ j) (ψ : Z₁ → ℝ)
    (hψm : Measurable ψ) (hψb : ∀ z, |ψ z| ≤ 1)
    (hLawRect : ∀ s t : ℝ, |s| ≤ b → |t| ≤ b →
      ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
            s • ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ (d i)).1 +
            t • ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ (d j)).1 ∧
        (S : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
            s • (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ (d i)).2 +
            t • (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ (d j)).2 ∧
        (R,S) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling) :
    PresentedRectangle μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling)
      P Q C.p0 C.q0 (modulateRaw ψ (C.e i)) (modulateRaw ψ (C.e j))
      b b := by
  intro s t hs ht
  obtain ⟨R,S,hR,hS,hMember⟩ := hLawRect s t hs ht
  have hRsum : (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
      (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
        ∑ k, pairCoefficients i j s t k • ((μ₁.prod μ₂).prod μW).withDensityᵥ
          (fun x => ψ x.1.1 * (d k).1 x) := by
    rw [pairCoefficients_sum]
    simpa only [modulateRaw,add_assoc] using hR
  have hSsum : (S : Measure (Z₁ × Z₂)).toSignedMeasure =
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
        ∑ k, pairCoefficients i j s t k • (μ₁.prod μ₂).withDensityᵥ
          (fun x => ψ x.1 * (d k).2 x) := by
    rw [pairCoefficients_sum]
    simpa only [modulateRaw,add_assoc] using hS
  have hAd := C.admissible_family (fun _ => ψ) (fun _ => hψm) (fun _ => hψb)
    (pairCoefficients i j s t) (fun k => (pairCoefficients_bound i j hij s t b hs ht k).trans hb)
    R S hMember hRsum hSsum
  have hG (k : Fin m) : ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ (C.e k)).1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ (d k)).1 := by
    apply WithDensityᵥEq.congr_ae
    filter_upwards [(C.e_ae k).1] with x hx
    dsimp only [modulateRaw]
    rw [hx]
  have hK (k : Fin m) : (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ (C.e k)).2 =
      (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ (d k)).2 := by
    apply WithDensityᵥEq.congr_ae
    filter_upwards [(C.e_ae k).2] with x hx
    dsimp only [modulateRaw]
    rw [hx]
  have hpEq : (fun x => C.p0 x + ∑ k, (pairCoefficients i j s t k * ψ x.1.1) * (C.e k).1 x) =
      Definitions.twoParameterDensity C.p0 (modulateRaw ψ (C.e i)).1
        (modulateRaw ψ (C.e j)).1 s t := by
    simpa only [modulateRaw,mul_assoc] using pairCoefficients_density C.p0
      (fun k x => ψ x.1.1 * (C.e k).1 x) i j s t
  have hqEq : (fun x => C.q0 x + ∑ k, (pairCoefficients i j s t k * ψ x.1) * (C.e k).2 x) =
      Definitions.twoParameterDensity C.q0 (modulateRaw ψ (C.e i)).2
        (modulateRaw ψ (C.e j)).2 s t := by
    simpa only [modulateRaw,mul_assoc] using pairCoefficients_density C.q0
      (fun k x => ψ x.1 * (C.e k).2 x) i j s t
  refine ⟨R,S,?_,?_,?_⟩
  · rw [hG i,hG j]
    exact hR
  · rw [hK i,hK j]
    exact hS
  · rw [hpEq,hqEq] at hAd
    exact hAd



-- keep: Currently unused saved-checkpoint/API compatibility endpoint commonFinite_first_segment_of_law in AlignmentV2NaturalBk4Components; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [positivity of the number of directions](hyp:hm), [positivity of the endpoint amplitude](hyp:ha), [measurability of the slicing multipliers](hyp:hψm), [the absolute bound one on the slicing multipliers](hyp:hψb), [positivity of the supplied radius](hyp:hr), [the actual modulated law segment on the supplied radius](hyp:hLaw). [The same preconstructed common family gives an admissible raw segment on some positive internal radius at most the supplied law radius](goal). -/
lemma commonFinite_first_segment_of_law
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (m : ℕ) (hm : 0 < m) (d : Fin m → RawDirection (Z₁ × Z₂) W) (a : ℝ) (ha : 0 < a)
    (C : CommonFiniteLawPresentation μ₁ μ₂ μW M ps qs coupling P Q m d a)
    (i : Fin m) (ψ : Z₁ → ℝ) (hψm : Measurable ψ) (hψb : ∀ z, |ψ z| ≤ 1)
    (r : ℝ) (hr : 0 < r)
    (hLaw : LawSegment μ₁ μ₂ μW (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q (modulateRaw ψ (d i)) r) :
    ∃ b : ℝ, 0 < b ∧ b ≤ r ∧
      AEScopeSourcePredicatesDraft.PresentedSegment μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling)
        P Q C.p0 C.q0 (modulateRaw ψ (C.e i)) b := by
  classical
  let b := min r (a / (m : ℝ))
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hb : 0 < b := lt_min hr (div_pos ha hmR)
  have hbr : b ≤ r := min_le_left _ _
  have hba : b ≤ a / (m : ℝ) := min_le_right _ _
  refine ⟨b,hb,hbr,?_⟩
  intro t ht
  obtain ⟨R,S,hR,hS,hMember⟩ := hLaw t (ht.trans hbr)
  have hCoeff : ∀ k, |pairCoefficients i i t 0 k| ≤ a / (m : ℝ) := by
    intro k
    by_cases hk : k = i
    · simpa [pairCoefficients,hk] using ht.trans hba
    · simpa [pairCoefficients,hk] using (div_pos ha hmR).le
  have hRsum : (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
      (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
        ∑ k, pairCoefficients i i t 0 k • ((μ₁.prod μ₂).prod μW).withDensityᵥ
          (fun x => ψ x.1.1*(d k).1 x) := by
    rw [pairCoefficients_sum]
    simpa only [zero_smul,add_zero,modulateRaw] using hR
  have hSsum : (S : Measure (Z₁ × Z₂)).toSignedMeasure =
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
        ∑ k, pairCoefficients i i t 0 k • (μ₁.prod μ₂).withDensityᵥ
          (fun x => ψ x.1*(d k).2 x) := by
    rw [pairCoefficients_sum]
    simpa only [zero_smul,add_zero,modulateRaw] using hS
  have hAd := C.admissible_family (fun _ => ψ) (fun _ => hψm) (fun _ => hψb)
    (pairCoefficients i i t 0) hCoeff R S hMember hRsum hSsum
  have hPEq : (fun x => C.p0 x + ∑ k, (pairCoefficients i i t 0 k*ψ x.1.1)*(C.e k).1 x) =
      Definitions.affineDensity C.p0 (modulateRaw ψ (C.e i)).1 t := by
    funext x
    have h := congrFun (pairCoefficients_density C.p0 (fun k x => ψ x.1.1*(C.e k).1 x) i i t 0) x
    simpa only [mul_assoc,Definitions.twoParameterDensity,Definitions.affineDensity,modulateRaw,zero_mul,add_zero] using h
  have hQEq : (fun x => C.q0 x + ∑ k, (pairCoefficients i i t 0 k*ψ x.1)*(C.e k).2 x) =
      Definitions.affineDensity C.q0 (modulateRaw ψ (C.e i)).2 t := by
    funext x
    have h := congrFun (pairCoefficients_density C.q0 (fun k x => ψ x.1*(C.e k).2 x) i i t 0) x
    simpa only [mul_assoc,Definitions.twoParameterDensity,Definitions.affineDensity,modulateRaw,zero_mul,add_zero] using h
  have hG := WithDensityᵥEq.congr_ae ((C.e_ae i).1.mono fun x hx =>
    show ψ x.1.1*(C.e i).1 x=ψ x.1.1*(d i).1 x by rw [hx])
  have hK := WithDensityᵥEq.congr_ae ((C.e_ae i).2.mono fun x hx =>
    show ψ x.1*(C.e i).2 x=ψ x.1*(d i).2 x by rw [hx])
  refine ⟨R,S,?_,?_,?_⟩
  · simpa only [modulateRaw,hG] using hR
  · simpa only [modulateRaw,hK] using hS
  · rw [hPEq,hQEq] at hAd
    exact hAd


-- keep: Currently unused saved-checkpoint/API compatibility endpoint commonFinite_mixed_rectangle_of_law in AlignmentV2NaturalBk4Components; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [positivity of the number of directions](hyp:hm), [positivity of the endpoint amplitude](hyp:ha), [distinctness of the two selected direction indices](hyp:hij), [measurability of the slicing multipliers](hyp:hψm), [the absolute bound one on the slicing multipliers](hyp:hψb), [positivity of the supplied radius](hyp:hr), [the simultaneous actual modulated law rectangle on the supplied radius](hyp:hLaw). [The same preconstructed common family gives an admissible raw two-direction rectangle on one positive common internal radius at most the supplied law radius](goal). -/
lemma commonFinite_mixed_rectangle_of_law
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (m : ℕ) (hm : 0 < m) (d : Fin m → RawDirection (Z₁ × Z₂) W) (a : ℝ) (ha : 0 < a)
    (C : CommonFiniteLawPresentation μ₁ μ₂ μW M ps qs coupling P Q m d a)
    (i j : Fin m) (hij : i ≠ j) (ψ : Z₁ → ℝ) (hψm : Measurable ψ) (hψb : ∀ z, |ψ z| ≤ 1)
    (r : ℝ) (hr : 0 < r)
    (hLaw : LawRectangle μ₁ μ₂ μW (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q
      (modulateRaw ψ (d i)) (modulateRaw ψ (d j)) r r) :
    ∃ b : ℝ, 0 < b ∧ b ≤ r ∧ PresentedRectangle μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q C.p0 C.q0
      (modulateRaw ψ (C.e i)) (modulateRaw ψ (C.e j)) b b := by
  let b := min r (a/(m : ℝ))
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨b,lt_min hr (div_pos ha hmR),min_le_left _ _,?_⟩
  apply commonFinite_pair_presented_rectangle_at_radius μ₁ μ₂ μW M ps qs coupling P Q m d a C
    b (min_le_right _ _) i j hij ψ hψm hψb
  intro s t hs ht
  exact hLaw s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))

end Papers.GeneralFunctional.RawCommonVersionsProposal

namespace Papers.GeneralFunctional.RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint legacySourceBk4_to_natural in AlignmentV2NaturalBk4Components; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The legacy admissible-presentation Bk4 condition entails the corresponding law-only first or mixed neighborhood condition, preserving its assertion-specific mode](goal). -/
lemma legacySourceBk4_to_natural
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (second : Option (RawDirection (Z₁ × Z₂) W))
    (ψ : Z₁ → ℝ)
    (h : AEScopeSourcePredicatesDraft.SourceBk4 μ₁ μ₂ μW M model P Q p q d second ψ) :
    SourceBk4Natural μ₁ μ₂ μW model P Q d second ψ := by
  cases second with
  | none =>
    obtain ⟨r,hr,hSeg⟩ := h
    refine ⟨r,hr,?_⟩
    intro t ht
    obtain ⟨R,S,hR,hS,hAd⟩ := hSeg t ht
    exact ⟨R,S,hR,hS,hAd.1⟩
  | some e =>
    obtain ⟨r,hr,hRect⟩ := h
    refine ⟨r,hr,?_⟩
    intro s t hs ht
    obtain ⟨R,S,hR,hS,hAd⟩ := hRect s t hs ht
    exact ⟨R,S,hR,hS,hAd.1⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceBk4Natural_first in AlignmentV2NaturalBk4Components; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [Either mode of natural Bk4 supplies a positive-radius law segment for the first modulated direction; in mixed mode the second time is set to zero](goal). -/
lemma sourceBk4Natural_first
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) (second : Option (RawDirection (Z₁ × Z₂) W))
    (ψ : Z₁ → ℝ) (h : SourceBk4Natural μ₁ μ₂ μW model P Q d second ψ) :
    ∃ r : ℝ, 0 < r ∧ LawSegment μ₁ μ₂ μW model P Q (modulateRaw ψ d) r := by
  cases second with
  | none => exact h
  | some e =>
    obtain ⟨r,hr,hRect⟩ := h
    refine ⟨r,hr,?_⟩
    intro t ht
    obtain ⟨R,S,hR,hS,hMember⟩ := hRect t 0 ht (by simpa only [abs_zero] using hr.le)
    exact ⟨R,S,by simpa only [zero_smul,add_zero] using hR,
      by simpa only [zero_smul,add_zero] using hS,hMember⟩

end Papers.GeneralFunctional.RawCommonVersionsProposal

end NaturalBk4SourcePart
