module

public import Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal
public import Papers.GeneralFunctional.Helpers.PresentationBridges
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ext
public import Papers.GeneralFunctional.AlignmentV2CommonMainComponents

/-!
# AlignmentV2SourceOwnerComponents

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

section CoupledOwnerCompletePart
/-! Append after checked common-family79. Actual accepted owner clauses: law L2
compatibility plus ONE common full-radius single-path family before ψ/time.
No blanket Measurable condition on arbitrary raw nuisance outputs. Pure original
paths are included for the parametric owner even without a modulation premise.
Multi-direction lower boxes remain separate; no full raw square is asserted. -/
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the raw training slice class](hyp:M), [the candidate law-pair model](hyp:model), [the training anchor law](hyp:P), [the target anchor law](hyp:Q), [the original raw training anchor density](hyp:phat), [the original raw target anchor density](hyp:qhat), [the paired raw density direction](hyp:d), [the common endpoint amplitude](hyp:a), [the law-indexed regression L2 classes](hyp:γClass), [the law-pair-indexed auxiliary L2 classes](hyp:αClass), [the raw regression slice evaluator](hyp:valueγ), [the raw auxiliary slice evaluator](hyp:valueα). [One common anchor-and-direction version, fixed before time, agrees almost everywhere with the supplied originals and gives admissible presentations and selected nuisance L2 versions on the full original path; the original literal affine densities also represent those same laws](goal). -/
def OriginalPathNuisanceVersions
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a : ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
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
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αClass R S)
        (rawAlpha valueα (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t))

/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the training anchor law](hyp:P), [the target anchor law](hyp:Q), [the original raw training anchor density](hyp:phat), [the original raw target anchor density](hyp:qhat), [the paired raw density direction](hyp:d), [the modulation radius](hyp:rmod). [For every admitted centered multiplier bounded by C, the original literal affine training and target densities represent their actual signed-path laws throughout the full inverse-C modulation interval](goal). -/
def OriginalModulatedDensityRepresentations
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ) : Prop :=
  ∀ (ψ : Z₁ → ℝ) (C : ℝ), Assumptions.BumpFunctionBounded ψ C →
    RawCentered μ₁ μ₂ μW (modulateRaw ψ d) → ∀ s : ℝ, |s| ≤ C⁻¹*rmod →
      RepresentsDensity ((μ₁.prod μ₂).prod μW)
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s)
        (Definitions.affineDensity phat (modulateRaw ψ d).1 s) ∧
      RepresentsDensity (μ₁.prod μ₂)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) s)
        (Definitions.affineDensity qhat (modulateRaw ψ d).2 s)

/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the raw training slice class](hyp:M), [the candidate law-pair model](hyp:model), [the training anchor law](hyp:P), [the target anchor law](hyp:Q), [the original raw training anchor density](hyp:phat), [the original raw target anchor density](hyp:qhat), [the paired raw density direction](hyp:d), [the original and modulation radii](hyp:a,rmod). [One pair of common anchor densities and one common direction version give compatible presentations for every admitted centered modulation on its full interval and also give admissible presentations throughout the full original a interval](goal). -/
def JointOriginalModulationPresentation
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a rmod : ℝ) : Prop :=
  ∃ p0 : (Z₁ × Z₂) × W → ℝ, ∃ q0 : Z₁ × Z₂ → ℝ, ∃ e : RawDirection (Z₁ × Z₂) W,
    BumpPresentationComponents.Full.IsCompatibleBumpPresentation μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e ∧
    ∀ t : ℝ, |t| ≤ a →
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
        (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t)

section Owner
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)

/-- [The complete owner combines global and fibre selected-L2 compatibility with common nuisance versions on every admitted original law path and one coupled density presentation for the original and modulated intervals, retaining same-law representation by the original raw affine densities](goal). -/
def SourceOwnerComplete : Prop :=
  Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs ∧
  (∀ P Q phat qhat (d : RawDirection (Z₁ × Z₂) W) (a : ℝ), (P,Q) ∈ model →
    RepresentsDensity ((μ₁.prod μ₂).prod μW) P phat → RepresentsDensity (μ₁.prod μ₂) Q qhat →
    (Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂)) → 0 < a →
    (∀ t : ℝ, |t| ≤ a → ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 ∧
        (S : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • (μ₁.prod μ₂).withDensityᵥ d.2 ∧ (R,S) ∈ model) →
    OriginalPathNuisanceVersions μ₁ μ₂ μW M model P Q phat qhat d a γClass αClass valueγ valueα) ∧
  ∀ P Q phat qhat (d : RawDirection (Z₁ × Z₂) W) (a rmod : ℝ), (P,Q) ∈ model →
    RepresentsDensity ((μ₁.prod μ₂).prod μW) P phat → RepresentsDensity (μ₁.prod μ₂) Q qhat →
    (Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂)) → 0 < a →
    (∀ t : ℝ, |t| ≤ a → ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 ∧
        (S : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • (μ₁.prod μ₂).withDensityᵥ d.2 ∧ (R,S) ∈ model) →
    Assumptions.BumpModulationClosure μ₁ μ₂ μW ps qs model P Q d rmod →
    JointOriginalModulationPresentation μ₁ μ₂ μW M model P Q phat qhat d a rmod ∧
    OriginalModulatedDensityRepresentations μ₁ μ₂ μW P Q phat qhat d rmod

/-- [The parametric-path owner is the same complete owner, including its fixed global/fibre L2 compatibility and its original-path and coupled modulation-presentation conditions](goal). -/
def SourceOwner2Complete : Prop :=
  SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs

/-- [The complete source owner entails the original global/fibre nuisance-version and statistical-selector compatibility condition](goal). -/
lemma sourceOwnerComplete_to_legacy
    (h : SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs) :
    Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs := h.1
end Owner

/-- Use [the first density representing the same probability law](hyp:hp), [the second density representing the same probability law](hyp:hq). [Two densities representing the same probability law relative to the same reference are equal almost everywhere](goal). -/
lemma represented_densities_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ProbabilityMeasure X) (p q : X → ℝ)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity μ P q) : p =ᵐ[μ] q := by
  apply (DensityPresentationComponents.represented_density_integrable μ P p hp).ae_eq_of_withDensityᵥ_eq
    (DensityPresentationComponents.represented_density_integrable μ P q hq)
  rw [DensityPresentationComponents.represented_density_signed μ P p hp,
    DensityPresentationComponents.represented_density_signed μ P q hq]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint compatible_nuisance_anchor_congr in AlignmentV2SourceOwnerComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [almost-everywhere equality of the training anchor densities](hyp:hp), [almost-everywhere equality of the target anchor densities](hyp:hq). [Almost-everywhere replacements of the supplied base density representatives preserve the compatible nuisance-version condition for the same laws, direction and modulation radius](goal). -/
lemma compatible_nuisance_anchor_congr
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p q : (Z₁ × Z₂) × W → ℝ) (u v : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hp : p =ᵐ[((μ₁.prod μ₂).prod μW)] q) (hq : u =ᵐ[μ₁.prod μ₂] v)
    (h : BumpPresentationComponents.Full.CompatibleNuisanceVersions μ₁ μ₂ μW M model P Q p u d rmod
      γClass αClass valueγ valueα) :
    BumpPresentationComponents.Full.CompatibleNuisanceVersions μ₁ μ₂ μW M model P Q q v d rmod
      γClass αClass valueγ valueα := by
  obtain ⟨p0,q0,e,hData,hOriginal,hMod,hIdentity,hDeriv⟩ := h
  exact ⟨p0,q0,e,⟨hData.1.trans hp,hData.2.1.trans hq,hData.2.2⟩,
    hOriginal,hMod,hIdentity,hDeriv⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint selected_l2_measurable_version in AlignmentV2SourceOwnerComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [Every selected L2 version has an almost-everywhere equal measurable representative that is still a selected version of the same L2 class](goal). -/
lemma selected_l2_measurable_version {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : Lp ℝ 2 μ) (f : X → ℝ) (h : Assumptions.IsSelectedL2Version μ v f) :
    ∃ g : X → ℝ, Measurable g ∧ g =ᵐ[μ] f := by
  exact ⟨v,(Lp.stronglyMeasurable v).measurable,(selectedVersion_ae_eq v f h).symm⟩

section Construction
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂]
  (M : Set (Z₂ × W → ℝ))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
local notation "model" => feasibleModel μ₁ μ₂ μW M ps qs coupling

/-- Use [convexity of the raw slice class](hyp:hM), [the global/fibre L2-version and statistical-selector compatibility](hyp:hOwner), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the base training density representation](hyp:hp), [the target density representation](hyp:hq), [measurability and absolute integrability of both raw direction components](hyp:hRaw), [positivity of the endpoint amplitude](hyp:ha), [the actual signed model-law paths on the full supplied time interval](hyp:hPaths). [The actual original law paths and legacy nuisance-version agreement yield one common admissible anchor-and-direction version on the full original interval, with the original affine densities representing the same laws and the raw nuisances representing their selected L2 classes](goal). -/
lemma originalPathNuisanceVersions_of_law_paths
    (hM : Convex ℝ M)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a : ℝ)
    (hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P phat)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q qhat)
    (hRaw : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂)) (ha : 0 < a)
    (hPaths : ∀ t : ℝ, |t| ≤ a → ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 ∧
        (S : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • (μ₁.prod μ₂).withDensityᵥ d.2 ∧ (R,S) ∈ model) :
    OriginalPathNuisanceVersions μ₁ μ₂ μW M model P Q phat qhat d a γClass αClass valueγ valueα := by
  classical
  have hAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M ps qs coupling P Q hMember
  have hps := represented_densities_ae ((μ₁.prod μ₂).prod μW) P (ps P) phat hAnchor.2.1 hp
  have hqs := represented_densities_ae (μ₁.prod μ₂) Q (qs Q) qhat hAnchor.2.2.1 hq
  let C := commonFiniteLawPresentation_of_law_paths μ₁ μ₂ μW M hM ps qs coupling P Q hMember
    1 (by decide) a ha (fun _ => d) (fun _ => hRaw) (fun _ => hPaths)
  have hData := BumpPresentationComponents.Full.actual_members_at_radius model P Q
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2) a hPaths
  refine ⟨C.p0,C.q0,C.e 0,C.p0_ae.trans hps,C.q0_ae.trans hqs,(C.e_ae 0).1,(C.e_ae 0).2,?_⟩
  intro t ht
  let R := signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t
  let S := signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t
  have hAt := hData t ht
  have ht1 : ∀ _i : Fin 1, |t| ≤ a/((1 : ℕ) : ℝ) := by intro _; simpa using ht
  have hR : (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
      (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
        ∑ _i : Fin 1, t • ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun x => (1 : ℝ)*d.1 x) := by
    simpa using hAt.1
  have hS : (S : Measure (Z₁ × Z₂)).toSignedMeasure =
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
        ∑ _i : Fin 1, t • (μ₁.prod μ₂).withDensityᵥ (fun x => (1 : ℝ)*d.2 x) := by
    simpa using hAt.2.1
  have hAd := C.admissible_family (fun _ _ => 1) (fun _ => measurable_const)
    (fun _ _ => by norm_num) (fun _ => t) ht1 R S hAt.2.2 hR hS
  have hpEq : (fun x => C.p0 x + ∑ i : Fin 1, (t*(1 : ℝ))*(C.e i).1 x) =
      Definitions.affineDensity C.p0 (C.e 0).1 t := by
    funext x
    simp [Definitions.affineDensity]
  have hqEq : (fun x => C.q0 x + ∑ i : Fin 1, (t*(1 : ℝ))*(C.e i).2 x) =
      Definitions.affineDensity C.q0 (C.e 0).2 t := by
    funext x
    simp [Definitions.affineDensity]
  rw [hpEq,hqEq] at hAd
  have hSel := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M ps qs coupling R S hAt.2.2
  have hpLiteral := DensityPresentationComponents.affine_density_represents ((μ₁.prod μ₂).prod μW)
    P R phat (ps R) d.1 hp hSel.2.1 hRaw.1 hRaw.2.1 t hAt.1
  have hqLiteral := DensityPresentationComponents.affine_density_represents (μ₁.prod μ₂)
    Q S qhat (qs S) d.2 hq hSel.2.2.1 hRaw.2.2.1 hRaw.2.2.2 t hAt.2.1
  have hOwn := hOwner.raw R S (Definitions.affineDensity C.p0 (C.e 0).1 t)
    (Definitions.affineDensity C.q0 (C.e 0).2 t) hAd
  exact ⟨hAd,hpLiteral,hqLiteral,hOwn.1,hOwn.2.1⟩

/-- Use [the base training density representation](hyp:hp), [the target density representation](hyp:hq), [measurability and absolute integrability of both raw direction components](hyp:hRaw), [positive-radius centered-modulation law paths](hyp:hMod). [Every admitted centered modulation has its actual training and target signed laws represented by the original literal affine densities on the full inverse-C modulation interval](goal). -/
lemma full_modulated_original_representations
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P phat)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q qhat)
    (hRaw : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂))
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW ps qs model P Q d rmod) :
    OriginalModulatedDensityRepresentations μ₁ μ₂ μW P Q phat qhat d rmod := by
  intro ψ C hψ hc s hs
  have hData := BumpPresentationComponents.Full.actual_members_at_radius model P Q
    (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)
    ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) (C⁻¹*rmod)
    (BumpPathComponents.modulated_endpoint_laws μ₁ μ₂ μW model P Q d rmod hMod.2.1 ψ C hψ hc)
  have hAt := hData s hs
  let R := signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s
  let S := signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) s
  have hSel := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M ps qs coupling R S hAt.2.2
  have hGM : Measurable (modulateRaw ψ d).1 :=
    (hψ.1.comp (measurable_fst.comp measurable_fst)).mul hRaw.1
  have hKM : Measurable (modulateRaw ψ d).2 := (hψ.1.comp measurable_fst).mul hRaw.2.2.1
  have hGI : Integrable (modulateRaw ψ d).1 ((μ₁.prod μ₂).prod μW) :=
    bounded_modulation_integrable _ d.1 (fun x => ψ x.1.1) hRaw.2.1
      (hψ.1.comp (measurable_fst.comp measurable_fst)) C (fun x => hψ.2.2 x.1.1)
  have hKI : Integrable (modulateRaw ψ d).2 (μ₁.prod μ₂) :=
    bounded_modulation_integrable _ d.2 (fun x => ψ x.1) hRaw.2.2.2
      (hψ.1.comp measurable_fst) C (fun x => hψ.2.2 x.1)
  exact ⟨DensityPresentationComponents.affine_density_represents _ P R phat (ps R) _ hp hSel.2.1 hGM hGI s hAt.1,
    DensityPresentationComponents.affine_density_represents _ Q S qhat (qs S) _ hq hSel.2.2.1 hKM hKI s hAt.2.1⟩

omit [SigmaFinite μ₁] [SigmaFinite μ₂] in

/-- Use [positive-radius centered-modulation law paths](hyp:hMod). [The original unmodulated signed direction has actual model probability-law paths throughout the full modulation radius](goal). -/
lemma bump_unmodulated_law_paths
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW ps qs model P Q d rmod) :
    ∀ t : ℝ, |t| ≤ rmod → ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 ∧
        (S : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • (μ₁.prod μ₂).withDensityᵥ d.2 ∧ (R,S) ∈ model := by
  have hOne : modulateRaw (fun _ : Z₁ => (1 : ℝ)) d = d := by
    apply Prod.ext <;> funext x <;> simp [modulateRaw]
  have hBound : Assumptions.BumpFunctionBounded (fun _ : Z₁ => (1 : ℝ)) 1 :=
    ⟨measurable_const,by norm_num,fun _ => by simp⟩
  have hCenter : RawCentered μ₁ μ₂ μW (modulateRaw (fun _ : Z₁ => (1 : ℝ)) d) := by
    rw [hOne]
    exact ⟨hMod.1.density.1,hMod.1.density.2.1⟩
  simpa only [hOne,inv_one,one_mul] using
    BumpPathComponents.modulated_endpoint_laws μ₁ μ₂ μW model P Q d rmod hMod.2.1
      (fun _ => 1) 1 hBound hCenter

/-- Use [convexity of the raw slice class](hyp:hM), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the base density representing its actual law](hyp:hp), [the endpoint density representing its actual law](hyp:hq), [measurability and absolute integrability of both raw direction components](hyp:hRaw), [positivity of the endpoint amplitude](hyp:ha), [the actual signed model-law paths on the full supplied time interval](hyp:hPaths), [positive-radius centered-modulation law paths](hyp:hMod). [One pair of common anchor densities and one common direction, equal almost everywhere to the originals, give admissible actual-law presentations on the full a interval, on the full rmod interval, and for each admitted centered multiplier bounded by C on the full rmod/C interval](goal). -/
lemma jointOriginalModulationPresentation_of_law_paths
    (hM : Convex ℝ M)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a rmod : ℝ)
    (hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P phat)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q qhat)
    (hRaw : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂)) (ha : 0 < a)
    (hPaths : ∀ t : ℝ, |t| ≤ a → ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 ∧
        (S : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • (μ₁.prod μ₂).withDensityᵥ d.2 ∧ (R,S) ∈ model)
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW ps qs model P Q d rmod) :
    JointOriginalModulationPresentation μ₁ μ₂ μW M model P Q phat qhat d a rmod := by
  classical
  let A := max a rmod
  have hA : 0 < A := lt_of_lt_of_le ha (le_max_left _ _)
  have hUnmod := bump_unmodulated_law_paths μ₁ μ₂ μW M ps qs coupling P Q d rmod hMod
  have hLarge : ∀ t : ℝ, |t| ≤ A → ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 ∧
        (S : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • (μ₁.prod μ₂).withDensityᵥ d.2 ∧ (R,S) ∈ model := by
    intro t ht
    by_cases har : rmod ≤ a
    · exact hPaths t (by simpa only [A,max_eq_left har] using ht)
    · have hra : a ≤ rmod := (lt_of_not_ge har).le
      exact hUnmod t (by simpa only [A,max_eq_right hra] using ht)
  let C := commonFiniteLawPresentation_of_law_paths μ₁ μ₂ μW M hM ps qs coupling P Q hMember
    1 (by decide) A hA (fun _ => d) (fun _ => hRaw) (fun _ => hLarge)
  have hAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M ps qs coupling P Q hMember
  have hps := represented_densities_ae ((μ₁.prod μ₂).prod μW) P (ps P) phat hAnchor.2.1 hp
  have hqs := represented_densities_ae (μ₁.prod μ₂) Q (qs Q) qhat hAnchor.2.2.1 hq
  have hLargeData := BumpPresentationComponents.Full.actual_members_at_radius model P Q
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2) A hLarge
  have hOriginal (t : ℝ) (ht : |t| ≤ A) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
        (Definitions.affineDensity C.p0 (C.e 0).1 t)
        (Definitions.affineDensity C.q0 (C.e 0).2 t) := by
    have hAt := hLargeData t ht
    have ht1 : ∀ _i : Fin 1, |t| ≤ A/((1 : ℕ) : ℝ) := by intro _; simpa using ht
    have hAd := C.admissible_family (fun _ _ => 1) (fun _ => measurable_const)
      (fun _ _ => by norm_num) (fun _ => t) ht1 _ _ hAt.2.2 (by simpa using hAt.1) (by simpa using hAt.2.1)
    have hpEq : (fun x => C.p0 x + ∑ i : Fin 1, (t*(1 : ℝ))*(C.e i).1 x) =
        Definitions.affineDensity C.p0 (C.e 0).1 t := by funext x; simp [Definitions.affineDensity]
    have hqEq : (fun x => C.q0 x + ∑ i : Fin 1, (t*(1 : ℝ))*(C.e i).2 x) =
        Definitions.affineDensity C.q0 (C.e 0).2 t := by funext x; simp [Definitions.affineDensity]
    rw [hpEq,hqEq] at hAd
    exact hAd
  refine ⟨C.p0,C.q0,C.e 0,?_,fun t ht => hOriginal t (ht.trans (le_max_left _ _))⟩
  refine ⟨C.p0_ae.trans hps,C.q0_ae.trans hqs,(C.e_ae 0).1,(C.e_ae 0).2,
    fun t ht => hOriginal t (ht.trans (le_max_right _ _)),?_⟩
  intro ψ B hψ hc s hs
  have hB : 0 < B := hψ.2.1
  have hBne : B ≠ 0 := ne_of_gt hB
  have hNorm (z : Z₁) : |ψ z/B| ≤ 1 := by
    rw [abs_div,abs_of_pos hB]
    exact (div_le_one hB).mpr (hψ.2.2 z)
  have hBudget : |s| * B ≤ rmod :=
    (le_div_iff₀ hB).mp (by simpa only [div_eq_mul_inv,mul_comm] using hs)
  have hCoef : ∀ _i : Fin 1, |s*B| ≤ A/((1 : ℕ) : ℝ) := by
    intro _
    simpa only [Nat.cast_one,div_one,abs_mul,abs_of_pos hB] using hBudget.trans (le_max_right a rmod)
  have hAt := (BumpPresentationComponents.Full.actual_members_at_radius model P Q
    (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)
    ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) (B⁻¹*rmod)
    (BumpPathComponents.modulated_endpoint_laws μ₁ μ₂ μW model P Q d rmod hMod.2.1 ψ B hψ hc)) s hs
  have hScaleG : ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun x => ψ x.1.1/B*d.1 x) =
      B⁻¹ • ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun x => ψ x.1.1*d.1 x) :=
    normalized_modulation_measure _ d.1 (fun x => ψ x.1.1) B hBne
  have hScaleK : (μ₁.prod μ₂).withDensityᵥ (fun x => ψ x.1/B*d.2 x) =
      B⁻¹ • (μ₁.prod μ₂).withDensityᵥ (fun x => ψ x.1*d.2 x) :=
    normalized_modulation_measure _ d.2 (fun x => ψ x.1) B hBne
  have hR : (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s : Measure _).toSignedMeasure =
      (P : Measure _).toSignedMeasure + ∑ _i : Fin 1,
        (s*B) • ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun x => (ψ x.1.1/B)*d.1 x) := by
    simpa only [Fin.sum_univ_one,hScaleG,smul_smul,mul_inv_cancel_right₀ hBne,modulateRaw] using hAt.1
  have hS : (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) s : Measure _).toSignedMeasure =
      (Q : Measure _).toSignedMeasure + ∑ _i : Fin 1,
        (s*B) • (μ₁.prod μ₂).withDensityᵥ (fun x => (ψ x.1/B)*d.2 x) := by
    simpa only [Fin.sum_univ_one,hScaleK,smul_smul,mul_inv_cancel_right₀ hBne,modulateRaw] using hAt.2.1
  have hAd := C.admissible_family (fun _ z => ψ z/B) (fun _ => hψ.1.div_const B)
    (fun _ => hNorm) (fun _ => s*B) hCoef _ _ hAt.2.2 hR hS
  have hpEq : (fun x => C.p0 x + ∑ i : Fin 1, ((s*B)*(ψ x.1.1/B))*(C.e i).1 x) =
      Definitions.affineDensity C.p0 (modulateRaw ψ (C.e 0)).1 s := by
    funext x
    simp only [Fin.sum_univ_one,Definitions.affineDensity,modulateRaw]
    field_simp [hBne]
  have hqEq : (fun x => C.q0 x + ∑ i : Fin 1, ((s*B)*(ψ x.1/B))*(C.e i).2 x) =
      Definitions.affineDensity C.q0 (modulateRaw ψ (C.e 0)).2 s := by
    funext x
    simp only [Fin.sum_univ_one,Definitions.affineDensity,modulateRaw]
    field_simp [hBne]
  rw [hpEq,hqEq] at hAd
  exact hAd

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceOwnerComplete_of_legacy in AlignmentV2SourceOwnerComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [convexity of the raw slice class](hyp:hM), [the global/fibre L2-version and statistical-selector compatibility](hyp:hOwner). [The original global and fibre L2-version compatibility together with convexity supplies the complete source owner: common admissible versions on the original and modulated paths, compatible selected nuisance versions, and same-law density representations of the original literal affine functions](goal). -/
lemma sourceOwnerComplete_of_legacy
    (hM : Convex ℝ M)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs) :
    SourceOwnerComplete μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs := by
  refine ⟨hOwner,?_,?_⟩
  · intro P Q phat qhat d a hMember hp hq hRaw ha hPaths
    exact originalPathNuisanceVersions_of_law_paths μ₁ μ₂ μW M ps qs coupling
      γClass αClass Γγ Γα valueγ valueα hM hOwner P Q phat qhat d a hMember hp hq hRaw ha hPaths
  · intro P Q phat qhat d a rmod hMember hp hq hRaw ha hPaths hMod
    exact ⟨jointOriginalModulationPresentation_of_law_paths μ₁ μ₂ μW M ps qs coupling
      hM P Q phat qhat d a rmod hMember hp hq hRaw ha hPaths hMod,
      full_modulated_original_representations μ₁ μ₂ μW M ps qs coupling P Q phat qhat d rmod hp hq hRaw hMod⟩
end Construction
end Papers.GeneralFunctional.RawCommonVersionsProposal

end CoupledOwnerCompletePart
