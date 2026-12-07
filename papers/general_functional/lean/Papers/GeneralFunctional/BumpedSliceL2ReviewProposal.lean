module

public import Papers.GeneralFunctional.BumpFiniteModulationComponents
public import Papers.GeneralFunctional.Helpers.GeneralReadings

/-!
# BumpedSliceL2ReviewProposal

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

/-!
Almost-everywhere slice agreement and fixed-domain target-slice independence, with finite-range first and mixed-second L2 formulas. The legacy global-measurability predicate is retained separately.
-/


set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical

namespace Papers.GeneralFunctional.BumpedSliceL2ReviewProposal

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Fix [second-coordinate reference measure](hyp:μ₂), [training slice class](hyp:M), [slice coordinate, unused by this domain](hyp:_z), [training slice p on Z₂ × W](hyp:p), [target slice q on Z₂](hyp:q). Then [the fixed slice domain consists exactly of training sections in M and target sections integrable under μ₂; its value does not depend on the slice coordinate](goal). -/
def canonicalSliceDomain
    (μ₂ : Measure Z₂) (M : Set (Z₂ × W → ℝ))
    (_z : Z₁) (p : Z₂ × W → ℝ) (q : Z₂ → ℝ) : Prop :=
  p ∈ M ∧ Integrable q μ₂

/-- Fix [second-coordinate reference measure](hyp:μ₂), [training slice class](hyp:M), [fixed raw slice-value map](hyp:Γ). Then [the representation has the same value for any two integrable target sections paired with the same training section in M, at every slice coordinate](goal). -/
def CanonicalPin67
    (μ₂ : Measure Z₂) (M : Set (Z₂ × W → ℝ))
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  Assumptions.NewPin67 Γ (canonicalSliceDomain μ₂ M)

omit [MeasurableSpace Z₁] [MeasurableSpace W] in
/-- Fix [second-coordinate reference measure](hyp:μ₂), [training slice class](hyp:M), [q-free slice-value map](hyp:V). Then [a representation constructed without a target-section argument satisfies the fixed-domain target-section independence condition](goal). -/
lemma canonicalPin67_pOnly
    (μ₂ : Measure Z₂) (M : Set (Z₂ × W → ℝ))
    (V : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ) :
    CanonicalPin67 μ₂ M (fun z p _q => V z p) := by
  intro z p q q' _ _
  rfl

/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [training slice class](hyp:M), [law-pair model](hyp:model), [statistical nuisance function](hyp:η), [fixed raw slice-value map](hyp:Γ). Then [every admissible presentation has an almost-everywhere strongly measurable raw slice value that agrees almost everywhere with the statistical nuisance, under μ₁.prod μ₂](goal). -/
def SourceAEAgreement
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set
      (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
        ProbabilityMeasure (Z₁ × Z₂)))
    (η : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  ∀ P Q p q, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
    AEStronglyMeasurable (rawEta Γ p q) (μ₁.prod μ₂) ∧
      η P Q =ᵐ[μ₁.prod μ₂] rawEta Γ p q

/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [training slice class](hyp:M), [law-pair model](hyp:model), [statistical nuisance function](hyp:η), [fixed raw slice-value map](hyp:Γ). Assume [for every admissible presentation, rawEta Γ p q is globally measurable and agrees almost everywhere with η(P,Q) under μ₁.prod μ₂](hyp:h). Then [the stronger legacy globally measurable agreement implies the approved almost-everywhere agreement predicate](goal). -/
lemma sourceAEAgreement_of_legacy
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set
      (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
        ProbabilityMeasure (Z₁ × Z₂)))
    (η : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (h : Assumptions.BumpedSliceDependence μ₁ μ₂ μW M model η Γ) :
    SourceAEAgreement μ₁ μ₂ μW M model η Γ := by
  intro P Q p q hAd
  have hAgreement := h P Q p q hAd
  exact ⟨hAgreement.1.aestronglyMeasurable,hAgreement.2⟩

/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [training slice class](hyp:M), [law-pair model](hyp:model), [law-indexed nuisance L2 classes](hyp:ηClass), [fixed raw slice-value map](hyp:Γ). Assume [on every admissible presentation, the raw nuisance is almost-everywhere strongly measurable, square integrable and represents the same law-indexed L2 class](hyp:hVersion). Then [the owner version certificates imply almost-everywhere strong measurability and agreement of each statistical L2 class with its raw slice presentation](goal). -/
lemma sourceAEAgreement_of_versions
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set
      (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
        ProbabilityMeasure (Z₁ × Z₂)))
    (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hVersion : ∀ P Q p q,
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (ηClass P Q) (rawEta Γ p q)) :
    SourceAEAgreement μ₁ μ₂ μW M model
      (fun P Q => (ηClass P Q : Z₁ × Z₂ → ℝ)) Γ := by
  intro P Q p q hAd
  have h := hVersion P Q p q hAd
  exact ⟨h.1,(selectedVersion_ae_eq _ _ h).symm⟩

/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [training slice class](hyp:M), [law-pair model](hyp:model), [statistical nuisance function](hyp:η), [fixed raw slice-value map](hyp:Γ). Then [source dependence combines almost-everywhere presentation agreement with a separate implication: if the statistical nuisance is independent of Q for every law argument, its fixed representation satisfies CanonicalPin67; the independence implication is not inferred from almost-everywhere agreement](goal). -/
def SourceBumpedSliceDependence
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set
      (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
        ProbabilityMeasure (Z₁ × Z₂)))
    (η : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  SourceAEAgreement μ₁ μ₂ μW M model η Γ ∧
    ((∀ P Q Q', η P Q = η P Q') → CanonicalPin67 μ₂ M Γ)

/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [training slice class](hyp:M), [law-pair model](hyp:model), [statistical nuisance function](hyp:η), [q-free slice-value map](hyp:V). Then [the P-only reading combines almost-everywhere agreement for a representation constructed without a target-section argument with its fixed-domain target-section independence](goal). -/
def POnlyBumpedSliceDependence
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set
      (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
        ProbabilityMeasure (Z₁ × Z₂)))
    (η : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (V : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ) : Prop :=
  SourceAEAgreement μ₁ μ₂ μW M model
      (fun P _Q => η P) (fun z p _q => V z p) ∧
    CanonicalPin67 μ₂ M (fun z p _q => V z p)

/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [training slice class](hyp:M), [law-pair model](hyp:model), [statistical nuisance function](hyp:η), [q-free slice-value map](hyp:V). Assume [for every admissible law and density presentation, the q-free raw slice value is almost-everywhere strongly measurable and agrees almost everywhere with η(P) under μ₁.prod μ₂](hyp:h). Then [the given almost-everywhere agreement and the q-free construction establish the P-only source reading](goal). -/
lemma pOnlyBumpedSliceDependence_of_agreement
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set
      (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
        ProbabilityMeasure (Z₁ × Z₂)))
    (η : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (V : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (h : SourceAEAgreement μ₁ μ₂ μW M model
      (fun P _Q => η P) (fun z p _q => V z p)) :
    POnlyBumpedSliceDependence μ₁ μ₂ μW M model η V :=
  ⟨h, canonicalPin67_pOnly μ₂ M V⟩

/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [outcome reference measure](hyp:μW), [training slice class](hyp:M), [law-pair model](hyp:model), [statistical nuisance function](hyp:η), [q-free slice-value map](hyp:V). Assume [for every admissible law and density presentation, the q-free raw slice value is almost-everywhere strongly measurable and agrees almost everywhere with η(P) under μ₁.prod μ₂](hyp:h). Then [a q-free representation with the supplied almost-everywhere agreement satisfies the generic source reading, including its separate independence implication](goal). -/
lemma sourceBumpedSliceDependence_pOnly
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set
      (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
        ProbabilityMeasure (Z₁ × Z₂)))
    (η : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (V : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (h : SourceAEAgreement μ₁ μ₂ μW M model
      (fun P _Q => η P) (fun z p _q => V z p)) :
    SourceBumpedSliceDependence μ₁ μ₂ μW M model
      (fun P _Q => η P) (fun z p _q => V z p) := by
  exact ⟨h, fun _ => canonicalPin67_pOnly μ₂ M V⟩

omit [MeasurableSpace W] in
/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [fixed raw slice-value map](hyp:Γ), [raw training density p on the observation space](hyp:p), [raw target density q on the covariate space](hyp:q), [direction set S on which local L2 path regularity and first linearity are required](hyp:S), [relation R selecting ordered pairs on which local two-parameter L2 regularity and mixed derivatives are required](hyp:R), [first-coordinate multiplier](hyp:ψ), [raw joint direction](hyp:d). Assume [local L2 membership, genuine first and ordered mixed L2 derivatives, first linearity and mixed bilinearity on the supplied direction domain and pair relation](hyp:hC2); [measurability of the multiplier](hyp:hψ); [finiteness of the multiplier range](hyp:hRange); [membership of d in the direction domain used by the regularity premise](hyp:hd). Then [the finite-range modulated presentation curve has a genuine L2 derivative at zero, and its selected derivative agrees almost everywhere with ψ times the original derivative; this is a reusable result on the supplied S/R domains, not a claim that an arbitrary subset is the full source domain](goal). -/
lemma finite_first_on_admitted
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (S : Set (RawDirection (Z₁ × Z₂) W))
    (R : RawDirection (Z₁ × Z₂) W →
      RawDirection (Z₁ × Z₂) W → Prop)
    (hC2 : RawC2At (μ₁.prod μ₂) (rawEta Γ) p q S R)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ)
    (hRange : (Set.range ψ).Finite)
    (d : RawDirection (Z₁ × Z₂) W) (hd : d ∈ S) :
    HasDerivAt
        (fun t => presentationL2 (μ₁.prod μ₂)
          (rawEta Γ
            (Definitions.affineDensity p (modulateRaw ψ d).1 t)
            (Definitions.affineDensity q (modulateRaw ψ d).2 t)))
        (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ)
          p q (modulateRaw ψ d)) 0 ∧
      l2First (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)
        =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1 *
            l2First (μ₁.prod μ₂) (rawEta Γ) p q d z) := by
  classical
  let μ := μ₁.prod μ₂
  let F : ℝ → Z₁ × Z₂ → ℝ := fun t =>
    rawEta Γ (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t)
  let H : ℝ → Z₁ × Z₂ → ℝ := fun t =>
    rawEta Γ
      (Definitions.affineDensity p (modulateRaw ψ d).1 t)
      (Definitions.affineDensity q (modulateRaw ψ d).2 t)
  let ψS : SimpleFunc Z₁ ℝ :=
    ⟨ψ, fun c => hψ (measurableSet_singleton c), hRange⟩
  let ψZ : SimpleFunc (Z₁ × Z₂) ℝ :=
    ψS.comp Prod.fst measurable_fst
  have hReg := hC2.2.1 d hd
  obtain ⟨a, ha, hMem⟩ := hReg.1
  have hMF : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (F t) 2 μ := by
    filter_upwards [
      Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha
    ] with t ht
    exact hMem t (abs_lt.mpr ht)
  obtain ⟨_, v, hV, hAE⟩ :=
    BumpFiniteModulationComponents.simple_time_path μ F
      (nuisanceFirst μ (rawEta Γ) p q d)
      hMF hReg.2 ψZ
  have hCurve :
      (fun t => presentationL2 μ (H t)) =
        (fun t => presentationL2 μ (fun z => F (t * ψZ z) z)) := by
    funext t
    congr 1
    funext z
    exact modulated_alpha_path_eq Γ p d.1 q d.2 ψ t z
  have hDH : HasDerivAt (fun t => presentationL2 μ (H t)) v 0 := by
    rw [hCurve]
    exact hV
  have hValue :
      nuisanceFirst μ (rawEta Γ) p q (modulateRaw ψ d) = v :=
    hDH.deriv
  refine ⟨?_, ?_⟩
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

variable {X : Type*} [MeasurableSpace X]

/-- Fix [reference measure](hyp:μ), [measurable restriction set](hyp:A), [L2 class](hyp:v). Assume [measurability of the restriction set](hyp:hA). Then [the two complementary continuous linear L2 restrictions sum to the original L2 class](goal). -/
lemma cut_add_compl
    (μ : Measure X) (A : Set X) (hA : MeasurableSet A)
    (v : Lp ℝ 2 μ) :
    BumpFiniteModulationComponents.cutOperator μ A hA v +
      BumpFiniteModulationComponents.cutOperator μ Aᶜ hA.compl v = v := by
  apply Lp.ext
  filter_upwards [
    BumpFiniteModulationComponents.cut_coe μ A hA v,
    BumpFiniteModulationComponents.cut_coe μ Aᶜ hA.compl v,
    Lp.coeFn_add
      (BumpFiniteModulationComponents.cut μ A hA v)
      (BumpFiniteModulationComponents.cut μ Aᶜ hA.compl v)
  ] with x hxA hxC hxSum
  change
    ((BumpFiniteModulationComponents.cut μ A hA v +
      BumpFiniteModulationComponents.cut μ Aᶜ hA.compl v :
        Lp ℝ 2 μ) : X → ℝ) x = v x
  rw [hxSum]
  change
    (BumpFiniteModulationComponents.cut μ A hA v : X → ℝ) x +
      (BumpFiniteModulationComponents.cut μ Aᶜ hA.compl v : X → ℝ) x = v x
  rw [hxA,hxC]
  by_cases hx : x ∈ A <;> simp [hx]

omit [MeasurableSpace W] in
/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [fixed raw slice-value map](hyp:Γ), [raw training density p on the observation space](hyp:p), [raw target density q on the covariate space](hyp:q), [direction set S on which local L2 path regularity and first linearity are required](hyp:S), [relation R selecting ordered pairs on which local two-parameter L2 regularity and mixed derivatives are required](hyp:R), [first-coordinate multiplier](hyp:ψ), [outer raw joint direction](hyp:d₀), [inner raw joint direction](hyp:d₁). Assume [local L2 membership, genuine first and ordered mixed L2 derivatives, first linearity and mixed bilinearity on the supplied direction domain and pair relation](hyp:hC2); [measurability of the multiplier](hyp:hψ); [the pointwise identity ψ² = 1](hyp:hSquare); [membership of the outer direction d₀ in that same regularity domain](hyp:hd₀); [membership of the inner direction d₁ in that same regularity domain](hyp:hd₁); [R d₀ d₁, so the ordered pair is covered by the mixed L2 regularity conditions](hyp:hR). Then [the modulated inner-derivative curve has the original mixed L2 derivative at zero, both mixed derivative classes are equal, and their selected functions satisfy the ψ-squared scaling identity almost everywhere; the result covers each supplied admitted ordered pair and asserts no scalar pointwise differentiability](goal). -/
lemma sign_second_on_admitted
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (S : Set (RawDirection (Z₁ × Z₂) W))
    (R : RawDirection (Z₁ × Z₂) W →
      RawDirection (Z₁ × Z₂) W → Prop)
    (hC2 : RawC2At (μ₁.prod μ₂) (rawEta Γ) p q S R)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ)
    (hSquare : ∀ z, ψ z ^ 2 = 1)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hd₀ : d₀ ∈ S) (hd₁ : d₁ ∈ S) (hR : R d₀ d₁) :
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
          (fun z => ψ z.1 ^ 2 *
            l2Second (μ₁.prod μ₂) (rawEta Γ) p q d₀ d₁ z) := by
  classical
  let μ := μ₁.prod μ₂
  let A : Set (Z₁ × Z₂) := {z | ψ z.1 = 1}
  have hA : MeasurableSet A :=
    (hψ.comp measurable_fst) (measurableSet_singleton 1)
  let F : ℝ → ℝ → Z₁ × Z₂ → ℝ := fun s t =>
    rawEta Γ
      (Definitions.affineDensity
        (Definitions.affineDensity p d₀.1 s) d₁.1 t)
      (Definitions.affineDensity
        (Definitions.affineDensity q d₀.2 s) d₁.2 t)
  let H : ℝ → ℝ → Z₁ × Z₂ → ℝ := fun s t =>
    rawEta Γ
      (Definitions.affineDensity
        (Definitions.affineDensity p (modulateRaw ψ d₀).1 s)
        (modulateRaw ψ d₁).1 t)
      (Definitions.affineDensity
        (Definitions.affineDensity q (modulateRaw ψ d₀).2 s)
        (modulateRaw ψ d₁).2 t)
  let D : ℝ → Lp ℝ 2 μ := fun s =>
    nuisanceFirst μ (rawEta Γ)
      (Definitions.affineDensity p d₀.1 s)
      (Definitions.affineDensity q d₀.2 s) d₁
  let v := nuisanceSecond μ (rawEta Γ) p q d₀ d₁
  obtain ⟨⟨a, b, ha, hb, hRect⟩, hOuter⟩ :=
    hC2.2.2.1 d₀ hd₀ d₁ hd₁ hR
  have hMem (s t : ℝ) (hs : |s| < a) (ht : |t| < b) :
      MemLp (F s t) 2 μ :=
    (hRect s t hs ht).1
  have hInner (s : ℝ) (hs : |s| < a) :
      HasDerivAt (fun t => presentationL2 μ (F s t)) (D s) 0 :=
    (hRect s 0 hs (by simpa using hb)).2
  change HasDerivAt D v 0 at hOuter
  have hScale (s t : ℝ) (z : Z₁ × Z₂) :
      H s t z = F (s * ψ z.1) (t * ψ z.1) z := by
    dsimp only [H, F, rawEta]
    congr 2
    · funext zw
      simp only [Definitions.affineDensity, modulateRaw]
      ring
    · funext z₂
      simp only [Definitions.affineDensity, modulateRaw]
      ring
  have hLocal (s t : ℝ) :
      H s t = A.piecewise (F s t) (F (-s) (-t)) := by
    funext z
    rw [hScale]
    by_cases hz : z ∈ A
    · have hzOne : ψ z.1 = 1 := hz
      simp [Set.piecewise, hz, hzOne]
    · have hzNotOne : ψ z.1 ≠ 1 := hz
      have hzNeg : ψ z.1 = -1 :=
        (sq_eq_one_iff.mp (hSquare z.1)).resolve_left hzNotOne
      simp [Set.piecewise, hz, hzNeg]
  let E : ℝ → Lp ℝ 2 μ := fun s =>
    BumpFiniteModulationComponents.cutOperator μ A hA (D s) +
      BumpFiniteModulationComponents.cutOperator μ Aᶜ hA.compl
        (-D (-s))
  have hInnerH (s : ℝ) (hs : |s| < a) :
      HasDerivAt (fun t => presentationL2 μ (H s t)) (E s) 0 := by
    have hsNeg : |-s| < a := by simpa only [abs_neg] using hs
    have hMF : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (F s t) 2 μ := by
      filter_upwards [
        Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb
      ] with t ht
      exact hMem s t hs (abs_lt.mpr ht)
    have hMG : ∀ᶠ t in 𝓝 (0 : ℝ),
        MemLp (F (-s) (-t)) 2 μ := by
      filter_upwards [
        Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb
      ] with t ht
      exact hMem (-s) (-t) hsNeg
        (by simpa only [abs_neg] using abs_lt.mpr ht)
    have hNeg :
        HasDerivAt (fun t => presentationL2 μ (F (-s) (-t)))
          (-D (-s)) 0 := by
      have hArg : HasDerivAt (fun t : ℝ => t * (-1)) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (-1)
      have hAt : HasDerivAt (fun t => presentationL2 μ (F (-s) t))
          (D (-s)) ((0 : ℝ) * (-1)) := by
        simpa only [zero_mul] using hInner (-s) hsNeg
      simpa only [Function.comp_def,mul_neg_one,neg_one_smul] using hAt.scomp 0 hArg
    have hPiece :=
      BumpFiniteModulationComponents.piecewise_path_hasDerivAt
        μ A hA (F s) (fun t => F (-s) (-t))
        (D s) (-D (-s)) hMF hMG (hInner s hs) hNeg
    apply hPiece.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t =>
      congrArg (presentationL2 μ) (hLocal s t)
  have hNegOuter : HasDerivAt (fun s => -D (-s)) v 0 := by
    have hArg : HasDerivAt (fun s : ℝ => s * (-1)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (-1)
    have hAt : HasDerivAt D v ((0 : ℝ) * (-1)) := by
      simpa only [zero_mul] using hOuter
    have hNeg := (hAt.scomp 0 hArg).neg
    simp only [neg_one_smul,neg_neg] at hNeg
    apply hNeg.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s => by
      simp only [Function.comp_def,mul_neg_one,Pi.neg_apply]
  have hE : HasDerivAt E v 0 := by
    have h₁ :=
      (BumpFiniteModulationComponents.cutOperator μ A hA).hasFDerivAt.comp_hasDerivAt 0 hOuter
    have h₂ :=
      (BumpFiniteModulationComponents.cutOperator μ Aᶜ hA.compl).hasFDerivAt.comp_hasDerivAt 0 hNegOuter
    have hSum := h₁.add h₂
    simp only [cut_add_compl μ A hA v] at hSum
    apply hSum.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s => rfl
  have hActual :
      HasDerivAt
        (fun s => deriv (fun t => presentationL2 μ (H s t)) 0)
        v 0 := by
    apply hE.congr_of_eventuallyEq
    filter_upwards [
      Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha
    ] with s hs
    exact (hInnerH s (abs_lt.mpr hs)).deriv
  have hSecond :
      nuisanceSecond μ (rawEta Γ) p q
        (modulateRaw ψ d₀) (modulateRaw ψ d₁) = v :=
    hActual.deriv
  refine ⟨hActual, hSecond, ?_⟩
  change
    (nuisanceSecond μ (rawEta Γ) p q
      (modulateRaw ψ d₀) (modulateRaw ψ d₁) : Z₁ × Z₂ → ℝ)
      =ᵐ[μ]
        (fun z => ψ z.1 ^ 2 *
          (nuisanceSecond μ (rawEta Γ) p q d₀ d₁ :
            Z₁ × Z₂ → ℝ) z)
  rw [hSecond]
  exact Filter.Eventually.of_forall fun z => by
    simp only [hSquare z.1, one_mul]
    rfl

/-- Fix [number of paired cells](hyp:m), [paired measurable partition](hyp:B), [cell-sign choices](hyp:signs). Assume [positivity of the cell count](hyp:hm); [measurable disjoint paired cells covering the first-coordinate space](hyp:hB). Then [the actual paired bump has finite range, contained in the two values 1 and -1](goal). -/
lemma paired_bump_finite_range
    (m : ℕ) (hm : 0 < m)
    (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B)
    (signs : Fin m → Bool) :
    (Set.range (Definitions.GeneralPairedBump m hm B hB signs)).Finite := by
  apply ((Set.finite_singleton (-1 : ℝ)).insert 1).subset
  rintro y ⟨z, rfl⟩
  have h :=
    sq_eq_one_iff.mp
      (PairedBumpComponents.bump_square_one hm B hB signs z)
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h

omit [MeasurableSpace W] in
/-- Fix [first-coordinate reference measure](hyp:μ₁), [second-coordinate reference measure](hyp:μ₂), [fixed raw slice-value map](hyp:Γ), [raw training density p on the observation space](hyp:p), [raw target density q on the covariate space](hyp:q), [direction set S on which local L2 path regularity and first linearity are required](hyp:S), [relation R selecting ordered pairs on which local two-parameter L2 regularity and mixed derivatives are required](hyp:R), [number of paired cells](hyp:m), [paired measurable partition](hyp:B), [cell-sign choices](hyp:signs). Assume [local L2 membership, genuine first and ordered mixed L2 derivatives, first linearity and mixed bilinearity on the supplied direction domain and pair relation](hyp:hC2); [positivity of the cell count](hyp:hm); [measurable disjoint paired cells covering the first-coordinate space](hyp:hB). Then [for every direction in S the paired modulation has the stated genuine L2 first derivative and almost-everywhere multiplication formula, and for every ordered pair in S satisfying R it has the genuine mixed derivative, class equality and squared-multiplier formula; S/R are the supplied helper domains](goal). -/
theorem paired_all_admitted
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (S : Set (RawDirection (Z₁ × Z₂) W))
    (R : RawDirection (Z₁ × Z₂) W →
      RawDirection (Z₁ × Z₂) W → Prop)
    (hC2 : RawC2At (μ₁.prod μ₂) (rawEta Γ) p q S R)
    (m : ℕ) (hm : 0 < m)
    (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool) :
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    (∀ d ∈ S,
      HasDerivAt
        (fun t => presentationL2 (μ₁.prod μ₂)
          (rawEta Γ
            (Definitions.affineDensity p (modulateRaw ψ d).1 t)
            (Definitions.affineDensity q (modulateRaw ψ d).2 t)))
        (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)) 0 ∧
      l2First (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)
        =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1 * l2First (μ₁.prod μ₂) (rawEta Γ) p q d z)) ∧
    (∀ d₀ ∈ S, ∀ d₁ ∈ S, R d₀ d₁ →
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
          (fun z => ψ z.1 ^ 2 *
            l2Second (μ₁.prod μ₂) (rawEta Γ) p q d₀ d₁ z)) := by
  dsimp only
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  have hψ : Measurable ψ :=
    PairedBumpComponents.bump_measurable hm B hB signs
  constructor
  · intro d hd
    exact finite_first_on_admitted μ₁ μ₂ Γ p q S R hC2 ψ hψ
      (paired_bump_finite_range m hm B hB signs) d hd
  · intro d₀ hd₀ d₁ hd₁ hR
    exact sign_second_on_admitted μ₁ μ₂ Γ p q S R hC2 ψ hψ
      (PairedBumpComponents.bump_square_one hm B hB signs)
      d₀ d₁ hd₀ hd₁ hR

/-!
Separate arbitrary-feasible path endpoint recommendation (not implemented here):

Replace hfinite ONLY for the general feasibility/full-radius/compatible-version
endpoint with measurable, integrable density certificates. Keep finite norm
inside the existing derivative theorem's sufficient regularity branch.

The source JointPerturbation structure has fields `density` and `path`.
From hmod.1.density.2.2 obtain the two bounded-density witnesses. Compare each
witness to the supplied integrable raw density using
Integrable.ae_eq_of_withDensityᵥ_eq, then eLpNorm_congr_ae. This obtains the exact
bounded raw components required by existing
BumpPathComponents.modulated_joint_perturbation and
BumpPathComponents.full_modulated_endpoint_laws without finite T norm.
Use BumpPresentationComponents.Full.full_compatible_presentations directly
with the measurable/integrable certificates. Its existing signature does not
need finite T norm. Preserve the already verified finite-norm law derivatives.

No new scalar differentiability, observable law restriction, assumed conclusion,
or uniform-in-parameter AE upgrade should be added to obtain these endpoints.
-/

end Papers.GeneralFunctional.BumpedSliceL2ReviewProposal

#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.canonicalSliceDomain
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.CanonicalPin67
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.canonicalPin67_pOnly
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.SourceAEAgreement
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.sourceAEAgreement_of_legacy
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.sourceAEAgreement_of_versions
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.SourceBumpedSliceDependence
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.POnlyBumpedSliceDependence
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.pOnlyBumpedSliceDependence_of_agreement
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.sourceBumpedSliceDependence_pOnly
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.finite_first_on_admitted
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.cut_add_compl
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.sign_second_on_admitted
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.paired_bump_finite_range
#print axioms Papers.GeneralFunctional.BumpedSliceL2ReviewProposal.paired_all_admitted
