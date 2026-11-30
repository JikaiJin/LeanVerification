module

public import Papers.GeneralFunctional.Helpers.ATEReadings
public import Papers.GeneralFunctional.Helpers.Slices
public import Papers.GeneralFunctional.AteHellingerFoundations
public import Papers.GeneralFunctional.DsLawComponents

set_option relaxedAutoImplicit false

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteFamilyDsDomainComponents

/-- For [anchor propensity, arm regressions and density](hyp:mhat,ghat,phat), and [alternative propensity, regression and density families](hyp:m,g,p), [the complete source density-family condition](goal) requires the literal four-cell Bernoulli identity at the anchor and at every alternative parameter simultaneously. -/
def AteDensityFamily {X Λ : Type*} (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (phat : (X × Bool) × Bool → ℝ) (m : Λ → X → ℝ)
    (g : Λ → Bool → X → ℝ) (p : Λ → (X × Bool) × Bool → ℝ) : Prop :=
  Assumptions.Pin29 mhat ghat phat ∧ ∀ a, Assumptions.Pin29 (m a) (g a) (p a)

/-- For [anchor functions](hyp:mhat,ghat,phat) and [alternative families](hyp:m,g,p), [the full density-family condition](hyp:hfamily) implies [the original anchor density identity](goal), including every binary treatment-response cell. -/
lemma family_anchor {X Λ : Type*} (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (phat : (X × Bool) × Bool → ℝ) (m : Λ → X → ℝ)
    (g : Λ → Bool → X → ℝ) (p : Λ → (X × Bool) × Bool → ℝ)
    (hfamily : AteDensityFamily mhat ghat phat m g p) :
    Assumptions.Pin29 mhat ghat phat := hfamily.1

/-- For [anchor functions](hyp:mhat,ghat,phat), [alternative families](hyp:m,g,p), and [any alternative parameter](hyp:a), [the full family condition](hyp:hfamily) gives [the original density identity at that parameter](goal). -/
lemma family_alternative {X Λ : Type*} (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (phat : (X × Bool) × Bool → ℝ) (m : Λ → X → ℝ)
    (g : Λ → Bool → X → ℝ) (p : Λ → (X × Bool) × Bool → ℝ)
    (hfamily : AteDensityFamily mhat ghat phat m g p) (a : Λ) :
    Assumptions.Pin29 (m a) (g a) (p a) := hfamily.2 a

/-- For [anchor propensity and regressions](hyp:mhat,ghat) and [arbitrary alternative nuisance families](hyp:m,g), [the existing literal density constructors satisfy the complete anchor-plus-all-alternatives condition](goal). The numerical densities are unchanged. -/
lemma literal_density_family {X Λ : Type*} (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (m : Λ → X → ℝ) (g : Λ → Bool → X → ℝ) :
    AteDensityFamily mhat ghat (ateBinaryDensity mhat ghat) m g
      (fun a => ateBinaryDensity (m a) (g a)) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

/-- For [anchor nuisances](hyp:mhat,ghat), [original error radii](hyp:εm,εg), [positive partition exponent](hyp:r,hr), and [the chosen paired partition](hyp:B,hB), [all existing paired-bump alternatives and the anchor satisfy the complete source density-family identity](goal). Both zero error radii and every sign parameter remain included. -/
lemma paired_alternative_density_family {X : Type*} [MeasurableSpace X]
    (mhat : X → ℝ) (ghat : Bool → X → ℝ) (εm εg : ℝ≥0)
    (r : ℕ) (hr : 0 < r) (B : Fin (2 ^ (r - 1)) × Bool → Set X)
    (hB : Definitions.IsPairedPartition B) :
    let mg := fun a => Definitions.AteAlternatives mhat ghat εm εg
      (Definitions.AtePairedBump r hr B hB a)
    AteDensityFamily mhat ghat (ateBinaryDensity mhat ghat)
      (fun a => (mg a).1) (fun a => (mg a).2)
      (fun a => ateBinaryDensity (mg a).1 (mg a).2) := by
  exact literal_density_family mhat ghat _ _

/-- For a [covariate probability law](hyp:PX), [anchor functions](hyp:mhat,ghat,phat), and [alternative families](hyp:m,g,p), assume [the full pointwise density identities](hyp:hfamily) and [valid measurable Bernoulli nuisance pairs at the anchor and every alternative](hyp:hanchor,halternatives). [These exact densities represent the existing anchor and alternative probability laws together](goal), with no trimming or renormalization. -/
lemma density_family_represents_actual_laws {X Λ : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (mhat : X → ℝ) (ghat : Bool → X → ℝ)
    (phat : (X × Bool) × Bool → ℝ) (m : Λ → X → ℝ)
    (g : Λ → Bool → X → ℝ) (p : Λ → (X × Bool) × Bool → ℝ)
    (hfamily : AteDensityFamily mhat ghat phat m g p)
    (hanchor : IsAteNuisancePair mhat ghat) (halternatives : ∀ a, IsAteNuisancePair (m a) (g a)) :
    let ν := (((PX : Measure X).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
    DensityRepresentative ν (ateBinaryLaw PX mhat ghat hanchor) phat ∧
      ∀ a, DensityRepresentative ν (ateBinaryLaw PX (m a) (g a) (halternatives a)) (p a) := by
  constructor
  · have heq : phat = ateBinaryDensity mhat ghat := funext hfamily.1
    rw [heq]
    exact AteHellingerFoundations.binary_law_density PX mhat ghat hanchor
  · intro a
    have heq : p a = ateBinaryDensity (m a) (g a) := funext (hfamily.2 a)
    rw [heq]
    exact AteHellingerFoundations.binary_law_density PX (m a) (g a) (halternatives a)

/-- For a [covariate reference](hyp:μX), a [binary-response training law](hyp:P), and [both known covariate laws](hyp:F₁,F₂), [the intrinsic distribution-shift target domain](goal) requires a represented training density with positive finite bounds and absolute continuity of both shift laws under the same reference. -/
def DsTargetDomain {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (P : ProbabilityMeasure (X × Bool)) (F₁ F₂ : ProbabilityMeasure X) : Prop :=
  (∃ p : X × Bool → ℝ, ∃ l u : ℝ,
    RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P p ∧
      0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool), l ≤ p o ∧ p o ≤ u) ∧
    (F₁ : Measure X) ≪ μX ∧ (F₂ : Measure X) ≪ μX

/-- For a [reference](hyp:μX), [training law and density](hyp:P,p), [known laws and their density functions](hyp:F₁,F₂,f₁,f₂), and [bounds](hyp:l,u), assume [training density representation](hyp:hp), [positive bounded training density](hyp:hb), and [actual representations of both shift laws](hyp:hf₁,hf₂). [The original data belong to the source target domain](goal). -/
lemma ds_domain_of_represented_densities {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × Bool)) (p : X × Bool → ℝ)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ) (l u : ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P p)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool), l ≤ p o ∧ p o ≤ u)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂) :
    DsTargetDomain μX P F₁ F₂ := by
  refine ⟨⟨p,l,u,hp,hb⟩,?_,?_⟩
  · rw [← hf₁.2.2]
    exact withDensity_absolutelyContinuous _ _
  · rw [← hf₂.2.2]
    exact withDensity_absolutelyContinuous _ _

/-- For a [reference](hyp:μX), [training law](hyp:P), and [two shift laws](hyp:F₁,F₂) satisfying [the positive dominated target-domain condition](hyp:_hdomain), [the source distribution-shift target](goal) is the exact existing difference of the two law means of the selected regression. -/
-- @node: def:ds-target
noncomputable def SourceDsTarget {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × Bool)) (F₁ F₂ : ProbabilityMeasure X)
    (_hdomain : DsTargetDomain μX P F₁ F₂) : ℝ := Definitions.DsTarget μX P F₁ F₂

/-- For a [reference](hyp:μX), [training law](hyp:P), [known shift laws](hyp:F₁,F₂), and [source-domain condition](hyp:hdomain), [the qualified target equals the entire original target value](goal). No estimator, law integral or regression selection changes. -/
lemma source_ds_target_value_eq {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × Bool)) (F₁ F₂ : ProbabilityMeasure X)
    (hdomain : DsTargetDomain μX P F₁ F₂) :
    SourceDsTarget μX P F₁ F₂ hdomain = Definitions.DsTarget μX P F₁ F₂ := rfl

/-- For a [probability reference](hyp:μX), [represented training law and density](hyp:P,p,hp), [both known laws and density functions](hyp:F₁,F₂,f₁,f₂,hf₁,hf₂), and [positive density bounds](hyp:l,u,hb), [the source target equals the absolutely integrable signed-density moment of the actual raw regression](goal). The proof reuses the existing represented-target identity. -/
lemma source_ds_target_raw_moment {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × Bool)) (p : X × Bool → ℝ)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ) (l u : ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P p)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool), l ≤ p o ∧ p o ≤ u)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂) :
    Integrable (fun x => binaryMean p x * (f₂ x - f₁ x)) μX ∧
      SourceDsTarget μX P F₁ F₂ (ds_domain_of_represented_densities μX P p F₁ F₂ f₁ f₂ l u hp hb hf₁ hf₂) =
        ∫ x, binaryMean p x * (f₂ x - f₁ x) ∂μX := by
  exact DsLawComponents.known_shift_target_representation μX P p hp l u hb.1 hb.2.2 F₁ F₂ f₁ f₂ hf₁ hf₂

/-- For a [probability reference](hyp:μX), [training law and any two represented density versions](hyp:P,p,p',hp,hp'), [known laws and their density functions](hyp:F₁,F₂,f₁,f₂,hf₁,hf₂), and [positive bounds on one version](hyp:l,u,hb), [the signed reference moments of both regression versions are exactly equal](goal). Bounds for the second version follow from almost-everywhere equality. -/
lemma source_ds_raw_version_integrals_eq {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × Bool)) (p p' : X × Bool → ℝ)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ) (l u : ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P p)
    (hp' : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P p')
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool), l ≤ p o ∧ p o ≤ u)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂) :
    (∫ x, binaryMean p x * (f₂ x - f₁ x) ∂μX) =
      ∫ x, binaryMean p' x * (f₂ x - f₁ x) ∂μX := by
  have heq : p' =ᵐ[μX.prod (Measure.count : Measure Bool)] p :=
    (ApplicationDensityComponents.application_density_ae _ (fun _ => True) P p' hp').symm.trans
      (ApplicationDensityComponents.application_density_ae _ (fun _ => True) P p hp)
  have hbox' : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool), l ≤ p' o ∧ p' o ≤ u := by
    filter_upwards [heq,hb.2.2] with o ho hbound
    rw [ho]
    exact hbound
  exact (DsLawComponents.known_shift_target_representation μX P p hp l u hb.1 hb.2.2 F₁ F₂ f₁ f₂ hf₁ hf₂).2.symm.trans
    (DsLawComponents.known_shift_target_representation μX P p' hp' l u hb.1 hbox' F₁ F₂ f₁ f₂ hf₁ hf₂).2

/-- For a [reference](hyp:μX), [anchor density and original regularity condition](hyp:phat,regular), [radius and positive box bounds](hyp:r,l,u,hl,hlu), [any member of the existing complete candidate class](hyp:P,hP), and [both represented known laws](hyp:F₁,F₂,f₁,f₂,hf₁,hf₂), [that candidate lies in the source target domain](goal). The class is not reduced. -/
lemma ds_candidate_domain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (phat : X × Bool → ℝ) (regular : (X × Bool → ℝ) → Prop)
    (r l u : ℝ) (hl : 0 < l) (hlu : l ≤ u)
    (P : ProbabilityMeasure (X × Bool))
    (hP : P ∈ applicationLawClass (μX.prod (Measure.count : Measure Bool)) regular phat r l u)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂) :
    DsTargetDomain μX P F₁ F₂ := by
  obtain ⟨p,hp,_hregular,_hdistance,hbox⟩ := hP
  exact ds_domain_of_represented_densities μX P p F₁ F₂ f₁ f₂ l u hp ⟨hl,hlu,hbox⟩ hf₁ hf₂

/-- For a [reference](hyp:μX), [anchor density and regularity condition](hyp:phat,regular), [radius and positive box bounds](hyp:r,l,u,hl,hlu), [any original candidate law](hyp:P,hP), and [both represented known laws](hyp:F₁,F₂,f₁,f₂,hf₁,hf₂), [the source-qualified target is defined and equals the old target on that candidate](goal). This covers every law in the existing class. -/
lemma ds_candidate_target_agreement {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (phat : X × Bool → ℝ) (regular : (X × Bool → ℝ) → Prop)
    (r l u : ℝ) (hl : 0 < l) (hlu : l ≤ u)
    (P : ProbabilityMeasure (X × Bool))
    (hP : P ∈ applicationLawClass (μX.prod (Measure.count : Measure Bool)) regular phat r l u)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂) :
    ∃ hdomain : DsTargetDomain μX P F₁ F₂,
      SourceDsTarget μX P F₁ F₂ hdomain = Definitions.DsTarget μX P F₁ F₂ :=
  ⟨ds_candidate_domain μX phat regular r l u hl hlu P hP F₁ F₂ f₁ f₂ hf₁ hf₂,rfl⟩

end Papers.GeneralFunctional.AteFamilyDsDomainComponents

#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.AteDensityFamily
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.family_anchor
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.family_alternative
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.literal_density_family
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.paired_alternative_density_family
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.density_family_represents_actual_laws
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.DsTargetDomain
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.ds_domain_of_represented_densities
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.SourceDsTarget
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.source_ds_target_value_eq
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.source_ds_target_raw_moment
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.source_ds_raw_version_integrals_eq
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.ds_candidate_domain
#print axioms Papers.GeneralFunctional.AteFamilyDsDomainComponents.ds_candidate_target_agreement
