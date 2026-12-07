module
public import Papers.GeneralFunctional.RieszMomentComponents
public import Papers.GeneralFunctional.IntegratedMomentContinuityComponents

/-!
The exact L2 image of a supplied dense raw domain, actual integrated-moment extension, and both nuisance memberships. Concrete derivative instances use the genuine weak domains supplied separately.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology

namespace Papers.GeneralFunctional.CertifiedLinearDomainComponents

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [training probability law P](hyp:P); [fixed raw function domain H](hyp:H); [H being closed under addition and real scaling, containing zero, consisting of measurable training-L2 functions and having dense L2 image](hyp:hH), [The resulting linear subspace consists exactly of training-marginal L2 classes represented by raw functions in H](goal). -/
def rawDomainImage (P : ProbabilityMeasure (Z × W))
    (H : Set (Z → ℝ)) (hH : Assumptions.IsDenseFunctionDomain P H) :
    Submodule ℝ (PopulationL2 P) where
  carrier := {v | ∃ f ∈ H,
    ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z), hf.toLp f = v}
  zero_mem' := ⟨0, hH.1, MemLp.zero, rfl⟩
  add_mem' := by
    rintro v u ⟨f, hf, hfLp, rfl⟩ ⟨g, hg, hgLp, rfl⟩
    exact ⟨f + g, hH.2.1 f hf g hg, hfLp.add hgLp,
      MemLp.toLp_add hfLp hgLp⟩
  smul_mem' := by
    rintro a v ⟨f, hf, hfLp, rfl⟩
    exact ⟨a • f, hH.2.2.1 a f hf, hfLp.const_smul a,
      MemLp.toLp_const_smul a hfLp⟩

/-- For [training probability law P](hyp:P); [fixed raw function domain H](hyp:H); [H being closed under addition and real scaling, containing zero, consisting of measurable training-L2 functions and having dense L2 image](hyp:hH), [The inclusion of the exact raw-domain image into the full population L2 space has dense range](goal). -/
lemma rawDomainImage_dense (P : ProbabilityMeasure (Z × W))
    (H : Set (Z → ℝ)) (hH : Assumptions.IsDenseFunctionDomain P H) :
    DenseRange (rawDomainImage P H hH).subtype := by
  change DenseRange (@Subtype.val (PopulationL2 P)
    (fun v => v ∈ rawDomainImage P H hH))
  apply denseRange_subtype_val.mpr
  exact hH.2.2.2.2

/-- For [training probability law P](hyp:P); [target probability law Q](hyp:Q); [actual moment map m₁ on a covariate and a raw function](hyp:m₁); [fixed raw function domain H](hyp:H); [true nuisance function γ and fitted nuisance function γhat](hyp:γ,γhat), [The structure records a measurable dense linear raw domain, pointwise linearity of the actual moment map on that domain, membership of both true and fitted nuisances, and one bounded population-L2 extension whose values equal all absolutely integrable target-domain moments](goal). -/
structure CertifiedLinearFunctionDomain
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (γ γhat : Z → ℝ) where
  dense : Assumptions.IsDenseFunctionDomain P H
  linear : ∀ z, LinearOnDomain H (m₁ z)
  true_mem : γ ∈ H
  fit_mem : γhat ∈ H
  extension : StrongDual ℝ (PopulationL2 P)
  moment : RieszMomentComponents.IsTargetMomentExtension P Q m₁ H extension

namespace CertifiedLinearFunctionDomain

variable {P : ProbabilityMeasure (Z × W)} {Q : ProbabilityMeasure Z}
  {m₁ : Z → (Z → ℝ) → ℝ} {H : Set (Z → ℝ)} {γ γhat : Z → ℝ}

/-- For [a source-domain structure D tying raw-domain density in the actual training L2 space, the actual moment, both nuisance memberships and its bounded extension together](hyp:D), [The L2 submodule is exactly the image of D’s fixed raw domain under the actual training-marginal L2 quotient map](goal). -/
-- @node: def:linear-function-domain
-- @realizes \mathcal H(the exact dense L2 image of the actual certified raw domain, moment extension and both nuisances)
def l2Domain (D : CertifiedLinearFunctionDomain P Q m₁ H γ γhat) :
    Submodule ℝ (PopulationL2 P) := rawDomainImage P H D.dense

/-- For [a source-domain structure D tying raw-domain density in the actual training L2 space, the actual moment, both nuisance memberships and its bounded extension together](hyp:D), [This L2 submodule has dense inclusion in the full population L2 space](goal). -/
lemma l2Domain_dense (D : CertifiedLinearFunctionDomain P Q m₁ H γ γhat) :
    DenseRange D.l2Domain.subtype := rawDomainImage_dense P H D.dense

/-- For [a source-domain structure D tying raw-domain density in the actual training L2 space, the actual moment, both nuisance memberships and its bounded extension together](hyp:D); [population L2 vector v](hyp:v), [An L2 vector belongs to the submodule exactly when some raw function in H with a training-marginal L2 membership proof represents that same vector](goal). -/
lemma mem_l2Domain_iff
    (D : CertifiedLinearFunctionDomain P Q m₁ H γ γhat)
    (v : PopulationL2 P) :
    v ∈ D.l2Domain ↔ ∃ f ∈ H,
      ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z), hf.toLp f = v := Iff.rfl

/-- For [a source-domain structure D tying raw-domain density in the actual training L2 space, the actual moment, both nuisance memberships and its bounded extension together](hyp:D), [Both nuisance functions are square-integrable under the actual training covariate marginal and their L2 classes belong to the exact source-domain image](goal). -/
lemma nuisances_in_domain (D : CertifiedLinearFunctionDomain P Q m₁ H γ γhat) :
    Assumptions.NuisancesInDomain P D.l2Domain γ γhat := by
  let hγ := (D.dense.2.2.2.1 γ D.true_mem).2
  let hγhat := (D.dense.2.2.2.1 γhat D.fit_mem).2
  exact ⟨hγ, hγhat, ⟨γ, D.true_mem, hγ, rfl⟩,
    ⟨γhat, D.fit_mem, hγhat, rfl⟩⟩

/-- For [a source-domain structure D tying raw-domain density in the actual training L2 space, the actual moment, both nuisance memberships and its bounded extension together](hyp:D), [Applying the legacy dense-submodule constructor to this certified L2 image returns that same entire image submodule](goal). -/
lemma legacy_value (D : CertifiedLinearFunctionDomain P Q m₁ H γ γhat) :
    Definitions.LinearFunctionDomain P D.l2Domain D.l2Domain_dense =
      rawDomainImage P H D.dense := rfl

/-- For [a source-domain structure D tying raw-domain density in the actual training L2 space, the actual moment, both nuisance memberships and its bounded extension together](hyp:D); [raw function f](hyp:f); [f belonging to the exact raw domain in this statement](hyp:hf); [f being square-integrable under the actual training covariate marginal](hyp:hLp), [The target moment of f is absolutely integrable under Q, and its integral equals D’s bounded extension evaluated at f’s actual training-marginal L2 class](goal). -/
lemma moment_agreement (D : CertifiedLinearFunctionDomain P Q m₁ H γ γhat)
    (f : Z → ℝ) (hf : f ∈ H)
    (hLp : MemLp f 2 (trainingMarginal P : Measure Z)) :
    Integrable (fun z => m₁ z f) (Q : Measure Z) ∧
      D.extension (hLp.toLp f) = ∫ z, m₁ z f ∂(Q : Measure Z) :=
  ⟨D.moment.2.1 f hf, D.moment.2.2 f hf hLp⟩

/-- For [a source-domain structure D tying raw-domain density in the actual training L2 space, the actual moment, both nuisance memberships and its bounded extension together](hyp:D); [raw function f and raw function g](hyp:f,g); [f belonging to the exact raw domain in this statement](hyp:hf); [g belonging to that same exact raw domain](hyp:hg); [f being square-integrable under the actual training covariate marginal](hyp:hfLp); [g being square-integrable under the actual training covariate marginal](hyp:hgLp); [the training-marginal L2 classes represented by f and g being equal](hyp:heq), [The two absolutely defined integrated target moments are equal; this identifies the integrated functional on L2 classes, without asserting pointwise moment equality](goal). -/
lemma integrated_moment_congr
    (D : CertifiedLinearFunctionDomain P Q m₁ H γ γhat)
    (f g : Z → ℝ) (hf : f ∈ H) (hg : g ∈ H)
    (hfLp : MemLp f 2 (trainingMarginal P : Measure Z))
    (hgLp : MemLp g 2 (trainingMarginal P : Measure Z))
    (heq : hfLp.toLp f = hgLp.toLp g) :
    (∫ z, m₁ z f ∂(Q : Measure Z)) =
      ∫ z, m₁ z g ∂(Q : Measure Z) := by
  calc
    _ = D.extension (hfLp.toLp f) := (D.moment.2.2 f hf hfLp).symm
    _ = D.extension (hgLp.toLp g) := congrArg D.extension heq
    _ = _ := D.moment.2.2 g hg hgLp

end CertifiedLinearFunctionDomain

/-- For [training probability law P](hyp:P); [target probability law Q](hyp:Q); [outcome reference measure μW](hyp:μW); [model of training-target law pairs](hyp:model); [raw joint-function selector p](hyp:p); [law-indexed true nuisance family γ](hyp:γ); [auxiliary function family α and population representer family νm](hyp:α,νm); [conditional-score derivative family νρ](hyp:νρ); [actual moment map m₁ on a covariate and a raw function](hyp:m₁); [observation score map ρ](hyp:ρ); [fixed raw function domain H](hyp:H); [fitted nuisance function γhat](hyp:γhat); [on every model pair, H being a dense domain containing the true regression and supporting moment linearity, with a measurable score derivative nonzero almost everywhere and agreeing almost everywhere with its density-defined expression, the auxiliary being its negative Riesz quotient almost everywhere, and one L2 representer of a bounded extension agreeing with its domain moments](hyp:hRiesz); [absolute integrability of domain moments, their training Riesz products, true scores and all ordered cross-law auxiliary times score differences](hyp:hInt); [the actual pair (P,Q) belonging to the model](hyp:hPQ); [the fitted nuisance γhat belonging to the actual raw source domain used in this declaration](hyp:hFit), [The actual domain and moment map, true nuisance γ P and fitted nuisance γhat form a certified linear function domain; one bounded extension of those same target moments is selected from the existing framework witnesses](goal). -/
noncomputable def from_framework
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (μW : Measure W)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ)
    (H : Set (Z → ℝ)) (γhat : Z → ℝ)
    (hRiesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ H)
    (hInt : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H)
    (hPQ : (P, Q) ∈ model) (hFit : γhat ∈ H) :
    CertifiedLinearFunctionDomain P Q m₁ H (γ P) γhat := by
  classical
  have h := RieszMomentComponents.certificate_from_framework P Q m₁ H
    μW model p γ α νm νρ ρ hRiesz hInt hPQ
  exact {
    dense := h.1
    linear := (hRiesz (P, Q) hPQ).2.2.1
    true_mem := h.2.1
    fit_mem := hFit
    extension := Classical.choose h.2.2
    moment := Classical.choose_spec h.2.2
  }

end Papers.GeneralFunctional.CertifiedLinearDomainComponents

#print axioms Papers.GeneralFunctional.CertifiedLinearDomainComponents.rawDomainImage
#print axioms Papers.GeneralFunctional.CertifiedLinearDomainComponents.rawDomainImage_dense
#print axioms Papers.GeneralFunctional.CertifiedLinearDomainComponents.CertifiedLinearFunctionDomain
#print axioms Papers.GeneralFunctional.CertifiedLinearDomainComponents.CertifiedLinearFunctionDomain.l2Domain
#print axioms Papers.GeneralFunctional.CertifiedLinearDomainComponents.CertifiedLinearFunctionDomain.l2Domain_dense
#print axioms Papers.GeneralFunctional.CertifiedLinearDomainComponents.CertifiedLinearFunctionDomain.mem_l2Domain_iff
#print axioms Papers.GeneralFunctional.CertifiedLinearDomainComponents.CertifiedLinearFunctionDomain.nuisances_in_domain
#print axioms Papers.GeneralFunctional.CertifiedLinearDomainComponents.CertifiedLinearFunctionDomain.legacy_value
#print axioms Papers.GeneralFunctional.CertifiedLinearDomainComponents.CertifiedLinearFunctionDomain.moment_agreement
#print axioms Papers.GeneralFunctional.CertifiedLinearDomainComponents.CertifiedLinearFunctionDomain.integrated_moment_congr
#print axioms Papers.GeneralFunctional.CertifiedLinearDomainComponents.from_framework
