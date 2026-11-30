module
public import Mathlib.MeasureTheory.Function.FactorsThrough

public import Papers.GeneralFunctional.CertifiedLinearDomainComponents
public import Papers.GeneralFunctional.WeakDerivativeDomainDensityDraft
public import Papers.GeneralFunctional.Helpers.ATEPartitions
public import Papers.GeneralFunctional.AteHellingerFoundations
public import Papers.GeneralFunctional.AteFamilyDsDomainComponents
public import Papers.GeneralFunctional.PlmConditionalCovarianceComponents
public import Papers.GeneralFunctional.AttLawComponents
public import Papers.GeneralFunctional.Helpers.ATECausal

/-! Class-valued targets and concrete source domains. The actual interfaces and proof bodies are retained; source alignment is assessed separately. -/

@[expose] public section

section TargetPacketPart1

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.TargetDomainSourceRepairs
open CertifiedLinearDomainComponents

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Fix [training observation law](hyp:P), [target covariate law](hyp:Q), [moment map acting on a whole nuisance function](hyp:m), [raw moment-function domain](hyp:H), [true nuisance function](hyp:γ), [fitted nuisance function](hyp:γhat), [the exact dense raw-image domain, integrated-moment extension and true/fitted membership certificate](hyp:D), [an L2 class belonging to that exact domain image](hyp:v). Then [the source target is the certified continuous integrated moment evaluated on the domain L2 class v](goal).

For [a training law](hyp:P), [target law](hyp:Q), [moment map](hyp:m),
[a raw domain](hyp:H), [true and fitted nuisances](hyp:γ,γhat), and [the actual
dense-domain and integrated-extension certificate](hyp:D), [the source target is
the continuous integrated moment evaluated on a nuisance class in that exact
L2 domain](goal). No pointwise evaluation of an arbitrary representative occurs. -/
noncomputable def sourceCsTarget
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) (γ γhat : Z → ℝ)
    (D : CertifiedLinearFunctionDomain P Q m H γ γhat)
    (v : D.l2Domain) : ℝ := D.extension v.val

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceCsTarget_integral in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [training observation law](hyp:P), [target covariate law](hyp:Q), [moment map acting on a whole nuisance function](hyp:m), [raw moment-function domain](hyp:H), [true nuisance function](hyp:γ), [fitted nuisance function](hyp:γhat), [the exact dense raw-image domain, integrated-moment extension and true/fitted membership certificate](hyp:D), [raw domain function](hyp:f), [raw domain membership of f](hyp:hf), [population L2 membership of f](hyp:hLp). Then [the actual raw moment of f is absolutely integrable under Q, and the source target at its admitted L2 class equals that raw moment integral](goal).

The class target agrees with the displayed target integral on every admitted
raw function, and that integral is absolutely defined. -/
lemma sourceCsTarget_integral
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) (γ γhat : Z → ℝ)
    (D : CertifiedLinearFunctionDomain P Q m H γ γhat)
    (f : Z → ℝ) (hf : f ∈ H)
    (hLp : MemLp f 2 (trainingMarginal P : Measure Z)) :
    Integrable (fun z => m z f) (Q : Measure Z) ∧
      sourceCsTarget P Q m H γ γhat D ⟨hLp.toLp f, ⟨f,hf,hLp,rfl⟩⟩ =
        ∫ z, m z f ∂(Q : Measure Z) := D.moment_agreement f hf hLp

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceCsTarget_raw_congr in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [training observation law](hyp:P), [target covariate law](hyp:Q), [moment map acting on a whole nuisance function](hyp:m), [raw moment-function domain](hyp:H), [true nuisance function](hyp:γ), [fitted nuisance function](hyp:γhat), [the exact dense raw-image domain, integrated-moment extension and true/fitted membership certificate](hyp:D), [raw domain function](hyp:f), [second raw domain function](hyp:g), [raw domain membership of f](hyp:hf), [raw domain membership of g](hyp:hg), [population L2 membership of f](hyp:hfLp), [population L2 membership of g](hyp:hgLp), [equality of the two population L2 classes](hyp:heq). Then [the two admitted raw functions with equal population L2 classes have the same integrated target moment under Q](goal).

Equivalent raw versions in the domain have the same integrated target. -/
lemma sourceCsTarget_raw_congr
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) (γ γhat : Z → ℝ)
    (D : CertifiedLinearFunctionDomain P Q m H γ γhat)
    (f g : Z → ℝ) (hf : f ∈ H) (hg : g ∈ H)
    (hfLp : MemLp f 2 (trainingMarginal P : Measure Z))
    (hgLp : MemLp g 2 (trainingMarginal P : Measure Z))
    (heq : hfLp.toLp f = hgLp.toLp g) :
    (∫ z, m z f ∂(Q : Measure Z)) = ∫ z, m z g ∂(Q : Measure Z) :=
  D.integrated_moment_congr f g hf hg hfLp hgLp heq

/-- Fix [training observation law](hyp:P), [target covariate law](hyp:Q), [moment map acting on a whole nuisance function](hyp:m), [raw moment-function domain](hyp:H), [law-indexed true nuisance family](hyp:γ), [fitted nuisance function](hyp:γhat), [the exact dense raw-image domain, integrated-moment extension and true/fitted membership certificate](hyp:D). Then [the certified class target at the actual true nuisance equals the complete original covariate-shift target functional under the same P and Q](goal).

The source class target at its certified true nuisance agrees with the entire
legacy functional for a nuisance family taking that value at P. -/
lemma sourceCsTarget_true_eq_legacy
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ) (γhat : Z → ℝ)
    (D : CertifiedLinearFunctionDomain P Q m H (γ P) γhat) :
    let hγ := (D.dense.2.2.2.1 (γ P) D.true_mem).2
    sourceCsTarget P Q m H (γ P) γhat D
      ⟨hγ.toLp (γ P), ⟨γ P,D.true_mem,hγ,rfl⟩⟩ =
        Definitions.CsTargetFunctional m γ P Q := by
  dsimp only [sourceCsTarget, Definitions.CsTargetFunctional]
  exact D.moment.2.2 (γ P) D.true_mem ((D.dense.2.2.2.1 (γ P) D.true_mem).2)

/-- For [the covariate reference](hyp:μX), [good covariate set](hyp:G), [weight](hyp:ω), [fixed raw anchor](hyp:anchor) and [actual training law](hyp:P), [the domain is exactly the actual training-marginal L2 image of measurable reference-L2 functions in the concrete WAD source domain, including genuine weak treatment derivatives on almost every covariate fibre](goal). -/
noncomputable def wadSourceL2Domain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) :
    Submodule ℝ (PopulationL2 P) :=
  WeakDerivativeDomainDensityDraft.sourceLpSubmodule μX G ω anchor
    (trainingMarginal P : Measure (X × ℝ))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint wadSourceL2Domain_weak_version in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [covariate reference](hyp:μX), [outer-fibre set used in the original common WAD domain](hyp:G), [interval weight function](hyp:ω), [raw nuisance anchor defining the common WAD moment domain](hyp:anchor), [training observation law](hyp:P), [an L2 class belonging to that exact domain image](hyp:v). Then [the domain L2 class admits a raw population-L2 representative with a genuine weak treatment derivative on μX-almost every fibre](goal).

Every member of this WAD L2 domain has a represented raw version with a genuine
weak treatment derivative on almost every covariate fibre. -/
lemma wadSourceL2Domain_weak_version {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (v : wadSourceL2Domain μX G ω anchor P) :
    ∃ f : X × ℝ → ℝ,
      ∃ hf : MemLp f 2 (trainingMarginal P : Measure (X × ℝ)),
        hf.toLp f = v.val ∧
          ∀ᵐ x ∂μX, ∃ df : ℝ → ℝ,
            HasWeakIntervalDerivative (fun t => f (x,t)) df := by
  obtain ⟨f,hf,hLp,heq⟩ := v.property
  exact ⟨f,hLp,heq,hf.2⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint wadCertifiedDomain_image in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [covariate reference](hyp:μX), [outer-fibre set used in the original common WAD domain](hyp:G), [interval weight function](hyp:ω), [raw nuisance anchor defining the common WAD moment domain](hyp:anchor), [training observation law](hyp:P), [target covariate law](hyp:Q), [true nuisance function](hyp:γ), [fitted nuisance function](hyp:γhat), [the exact dense raw-image domain, integrated-moment extension and true/fitted membership certificate](hyp:D). Then [the certified WAD domain image is exactly the concrete WAD weak-source L2 submodule](goal).

A certificate on the concrete weak WAD domain has exactly this source image;
its actual moment extension and nuisance memberships are preserved. -/
lemma wadCertifiedDomain_image {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (γ γhat : X × ℝ → ℝ)
    (D : CertifiedLinearFunctionDomain P Q (wadLinearMap ω)
      (WeakDerivativeDomainCoreDraft.sourceDomain μX G ω anchor) γ γhat) :
    D.l2Domain = wadSourceL2Domain μX G ω anchor P := by
  ext v
  rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint wadSourceTarget_integral in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [covariate reference](hyp:μX), [outer-fibre set used in the original common WAD domain](hyp:G), [interval weight function](hyp:ω), [the C1 normalized interval weight with vanishing endpoint values](hyp:hω), [raw nuisance anchor defining the common WAD moment domain](hyp:anchor), [training observation law](hyp:P), [target covariate law](hyp:Q), [the no-shift identity Q = trainingMarginal P](hyp:hQ), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp), [true nuisance function](hyp:γ), [fitted nuisance function](hyp:γhat), [the exact dense raw-image domain, integrated-moment extension and true/fitted membership certificate](hyp:D), [raw domain function](hyp:f), [raw domain membership of f](hyp:hf), [population L2 membership of f](hyp:hLp). Then [the genuine weighted weak-derivative moment of f is integrable under Q, and its Q-integral equals the same certified bounded-extension value at the population L2 class of f](goal).

On the concrete weak domain, the derivative moment agrees with the IBP moment
under the actual no-shift target. This invokes the existing proved version bridge. -/
lemma wadSourceTarget_integral
    {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (G : Set X) (ω : ℝ → ℝ) (hω : WadWeight ω) (anchor : X × ℝ → ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (hQ : Q = trainingMarginal P)
    (p : (X × ℝ) × Bool → ℝ) (hp : RepresentsDensity (continuousReference μX) P p)
    (γ γhat : X × ℝ → ℝ)
    (D : CertifiedLinearFunctionDomain P Q (wadLinearMap ω)
      (WeakDerivativeDomainCoreDraft.sourceDomain μX G ω anchor) γ γhat)
    (f : X × ℝ → ℝ)
    (hf : f ∈ WeakDerivativeDomainCoreDraft.sourceDomain μX G ω anchor)
    (hLp : MemLp f 2 (trainingMarginal P : Measure (X × ℝ))) :
    Integrable (fun z => WeakDerivativeDomainCoreDraft.weakWadMoment ω z f)
      (Q : Measure (X × ℝ)) ∧
      D.extension (hLp.toLp f) =
        ∫ z, WeakDerivativeDomainCoreDraft.weakWadMoment ω z f ∂(Q : Measure (X × ℝ)) := by
  have heq := WeakDerivativeDomainDensityDraft.genuine_moment_target_ae
    μX G ω hω anchor P Q hQ p hp f hf
  exact ⟨(D.moment.2.1 f hf).congr heq.symm,
    (D.moment.2.2 f hf hLp).trans (integral_congr_ae heq.symm)⟩

/-- For [the actual training and target laws](hyp:P,Q), [weight and true/fitted nuisances](hyp:w,γ,γhat) and [the certified domain and integrated moment extension on the actual bounded dose-test domain](hyp:D), [the domain is the certificate’s exact L2 image of the bounded differentiable dose-test functions; every represented member has the actual weak treatment derivative supplied by that test domain](goal). -/
noncomputable def eqdSourceL2Domain {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (Q : ProbabilityMeasure (X × ℝ))
    (w γ γhat : X × ℝ → ℝ)
    (D : CertifiedLinearFunctionDomain P Q (eqdLinearMap w)
      (EqdLawTestDomainDraft.boundedDoseDomain X) γ γhat) :
    Submodule ℝ (PopulationL2 P) := D.l2Domain

-- keep: Currently unused saved-checkpoint/API compatibility endpoint eqdSourceL2Domain_weak_version in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [training observation law](hyp:P), [target covariate law](hyp:Q), [EQD covariate-and-dose weight function](hyp:w), [true nuisance function](hyp:γ), [fitted nuisance function](hyp:γhat), [the exact dense raw-image domain, integrated-moment extension and true/fitted membership certificate](hyp:D), [an L2 class belonging to that exact domain image](hyp:v). Then [the domain L2 class has a raw population-L2 representative whose every treatment fibre has a genuine weak derivative equal to its within-interval classical derivative](goal). -/
lemma eqdSourceL2Domain_weak_version {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (Q : ProbabilityMeasure (X × ℝ)) (w γ γhat : X × ℝ → ℝ)
    (D : CertifiedLinearFunctionDomain P Q (eqdLinearMap w)
      (EqdLawTestDomainDraft.boundedDoseDomain X) γ γhat)
    (v : eqdSourceL2Domain P Q w γ γhat D) :
    ∃ f : X × ℝ → ℝ,
      ∃ hf : MemLp f 2 (trainingMarginal P : Measure (X × ℝ)),
        hf.toLp f = v.val ∧ ∀ x,
          HasWeakIntervalDerivative (fun t => f (x,t))
            (fun t => derivWithin (fun u => f (x,u)) (Set.Icc 0 1) t) := by
  obtain ⟨f,hf,hLp,heq⟩ := v.property
  exact ⟨f,hLp,heq,fun x => WeakDerivativeDomainCoreDraft.boundedDose_has_weak f hf x⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceWadCsTarget in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [covariate reference](hyp:μX), [outer-fibre set used in the original common WAD domain](hyp:G), [interval weight function](hyp:ω), [raw nuisance anchor defining the common WAD moment domain](hyp:anchor), [training observation law](hyp:P), [target covariate law](hyp:Q), [true nuisance function](hyp:γ), [fitted nuisance function](hyp:γhat), [the exact dense raw-image domain, integrated-moment extension and true/fitted membership certificate](hyp:D), [an L2 class belonging to that exact domain image](hyp:v). Then [the WAD source covariate-shift target evaluates the same certified integrated extension on v in the exact weak-source L2 image](goal).

The WAD source target uses its exact genuine weak raw domain and IBP certificate. -/
noncomputable def sourceWadCsTarget {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (G : Set X) (ω : ℝ → ℝ) (anchor : X × ℝ → ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (γ γhat : X × ℝ → ℝ)
    (D : CertifiedLinearFunctionDomain P Q (wadLinearMap ω)
      (WeakDerivativeDomainCoreDraft.sourceDomain μX G ω anchor) γ γhat)
    (v : D.l2Domain) : ℝ :=
  sourceCsTarget P Q (wadLinearMap ω)
    (WeakDerivativeDomainCoreDraft.sourceDomain μX G ω anchor) γ γhat D v

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceEqdCsTarget in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [training observation law](hyp:P), [target covariate law](hyp:Q), [EQD covariate-and-dose weight function](hyp:w), [true nuisance function](hyp:γ), [fitted nuisance function](hyp:γhat), [the exact dense raw-image domain, integrated-moment extension and true/fitted membership certificate](hyp:D), [an L2 class belonging to that exact domain image](hyp:v). Then [the EQD source covariate-shift target evaluates the same certified integrated extension on v in the exact differentiable-dose L2 image](goal).

The EQD source target uses its actual differentiable raw domain, whose members have genuine weak derivatives. -/
noncomputable def sourceEqdCsTarget {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (Q : ProbabilityMeasure (X × ℝ))
    (w γ γhat : X × ℝ → ℝ)
    (D : CertifiedLinearFunctionDomain P Q (eqdLinearMap w)
      (EqdLawTestDomainDraft.boundedDoseDomain X) γ γhat)
    (v : D.l2Domain) : ℝ :=
  sourceCsTarget P Q (eqdLinearMap w)
    (EqdLawTestDomainDraft.boundedDoseDomain X) γ γhat D v

end Papers.GeneralFunctional.TargetDomainSourceRepairs

end TargetPacketPart1

section TargetPacketPart2

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.TargetDomainSourceRepairs

/-- Fix [covariate dimension](hyp:K), [the fixed covariate probability law](hyp:PX), [anchor propensity function](hyp:mhat), [integer partition depth](hyp:r), [paired partition cells](hyp:B). Then [the covariate law is the uniform cube reference and the paired cells satisfy the entire original selected-partition condition](goal).

The paper partition lives on the actual uniform cube covariate law and retains
all original paired-cell, weight, disjointness and coverage requirements. -/
-- @node: ass:ate-selected-partition
def UniformAteSelectedPartition (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (mhat : AteCube K → ℝ) (r : ℕ)
    (B : Fin (2 ^ (r-1)) × Bool → Set (AteCube K)) : Prop :=
  (PX : Measure (AteCube K)) = ateCubeReference K ∧
    Assumptions.AteSelectedPartition (PX : Measure (AteCube K)) mhat r B

-- keep: Currently unused saved-checkpoint/API compatibility endpoint uniformAteSelectedPartition_of_source in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [covariate dimension](hyp:K), [the fixed covariate probability law](hyp:PX), [the identity of PX with the uniform cube reference](hyp:hU), [anchor propensity function](hyp:mhat), [integer partition depth](hyp:r), [paired partition cells](hyp:B), [the complete original selected-partition condition under PX](hyp:hB). Then [the original selected partition under the uniform cube law satisfies the source uniform-partition predicate](goal). -/
lemma uniformAteSelectedPartition_of_source (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (r : ℕ)
    (B : Fin (2 ^ (r-1)) × Bool → Set (AteCube K))
    (hB : Assumptions.AteSelectedPartition (PX : Measure (AteCube K)) mhat r B) :
    UniformAteSelectedPartition K PX mhat r B := ⟨hU,hB⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint uniformAteSelectedPartition_balances in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [covariate dimension](hyp:K), [the fixed covariate probability law](hyp:PX), [anchor propensity function](hyp:mhat), [integer partition depth](hyp:r), [paired partition cells](hyp:B), [the actual uniform law and complete selected partition certificate](hyp:h). Then [the partition depth is positive and the cells are balanced under the actual uniform covariate law for both the constant-one and 2mhat−1 weights](goal). -/
lemma uniformAteSelectedPartition_balances (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K)) (mhat : AteCube K → ℝ) (r : ℕ)
    (B : Fin (2 ^ (r-1)) × Bool → Set (AteCube K))
    (h : UniformAteSelectedPartition K PX mhat r B) :
    0 < r ∧ BalancedCells (PX : Measure (AteCube K)) B
      {fun _ => 1,fun x => 2*mhat x-1} := ⟨h.2.1,h.2.2.2⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint uniform_ate_candidate_represents in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [covariate dimension](hyp:K), [the fixed covariate probability law](hyp:PX), [candidate propensity function](hyp:m), [candidate arm-regression functions](hyp:g), [measurability and unit-range validity of the Bernoulli nuisance pair](hyp:h). Then [the actual candidate Bernoulli law has the complete original binary density as a density representative under the same covariate-times-counting reference](goal).

Source data include the actual Bernoulli law and its literal density
representation. The representation is derived from the existing constructor. -/
lemma uniform_ate_candidate_represents (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (m : AteCube K → ℝ) (g : Bool → AteCube K → ℝ) (h : IsAteNuisancePair m g) :
    DensityRepresentative (binaryReference (PX : Measure (AteCube K)))
      (ateBinaryLaw PX m g h) (ateBinaryDensity m g) :=
  AteHellingerFoundations.binary_law_density PX m g h

end Papers.GeneralFunctional.TargetDomainSourceRepairs

end TargetPacketPart2

section TargetPacketPart3

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.TargetDomainSourceRepairs

/-- Fix [covariate reference](hyp:μX), [training observation law](hyp:P), [first shift covariate law](hyp:F₁), [second shift covariate law](hyp:F₂). Then [the binary observation law has a density under the fixed covariate-times-counting reference, and both shift laws have represented covariate densities with one positive finite common absolute bound; no lower binary-cell bound is imposed](goal).

The law has an actual represented joint density. Both known shift laws have
actual bounded densities under the same reference. No positive lower cell bound is imposed
on the candidate: deterministic binary responses remain admissible.

This is a broader auxiliary represented domain. It does not impose domination of the shift laws by the candidate covariate law; class invariance on that enlarged domain therefore needs a separate support or version statement. -/
def DsRepresentedDomain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × Bool))
    (F₁ F₂ : ProbabilityMeasure X) : Prop :=
  (∃ p : X × Bool → ℝ,
    RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P p) ∧
  (∃ f₁ f₂ : X → ℝ, ∃ C : ℝ,
    RepresentsDensity μX F₁ f₁ ∧ RepresentsDensity μX F₂ f₂ ∧
      0 < C ∧ ∀ x, |f₁ x| ≤ C ∧ |f₂ x| ≤ C)

/-- Fix [covariate reference](hyp:μX), [a binary training law and two shift laws with the complete represented density and bounded shift-density domain](hyp:data). Then [the auxiliary represented-domain distribution-shift expression is the original DsTarget at the represented law triple](goal).

This auxiliary target has the original value on its represented domain;
there is no candidate uniform joint-density positivity requirement.

This broader helper does not by itself identify a regression class on shift-law mass outside the training covariate support. The canonical paper-facing DS carrier retains the source-granted positive local candidate domain. -/
noncomputable def representedDsTarget {X : Type*} [MeasurableSpace X]
    (μX : Measure X)
    (data : {d : ProbabilityMeasure (X × Bool) × ProbabilityMeasure X × ProbabilityMeasure X //
      DsRepresentedDomain μX d.1 d.2.1 d.2.2}) : ℝ :=
  Definitions.DsTarget μX data.val.1 data.val.2.1 data.val.2.2

/-- Fix [covariate reference](hyp:μX), [training observation law](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp). Then [the raw binary conditional-mean expression lies between zero and one μX-almost everywhere, including fibres with zero cell mass](goal).

Nonnegative represented binary cells imply a regression range bound, even
when an outcome cell or the whole covariate fibre has zero mass. -/
lemma binary_mean_range_of_represented {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × Bool)) (p : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P p) :
    ∀ᵐ x ∂μX, 0 ≤ binaryMean p x ∧ binaryMean p x ≤ 1 := by
  filter_upwards [Measure.ae_ae_of_ae_prod hp.2.1] with x hx
  have h0 := Measure.ae_count_iff.mp hx false
  have h1 := Measure.ae_count_iff.mp hx true
  change 0 ≤ p (x,true)/(p (x,false)+p (x,true)) ∧
    p (x,true)/(p (x,false)+p (x,true)) ≤ 1
  constructor
  · exact div_nonneg h1 (add_nonneg h0 h1)
  · by_cases hm : p (x,false)+p (x,true)=0
    · simp [hm]
    · apply (div_le_one (lt_of_le_of_ne (add_nonneg h0 h1) (Ne.symm hm))).mpr
      linarith

-- keep: Currently unused saved-checkpoint/API compatibility endpoint ds_target_representation_without_floor in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [finite covariate reference](hyp:μX), [training observation law](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp), [first shift covariate law](hyp:F₁), [second shift covariate law](hyp:F₂), [density of the first shift law](hyp:f₁), [density of the second shift law](hyp:f₂), [representation of the first shift law by f₁](hyp:hf₁), [representation of the second shift law by f₂](hyp:hf₂). Then [the binary mean times the difference of the two represented shift densities is integrable, and its reference integral equals the actual distribution-shift target without a positive cell floor](goal).

The original target equals the absolutely integrable signed shift-density
moment for every represented binary law; no lower cell bound is used. -/
lemma ds_target_representation_without_floor {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (P : ProbabilityMeasure (X × Bool)) (p : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P p)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂) :
    Integrable (fun x => binaryMean p x*(f₂ x-f₁ x)) μX ∧
      Definitions.DsTarget μX P F₁ F₂ =
        ∫ x, binaryMean p x*(f₂ x-f₁ x) ∂μX := by
  have hm := DsLawComponents.binary_mean_measurable p hp.1
  have hb := binary_mean_range_of_represented μX P p hp
  have hAbs : ∀ᵐ x ∂μX, ‖binaryMean p x‖ ≤ 1 := hb.mono fun x hx => by
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  have hI₁ := DensityPresentationComponents.represented_density_integrable μX F₁ f₁ hf₁
  have hI₂ := DensityPresentationComponents.represented_density_integrable μX F₂ f₂ hf₂
  have hProd₁ := hI₁.bdd_mul hm.aestronglyMeasurable hAbs
  have hProd₂ := hI₂.bdd_mul hm.aestronglyMeasurable hAbs
  have hRewrite : (fun x => binaryMean p x*f₂ x-binaryMean p x*f₁ x)=
      (fun x => binaryMean p x*(f₂ x-f₁ x)) := by funext x; ring
  have hInt : Integrable (fun x => binaryMean p x*(f₂ x-f₁ x)) μX :=
    hRewrite ▸ hProd₂.sub hProd₁
  have hVersion : binaryMean
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) P)
        =ᵐ[μX] binaryMean p :=
    DsLawComponents.binary_mean_congr_ae μX _ _
      (ApplicationDensityComponents.application_density_ae _ (fun _ => True) P p hp)
  have hAC₁ : (F₁ : Measure X) ≪ μX := by
    rw [← hf₁.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hAC₂ : (F₂ : Measure X) ≪ μX := by
    rw [← hf₂.2.2]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨hInt,?_⟩
  unfold Definitions.DsTarget
  dsimp only
  rw [integral_congr_ae (hVersion.filter_mono hAC₂.ae_le),
    integral_congr_ae (hVersion.filter_mono hAC₁.ae_le),
    GeneralUpperBiasComponents.represented_integral μX F₂ f₂ (binaryMean p) hf₂,
    GeneralUpperBiasComponents.represented_integral μX F₁ f₁ (binaryMean p) hf₁,
    ← integral_sub hProd₂ hProd₁,hRewrite]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint ds_domain_of_actual_densities in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [covariate reference](hyp:μX), [training observation law](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp), [first shift covariate law](hyp:F₁), [second shift covariate law](hyp:F₂), [density of the first shift law](hyp:f₁), [density of the second shift law](hyp:f₂), [representation of the first shift law by f₁](hyp:hf₁), [representation of the second shift law by f₂](hyp:hf₂), [common shift-density absolute bound](hyp:C), [positivity of the common bound](hyp:hC), [both shift densities bounded pointwise in absolute value by C](hyp:hBound). Then [the actual density representations and common finite shift-density bound give the complete represented distribution-shift domain](goal).

The actual represented candidate and bounded known shift densities supply the
source domain directly, without any candidate response-cell floor. -/
lemma ds_domain_of_actual_densities {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × Bool)) (p : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P p)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (C : ℝ) (hC : 0 < C) (hBound : ∀ x, |f₁ x| ≤ C ∧ |f₂ x| ≤ C) :
    DsRepresentedDomain μX P F₁ F₂ := ⟨⟨p,hp⟩,⟨f₁,f₂,C,hf₁,hf₂,hC,hBound⟩⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint representedDsTarget_value in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [covariate reference](hyp:μX), [training observation law](hyp:P), [first shift covariate law](hyp:F₁), [second shift covariate law](hyp:F₂), [the represented binary-law and bounded shift-density domain](hyp:h). Then [the represented-domain distribution-shift target has exactly the original DsTarget value](goal).

The source-qualified target preserves the old value on every represented
candidate, including zero response cells. -/
lemma representedDsTarget_value {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × Bool))
    (F₁ F₂ : ProbabilityMeasure X) (h : DsRepresentedDomain μX P F₁ F₂) :
    representedDsTarget μX ⟨(P,F₁,F₂),h⟩ = Definitions.DsTarget μX P F₁ F₂ := rfl

end Papers.GeneralFunctional.TargetDomainSourceRepairs

end TargetPacketPart3

section TargetPacketPart4

set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.TargetDomainSourceRepairs

variable {X : Type*} [MeasurableSpace X]

/-- For [the observation law](hyp:P), [the actual covariate law is the training observation law pushed forward to its X coordinate](goal). -/
noncomputable def covariateLaw (P : ProbabilityMeasure ((X × Bool) × Bool)) : ProbabilityMeasure X :=
  P.map (measurable_fst.comp measurable_fst).aemeasurable

/-- For [the observation law](hyp:P) and [treatment arm](hyp:d), [the unnormalized arm covariate measure is the X-pushforward of the observation law restricted to treatment d; its zero sets locate the support where that arm regression is identified](goal). -/
noncomputable def armCovariateMeasure (P : ProbabilityMeasure ((X × Bool) × Bool)) (d : Bool) : Measure X :=
  ((P : Measure ((X × Bool) × Bool)).restrict {o | o.1.2 = d}).map (fun o => o.1.1)

/-- Fix [training observation law](hyp:P), [binary treatment arm](hyp:d). Then [the actual arm conditional mean has a measurable covariate function whose pullback is that same observation-space mean](goal).

The actual arm conditional mean is covariate-measurable and therefore admits
a measurable factor on X, on arbitrary measurable covariate spaces. -/
lemma actualArmMean_factor_exists (P : ProbabilityMeasure ((X × Bool) × Bool)) (d : Bool) :
    ∃ g : X → ℝ, Measurable g ∧
      sourceArmMean (P : Measure ((X × Bool) × Bool))
        (fun o => o.1.1) (fun o => o.1.2) (fun o => if o.2 then (1 : ℝ) else 0) d =
          (fun o => g o.1.1) := by
  let μ : Measure ((X × Bool) × Bool) := P
  let σ := MeasurableSpace.comap (fun o : (X × Bool) × Bool => o.1.1)
    (inferInstance : MeasurableSpace X)
  let FN : (X × Bool) × Bool → ℝ :=
    fun o => if o.1.2 = d then (if o.2 then (1 : ℝ) else 0) else 0
  let FD : (X × Bool) × Bool → ℝ := fun o => if o.1.2 = d then 1 else 0
  have hNum := stronglyMeasurable_condExp (μ := μ) (m := σ) (f := FN)
  have hDen := stronglyMeasurable_condExp (μ := μ) (m := σ) (f := FD)
  have hSM : StronglyMeasurable[σ] (fun o => (μ[FN | σ]) o / (μ[FD | σ]) o) :=
    StronglyMeasurable.div hNum hDen
  obtain ⟨g,hg,hfactor⟩ := hSM.exists_eq_measurable_comp
    (f := fun o : (X × Bool) × Bool => o.1.1)
  exact ⟨g,hg.measurable,hfactor⟩

/-- Fix [training observation law](hyp:P), [binary treatment arm](hyp:d). Then [the arm regression is one measurable covariate factor of the actual arm conditional mean of the binary response](goal).

A fixed covariate factor of the actual conditional arm mean, not a raw-density
fallback. All pointwise choices are tied to the actual sourceArmMean random variable. -/
noncomputable def actualArmRegression (P : ProbabilityMeasure ((X × Bool) × Bool))
    (d : Bool) : X → ℝ := Classical.choose (actualArmMean_factor_exists P d)

/-- Fix [training observation law](hyp:P), [binary treatment arm](hyp:d). Then [the actual arm regression is covariate-measurable](goal). -/
lemma actualArmRegression_measurable (P : ProbabilityMeasure ((X × Bool) × Bool)) (d : Bool) :
    Measurable (actualArmRegression P d) :=
  (Classical.choose_spec (actualArmMean_factor_exists P d)).1

/-- Fix [training observation law](hyp:P), [binary treatment arm](hyp:d). Then [pulling the actual arm regression back by the covariate coordinate gives exactly the original observation-space arm conditional mean](goal). -/
lemma actualArmRegression_pullback (P : ProbabilityMeasure ((X × Bool) × Bool)) (d : Bool) :
    sourceArmMean (P : Measure ((X × Bool) × Bool))
      (fun o => o.1.1) (fun o => o.1.2) (fun o => if o.2 then (1 : ℝ) else 0) d =
        (fun o => actualArmRegression P d o.1.1) :=
  (Classical.choose_spec (actualArmMean_factor_exists P d)).2

/-- Fix [training observation law](hyp:P), [binary treatment arm](hyp:d). Then [the unnormalized arm covariate measure is bounded above by the full actual covariate law](goal). -/
lemma armCovariateMeasure_le_covariate (P : ProbabilityMeasure ((X × Bool) × Bool)) (d : Bool) :
    armCovariateMeasure P d ≤ (covariateLaw P : Measure X) := by
  exact Measure.map_mono Measure.restrict_le_self (measurable_fst.comp measurable_fst)

/-- Fix [the fixed covariate probability law](hyp:PX), [training observation law](hyp:P), [the actual covariate law of P being PX](hyp:hX). Then [the selected density relative to the actual covariate-times-counting reference represents the complete observation law P](goal).

Every binary observation law has an actually represented density relative to
its own covariate marginal and the two finite counting references. -/
lemma selected_actual_covariate_density_represents
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool))
    (hX : covariateLaw P = PX) :
    RepresentsDensity (binaryReference (PX : Measure X)) P
      (applicationDensity (binaryReference (PX : Measure X)) (fun _ => True) P) := by
  let μ := binaryReference (PX : Measure X)
  let : SigmaFinite μ := by dsimp only [μ,binaryReference]; infer_instance
  let p := fun o => ((P : Measure ((X × Bool) × Bool)).rnDeriv μ o).toReal
  have hAC := PlmConditionalCovarianceComponents.fixed_marginal_binary_ac PX P hX
  have hRN : (fun o => ENNReal.ofReal (p o)) =ᵐ[μ]
      (P : Measure ((X × Bool) × Bool)).rnDeriv μ := by
    filter_upwards [Measure.rnDeriv_ne_top (P : Measure ((X × Bool) × Bool)) μ] with o ho
    exact ENNReal.ofReal_toReal ho
  have hp : RepresentsDensity μ P p := by
    refine ⟨(Measure.measurable_rnDeriv _ _).ennreal_toReal,
      Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg),?_⟩
    exact (withDensity_congr_ae hRN).trans (Measure.withDensity_rnDeriv_eq _ _ hAC)
  exact ApplicationDensityComponents.application_density_represents μ (fun _ => True) P p hp

/-- Fix [training observation law](hyp:P), [target covariate law](hyp:Q). Then [Q is absolutely continuous with respect to the unnormalized control-arm covariate measure and the actual control regression is integrable under Q](goal).

The ATT control target is defined on target laws supported by the actual
control covariate measure. Absolute integrability is part of its genuine integral
domain, not an assumed equality to a legacy target or rate. -/
def AttControlTargetDomain (P : ProbabilityMeasure ((X × Bool) × Bool))
    (Q : ProbabilityMeasure X) : Prop :=
  (Q : Measure X) ≪ armCovariateMeasure P false ∧
    Integrable (actualArmRegression P false) (Q : Measure X)

/-- Fix [training observation law](hyp:P), [a target probability law dominated by the control-arm covariate measure and integrating the actual control regression](hyp:Q). Then [the intrinsic ATT control functional is the Q-integral of the actual control-arm regression](goal). -/
noncomputable def intrinsicAttFunctional (P : ProbabilityMeasure ((X × Bool) × Bool))
    (Q : {Q : ProbabilityMeasure X // AttControlTargetDomain P Q}) : ℝ :=
  ∫ x, actualArmRegression P false x ∂(Q.val : Measure X)

/-- Fix [training observation law](hyp:P), [strictly positive treated probability](hyp:hT), [control support and integrability for the normalized treated covariate law](hyp:hDomain). Then [the intrinsic ATT target is the treated response mean minus the actual control regression averaged under the same normalized treated covariate law](goal).

Positive treated mass fixes the normalized treated covariate law. The domain
requires that law to see only control-identifiable covariates. -/
noncomputable def intrinsicAttTarget (P : ProbabilityMeasure ((X × Bool) × Bool))
    (hT : 0 < (P : Measure ((X × Bool) × Bool)) {o | o.1.2 = true})
    (hDomain : AttControlTargetDomain P (Definitions.AttCoupledModel P hT)) : ℝ :=
  (∫ o, (if o.2 then (1 : ℝ) else 0) ∂treatedMeasure P) -
    intrinsicAttFunctional P ⟨Definitions.AttCoupledModel P hT,hDomain⟩

/-- Fix [covariate dimension](hyp:K), [the fixed covariate probability law](hyp:PX), [the identity of PX with the uniform cube reference](hyp:_hU), [an actual candidate law with marginal PX, domination of PX by both arm covariate measures, and integrable actual arm regressions](hyp:P). Then [the intrinsic uniform-cube candidate ATE is the common covariate-law integral of that candidate law’s actual treated regression minus its actual control regression](goal).

Uniform-cube candidate ATE target: both arm regressions are intrinsic to the
same candidate law and the covariate marginal is the prescribed uniform law. -/
noncomputable def intrinsicAteAlternativeTarget (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (_hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) //
      covariateLaw P = PX ∧
      (∀ d, (PX : Measure (AteCube K)) ≪ armCovariateMeasure P d) ∧
      ∀ d, Integrable (actualArmRegression P d) (PX : Measure (AteCube K))}) : ℝ :=
  ∫ x, actualArmRegression P.val true x-actualArmRegression P.val false x
    ∂(PX : Measure (AteCube K))

/-- Fix [training observation law](hyp:P), [measurable observation function](hyp:F), [measurability of the observation function](hyp:hF), [the observation function bounded pointwise in norm by one](hyp:hBound). Then [the measurable observation function bounded in norm by one is integrable under P](goal).

A bound-one measurable function on the binary observation space is integrable
under every probability law; this helper is used for the masked binary scores. -/
lemma binary_bounded_integrable (P : ProbabilityMeasure ((X × Bool) × Bool))
    (F : (X × Bool) × Bool → ℝ) (hF : Measurable F) (hBound : ∀ o, ‖F o‖ ≤ 1) :
    Integrable F (P : Measure ((X × Bool) × Bool)) :=
  (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall hBound)

/-- Fix [the fixed covariate probability law](hyp:PX), [training observation law](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp), [the actual covariate law of P being PX](hyp:hX), [binary treatment arm](hyp:d). Then [the actual arm regression equals the same raw-density arm-mean expression almost everywhere under PX](goal).

For a density under the actual X marginal, the selected conditional arm mean
is exactly the literal binary arm ratio almost everywhere under that marginal.
No lower bound on any outcome cell is used. -/
lemma actualArmRegression_eq_density (PX : ProbabilityMeasure X)
    (P : ProbabilityMeasure ((X × Bool) × Bool))
    (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) P p)
    (hX : covariateLaw P = PX) (d : Bool) :
    actualArmRegression P d =ᵐ[(PX : Measure X)] binaryArmMean p d := by
  let FY : (X × Bool) × Bool → ℝ :=
    fun o => if o.1.2 = d then (if o.2 then (1 : ℝ) else 0) else 0
  let FD : (X × Bool) × Bool → ℝ := fun o => if o.1.2 = d then 1 else 0
  have hY : Integrable FY (P : Measure ((X × Bool) × Bool)) := by
    apply binary_bounded_integrable P FY
    · exact (measurable_of_countable (fun dy : Bool × Bool =>
        if dy.1 = d then (if dy.2 then (1 : ℝ) else 0) else 0)).comp
          (measurable_fst.snd.prodMk measurable_snd)
    · intro o; dsimp only [FY]; split_ifs <;> norm_num
  have hD : Integrable FD (P : Measure ((X × Bool) × Bool)) := by
    apply binary_bounded_integrable P FD
    · exact (measurable_of_countable (fun b : Bool => if b=d then (1 : ℝ) else 0)).comp
        measurable_fst.snd
    · intro o; dsimp only [FD]; split_ifs <;> norm_num
  obtain ⟨gY,_hgYm,_hgYi,hYfactor,hYsum⟩ :=
    PlmConditionalCovarianceComponents.conditional_factor_cell_sum PX P p FY hp hX hY
  obtain ⟨gD,_hgDm,_hgDi,hDfactor,hDsum⟩ :=
    PlmConditionalCovarianceComponents.conditional_factor_cell_sum PX P p FD hp hX hD
  have hPull : (fun o : (X × Bool) × Bool => actualArmRegression P d o.1.1) =
      (fun o => gY o.1.1/gD o.1.1) := by
    rw [← actualArmRegression_pullback P d]
    change (fun o => ((P : Measure ((X × Bool) × Bool))[FY |
      MeasurableSpace.comap (fun o => o.1.1) (inferInstance : MeasurableSpace X)]) o /
      ((P : Measure ((X × Bool) × Bool))[FD |
      MeasurableSpace.comap (fun o => o.1.1) (inferInstance : MeasurableSpace X)]) o) = _
    rw [hYfactor,hDfactor]
  have hRef : (fun x => actualArmRegression P d x) =ᵐ[(PX : Measure X)]
      (fun x => gY x/gD x) := by
    have hAE : (fun o : (X × Bool) × Bool => actualArmRegression P d o.1.1) =ᵐ[(P : Measure ((X × Bool) × Bool))]
        (fun o => gY o.1.1/gD o.1.1) := Filter.Eventually.of_forall (congrFun hPull)
    have hMeas : Measurable (fun o : (X × Bool) × Bool => o.1.1) :=
      measurable_fst.comp measurable_fst
    have hMap : (P : Measure ((X × Bool) × Bool)).map (fun o => o.1.1) =
        (PX : Measure X) := by
      change (covariateLaw P : Measure X) = (PX : Measure X)
      rw [hX]
    rw [← hMap]
    exact (ae_map_iff hMeas.aemeasurable
      (measurableSet_eq_fun (actualArmRegression_measurable P d)
        (_hgYm.div _hgDm))).mpr hAE
  filter_upwards [hRef,hYsum,hDsum] with x hx hys hds
  rw [hx,hys,hds]
  cases d <;>
    simp [FY,FD,binaryArmMean,add_comm]

/-- Fix [the fixed covariate probability law](hyp:PX), [candidate propensity function](hyp:m), [candidate arm-regression functions](hyp:g), [measurability and unit-range validity of the Bernoulli nuisance pair](hyp:h). Then [the actual Bernoulli candidate law has covariate marginal exactly PX](goal).

The actual Bernoulli candidate has the supplied covariate probability law.
This identity is derived from the existing cylinder-measure theorem. -/
lemma actual_binary_candidate_covariate (PX : ProbabilityMeasure X)
    (m : X → ℝ) (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) :
    covariateLaw (ateBinaryLaw PX m g h) = PX := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro B hB
  change (Measure.map (fun o : (X × Bool) × Bool => o.1.1)
    (ateBinaryLaw PX m g h : Measure ((X × Bool) × Bool))) B = _
  rw [Measure.map_apply (show Measurable (fun o : (X × Bool) × Bool => o.1.1) from measurable_fst.comp measurable_fst) hB]
  exact AteHellingerFoundations.binary_law_cell_measure PX m g h B hB

/-- Fix [the fixed covariate probability law](hyp:PX), [candidate propensity function](hyp:m), [candidate arm-regression functions](hyp:g), [measurability and unit-range validity of the Bernoulli nuisance pair](hyp:h), [strict propensity overlap almost everywhere under PX](hyp:hm), [binary treatment arm](hyp:d). Then [under strict propensity overlap almost everywhere, the candidate law’s actual arm regression equals its prescribed arm regression under PX-almost-everywhere equality](goal).

At covariates where both treatment probabilities are positive, the constructed
candidate's actual arm regressions equal the supplied g. Outcome probabilities may
be zero or one; no positive response-cell floor is used. -/
lemma actual_binary_candidate_regression (PX : ProbabilityMeasure X)
    (m : X → ℝ) (g : Bool → X → ℝ) (h : IsAteNuisancePair m g)
    (hm : ∀ᵐ x ∂(PX : Measure X), 0 < m x ∧ m x < 1) (d : Bool) :
    actualArmRegression (ateBinaryLaw PX m g h) d =ᵐ[(PX : Measure X)] g d := by
  have hdensity : RepresentsDensity (binaryReference (PX : Measure X))
      (ateBinaryLaw PX m g h) (ateBinaryDensity m g) :=
    let hh := AteHellingerFoundations.binary_law_density PX m g h
    ⟨hh.1,Filter.Eventually.of_forall hh.2.1,hh.2.2⟩
  have heq := actualArmRegression_eq_density PX (ateBinaryLaw PX m g h)
    (ateBinaryDensity m g) hdensity (actual_binary_candidate_covariate PX m g h) d
  filter_upwards [heq,hm] with x hx hm
  rw [hx]
  cases d <;> dsimp only [binaryArmMean,ateBinaryDensity] <;> simp only [Bool.false_eq_true,↓reduceIte]
  · have hn : 1-m x ≠ 0 := ne_of_gt (sub_pos.mpr hm.2)
    have hden : (1-m x)*(1-g false x)+(1-m x)*g false x = 1-m x := by ring
    rw [hden]
    exact mul_div_cancel_left₀ (g false x) hn
  · have hn : m x ≠ 0 := ne_of_gt hm.1
    have hden : m x*(1-g true x)+m x*g true x = m x := by ring
    rw [hden]
    exact mul_div_cancel_left₀ (g true x) hn

/-- Fix [the fixed covariate probability law](hyp:PX), [candidate propensity function](hyp:m), [candidate arm-regression functions](hyp:g), [measurability and unit-range validity of the Bernoulli nuisance pair](hyp:h), [strict propensity overlap almost everywhere under PX](hyp:hm). Then [the actual candidate regression contrast integrated under PX equals the original candidate ATE contrast target](goal).

Under the same actual candidate and overlap condition, its intrinsic arm
contrast is exactly the existing alternative target, not an unrelated g integral. -/
lemma actual_binary_candidate_target (PX : ProbabilityMeasure X)
    (m : X → ℝ) (g : Bool → X → ℝ) (h : IsAteNuisancePair m g)
    (hm : ∀ᵐ x ∂(PX : Measure X), 0 < m x ∧ m x < 1) :
    (∫ x, actualArmRegression (ateBinaryLaw PX m g h) true x-
        actualArmRegression (ateBinaryLaw PX m g h) false x ∂(PX : Measure X)) =
      Definitions.AteAlternativeTarget PX g := by
  apply integral_congr_ae
  exact (actual_binary_candidate_regression PX m g h hm true).sub
    (actual_binary_candidate_regression PX m g h hm false)

/-- Fix [the fixed covariate probability law](hyp:PX), [training observation law](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp), [the actual covariate law of P being PX](hyp:hX), [a target probability law dominated by the control-arm covariate measure and integrating the actual control regression](hyp:Q), [absolute continuity of the target law with respect to PX](hyp:hQ). Then [the intrinsic control functional equals the Q-integral of the raw-density control-arm mean](goal).

The fixed arm mean is unchanged in Q-integral by replacing a density ratio
with its proved intrinsic regression version, when Q is supported by the actual
covariate marginal. This is a version bridge, not an assumed target identity. -/
lemma intrinsicAttFunctional_density_integral (PX : ProbabilityMeasure X)
    (P : ProbabilityMeasure ((X × Bool) × Bool))
    (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) P p)
    (hX : covariateLaw P = PX)
    (Q : {Q : ProbabilityMeasure X // AttControlTargetDomain P Q})
    (hQ : (Q.val : Measure X) ≪ (PX : Measure X)) :
    intrinsicAttFunctional P Q = ∫ x, binaryArmMean p false x ∂(Q.val : Measure X) := by
  apply integral_congr_ae
  exact (actualArmRegression_eq_density PX P p hp hX false).filter_mono hQ.ae_le

/-- Fix [training observation law](hyp:P), [target covariate law](hyp:Q), [control-arm domination and actual control-regression integrability](hyp:h). Then [the ATT control-target domain entails absolute continuity of Q with respect to the actual full covariate law](goal).

The target-support condition already implies Q is supported by the actual
covariate law; the version-transfer support is not a new public premise. -/
lemma attControlTargetDomain_covariate_ac
    (P : ProbabilityMeasure ((X × Bool) × Bool))
    (Q : ProbabilityMeasure X) (h : AttControlTargetDomain P Q) :
    (Q : Measure X) ≪ (covariateLaw P : Measure X) :=
  h.1.trans (armCovariateMeasure_le_covariate P false).absolutelyContinuous

/-- Fix [training observation law](hyp:P), [a target probability law dominated by the control-arm covariate measure and integrating the actual control regression](hyp:Q). Then [the intrinsic control functional equals the original AttFunctional computed using P’s actual covariate law as reference](goal).

With the actual marginal as reference, the old selected-density functional
is proved equal to the intrinsic control-regression target for every law in the
proper target-support domain. Its density representation is derived above. -/
lemma intrinsicAttFunctional_eq_legacy_actual_reference
    (P : ProbabilityMeasure ((X × Bool) × Bool))
    (Q : {Q : ProbabilityMeasure X // AttControlTargetDomain P Q}) :
    intrinsicAttFunctional P Q =
      Definitions.AttFunctional (covariateLaw P : Measure X) P Q.val := by
  exact intrinsicAttFunctional_density_integral (covariateLaw P) P
    (applicationDensity (binaryReference (covariateLaw P : Measure X)) (fun _ => True) P)
    (selected_actual_covariate_density_represents (covariateLaw P) P rfl) rfl Q
    (attControlTargetDomain_covariate_ac P Q.val Q.property)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint intrinsicAttTarget_eq_legacy_actual_reference in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [training observation law](hyp:P), [strictly positive treated probability](hyp:hT), [control support and integrability for the normalized treated covariate law](hyp:hDomain). Then [the intrinsic ATT target equals the original AttTarget under the actual covariate reference and the same positive treated mass](goal). -/
lemma intrinsicAttTarget_eq_legacy_actual_reference
    (P : ProbabilityMeasure ((X × Bool) × Bool))
    (hT : 0 < (P : Measure ((X × Bool) × Bool)) {o | o.1.2 = true})
    (hDomain : AttControlTargetDomain P (Definitions.AttCoupledModel P hT)) :
    intrinsicAttTarget P hT hDomain =
      Definitions.AttTarget (covariateLaw P : Measure X) P hT := by
  unfold intrinsicAttTarget Definitions.AttTarget
  rw [intrinsicAttFunctional_eq_legacy_actual_reference]

/-- Fix [training observation law](hyp:P), [binary treatment arm](hyp:d). Then [the actual arm regression is between zero and one almost everywhere under the actual full covariate law](goal).

The intrinsic arm mean lies in the unit interval under the actual covariate
law, including covariates where that arm has zero probability. -/
lemma actualArmRegression_range (P : ProbabilityMeasure ((X × Bool) × Bool)) (d : Bool) :
    ∀ᵐ x ∂(covariateLaw P : Measure X),
      0 ≤ actualArmRegression P d x ∧ actualArmRegression P d x ≤ 1 := by
  let PX := covariateLaw P
  let p := applicationDensity (binaryReference (PX : Measure X)) (fun _ => True) P
  have hp := selected_actual_covariate_density_represents PX P rfl
  have heq := actualArmRegression_eq_density PX P p hp rfl d
  have hCells := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hp.2.1)
  filter_upwards [heq,hCells] with x hx hcell
  have hc := Measure.ae_count_iff.mp hcell d
  have h0 := Measure.ae_count_iff.mp hc false
  have h1 := Measure.ae_count_iff.mp hc true
  rw [hx]
  change 0 ≤ p ((x,d),true)/(p ((x,d),false)+p ((x,d),true)) ∧
    p ((x,d),true)/(p ((x,d),false)+p ((x,d),true)) ≤ 1
  constructor
  · exact div_nonneg h1 (add_nonneg h0 h1)
  · by_cases hm : p ((x,d),false)+p ((x,d),true)=0
    · simp [hm]
    · apply (div_le_one (lt_of_le_of_ne (add_nonneg h0 h1) (Ne.symm hm))).mpr
      linarith

/-- Fix [training observation law](hyp:P), [target covariate law](hyp:Q), [absolute continuity of Q with respect to the control-arm covariate measure](hyp:hSupport). Then [absolute continuity of Q with respect to the control-arm covariate measure implies the complete control-target domain, including integrability of the control regression](goal).

Genuine control support suffices for the entire ATT target domain;
measurability and integrability of the intrinsic regression are derived. -/
lemma attControlTargetDomain_of_support
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure X)
    (hSupport : (Q : Measure X) ≪ armCovariateMeasure P false) :
    AttControlTargetDomain P Q := by
  have hAC := hSupport.trans (armCovariateMeasure_le_covariate P false).absolutelyContinuous
  have hRange := (actualArmRegression_range P false).filter_mono hAC.ae_le
  refine ⟨hSupport, (integrable_const (1 : ℝ)).mono'
    (actualArmRegression_measurable P false).aestronglyMeasurable ?_⟩
  filter_upwards [hRange] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2

/-- Fix [sigma-finite covariate reference](hyp:μX), [training observation law](hyp:P), [raw joint density](hyp:p), [integrable observation function](hyp:F), [representation of P by p under the designated product reference](hyp:hp), [absolute integrability of the observation function under P](hyp:hF), [covariate event](hyp:A), [measurability of the covariate event](hyp:hA). Then [the observation integral of F over a measurable covariate event equals the covariate-reference integral over that event of the sum of F times p over all four binary cells](goal).

Integrating a represented binary law over an X-cylinder works for the fixed
paper reference, which need not be the actual X marginal or a probability law. -/
lemma fixed_reference_covariate_set_integral (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (p F : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) P p)
    (hF : Integrable F (P : Measure ((X × Bool) × Bool)))
    (A : Set X) (hA : MeasurableSet A) :
    (∫ o in (fun o : (X × Bool) × Bool => o.1.1) ⁻¹' A, F o ∂(P : Measure _)) =
      ∫ x in A, ∑ d : Bool, ∑ y : Bool, F ((x,d),y)*p ((x,d),y) ∂μX := by
  have hFi := (GeneralUpperBiasComponents.represented_integrable_iff
    (binaryReference μX) P p F hp).mp hF
  have hCovMeas : Measurable (fun o : (X × Bool) × Bool => o.1.1) :=
    measurable_fst.comp measurable_fst
  rw [GeneralUpperBiasComponents.represented_set_integral
    (binaryReference μX) P p F hp _ (hCovMeas hA)]
  have hSet : (fun o : (X × Bool) × Bool => o.1.1) ⁻¹' A =
      (A ×ˢ (Set.univ : Set Bool)) ×ˢ (Set.univ : Set Bool) := by ext o; simp
  rw [hSet]
  dsimp only [binaryReference] at hFi ⊢
  rw [setIntegral_prod _ (s := A ×ˢ (Set.univ : Set Bool))
    (t := Set.univ) hFi.integrableOn]
  simp only [Measure.restrict_univ]
  rw [setIntegral_prod _ (s := A) (t := Set.univ)
    hFi.integral_prod_left.integrableOn]
  simp only [Measure.restrict_univ,integral_count]

/-- Fix [sigma-finite covariate reference](hyp:μX), [training observation law](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp). Then [the sum of the four raw binary cell densities represents P’s actual covariate law under μX](goal).

The actual X marginal has the four-cell density under the fixed paper
reference. This is the precise reference-change density, without a cell floor. -/
lemma fixed_reference_covariate_represents (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) P p) :
    RepresentsDensity μX (covariateLaw P) (binaryCovariateMass p) := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents
    (μX.prod (Measure.count : Measure Bool)) (Measure.count : Measure Bool) P p hp
  have hCov := GeneralUpperBiasComponents.marginal_represents μX
    (Measure.count : Measure Bool) (trainingMarginal P)
    (marginalDensity (Measure.count : Measure Bool) p) hMarg
  rw [PlmLawComponents.double_marginal] at hCov
  have heq : marginalDensity (Measure.count : Measure Bool)
      (marginalDensity (Measure.count : Measure Bool) p) = binaryCovariateMass p :=
    funext (PlmLawComponents.covariate_mass_formula p)
  rw [heq] at hCov
  exact hCov

/-- Fix [sigma-finite covariate reference](hyp:μX), [training observation law](hyp:P), [raw joint density](hyp:p), [integrable observation function](hyp:F), [representation of P by p under the designated product reference](hyp:hp), [absolute integrability of the observation function under P](hyp:hF). Then [the actual covariate-conditional expectation of F has a measurable factor g, and g times the raw covariate mass equals the four-cell density-weighted sum of F μX-almost everywhere](goal).

Conditional expectations factor on X with the density-weighted cell identity
under the fixed reference, not an assumed normalization to unit raw mass. -/
lemma fixed_reference_conditional_factor (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (p F : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) P p)
    (hF : Integrable F (P : Measure ((X × Bool) × Bool))) :
    ∃ g : X → ℝ, Measurable g ∧
      ((P : Measure ((X × Bool) × Bool))[F |
        MeasurableSpace.comap (fun o => o.1.1) (inferInstance : MeasurableSpace X)]) =
          (fun o => g o.1.1) ∧
      ∀ᵐ x ∂μX, g x * binaryCovariateMass p x =
        ∑ d : Bool, ∑ y : Bool, F ((x,d),y)*p ((x,d),y) := by
  have hCovMeas : Measurable (fun o : (X × Bool) × Bool => o.1.1) :=
    measurable_fst.comp measurable_fst
  have hσ := hCovMeas.comap_le
  obtain ⟨g,hg,hFactor⟩ :=
    (stronglyMeasurable_condExp (μ := (P : Measure ((X × Bool) × Bool)))
      (m := MeasurableSpace.comap (fun o => o.1.1) (inferInstance : MeasurableSpace X))
      (f := F)).exists_eq_measurable_comp (f := fun o : (X × Bool) × Bool => o.1.1)
  have hCInt : Integrable (fun o : (X × Bool) × Bool => g o.1.1)
      (P : Measure ((X × Bool) × Bool)) := by
    change Integrable (g ∘ (fun o : (X × Bool) × Bool => o.1.1)) (P : Measure _)
    rw [← hFactor]
    exact integrable_condExp
  have hFi := (GeneralUpperBiasComponents.represented_integrable_iff
    (binaryReference μX) P p F hp).mp hF
  have hGi := (GeneralUpperBiasComponents.represented_integrable_iff
    (binaryReference μX) P p (fun o => g o.1.1) hp).mp hCInt
  have hSumEq : (fun x => ∑ d : Bool, ∑ y : Bool, g x*p ((x,d),y)) =
      (fun x => g x*binaryCovariateMass p x) := by
    funext x
    simp only [Fintype.sum_bool,binaryCovariateMass,binaryTreatmentMass]
    ring
  have hGmInt : Integrable (fun x => g x*binaryCovariateMass p x) μX := by
    have h := hGi.integral_prod_left.integral_prod_left
    simpa only [integral_count,← hSumEq] using h
  have hNInt : Integrable
      (fun x => ∑ d : Bool, ∑ y : Bool, F ((x,d),y)*p ((x,d),y)) μX := by
    simpa only [integral_count] using hFi.integral_prod_left.integral_prod_left
  refine ⟨g,hg.measurable,hFactor,?_⟩
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hGmInt hNInt
  intro A hA _hfinite
  have hAσ : MeasurableSet[MeasurableSpace.comap
      (fun o : (X × Bool) × Bool => o.1.1) (inferInstance : MeasurableSpace X)]
      ((fun o => o.1.1) ⁻¹' A) := ⟨A,hA,rfl⟩
  have hCE := setIntegral_condExp hσ hF hAσ
  rw [hFactor] at hCE
  have hGSet := fixed_reference_covariate_set_integral μX P p
    (fun o => g o.1.1) hp hCInt A hA
  rw [hSumEq] at hGSet
  exact hGSet.symm.trans (hCE.trans
    (fixed_reference_covariate_set_integral μX P p F hp hF A hA))

/-- Fix [sigma-finite covariate reference](hyp:μX), [training observation law](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp), [binary treatment arm](hyp:d). Then [the actual arm regression equals the fixed-reference raw-density arm mean almost everywhere under P’s actual covariate law](goal).

The intrinsic arm regression agrees with the fixed-paper-reference density
ratio under the actual covariate law, without changing references in the target. -/
lemma actualArmRegression_eq_fixed_reference (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) P p) (d : Bool) :
    actualArmRegression P d =ᵐ[(covariateLaw P : Measure X)] binaryArmMean p d := by
  let FY : (X × Bool) × Bool → ℝ :=
    fun o => if o.1.2 = d then (if o.2 then (1 : ℝ) else 0) else 0
  let FD : (X × Bool) × Bool → ℝ := fun o => if o.1.2 = d then 1 else 0
  have hY : Integrable FY (P : Measure ((X × Bool) × Bool)) := by
    apply binary_bounded_integrable P FY
    · exact (measurable_of_countable (fun dy : Bool × Bool =>
        if dy.1 = d then (if dy.2 then (1 : ℝ) else 0) else 0)).comp
          (measurable_fst.snd.prodMk measurable_snd)
    · intro o; dsimp only [FY]; split_ifs <;> norm_num
  have hD : Integrable FD (P : Measure ((X × Bool) × Bool)) := by
    apply binary_bounded_integrable P FD
    · exact (measurable_of_countable (fun b : Bool => if b=d then (1 : ℝ) else 0)).comp
        measurable_fst.snd
    · intro o; dsimp only [FD]; split_ifs <;> norm_num
  obtain ⟨gY,hgY,hYfactor,hYsum⟩ := fixed_reference_conditional_factor μX P p FY hp hY
  obtain ⟨gD,hgD,hDfactor,hDsum⟩ := fixed_reference_conditional_factor μX P p FD hp hD
  have hPull : (fun o : (X × Bool) × Bool => actualArmRegression P d o.1.1) =
      (fun o => gY o.1.1/gD o.1.1) := by
    rw [← actualArmRegression_pullback P d]
    change (fun o => ((P : Measure ((X × Bool) × Bool))[FY |
      MeasurableSpace.comap (fun o => o.1.1) (inferInstance : MeasurableSpace X)]) o /
      ((P : Measure ((X × Bool) × Bool))[FD |
      MeasurableSpace.comap (fun o => o.1.1) (inferInstance : MeasurableSpace X)]) o) = _
    rw [hYfactor,hDfactor]
  have hRef : actualArmRegression P d =ᵐ[(covariateLaw P : Measure X)]
      (fun x => gY x/gD x) := by
    change ∀ᵐ x ∂(P : Measure ((X × Bool) × Bool)).map (fun o => o.1.1), _
    apply (ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable
      (measurableSet_eq_fun (actualArmRegression_measurable P d) (hgY.div hgD))).mpr
    exact Filter.Eventually.of_forall (congrFun hPull)
  have hCov := fixed_reference_covariate_represents μX P p hp
  have hAC : (covariateLaw P : Measure X) ≪ μX := by
    rw [← hCov.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hMarg := GeneralUpperBiasComponents.marginal_represents
    (μX.prod (Measure.count : Measure Bool)) (Measure.count : Measure Bool) P p hp
  have hPositive := GeneralUpperBiasComponents.marginal_density_positive μX
    (Measure.count : Measure Bool) (trainingMarginal P)
    (marginalDensity (Measure.count : Measure Bool) p) hMarg
  rw [PlmLawComponents.double_marginal] at hPositive
  simp only [PlmLawComponents.covariate_mass_formula] at hPositive
  filter_upwards [hRef,hYsum.filter_mono hAC.ae_le,hDsum.filter_mono hAC.ae_le,hPositive]
    with x hx hys hds hpos
  have hy : gY x = (∑ a : Bool, ∑ y : Bool, FY ((x,a),y)*p ((x,a),y)) /
      binaryCovariateMass p x := (eq_div_iff hpos.ne').mpr hys
  have hd : gD x = (∑ a : Bool, ∑ y : Bool, FD ((x,a),y)*p ((x,a),y)) /
      binaryCovariateMass p x := (eq_div_iff hpos.ne').mpr hds
  rw [hx,hy,hd,div_div_div_cancel_right₀ hpos.ne']
  cases d <;> simp [FY,FD,binaryArmMean,add_comm]

/-- Fix [sigma-finite covariate reference](hyp:μX), [training observation law](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp), [a target probability law dominated by the control-arm covariate measure and integrating the actual control regression](hyp:Q). Then [the intrinsic control functional equals the original AttFunctional under the same fixed reference μX](goal).

The legacy fixed-reference control functional agrees with the intrinsic one
on the actual target-support domain; representation is explicit, not a fallback. -/
lemma intrinsicAttFunctional_eq_legacy_fixed_reference (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) P p)
    (Q : {Q : ProbabilityMeasure X // AttControlTargetDomain P Q}) :
    intrinsicAttFunctional P Q = Definitions.AttFunctional μX P Q.val := by
  let : SigmaFinite (binaryReference μX) := by unfold binaryReference; infer_instance
  have hSelected := ApplicationDensityComponents.application_density_represents
    (binaryReference μX) (fun _ => True) P p hp
  apply integral_congr_ae
  exact (actualArmRegression_eq_fixed_reference μX P _ hSelected false).filter_mono
    (attControlTargetDomain_covariate_ac P Q.val Q.property).ae_le

/-- Fix [sigma-finite covariate reference](hyp:μX), [training observation law](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp), [strictly positive treated probability](hyp:hT), [control support and integrability for the normalized treated covariate law](hyp:hDomain). Then [the intrinsic ATT target equals the original AttTarget under the same fixed reference μX](goal). -/
lemma intrinsicAttTarget_eq_legacy_fixed_reference (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) P p)
    (hT : 0 < (P : Measure ((X × Bool) × Bool)) {o | o.1.2 = true})
    (hDomain : AttControlTargetDomain P (Definitions.AttCoupledModel P hT)) :
    intrinsicAttTarget P hT hDomain = Definitions.AttTarget μX P hT := by
  unfold intrinsicAttTarget Definitions.AttTarget
  rw [intrinsicAttFunctional_eq_legacy_fixed_reference μX P p hp]

/-- Fix [sigma-finite covariate reference](hyp:μX), [training observation law](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp), [strict positivity of the raw joint density almost everywhere](hyp:hPositive), [binary treatment arm](hyp:d). Then [strict positivity of the represented joint density almost everywhere implies that μX is absolutely continuous with respect to each chosen arm’s covariate measure](goal).

Positive represented joint density implies that the fixed reference charges
no control-arm null set. The positivity is supplied by existing local density
bounds, not added to the target definition. -/
lemma reference_ac_arm_of_positive_density (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) P p)
    (hPositive : ∀ᵐ o ∂binaryReference μX, 0 < p o) (d : Bool) :
    μX ≪ armCovariateMeasure P d := by
  have hAC : binaryReference μX ≪ (P : Measure ((X × Bool) × Bool)) := by
    rw [← hp.2.2]
    exact withDensity_absolutelyContinuous' hp.1.ennreal_ofReal.aemeasurable
      (hPositive.mono fun o ho => ne_of_gt (ENNReal.ofReal_pos.mpr ho))
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hNull
  have hCovMeas : Measurable (fun o : (X × Bool) × Bool => o.1.1) :=
    measurable_fst.comp measurable_fst
  have hPre : MeasurableSet ((fun o : (X × Bool) × Bool => o.1.1) ⁻¹' A) := hCovMeas hA
  have hZero : (P : Measure ((X × Bool) × Bool))
      (((fun o : (X × Bool) × Bool => o.1.1) ⁻¹' A) ∩ {o | o.1.2=d}) = 0 := by
    simpa only [armCovariateMeasure,Measure.map_apply hCovMeas hA,
      Measure.restrict_apply hPre] using hNull
  have hRefZero := hAC hZero
  have hAE := Measure.ae_ae_of_ae_prod
    (Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp hRefZero))
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hAE] with x hx
  have hd := Measure.ae_count_iff.mp hx d
  have hy := Measure.ae_count_iff.mp hd false
  simpa only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,and_true] using hy

/-- Fix [training observation law](hyp:P), [strictly positive treated probability](hyp:hT). Then [the normalized treated covariate law is absolutely continuous with respect to P’s actual full covariate law](goal).

The normalized treated covariate law is always dominated by the actual X
marginal. This uses restriction and normalization only. -/
lemma treated_covariate_ac_actual (P : ProbabilityMeasure ((X × Bool) × Bool))
    (hT : 0 < (P : Measure ((X × Bool) × Bool)) {o | o.1.2=true}) :
    (Definitions.AttCoupledModel P hT : Measure X) ≪ (covariateLaw P : Measure X) := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hNull
  have hCovMeas : Measurable (fun o : (X × Bool) × Bool => o.1.1) :=
    measurable_fst.comp measurable_fst
  have hPre : (P : Measure ((X × Bool) × Bool))
      ((fun o : (X × Bool) × Bool => o.1.1) ⁻¹' A) = 0 := by
    change ((P : Measure ((X × Bool) × Bool)).map (fun o => o.1.1)) A = 0 at hNull
    rwa [Measure.map_apply hCovMeas hA] at hNull
  have hRestrict : (P : Measure ((X × Bool) × Bool))
      (((fun o : (X × Bool) × Bool => o.1.1) ⁻¹' A) ∩ {o | o.1.2=true}) = 0 :=
    measure_mono_null Set.inter_subset_left hPre
  change ((treatedMeasure P).map (fun o : (X × Bool) × Bool => o.1.1)) A = 0
  rw [Measure.map_apply hCovMeas hA]
  simp only [treatedMeasure,Measure.smul_apply,
    Measure.restrict_apply (hCovMeas hA),hRestrict,smul_eq_mul,mul_zero]

/-- Fix [sigma-finite covariate reference](hyp:μX), [training observation law](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp), [local density lower bound](hyp:lo), [local density upper bound](hyp:hi), [strict positivity of the density lower bound](hyp:hlo), [the original density-box inequalities almost everywhere](hyp:hBox), [strictly positive treated probability](hyp:hT). Then [the original positive density box and positive treated mass put the normalized treated covariate law in the complete control-target domain](goal).

Existing positive local density bounds imply the complete intrinsic ATT
control-support and integrability domain. No support premise is added. -/
lemma att_domain_of_original_density_box (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) P p)
    (lo hi : ℝ) (hlo : 0 < lo)
    (hBox : ∀ᵐ o ∂binaryReference μX, lo ≤ p o ∧ p o ≤ hi)
    (hT : 0 < (P : Measure ((X × Bool) × Bool)) {o | o.1.2=true}) :
    AttControlTargetDomain P (Definitions.AttCoupledModel P hT) := by
  have hCov := fixed_reference_covariate_represents μX P p hp
  have hCovAC : (covariateLaw P : Measure X) ≪ μX := by
    rw [← hCov.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hPositive := hBox.mono fun o ho => hlo.trans_le ho.1
  exact attControlTargetDomain_of_support P (Definitions.AttCoupledModel P hT)
    ((treated_covariate_ac_actual P hT).trans (hCovAC.trans
      (reference_ac_arm_of_positive_density μX P p hp hPositive false)))

/-- Fix [sigma-finite covariate reference](hyp:μX), [the original raw-density regularity predicate](hyp:regular), [raw anchor density](hyp:phat), [local density-distance radius](hyp:r), [local density lower bound](hyp:lo), [local density upper bound](hyp:hi), [strict positivity of the density lower bound](hyp:hlo), [training observation law](hyp:P), [candidate membership in the original regular local density-box class](hyp:hP), [strictly positive treated probability](hyp:hT). Then [membership in the original local density-box law class and positive treated mass imply the complete control-target domain for the normalized treated covariate law](goal).

Every original local density-class candidate has the intrinsic ATT domain;
the raw representation is obtained from its existing membership witness. -/
lemma att_domain_of_original_candidate (μX : Measure X) [SigmaFinite μX]
    (regular : ((X × Bool) × Bool → ℝ) → Prop)
    (phat : (X × Bool) × Bool → ℝ) (r lo hi : ℝ) (hlo : 0 < lo)
    (P : ProbabilityMeasure ((X × Bool) × Bool))
    (hP : P ∈ applicationLawClass (binaryReference μX) regular phat r lo hi)
    (hT : 0 < (P : Measure ((X × Bool) × Bool)) {o | o.1.2=true}) :
    AttControlTargetDomain P (Definitions.AttCoupledModel P hT) := by
  obtain ⟨p,hp,_hRegular,_hDistance,hBox⟩ := hP
  exact att_domain_of_original_density_box μX P p hp lo hi hlo hBox hT

/-- Fix [sigma-finite covariate reference](hyp:μX), [the original raw-density regularity predicate](hyp:regular), [raw anchor density](hyp:phat), [local density-distance radius](hyp:r), [local density lower bound](hyp:lo), [local density upper bound](hyp:hi), [strict positivity of the density lower bound](hyp:hlo), [a law in the original regular local density-box class](hyp:P), [strictly positive treated probability](hyp:hT). Then [the source ATT target on the original local candidate law is the same intrinsic treated-mean-minus-control-regression target, using the original positive box to certify its control-support domain](goal).

The source ATT target is defined from intrinsic conditional control means
for every law in the existing local class, and equals the full old target under
the original fixed reference. The class membership is not strengthened. -/
-- @node: def:att-target
noncomputable def sourceAttTargetOnCandidate (μX : Measure X) [SigmaFinite μX]
    (regular : ((X × Bool) × Bool → ℝ) → Prop)
    (phat : (X × Bool) × Bool → ℝ) (r lo hi : ℝ) (hlo : 0 < lo)
    (P : {P : ProbabilityMeasure ((X × Bool) × Bool) //
      P ∈ applicationLawClass (binaryReference μX) regular phat r lo hi})
    (hT : 0 < (P.val : Measure ((X × Bool) × Bool)) {o | o.1.2=true}) : ℝ :=
  intrinsicAttTarget P.val hT
    (att_domain_of_original_candidate μX regular phat r lo hi hlo P.val P.property hT)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceAttTargetOnCandidate_value in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [sigma-finite covariate reference](hyp:μX), [the original raw-density regularity predicate](hyp:regular), [raw anchor density](hyp:phat), [local density-distance radius](hyp:r), [local density lower bound](hyp:lo), [local density upper bound](hyp:hi), [strict positivity of the density lower bound](hyp:hlo), [a law in the original regular local density-box class](hyp:P), [strictly positive treated probability](hyp:hT). Then [the source ATT target on this candidate has exactly the original AttTarget value at the same P and fixed reference](goal). -/
lemma sourceAttTargetOnCandidate_value (μX : Measure X) [SigmaFinite μX]
    (regular : ((X × Bool) × Bool → ℝ) → Prop)
    (phat : (X × Bool) × Bool → ℝ) (r lo hi : ℝ) (hlo : 0 < lo)
    (P : {P : ProbabilityMeasure ((X × Bool) × Bool) //
      P ∈ applicationLawClass (binaryReference μX) regular phat r lo hi})
    (hT : 0 < (P.val : Measure ((X × Bool) × Bool)) {o | o.1.2=true}) :
    sourceAttTargetOnCandidate μX regular phat r lo hi hlo P hT =
      Definitions.AttTarget μX P.val hT := by
  obtain ⟨p,hp,_hRegular,_hDistance,_hBox⟩ := P.property
  exact intrinsicAttTarget_eq_legacy_fixed_reference μX P.val p hp hT _

/-- Fix [sigma-finite covariate reference](hyp:μX), [training observation law](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp), [binary treatment arm](hyp:d), [strict positivity of the raw arm total mass almost everywhere](hyp:hMass). Then [positivity of the raw total arm mass μX-almost everywhere implies that μX is absolutely continuous with respect to that arm’s covariate measure](goal).

Positive arm mass, rather than positivity of each response cell, is enough
for support of the arm covariate measure. Deterministic responses are allowed. -/
lemma reference_ac_arm_of_positive_mass (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) P p) (d : Bool)
    (hMass : ∀ᵐ x ∂μX, 0 < p ((x,d),false)+p ((x,d),true)) :
    μX ≪ armCovariateMeasure P d := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hNull
  have hCovMeas : Measurable (fun o : (X × Bool) × Bool => o.1.1) :=
    measurable_fst.comp measurable_fst
  have hPre : MeasurableSet ((fun o : (X × Bool) × Bool => o.1.1) ⁻¹' A) := hCovMeas hA
  have hZero : (P : Measure ((X × Bool) × Bool))
      (((fun o : (X × Bool) × Bool => o.1.1) ⁻¹' A) ∩ {o | o.1.2=d}) = 0 := by
    simpa only [armCovariateMeasure,Measure.map_apply hCovMeas hA,
      Measure.restrict_apply hPre] using hNull
  have hWeighted := measure_eq_zero_iff_ae_notMem.mp hZero
  rw [← hp.2.2,ae_withDensity_iff hp.1.ennreal_ofReal] at hWeighted
  have hAE := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hWeighted)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hAE,hMass] with x hx hmass
  have hd := Measure.ae_count_iff.mp hx d
  by_cases h0 : 0 < p ((x,d),false)
  · have hf := Measure.ae_count_iff.mp hd false
    have hNot := hf (ne_of_gt (ENNReal.ofReal_pos.mpr h0))
    simpa only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,and_true] using hNot
  · have h1 : 0 < p ((x,d),true) := by linarith
    have ht := Measure.ae_count_iff.mp hd true
    have hNot := ht (ne_of_gt (ENNReal.ofReal_pos.mpr h1))
    simpa only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,and_true] using hNot

/-- Fix [the fixed covariate probability law](hyp:PX), [candidate propensity function](hyp:m), [candidate arm-regression functions](hyp:g), [measurability and unit-range validity of the Bernoulli nuisance pair](hyp:h), [strict propensity overlap almost everywhere under PX](hyp:hm), [binary treatment arm](hyp:d). Then [strict propensity overlap almost everywhere implies that PX is absolutely continuous with respect to the candidate law’s covariate measure in arm d](goal).

The canonical ATE law has support for each arm under strict propensity,
without a response-cell positivity premise. -/
lemma actual_binary_candidate_arm_support (PX : ProbabilityMeasure X)
    (m : X → ℝ) (g : Bool → X → ℝ) (h : IsAteNuisancePair m g)
    (hm : ∀ᵐ x ∂(PX : Measure X), 0 < m x ∧ m x < 1) (d : Bool) :
    (PX : Measure X) ≪ armCovariateMeasure (ateBinaryLaw PX m g h) d := by
  apply reference_ac_arm_of_positive_mass (PX : Measure X) (ateBinaryLaw PX m g h)
    (ateBinaryDensity m g) (by
      have hh := AteHellingerFoundations.binary_law_density PX m g h
      exact ⟨hh.1,Filter.Eventually.of_forall hh.2.1,hh.2.2⟩) d
  filter_upwards [hm] with x hx
  cases d <;> dsimp only [ateBinaryDensity] <;> simp only [Bool.false_eq_true,↓reduceIte]
  · have heq : (1-m x)*(1-g false x)+(1-m x)*g false x = 1-m x := by ring
    rw [heq]
    exact sub_pos.mpr hx.2
  · have heq : m x*(1-g true x)+m x*g true x = m x := by ring
    rw [heq]
    exact hx.1

/-- Fix [the fixed covariate probability law](hyp:PX), [candidate propensity function](hyp:m), [candidate arm-regression functions](hyp:g), [measurability and unit-range validity of the Bernoulli nuisance pair](hyp:h), [binary treatment arm](hyp:d). Then [the actual candidate arm regression is integrable under its prescribed full covariate law PX](goal). -/
lemma actual_binary_candidate_arm_integrable (PX : ProbabilityMeasure X)
    (m : X → ℝ) (g : Bool → X → ℝ) (h : IsAteNuisancePair m g) (d : Bool) :
    Integrable (actualArmRegression (ateBinaryLaw PX m g h) d) (PX : Measure X) := by
  have hRange := actualArmRegression_range (ateBinaryLaw PX m g h) d
  rw [actual_binary_candidate_covariate PX m g h] at hRange
  apply (integrable_const (1 : ℝ)).mono'
    (actualArmRegression_measurable (ateBinaryLaw PX m g h) d).aestronglyMeasurable
  filter_upwards [hRange] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2

/-- Fix [covariate dimension](hyp:K), [the fixed covariate probability law](hyp:PX), [candidate propensity function](hyp:m), [candidate arm-regression functions](hyp:g), [measurability and unit-range validity of the Bernoulli nuisance pair](hyp:h), [strict propensity overlap almost everywhere under PX](hyp:hm). Then [the original Bernoulli candidate is equipped with its exact PX marginal, domination of PX by both arm covariate measures, and integrability of both actual arm regressions](goal).

The actual Bernoulli candidate supplies the full source target carrier from
its existing strict-propensity certificate; no target equality is assumed. -/
noncomputable def uniformAteCandidate (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (m : AteCube K → ℝ) (g : Bool → AteCube K → ℝ) (h : IsAteNuisancePair m g)
    (hm : ∀ᵐ x ∂(PX : Measure (AteCube K)), 0 < m x ∧ m x < 1) :
    {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) //
      covariateLaw P = PX ∧
      (∀ d, (PX : Measure (AteCube K)) ≪ armCovariateMeasure P d) ∧
      ∀ d, Integrable (actualArmRegression P d) (PX : Measure (AteCube K))} :=
  ⟨ateBinaryLaw PX m g h,actual_binary_candidate_covariate PX m g h,
    actual_binary_candidate_arm_support PX m g h hm,
    actual_binary_candidate_arm_integrable PX m g h⟩

/-- Fix [covariate dimension](hyp:K), [the fixed covariate probability law](hyp:PX), [the identity of PX with the uniform cube reference](hyp:hU), [candidate propensity function](hyp:m), [candidate arm-regression functions](hyp:g), [measurability and unit-range validity of the Bernoulli nuisance pair](hyp:h), [strict propensity overlap almost everywhere under PX](hyp:hm). Then [the intrinsic target of the actual Bernoulli candidate equals the original prescribed-arm-contrast ATE target](goal). -/
lemma intrinsicAteAlternativeTarget_candidate_value (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (m : AteCube K → ℝ) (g : Bool → AteCube K → ℝ) (h : IsAteNuisancePair m g)
    (hm : ∀ᵐ x ∂(PX : Measure (AteCube K)), 0 < m x ∧ m x < 1) :
    intrinsicAteAlternativeTarget K PX hU (uniformAteCandidate K PX m g h hm) =
      Definitions.AteAlternativeTarget PX g := actual_binary_candidate_target PX m g h hm

/-- Fix [covariate dimension](hyp:K), [the fixed covariate probability law](hyp:PX), [the original raw-density regularity predicate](hyp:regular), [raw anchor density](hyp:phat), [local density-distance radius](hyp:r), [local density lower bound](hyp:lo), [local density upper bound](hyp:hi), [strict positivity of the density lower bound](hyp:hlo), [a law in the original regular local density box with covariate marginal exactly PX](hyp:P). Then [the unchanged local candidate law is equipped with its exact PX marginal, both arm-support domination conditions and both actual arm-regression integrability conditions](goal).

A positive local represented law with the source uniform covariate marginal
supplies the intrinsic ATE carrier. The original local class is not narrowed. -/
noncomputable def uniformAteCandidateFromLocalLaw (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (regular : ((AteCube K × Bool) × Bool → ℝ) → Prop)
    (phat : (AteCube K × Bool) × Bool → ℝ) (r lo hi : ℝ) (hlo : 0 < lo)
    (P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) //
      P ∈ applicationLawClass (binaryReference (PX : Measure (AteCube K))) regular phat r lo hi ∧
      covariateLaw P = PX}) :
    {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) //
      covariateLaw P = PX ∧
      (∀ d, (PX : Measure (AteCube K)) ≪ armCovariateMeasure P d) ∧
      ∀ d, Integrable (actualArmRegression P d) (PX : Measure (AteCube K))} := by
  refine ⟨P.val,P.property.2,?_,?_⟩
  · intro d
    obtain ⟨p,hp,_hReg,_hDist,hBox⟩ := P.property.1
    have hPos := hBox.mono fun o ho => hlo.trans_le ho.1
    exact reference_ac_arm_of_positive_density (PX : Measure (AteCube K)) P.val p hp hPos d
  · intro d
    have hRange := actualArmRegression_range P.val d
    rw [P.property.2] at hRange
    apply (integrable_const (1 : ℝ)).mono'
      (actualArmRegression_measurable P.val d).aestronglyMeasurable
    filter_upwards [hRange] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2

-- keep: Currently unused saved-checkpoint/API compatibility endpoint intrinsicAteAlternativeTarget_local_value in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [covariate dimension](hyp:K), [the fixed covariate probability law](hyp:PX), [the identity of PX with the uniform cube reference](hyp:hU), [the original raw-density regularity predicate](hyp:regular), [raw anchor density](hyp:phat), [local density-distance radius](hyp:r), [local density lower bound](hyp:lo), [local density upper bound](hyp:hi), [strict positivity of the density lower bound](hyp:hlo), [a law in the original regular local density box with covariate marginal exactly PX](hyp:P), [raw joint density](hyp:p), [representation of P by p under the designated product reference](hyp:hp). Then [the intrinsic ATE target of the unchanged local candidate equals the original ATE target computed from its represented raw-density arm means](goal).

The example-law target uses the actual regressions of the same represented
candidate. The supplied g is not an unrestricted parameter at an unobserved arm. -/
lemma intrinsicAteAlternativeTarget_local_value (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (regular : ((AteCube K × Bool) × Bool → ℝ) → Prop)
    (phat : (AteCube K × Bool) × Bool → ℝ) (r lo hi : ℝ) (hlo : 0 < lo)
    (P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) //
      P ∈ applicationLawClass (binaryReference (PX : Measure (AteCube K))) regular phat r lo hi ∧
      covariateLaw P = PX})
    (p : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P.val p) :
    intrinsicAteAlternativeTarget K PX hU
      (uniformAteCandidateFromLocalLaw K PX regular phat r lo hi hlo P) =
        Definitions.AteAlternativeTarget PX (binaryArmMean p) := by
  apply integral_congr_ae
  exact (actualArmRegression_eq_density PX P.val p hp P.property.2 true).sub
    (actualArmRegression_eq_density PX P.val p hp P.property.2 false)

/-- Fix [the fixed covariate probability law](hyp:PX), [candidate propensity function](hyp:m), [candidate arm-regression functions](hyp:g), [local density lower bound](hyp:lo), [strict positivity of the density lower bound](hyp:hlo), [the original density-box inequalities almost everywhere](hyp:hBox). Then [a common positive lower bound on all raw binary cells forces the propensity to lie strictly between zero and one PX-almost everywhere](goal).

Positive local cells force strict treatment probabilities in a constructed
Bernoulli candidate. Outcome degeneracy outside this local-law case is not removed
from the standalone pair-indexed experiment. -/
lemma strict_propensity_from_local_binary_box (PX : ProbabilityMeasure X)
    (m : X → ℝ) (g : Bool → X → ℝ) (lo : ℝ) (hlo : 0 < lo)
    (hBox : ∀ᵐ o ∂binaryReference (PX : Measure X),
      lo ≤ ateBinaryDensity m g o) :
    ∀ᵐ x ∂(PX : Measure X), 0 < m x ∧ m x < 1 := by
  have hFib := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hBox)
  filter_upwards [hFib] with x hx
  have hD0 := Measure.ae_count_iff.mp hx false
  have hD1 := Measure.ae_count_iff.mp hx true
  have h00 := Measure.ae_count_iff.mp hD0 false
  have h01 := Measure.ae_count_iff.mp hD0 true
  have h10 := Measure.ae_count_iff.mp hD1 false
  have h11 := Measure.ae_count_iff.mp hD1 true
  simp only [ateBinaryDensity,Bool.false_eq_true,↓reduceIte] at h00 h01 h10 h11
  have hFalse : (1-m x)*(1-g false x)+(1-m x)*g false x = 1-m x := by ring
  have hTrue : m x*(1-g true x)+m x*g true x = m x := by ring
  constructor <;> linarith

-- keep: Currently unused saved-checkpoint/API compatibility endpoint intrinsicAteAlternativeTarget_candidate_from_box in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [covariate dimension](hyp:K), [the fixed covariate probability law](hyp:PX), [the identity of PX with the uniform cube reference](hyp:hU), [candidate propensity function](hyp:m), [candidate arm-regression functions](hyp:g), [measurability and unit-range validity of the Bernoulli nuisance pair](hyp:h), [local density lower bound](hyp:lo), [strict positivity of the density lower bound](hyp:hlo), [the original density-box inequalities almost everywhere](hyp:hBox). Then [the intrinsic target of the Bernoulli candidate certified by its original positive cell box equals the original prescribed-arm ATE target](goal).

For the actual example-law Bernoulli candidate, the original local density
box derives overlap and therefore the old target formula equals its law target. -/
lemma intrinsicAteAlternativeTarget_candidate_from_box (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (m : AteCube K → ℝ) (g : Bool → AteCube K → ℝ) (h : IsAteNuisancePair m g)
    (lo : ℝ) (hlo : 0 < lo)
    (hBox : ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)), lo ≤ ateBinaryDensity m g o) :
    intrinsicAteAlternativeTarget K PX hU
      (uniformAteCandidate K PX m g h
        (strict_propensity_from_local_binary_box PX m g lo hlo hBox)) =
      Definitions.AteAlternativeTarget PX g :=
  intrinsicAteAlternativeTarget_candidate_value K PX hU m g h _

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceAteAlternativeTargetOnCandidate in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [covariate dimension](hyp:K), [the fixed covariate probability law](hyp:PX), [the identity of PX with the uniform cube reference](hyp:hU), [the original raw-density regularity predicate](hyp:regular), [raw anchor density](hyp:phat), [local density-distance radius](hyp:r), [local density lower bound](hyp:lo), [local density upper bound](hyp:hi), [strict positivity of the density lower bound](hyp:hlo), [a law in the original regular local density box with covariate marginal exactly PX](hyp:P). Then [the source candidate ATE target is the intrinsic treated-minus-control regression contrast of the unchanged local law with the prescribed uniform covariate marginal](goal).

The source-facing ATE example target has the existing actual local law and
uniform marginal as its carrier. The broader pair-indexed minimax factory is
preserved separately and is not redefined by this source wrapper. -/
noncomputable def sourceAteAlternativeTargetOnCandidate (K : ℕ)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (regular : ((AteCube K × Bool) × Bool → ℝ) → Prop)
    (phat : (AteCube K × Bool) × Bool → ℝ) (r lo hi : ℝ) (hlo : 0 < lo)
    (P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) //
      P ∈ applicationLawClass (binaryReference (PX : Measure (AteCube K))) regular phat r lo hi ∧
      covariateLaw P = PX}) : ℝ :=
  intrinsicAteAlternativeTarget K PX hU
    (uniformAteCandidateFromLocalLaw K PX regular phat r lo hi hlo P)

/-- Fix [sigma-finite covariate reference](hyp:μX), [the original raw-density regularity predicate](hyp:regular), [raw anchor density](hyp:phat), [local density-distance radius](hyp:r), [local density lower bound](hyp:lo), [local density upper bound](hyp:hi), [strict positivity of the density lower bound](hyp:hlo), [a law in the original regular local density-box class](hyp:P), [strictly positive treated probability](hyp:hT). Then [the source control functional averages the actual control regression under the normalized treated covariate law, with its domain derived from the original positive local density box](goal).

The source ATT control functional uses the same normalized treated target
law as its ATT target, and its support and integrability follow from the original
candidate's positive local density box. -/
noncomputable def sourceAttFunctionalOnCandidate (μX : Measure X) [SigmaFinite μX]
    (regular : ((X × Bool) × Bool → ℝ) → Prop)
    (phat : (X × Bool) × Bool → ℝ) (r lo hi : ℝ) (hlo : 0 < lo)
    (P : {P : ProbabilityMeasure ((X × Bool) × Bool) //
      P ∈ applicationLawClass (binaryReference μX) regular phat r lo hi})
    (hT : 0 < (P.val : Measure ((X × Bool) × Bool)) {o | o.1.2=true}) : ℝ :=
  intrinsicAttFunctional P.val ⟨Definitions.AttCoupledModel P.val hT,
    att_domain_of_original_candidate μX regular phat r lo hi hlo P.val P.property hT⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceAttFunctionalOnCandidate_value in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [sigma-finite covariate reference](hyp:μX), [the original raw-density regularity predicate](hyp:regular), [raw anchor density](hyp:phat), [local density-distance radius](hyp:r), [local density lower bound](hyp:lo), [local density upper bound](hyp:hi), [strict positivity of the density lower bound](hyp:hlo), [a law in the original regular local density-box class](hyp:P), [strictly positive treated probability](hyp:hT). Then [the source control functional has exactly the original AttFunctional value under the fixed reference and the same normalized treated covariate law](goal). -/
lemma sourceAttFunctionalOnCandidate_value (μX : Measure X) [SigmaFinite μX]
    (regular : ((X × Bool) × Bool → ℝ) → Prop)
    (phat : (X × Bool) × Bool → ℝ) (r lo hi : ℝ) (hlo : 0 < lo)
    (P : {P : ProbabilityMeasure ((X × Bool) × Bool) //
      P ∈ applicationLawClass (binaryReference μX) regular phat r lo hi})
    (hT : 0 < (P.val : Measure ((X × Bool) × Bool)) {o | o.1.2=true}) :
    sourceAttFunctionalOnCandidate μX regular phat r lo hi hlo P hT =
      Definitions.AttFunctional μX P.val (Definitions.AttCoupledModel P.val hT) := by
  obtain ⟨p,hp,_hRegular,_hDistance,_hBox⟩ := P.property
  exact intrinsicAttFunctional_eq_legacy_fixed_reference μX P.val p hp _

/-- Fix [sigma-finite covariate reference](hyp:μX), [a fixed-reference represented training law and a target law dominated by its control-arm covariate measure](hyp:data). Then [the source two-law control functional is the target-law integral of the actual training-law control regression, retaining Q free on its genuine control-support domain](goal).

The two-law control functional keeps Q free on its genuine regression-support
domain. Domination of P under the fixed reference and control support of Q are
intrinsic domain data; integrability is derived, and no old target equality is a premise. -/
-- @node: def:att-functional
noncomputable def sourceAttFunctionalOnSupportedPair (μX : Measure X) [SigmaFinite μX]
    (data : {PQ : ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure X //
      (∃ p : (X × Bool) × Bool → ℝ, RepresentsDensity (binaryReference μX) PQ.1 p) ∧
      (PQ.2 : Measure X) ≪ armCovariateMeasure PQ.1 false}) : ℝ :=
  intrinsicAttFunctional data.val.1 ⟨data.val.2,
    attControlTargetDomain_of_support data.val.1 data.val.2 data.property.2⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceAttFunctionalOnSupportedPair_value in TargetDomainSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [sigma-finite covariate reference](hyp:μX), [a fixed-reference represented training law and a target law dominated by its control-arm covariate measure](hyp:data). Then [the source supported-pair control functional equals the original AttFunctional under the same fixed reference and the same training and target laws](goal). -/
lemma sourceAttFunctionalOnSupportedPair_value (μX : Measure X) [SigmaFinite μX]
    (data : {PQ : ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure X //
      (∃ p : (X × Bool) × Bool → ℝ, RepresentsDensity (binaryReference μX) PQ.1 p) ∧
      (PQ.2 : Measure X) ≪ armCovariateMeasure PQ.1 false}) :
    sourceAttFunctionalOnSupportedPair μX data =
      Definitions.AttFunctional μX data.val.1 data.val.2 := by
  obtain ⟨p,hp⟩ := data.property.1
  exact intrinsicAttFunctional_eq_legacy_fixed_reference μX data.val.1 p hp _

end Papers.GeneralFunctional.TargetDomainSourceRepairs

end TargetPacketPart4

