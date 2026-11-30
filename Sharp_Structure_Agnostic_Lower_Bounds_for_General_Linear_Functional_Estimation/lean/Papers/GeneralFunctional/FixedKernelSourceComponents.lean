module
public import Papers.GeneralFunctional.LawMixedBias
public import Papers.GeneralFunctional.LawMain
public import Papers.GeneralFunctional.RieszMomentComponents
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
public import Papers.GeneralFunctional.UpperQuantileComponents
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Fixed conditional-kernel source contracts

The shared-kernel predicates and score means are exposed so downstream module
proofs can unfold their original conjunctions and conditional-integral formulas.
-/

@[expose] public section

-- BEGIN formalization/checks/conditional_family_source_repair/ConditionalFamilySourceDraft.lean
section MinimalGenericPart1

/-!
Not a canonical source binding.
Author approved one shared conditional kernel (receipt 20261030).
Kernel moments use finite FIBRE integrals only. Global score L1 is optional
for the legacy ordinary condExp bridge, not a prerequisite of the kernel moment.
No all-competitor unconditional L1 neighborhood is required here.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.ConditionalFamilySourceDraft
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]



/-- [One fixed probability kernel disintegrates the actual training law over its covariate marginal. The same kernel is used for every score argument and measurable fitted substitution.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ). -/
def ConditionalKernelOf (P : ProbabilityMeasure (Z × W))
    (κ : Kernel Z W) : Prop :=
  IsMarkovKernel κ ∧
    (trainingMarginal P : Measure Z).compProd κ = (P : Measure (Z × W))

/-- [The conditional score mean is the integral of the score at the scalar argument against that fixed conditional distribution.](goal) Use [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the retained covariate](hyp:z), [the local path radius](hyp:a). -/
noncomputable def kernelScoreMean (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (z : Z) (a : ℝ) : ℝ :=
  ∫ w, ρ (z,w) a ∂κ z

/-- [On one covariate set of full marginal measure, every argument in the specified local domain has an integrable conditional score section and the chosen mean equals its integral against the same kernel. Global score integrability is not required.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the auxiliary bound](hyp:A), [the chosen conditional score family](hyp:mean). -/
def SharedKernelScoreFamily (P : ProbabilityMeasure (Z × W))
    (κ : Kernel Z W) (ρ : Z × W → ℝ → ℝ)
    (A : Z → Set ℝ) (mean : Z → ℝ → ℝ) : Prop :=
  ConditionalKernelOf P κ ∧
  ∀ᵐ z ∂(trainingMarginal P : Measure Z), ∀ a ∈ A z,
    Integrable (fun w => ρ (z,w) a) (κ z) ∧
      mean z a = kernelScoreMean κ ρ z a

/-- [The actual conditional score sections at the true nuisance are integrable and have zero mean almost everywhere under the covariate marginal. Unconditional absolute score integrability is not imposed.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ). -/
-- @node: ass:pin-104
def KernelScoreMoment (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ) : Prop :=
  ConditionalKernelOf P κ ∧
  ∀ᵐ z ∂(trainingMarginal P : Measure Z),
    Integrable (fun w => ρ (z,w) (γ z)) (κ z) ∧
    kernelScoreMean κ ρ z (γ z) = 0


/-- [The same well-defined conditional score family obeys the simultaneous Lipschitz bound on the closed interval between the true and fitted nuisance values, on one marginal full-measure set.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the chosen conditional score family](hyp:mean), [the conditional-mean Lipschitz constant](hyp:C). -/
def SharedKernelUpperLipschitz (P : ProbabilityMeasure (Z × W))
    (κ : Kernel Z W) (ρ : Z × W → ℝ → ℝ)
    (γ γhat : Z → ℝ) (mean : Z → ℝ → ℝ) (C : ℝ) : Prop :=
  SharedKernelScoreFamily P κ ρ (fun z => Set.uIcc (γ z) (γhat z)) mean ∧
  0 ≤ C ∧ ∀ᵐ z ∂(trainingMarginal P : Measure Z),
    ∀ a ∈ Set.uIcc (γ z) (γhat z), ∀ b ∈ Set.uIcc (γ z) (γhat z),
      |mean z a - mean z b| ≤ C * |a-b|

/-- [The fixed conditional score family has finite integrable sections on a local shift interval, has the stated derivative at zero and that derivative is nonzero almost everywhere. The shift radius may depend on the covariate; global true-score integrability is not required.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the conditional-score derivative](hyp:νρ). -/
def SharedKernelDerivativeDomain (P : ProbabilityMeasure (Z × W))
    (κ : Kernel Z W) (ρ : Z × W → ℝ → ℝ)
    (γ νρ : Z → ℝ) : Prop :=
  ConditionalKernelOf P κ ∧
  ∀ᵐ z ∂(trainingMarginal P : Measure Z),
    (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Set.Ioo (-δ) δ,
      Integrable (fun w => ρ (z,w) (γ z+a)) (κ z)) ∧
    HasDerivAt (fun a => kernelScoreMean κ ρ z (γ z+a)) (νρ z) 0 ∧
    νρ z ≠ 0




end Papers.GeneralFunctional.ConditionalFamilySourceDraft


end MinimalGenericPart1
-- END formalization/checks/conditional_family_source_repair/ConditionalFamilySourceDraft.lean

-- BEGIN formalization/checks/conditional_family_source_repair/KernelUpperBiasDraft.lean
section MinimalGenericPart2

/-! analytic upper bridge. Reuses existing bias proof after
replacing true-score ordinary-condExp subtraction by an ACTUAL integrable
kernel remainder. No true-score globalL1 and no all-competitor scoreL1. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.ConditionalFamilySourceDraft
open GeneralUpperBiasComponents
/-- [The population bias is bounded by the product of the two nuisance errors plus the bounded-weight expected absolute remainder. The remainder identity uses the actual fitted-score conditional expectation and does not require a globally integrable true score.](goal) Use [the reference spaces](hyp:Z,W), [the reference measures](hyp:μZ,μW), [the nuisance error radii](hyp:εd,εa), [the training probability law](hyp:P), [the training density presentation](hyp:p), [the actual fitted observation score](hyp:score1), [the actual conditional remainder mean](hyp:remainder), [the training density representation](hyp:hp), [the score-derivative version](hyp:a), [the representer version](hyp:nu), [the raw signed-density direction](hyp:d), [the fitted auxiliary version](hyp:ahat), [the bounded auxiliary version](hyp:w), [the auxiliary bound](hyp:A), [the conditional-mean Lipschitz constant](hyp:C), [the nonnegative auxiliary bound](hyp:_hA), [the nonnegative Lipschitz constant](hyp:hC), [measurability of the fitted weight](hyp:hHat), [measurability of the actual bounded weight](hyp:hw), [the fitted-weight absolute bound](hyp:hHatB), [the actual-weight absolute bound](hyp:hwB), [integrability of the actual fitted score](hyp:h1), [integrability of the conditional remainder mean](hyp:hRInt), [the conditional remainder identity](hyp:hRValue), [the weighted derivative cancellation identity](hyp:hRelation), [the actual fitted conditional-mean bound](hyp:hMeanB), [the representer’s square integrability](hyp:hNu), [the nuisance-difference square integrability](hyp:hD), [the auxiliary-difference square integrability](hyp:hErr), [the regression error-norm bound](hyp:hDB), [the auxiliary error-norm bound](hyp:hErrB). -/
lemma conditional_bias_from_kernel_remainder {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p score1 remainder : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (a nu d ahat w : Z → ℝ) (A C : ℝ)
    (_hA : 0 ≤ A) (hC : 0 ≤ C) (hHat : Measurable ahat) (hw : Measurable w)
    (hHatB : ∀ z, |ahat z| ≤ A) (hwB : ∀ z, |w z| ≤ A)
    (h1 : Integrable score1 (P : Measure (Z × W)))
    (hRInt : Integrable remainder (P : Measure (Z × W)))
    (hRValue : ∀ᵐ o ∂(P : Measure (Z × W)), remainder o =
      ((P : Measure (Z × W))[score1 | MeasurableSpace.comap Prod.fst
        (inferInstance : MeasurableSpace Z)]) o - a o.1*d o.1)
    (hRelation : ∀ᵐ z ∂(trainingMarginal P : Measure Z), w z*a z*d z = -nu z*d z)
    (hMeanB : ∀ᵐ o ∂(P : Measure (Z × W)),
      |((P : Measure (Z × W))[score1 | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) o| ≤ C*|d o.1|)
    (hNu : MemLp nu 2 (trainingMarginal P : Measure Z)) (hD : MemLp d 2 (trainingMarginal P : Measure Z))
    (hErr : MemLp (fun z => ahat z-w z) 2 (trainingMarginal P : Measure Z))
    (εd εa : ℝ≥0) (hDB : eLpNorm d 2 (trainingMarginal P : Measure Z) ≤ (εd : ℝ≥0∞))
    (hErrB : eLpNorm (fun z => ahat z-w z) 2 (trainingMarginal P : Measure Z) ≤ (εa : ℝ≥0∞)) :
    |(∫ z, nu z*d z ∂(trainingMarginal P : Measure Z))+(∫ o, ahat o.1*score1 o ∂(P : Measure (Z × W)))| ≤
      C*(εa : ℝ)*(εd : ℝ)+A*(∫ o, |remainder o| ∂(P : Measure (Z × W))) := by
  have _represented_joint := hp
  let μ := (P : Measure (Z × W))
  let U := fun o : Z × W => a o.1*d o.1
  let σ := MeasurableSpace.comap (Prod.fst : Z × W → Z) (inferInstance : MeasurableSpace Z)
  let FC := μ[score1 | σ]
  let RC := remainder
  have hNuInt : Integrable (fun z => nu z*d z) (trainingMarginal P : Measure Z) := hNu.integrable_mul hD
  have hNuJoint : Integrable (fun o : Z × W => nu o.1*d o.1) μ := hNuInt.comp_measurable measurable_fst
  have hNuMap : (∫ o, nu o.1*d o.1 ∂μ) = ∫ z, nu z*d z ∂(trainingMarginal P : Measure Z) :=
    (integral_map measurable_fst.aemeasurable hNuInt.aestronglyMeasurable).symm
  have hFCInt : Integrable FC μ := integrable_condExp
  have hRCInt : Integrable RC μ := hRInt
  have hHatFC : Integrable (fun o : Z × W => ahat o.1*FC o) μ := hFCInt.bdd_mul
    (hHat.comp measurable_fst).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun o => by simpa only [Real.norm_eq_abs] using hHatB o.1))
  have hWRC : Integrable (fun o : Z × W => w o.1*RC o) μ := hRCInt.bdd_mul
    (hw.comp measurable_fst).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun o => by simpa only [Real.norm_eq_abs] using hwB o.1))
  have hErrBound (z : Z) : |ahat z-w z| ≤ 2*A :=
    (abs_sub _ _).trans ((add_le_add (hHatB z) (hwB z)).trans_eq (by ring))
  have hErrFC : Integrable (fun o : Z × W => (ahat o.1-w o.1)*FC o) μ := hFCInt.bdd_mul
    ((hHat.sub hw).comp measurable_fst).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun o => by simpa only [Real.norm_eq_abs] using hErrBound o.1))
  have hRelP : ∀ᵐ o ∂μ, w o.1*a o.1*d o.1 = -nu o.1*d o.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hRelation
  have hFactor : (∫ o, ahat o.1*score1 o ∂μ) = ∫ o, ahat o.1*FC o ∂μ :=
    bounded_covariate_integral_condExp P score1 ahat A h1 hHat hHatB
  have hRewrite : (∫ z, nu z*d z ∂(trainingMarginal P : Measure Z))+(∫ o, ahat o.1*score1 o ∂μ) =
      (∫ o, (ahat o.1-w o.1)*FC o ∂μ)+(∫ o, w o.1*RC o ∂μ) := by
    rw [← hNuMap,hFactor]
    calc
      _ = ∫ o, nu o.1*d o.1+ahat o.1*FC o ∂μ := (integral_add hNuJoint hHatFC).symm
      _ = ∫ o, (ahat o.1-w o.1)*FC o+w o.1*RC o ∂μ := by
        apply integral_congr_ae
        filter_upwards [hRelP,hRValue] with o ho hr
        change nu o.1*d o.1+ahat o.1*FC o =
          (ahat o.1-w o.1)*FC o+w o.1*remainder o
        rw [hr]
        change nu o.1*d o.1+ahat o.1*FC o =
          (ahat o.1-w o.1)*FC o+w o.1*(FC o-a o.1*d o.1)
        nlinarith [ho]
      _ = _ := integral_add hErrFC hWRC
  have hProd : Integrable (fun z => |(ahat z-w z)*d z|) (trainingMarginal P : Measure Z) :=
    (hErr.integrable_mul hD).norm
  have hProdJoint : Integrable (fun o : Z × W => |(ahat o.1-w o.1)*d o.1|) μ := hProd.comp_measurable measurable_fst
  have hProdMap : (∫ o, |(ahat o.1-w o.1)*d o.1| ∂μ) =
      ∫ z, |(ahat z-w z)*d z| ∂(trainingMarginal P : Measure Z) :=
    (integral_map measurable_fst.aemeasurable hProd.aestronglyMeasurable).symm
  have hCS := AteUpperComponents.integral_abs_mul_le_errors (trainingMarginal P : Measure Z)
    (fun z => ahat z-w z) d εa εd hErr.aestronglyMeasurable hD.aestronglyMeasurable hErrB hDB
  have hMixed : |∫ o, (ahat o.1-w o.1)*FC o ∂μ| ≤ C*(εa : ℝ)*(εd : ℝ) := by
    apply abs_integral_le_integral_abs.trans
    have hDom : ∀ᵐ o ∂μ, |(ahat o.1-w o.1)*FC o| ≤ C*|(ahat o.1-w o.1)*d o.1| := by
      filter_upwards [hMeanB] with o ho
      rw [abs_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left ho (abs_nonneg _)).trans_eq (by ring)
    have hh := integral_mono_ae hErrFC.norm (hProdJoint.const_mul C) hDom
    rw [integral_const_mul,hProdMap] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hCS hC).trans_eq (by ring))
  have hRBound : |∫ o, w o.1*RC o ∂μ| ≤ A*(∫ o, |RC o| ∂μ) := by
    apply abs_integral_le_integral_abs.trans
    have hDom : ∀ᵐ o ∂μ, |w o.1*RC o| ≤ A*|RC o| := Filter.Eventually.of_forall (fun o => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hwB o.1) (abs_nonneg _))
    exact (integral_mono_ae hWRC.norm (hRCInt.norm.const_mul A) hDom).trans_eq (integral_const_mul _ _)
  rw [hRewrite]
  exact (abs_add_le _ _).trans (add_le_add hMixed hRBound)
set_option maxHeartbeats 1000000

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- [The conditional Taylor remainder is the integral of the fitted-minus-true score difference minus its derivative linearization against the same conditional distribution.](goal) Use [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the score-derivative version](hyp:a), [the retained covariate](hyp:z). -/
noncomputable def kernelRemainder (κ : Kernel Z W) (ρ : Z × W → ℝ → ℝ)
    (γ γhat a : Z → ℝ) (z : Z) : ℝ :=
  ∫ w, ρ (z,w) (γhat z) - ρ (z,w) (γ z) - a z * (γhat z-γ z) ∂κ z

/-- [The zero true conditional score mean identifies the conditional remainder with the fitted conditional score mean minus its linearization, almost everywhere under the actual covariate marginal.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the score-derivative version](hyp:a), [the finite-fibre zero kernel score moment](hyp:hMoment), [fitted-score conditional integrability](hyp:hFit). -/
lemma kernel_remainder_identity
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ γhat a : Z → ℝ)
    (hMoment : KernelScoreMoment P κ ρ γ)
    (hFit : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      Integrable (fun w => ρ (z,w) (γhat z)) (κ z)) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      kernelRemainder κ ρ γ γhat a z =
        kernelScoreMean κ ρ z (γhat z) - a z*(γhat z-γ z) := by
  let : IsMarkovKernel κ := hMoment.1.1
  filter_upwards [hMoment.2,hFit] with z hM hF
  have hConst : Integrable (fun _w : W => a z*(γhat z-γ z)) (κ z) := integrable_const _
  have hSub := integral_sub (hF.sub hM.1) hConst
  have hDiff := integral_sub hF hM.1
  simp only [Pi.sub_apply] at hSub hDiff
  have hZero : (∫ w, ρ (z,w) (γ z) ∂κ z) = 0 := hM.2
  unfold kernelRemainder kernelScoreMean
  rw [hSub,hDiff,hZero,sub_zero]
  simp





/-- [Every admissible square-integrable comparison within the stated radius has integrable conditional remainder sections and an integrable conditional remainder mean whose expected absolute value is bounded by the constant times squared nuisance error. This is a conditional domain, not unconditional integrability of every comparison score.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the score-derivative version](hyp:a), [the nuisance function domain](hyp:domain), [the quadratic remainder bound](hyp:C2), [the conditional remainder radius](hyp:r2). -/
def KernelScoreSecondOrderRemainder
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ a : Z → ℝ)
    (domain : Set (Z → ℝ)) (C2 r2 : ℝ) : Prop :=
  0 ≤ C2 ∧ 0 < r2 ∧ ∀ g ∈ domain,
    MemLp g 2 (trainingMarginal P : Measure Z) →
    l2Error (trainingMarginal P : Measure Z) g γ ≤ ENNReal.ofReal r2 →
    (∀ᵐ z ∂(trainingMarginal P : Measure Z),
      Integrable (fun w => ρ (z,w) (g z)-ρ (z,w) (γ z)-a z*(g z-γ z)) (κ z)) ∧
    Integrable (kernelRemainder κ ρ γ g a) (trainingMarginal P : Measure Z) ∧
    (∫ z, |kernelRemainder κ ρ γ g a z| ∂(trainingMarginal P : Measure Z)) ≤
      C2 * (l2Error (trainingMarginal P : Measure Z) g γ).toReal ^ 2

/-- [The universal local remainder condition supplies the fitted comparison’s integrability and quadratic error bound at the permitted error radius.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the score-derivative version](hyp:a), [the nuisance function domain](hyp:domain), [the quadratic remainder bound](hyp:C2), [the conditional remainder radius](hyp:r2), [the regression error radius](hyp:εd), [the universal local remainder condition](hyp:hR), [the fitted nuisance’s domain membership](hyp:hFit), [the comparison’s square integrability](hyp:hFitLp), [the regression error-norm bound](hyp:hDB), [the fitted error’s inclusion in the remainder radius](hyp:hRadius). -/
lemma source_kernel_remainder_at_fit
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ γhat a : Z → ℝ)
    (domain : Set (Z → ℝ)) (C2 r2 : ℝ) (εd : ℝ≥0)
    (hR : KernelScoreSecondOrderRemainder P κ ρ γ a domain C2 r2)
    (hFit : γhat ∈ domain) (hFitLp : MemLp γhat 2 (trainingMarginal P : Measure Z))
    (hDB : l2Error (trainingMarginal P : Measure Z) γhat γ ≤ (εd : ℝ≥0∞))
    (hRadius : (εd : ℝ) ≤ r2) :
    Integrable (kernelRemainder κ ρ γ γhat a) (trainingMarginal P : Measure Z) ∧
    (∫ z, |kernelRemainder κ ρ γ γhat a z| ∂(trainingMarginal P : Measure Z)) ≤
      C2 * (εd : ℝ)^2 := by
  have hRad : l2Error (trainingMarginal P : Measure Z) γhat γ ≤ ENNReal.ofReal r2 :=
    hDB.trans (by simpa using ENNReal.ofReal_le_ofReal hRadius)
  have hRem := hR.2.2 γhat hFit hFitLp hRad
  have hReal : (l2Error (trainingMarginal P : Measure Z) γhat γ).toReal ≤ (εd : ℝ) := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hDB
  refine ⟨hRem.2.1,hRem.2.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hR.1
  nlinarith [(show 0 ≤ (l2Error (trainingMarginal P : Measure Z) γhat γ).toReal from ENNReal.toReal_nonneg)]


end Papers.GeneralFunctional.ConditionalFamilySourceDraft






end MinimalGenericPart2
-- END formalization/checks/conditional_family_source_repair/KernelUpperBiasDraft.lean

-- BEGIN formalization/checks/conditional_family_source_repair/KernelWeightedRieszSourceDraft.lean
section MinimalGenericPart3

/-! additive canonical source carriers. Frozen43/group2's48 stay.
The source derivative version is measurable, as required by conditional-prob-
functional(2); no derivation from an arbitrary nonjointmeasurable score is claimed.
The actual target extension certificate is preserved separately, never replaced
by an arbitrary raw nu_m. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.KernelWeightedRieszSourceDraft
open ConditionalFamilySourceDraft
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- [The chosen derivative is measurable and belongs to the genuine local derivative domain of the actual fixed conditional score family.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the conditional-score derivative](hyp:νρ). -/
def SourceKernelDerivative (P : ProbabilityMeasure (Z × W))
    (κ : Kernel Z W) (ρ : Z × W → ℝ → ℝ) (γ νρ : Z → ℝ) : Prop :=
  Measurable νρ ∧ SharedKernelDerivativeDomain P κ ρ γ νρ


/-- [The weighted Riesz pair consists of the chosen conditional-score derivative and the negative actual Riesz representer of the bounded extension divided by that derivative. Target-domain agreement is certified separately.](goal) Use [the training probability law](hyp:P), [the certified bounded target extension](hyp:extension), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the conditional-score derivative](hyp:νρ), [the source derivative certificate](hyp:_h). -/
noncomputable def kernelWeightedRiesz
    (P : ProbabilityMeasure (Z × W)) (extension : StrongDual ℝ (PopulationL2 P))
    (κ : Kernel Z W) (ρ : Z × W → ℝ → ℝ) (γ νρ : Z → ℝ)
    (_h : SourceKernelDerivative P κ ρ γ νρ) : (Z → ℝ) × (Z → ℝ) :=
  (νρ, fun z => -(Definitions.RieszRepresenter P extension : Z → ℝ) z / νρ z)



/-- [The same weighted Riesz pair uses the actual bounded extension certified for the target moment on its dense domain, retaining target-moment integrability and extension agreement.](goal) Use [the actual training and target laws](hyp:P,Q), [the target moment map](hyp:m), [the nuisance function domain](hyp:H), [the certified bounded target extension](hyp:extension), [the target-extension certificate](hyp:_hExt), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the conditional-score derivative](hyp:νρ), [the measurable genuine kernel derivative certificate](hyp:h), [the quotient population-L2 membership](hyp:_hL2). -/
-- @node: def:weighted-riesz
noncomputable def sourceMomentKernelWeightedRiesz
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ))
    (extension : StrongDual ℝ (PopulationL2 P))
    (_hExt : RieszMomentComponents.IsTargetMomentExtension P Q m H extension)
    (κ : Kernel Z W) (ρ : Z × W → ℝ → ℝ) (γ νρ : Z → ℝ)
    (h : SourceKernelDerivative P κ ρ γ νρ)
    (_hL2 : MemLp (fun z => -(Definitions.RieszRepresenter P extension : Z → ℝ) z / νρ z)
      2 (trainingMarginal P : Measure Z)) : (Z → ℝ) × (Z → ℝ) :=
  kernelWeightedRiesz P extension κ ρ γ νρ h









end Papers.GeneralFunctional.KernelWeightedRieszSourceDraft


end MinimalGenericPart3
-- END formalization/checks/conditional_family_source_repair/KernelWeightedRieszSourceDraft.lean

-- BEGIN formalization/checks/conditional_family_source_repair/FixedSourceKernelCompatibilityAddendum.lean
section MinimalGenericPart4

/-! source-scope correction. The SOURCE fixes κ with actual
ConditionalKernelOf P κ. No equality between arbitrary disintegrations and the
canonical density kernel is asserted. Only actual fitted-score L1 is used. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedSourceKernelCompatibilityDraft
open ConditionalFamilySourceDraft
open GeneralUpperBiasComponents
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- [The ordinary conditional expectation of this measurable integrable observation function equals its integral against the actual fixed conditional distribution almost everywhere. The result uses disintegration, not equality of arbitrary kernels.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the actual disintegration identity](hyp:hκ), [the actual observation integrand](hyp:F), [measurability of the actual observation function](hyp:hFmeas), [integrability of the actual observation function](hyp:hF). -/
lemma conditional_expectation_of_fixed_kernel
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (hκ : ConditionalKernelOf P κ) (F : Z × W → ℝ)
    (hFmeas : Measurable F) (hF : Integrable F (P : Measure (Z × W))) :
    ((P : Measure (Z × W))[F |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)])
      =ᵐ[(P : Measure (Z × W))]
        (fun o => ∫ w, F (o.1,w) ∂κ o.1) := by
  let : IsMarkovKernel κ := hκ.1
  let μ := (trainingMarginal P : Measure Z)
  let g : Z → ℝ := fun z => ∫ w, F (z,w) ∂κ z
  have hFprod : Integrable F (μ.compProd κ) := by rw [hκ.2]; exact hF
  have hgStrong : StronglyMeasurable g :=
    hFmeas.stronglyMeasurable.integral_kernel_prod_right'
  have hNorm : Integrable (fun z => ∫ w, ‖F (z,w)‖ ∂κ z) μ :=
    ((Measure.integrable_compProd_iff hFprod.aestronglyMeasurable).mp hFprod).2
  have hgInt : Integrable g μ := hNorm.mono' hgStrong.aestronglyMeasurable
    (ae_of_all _ fun z => norm_integral_le_integral_norm _)
  have hgJoint : Integrable (fun o : Z × W => g o.1) (P : Measure (Z × W)) :=
    hgInt.comp_measurable measurable_fst
  let ambient : MeasurableSpace (Z × W) := inferInstance
  let σ := MeasurableSpace.comap (Prod.fst : Z × W → Z) (inferInstance : MeasurableSpace Z)
  let : MeasurableSpace (Z × W) := ambient
  have hσ : σ ≤ ambient :=
    (measurable_fst : Measurable (Prod.fst : Z × W → Z)).comap_le
  have hgm : AEStronglyMeasurable[σ] (fun o : Z × W => g o.1)
      (P : Measure (Z × W)) :=
    (hgStrong.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hσ hF
  · intro s hs hfinite
    exact hgJoint.integrableOn
  · intro s hs hfinite
    obtain ⟨t,ht,rfl⟩ := hs
    have hpre : (Prod.fst ⁻¹' t : Set (Z × W)) = t ×ˢ Set.univ := by
      ext o
      simp
    have hMap : (∫ o in Prod.fst ⁻¹' t, g o.1 ∂(P : Measure (Z × W))) =
        ∫ z in t, g z ∂μ :=
      (setIntegral_map ht hgStrong.aestronglyMeasurable measurable_fst.aemeasurable).symm
    have hKernel : (∫ o in Prod.fst ⁻¹' t, F o ∂(P : Measure (Z × W))) =
        ∫ z in t, g z ∂μ := by
      rw [hpre,← hκ.2,Measure.setIntegral_compProd ht MeasurableSet.univ hFprod.integrableOn]
      simp only [Measure.restrict_univ,g]
    exact hMap.trans hKernel.symm
  · exact hgm

/-- [The conditional expectation of the actual fitted score equals its mean under the fixed source kernel. Integrability is required only for that fitted score.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the actual disintegration identity](hyp:hκ), [the observation score](hyp:ρ), [the fitted regression](hyp:γhat), [the estimator-input measurability](hyp:hMeas), [the required integrability certificate](hyp:hInt). -/
lemma fitted_score_CE_fixed_kernel
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (hκ : ConditionalKernelOf P κ) (ρ : Z × W → ℝ → ℝ) (γhat : Z → ℝ)
    (hMeas : Measurable (fun o => ρ o (γhat o.1)))
    (hInt : Integrable (fun o => ρ o (γhat o.1)) (P : Measure (Z × W))) :
    ((P : Measure (Z × W))[fun o => ρ o (γhat o.1) |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)])
      =ᵐ[(P : Measure (Z × W))]
        (fun o => kernelScoreMean κ ρ o.1 (γhat o.1)) :=
  conditional_expectation_of_fixed_kernel P κ hκ (fun o => ρ o (γhat o.1)) hMeas hInt

/-- [The fitted-score conditional expectation is bounded by the Lipschitz constant times the nuisance difference. The proof subtracts the zero true kernel mean without assuming global true-score integrability.](goal) Use [the reference measures](hyp:μZ,μW), [the training probability law](hyp:P), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the chosen conditional score family](hyp:mean), [the conditional-mean Lipschitz constant](hyp:C), [the training density representation](hyp:hp), [the finite-fibre zero kernel score moment](hyp:hMoment), [the simultaneous interval conditional Lipschitz bound](hyp:hLip), [measurability of the fitted score](hyp:hFitMeas), [integrability of the actual fitted score](hyp:hFitInt). -/
lemma fitted_condExp_bound_fixed_kernel
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ γhat : Z → ℝ) (mean : Z → ℝ → ℝ) (C : ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hMoment : KernelScoreMoment P κ ρ γ)
    (hLip : SharedKernelUpperLipschitz P κ ρ γ γhat mean C)
    (hFitMeas : Measurable (fun o => ρ o (γhat o.1)))
    (hFitInt : Integrable (fun o => ρ o (γhat o.1)) (P : Measure (Z × W))) :
    ∀ᵐ o ∂(P : Measure (Z × W)),
      |((P : Measure (Z × W))[fun o => ρ o (γhat o.1) |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) o|
        ≤ C * |γhat o.1-γ o.1| := by
  have _source_density := hp
  have hCE := fitted_score_CE_fixed_kernel P κ hMoment.1 ρ γhat hFitMeas hFitInt
  have hBound : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      |kernelScoreMean κ ρ z (γhat z)| ≤ C*|γhat z-γ z| := by
    filter_upwards [hMoment.2,hLip.1.2,hLip.2.2] with z hM hFamily hL
    have hl := hL (γhat z) Set.right_mem_uIcc (γ z) Set.left_mem_uIcc
    rw [(hFamily (γhat z) Set.right_mem_uIcc).2,
      (hFamily (γ z) Set.left_mem_uIcc).2,hM.2,sub_zero] at hl
    exact hl
  have hPull := ae_of_ae_map measurable_fst.aemeasurable hBound
  filter_upwards [hCE,hPull] with o hco hbo
  rw [hco]
  exact hbo


/-- [The population bias has the product-plus-quadratic nuisance-error bound using the same fixed conditional family and its integrable conditional remainder mean.](goal) Use [the reference measures](hyp:μZ,μW), [the nuisance error radii](hyp:εd,εa), [the training probability law](hyp:P), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the score-derivative version](hyp:a), [the representer version](hyp:nu), [the fitted auxiliary version](hyp:ahat), [the bounded auxiliary version](hyp:w), [the chosen conditional score family](hyp:mean), [the auxiliary bound](hyp:A), [the conditional-mean Lipschitz constant](hyp:C), [the quadratic remainder bound](hyp:C2), [the nonnegative auxiliary bound](hyp:hA), [the training density representation](hyp:hp), [the finite-fibre zero kernel score moment](hyp:hMoment), [the simultaneous interval conditional Lipschitz bound](hyp:hLip), [measurability of the fitted score](hyp:hFitMeas), [integrability of the actual fitted score](hyp:hFitInt), [integrability of the conditional remainder mean](hyp:hRInt), [measurability of the fitted weight](hyp:hHat), [measurability of the actual bounded weight](hyp:hw), [the fitted-weight absolute bound](hyp:hHatB), [the actual-weight absolute bound](hyp:hwB), [the weighted derivative cancellation identity](hyp:hRelation), [the representer’s square integrability](hyp:hNu), [the nuisance-difference square integrability](hyp:hD), [the auxiliary-difference square integrability](hyp:hErr), [the regression error-norm bound](hyp:hDB), [the auxiliary error-norm bound](hyp:hErrB), [the expected absolute conditional remainder bound](hyp:hRBound). -/
lemma upper_fixed_kernel_bias
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ γhat a nu ahat w : Z → ℝ)
    (mean : Z → ℝ → ℝ) (A C C2 : ℝ) (hA : 0 ≤ A)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hMoment : KernelScoreMoment P κ ρ γ)
    (hLip : SharedKernelUpperLipschitz P κ ρ γ γhat mean C)
    (hFitMeas : Measurable (fun o => ρ o (γhat o.1)))
    (hFitInt : Integrable (fun o => ρ o (γhat o.1)) (P : Measure (Z × W)))
    (hRInt : Integrable (kernelRemainder κ ρ γ γhat a)
      (trainingMarginal P : Measure Z))
    (hHat : Measurable ahat) (hw : Measurable w)
    (hHatB : ∀ z, |ahat z| ≤ A) (hwB : ∀ z, |w z| ≤ A)
    (hRelation : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      w z*a z*(γhat z-γ z) = -nu z*(γhat z-γ z))
    (hNu : MemLp nu 2 (trainingMarginal P : Measure Z))
    (hD : MemLp (fun z => γhat z-γ z) 2 (trainingMarginal P : Measure Z))
    (hErr : MemLp (fun z => ahat z-w z) 2 (trainingMarginal P : Measure Z))
    (εd εa : ℝ≥0)
    (hDB : eLpNorm (fun z => γhat z-γ z) 2
      (trainingMarginal P : Measure Z) ≤ (εd : ℝ≥0∞))
    (hErrB : eLpNorm (fun z => ahat z-w z) 2
      (trainingMarginal P : Measure Z) ≤ (εa : ℝ≥0∞))
    (hRBound : ∫ z, |kernelRemainder κ ρ γ γhat a z|
      ∂(trainingMarginal P : Measure Z) ≤ C2 * (εd : ℝ)^2) :
    |(∫ z, nu z*(γhat z-γ z) ∂(trainingMarginal P : Measure Z)) +
      (∫ o, ahat o.1 * ρ o (γhat o.1) ∂(P : Measure (Z × W)))| ≤
      C*(εa : ℝ)*(εd : ℝ) + A*C2*(εd : ℝ)^2 := by
  have hFit : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      Integrable (fun w => ρ (z,w) (γhat z)) (κ z) :=
    hLip.1.2.mono fun z hz => (hz (γhat z) Set.right_mem_uIcc).1
  have hRValue := kernel_remainder_identity P κ ρ γ γhat a hMoment hFit
  have hCE := fitted_score_CE_fixed_kernel P κ hMoment.1 ρ γhat hFitMeas hFitInt
  have hRJoint : Integrable (fun o : Z × W => kernelRemainder κ ρ γ γhat a o.1)
      (P : Measure (Z × W)) := hRInt.comp_measurable measurable_fst
  have hPull := ae_of_ae_map measurable_fst.aemeasurable hRValue
  have hRCE : ∀ᵐ o ∂(P : Measure (Z × W)), kernelRemainder κ ρ γ γhat a o.1 =
      ((P : Measure (Z × W))[fun o => ρ o (γhat o.1) |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) o -
        a o.1*(γhat o.1-γ o.1) := by
    filter_upwards [hPull,hCE] with o hr hc
    rw [hc]
    exact hr
  have hMeanB := fitted_condExp_bound_fixed_kernel μZ μW P p κ ρ γ γhat mean C
    hp hMoment hLip hFitMeas hFitInt
  have hBase := conditional_bias_from_kernel_remainder μZ μW P p
    (fun o => ρ o (γhat o.1)) (fun o => kernelRemainder κ ρ γ γhat a o.1)
    hp a nu (fun z => γhat z-γ z) ahat w A C hA hLip.2.1 hHat hw hHatB hwB
    hFitInt hRJoint hRCE hRelation hMeanB hNu hD hErr εd εa hDB hErrB
  have hMap : (∫ o, |kernelRemainder κ ρ γ γhat a o.1| ∂(P : Measure (Z × W))) =
      ∫ z, |kernelRemainder κ ρ γ γhat a z| ∂(trainingMarginal P : Measure Z) :=
    (integral_map measurable_fst.aemeasurable hRInt.norm.aestronglyMeasurable).symm
  rw [hMap] at hBase
  exact hBase.trans (by nlinarith [mul_le_mul_of_nonneg_left hRBound hA])


/-- [The original debiased estimator satisfies the independent two-sample probability bound with the actual Riesz target and product, quadratic and inverse-square-root sample terms. Fitted-score integrability follows from its second-moment bound.](goal) Use [the reference measures](hyp:μZ,μW), [the actual training and target laws](hyp:P,Q), [the nuisance error radii](hyp:εd,εa), [the target moment map](hyp:m₁), [the certified bounded target extension](hyp:extension), [the nuisance function domain](hyp:domain), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the score-derivative version](hyp:a), [the fitted auxiliary version](hyp:ahat), [the bounded auxiliary version](hyp:w), [the chosen conditional score family](hyp:mean), [the auxiliary bound](hyp:A), [the conditional-mean Lipschitz constant](hyp:C), [the quadratic remainder bound](hyp:C2), [the target-moment bound](hyp:Cm), [the fitted-score L2 bound](hyp:Cρ), [the nonnegative auxiliary bound](hyp:hA), [the nonnegative remainder constant](hyp:hC2), [the training density representation](hyp:hp), [the finite-fibre zero kernel score moment](hyp:hMoment), [the simultaneous interval conditional Lipschitz bound](hyp:hLip), [integrability of the conditional remainder mean](hyp:hRInt), [measurability of the fitted weight](hyp:hHat), [measurability of the actual bounded weight](hyp:hw), [the fitted-weight absolute bound](hyp:hHatB), [the actual-weight absolute bound](hyp:hwB), [the genuine local kernel derivative domain](hyp:hDerivative), [the actual negative Riesz quotient identity](hyp:hWeight), [the nuisance-difference square integrability](hyp:hD), [the auxiliary-difference square integrability](hyp:hErr), [the regression error-norm bound](hyp:hDB), [the auxiliary error-norm bound](hyp:hErrB), [the expected absolute conditional remainder bound](hyp:hRBound), [true-nuisance domain membership](hyp:hTrueDomain), [fitted-nuisance domain membership](hyp:hFitDomain), [the target-moment extension agreement](hyp:hExt), [the estimator-input measurability](hyp:hMeas), [the uniform fitted-moment and auxiliary bounds](hyp:hU), [the fitted-score second-moment bound](hyp:hM), [the sample count](hyp:n), [the positive sample count](hyp:hn), [the probability tail level](hyp:δ), [the positive tail level](hyp:hδ). -/
lemma upper_fixed_kernel_probability
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (extension : StrongDual ℝ (PopulationL2 P))
    (domain : Set (Z → ℝ)) (p : Z × W → ℝ) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ γhat a ahat w : Z → ℝ)
    (mean : Z → ℝ → ℝ) (A C C2 Cm Cρ : ℝ) (hA : 0 ≤ A) (hC2 : 0 ≤ C2)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hMoment : KernelScoreMoment P κ ρ γ)
    (hLip : SharedKernelUpperLipschitz P κ ρ γ γhat mean C)
    (hRInt : Integrable (kernelRemainder κ ρ γ γhat a)
      (trainingMarginal P : Measure Z))
    (hHat : Measurable ahat) (hw : Measurable w)
    (hHatB : ∀ z, |ahat z| ≤ A) (hwB : ∀ z, |w z| ≤ A)
    (hDerivative : SharedKernelDerivativeDomain P κ ρ γ a)
    (hWeight : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      w z = -(Definitions.RieszRepresenter P extension : Z → ℝ) z / a z)
    (hD : MemLp (fun z => γhat z-γ z) 2 (trainingMarginal P : Measure Z))
    (hErr : MemLp (fun z => ahat z-w z) 2 (trainingMarginal P : Measure Z))
    (εd εa : ℝ≥0)
    (hDB : eLpNorm (fun z => γhat z-γ z) 2
      (trainingMarginal P : Measure Z) ≤ (εd : ℝ≥0∞))
    (hErrB : eLpNorm (fun z => ahat z-w z) 2
      (trainingMarginal P : Measure Z) ≤ (εa : ℝ≥0∞))
    (hRBound : ∫ z, |kernelRemainder κ ρ γ γhat a z|
      ∂(trainingMarginal P : Measure Z) ≤ C2 * (εd : ℝ)^2)
    (hTrueDomain : γ ∈ domain) (hFitDomain : γhat ∈ domain)
    (hExt : ∀ f ∈ domain, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z),
      extension (hf.toLp f) = ∫ z, m₁ z f ∂(Q : Measure Z))
    (hMeas : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable ahat ∧
      Measurable (fun z => m₁ z γhat))
    (hU : Assumptions.UpperUniformBounds m₁ γhat ahat w A Cm)
    (hM : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ)
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    let Cδ := Real.sqrt (2/δ)
    0 < Cδ ∧ (jointSampleLaw P Q n).real {sample |
      |Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2 -
        (∫ z, m₁ z γ ∂(Q : Measure Z))| ≤
      Cδ * (C*(εa : ℝ)*(εd : ℝ) + A*C2*(εd : ℝ)^2 +
        (Cm+A*Cρ)*(Real.sqrt n)⁻¹)} ≥ 1-δ := by
  let nu := (Definitions.RieszRepresenter P extension : Z → ℝ)
  have hNu : MemLp nu 2 (trainingMarginal P : Measure Z) := Lp.memLp _
  have hScoreL2 : MemLp (fun o => ρ o (γhat o.1)) 2 (P : Measure (Z × W)) :=
    ⟨hMeas.1.aestronglyMeasurable,hM.2.trans_lt ENNReal.ofReal_lt_top⟩
  have hFitInt : Integrable (fun o => ρ o (γhat o.1)) (P : Measure (Z × W)) :=
    hScoreL2.integrable (by norm_num)
  have hRelation : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      w z*a z*(γhat z-γ z) = -nu z*(γhat z-γ z) := by
    filter_upwards [hWeight,hDerivative.2] with z hwz hdz
    rw [hwz,div_mul_cancel₀ _ hdz.2.2]
  have hC : 0 ≤ C := hLip.2.1
  have hBiasCore := upper_fixed_kernel_bias μZ μW P p κ ρ γ γhat a nu ahat w mean A C C2 hA hp
    hMoment hLip hMeas.1 hFitInt hRInt hHat hw hHatB hwB hRelation hNu hD hErr εd εa
    hDB hErrB hRBound
  have hTarget := GeneralUpperBiasComponents.riesz_target_difference P Q m₁ extension domain
    γ γhat hTrueDomain hFitDomain hExt
  have hBias : |(∫ z, m₁ z γhat ∂(Q : Measure Z)) +
      (∫ o, ahat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W))) -
      (∫ z, m₁ z γ ∂(Q : Measure Z))| ≤
      C*(εa : ℝ)*(εd : ℝ)+A*C2*(εd : ℝ)^2 := by
    have hAlgebra : (∫ z, m₁ z γhat ∂(Q : Measure Z)) +
        (∫ o, ahat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W))) -
        (∫ z, m₁ z γ ∂(Q : Measure Z)) =
        (∫ z, nu z*(γhat z-γ z) ∂(trainingMarginal P : Measure Z)) +
        (∫ o, ahat o.1*ρ o (γhat o.1) ∂(P : Measure (Z × W))) := by
      dsimp only [nu]
      linarith [hTarget]
    rw [hAlgebra]
    exact hBiasCore
  have hB : 0 ≤ C*(εa : ℝ)*(εd : ℝ)+A*C2*(εd : ℝ)^2 := by
    positivity
  exact GeneralUpperBiasComponents.upper_probability_from_bias P Q m₁ ρ γhat ahat w
    A Cm Cρ (∫ z, m₁ z γ ∂(Q : Measure Z))
    (C*(εa : ℝ)*(εd : ℝ)+A*C2*(εd : ℝ)^2) hMeas hU hM hB hBias n hn δ hδ


/-- [The full upper probability bound follows from the universal local conditional remainder condition, using the author-fixed source kernel, the original estimator and target extension. No global true-score or unconditional all-comparison score integrability is added.](goal) Use [the reference measures](hyp:μZ,μW), [the actual training and target laws](hyp:P,Q), [the nuisance error radii](hyp:εd,εa), [the target moment map](hyp:m₁), [the certified bounded target extension](hyp:extension), [the nuisance function domain](hyp:domain), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the score-derivative version](hyp:a), [the fitted auxiliary version](hyp:ahat), [the bounded auxiliary version](hyp:w), [the chosen conditional score family](hyp:mean), [the auxiliary bound](hyp:A), [the conditional-mean Lipschitz constant](hyp:C), [the quadratic remainder bound](hyp:C2), [the target-moment bound](hyp:Cm), [the fitted-score L2 bound](hyp:Cρ), [the nonnegative auxiliary bound](hyp:hA), [the nonnegative remainder constant](hyp:hC2), [the training density representation](hyp:hp), [the finite-fibre zero kernel score moment](hyp:hMoment), [the simultaneous interval conditional Lipschitz bound](hyp:hLip), [the conditional remainder radius](hyp:r2), [the universal local remainder condition](hyp:hR), [measurability of the fitted weight](hyp:hHat), [measurability of the actual bounded weight](hyp:hw), [the fitted-weight absolute bound](hyp:hHatB), [the actual-weight absolute bound](hyp:hwB), [the genuine local kernel derivative domain](hyp:hDerivative), [the actual negative Riesz quotient identity](hyp:hWeight), [the nuisance-difference square integrability](hyp:hD), [the auxiliary-difference square integrability](hyp:hErr), [the fitted error’s inclusion in the remainder radius](hyp:hRadius), [the regression error-norm bound](hyp:hDB), [the auxiliary error-norm bound](hyp:hErrB), [true-nuisance domain membership](hyp:hTrueDomain), [fitted-nuisance domain membership](hyp:hFitDomain), [the target-moment extension agreement](hyp:hExt), [the estimator-input measurability](hyp:hMeas), [the uniform fitted-moment and auxiliary bounds](hyp:hU), [the fitted-score second-moment bound](hyp:hM), [the sample count](hyp:n), [the positive sample count](hyp:hn), [the probability tail level](hyp:δ), [the positive tail level](hyp:hδ). -/
-- @node: thm:upper-bound-general
lemma upper_from_fixed_kernel_source_remainder
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (extension : StrongDual ℝ (PopulationL2 P))
    (domain : Set (Z → ℝ)) (p : Z × W → ℝ) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ γhat a ahat w : Z → ℝ)
    (mean : Z → ℝ → ℝ) (A C C2 Cm Cρ : ℝ) (hA : 0 ≤ A) (hC2 : 0 ≤ C2)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hMoment : KernelScoreMoment P κ ρ γ)
    (hLip : SharedKernelUpperLipschitz P κ ρ γ γhat mean C)
    (r2 : ℝ)
    (hR : KernelScoreSecondOrderRemainder P κ
      ρ γ a domain C2 r2)
    (hHat : Measurable ahat) (hw : Measurable w)
    (hHatB : ∀ z, |ahat z| ≤ A) (hwB : ∀ z, |w z| ≤ A)
    (hDerivative : SharedKernelDerivativeDomain P κ ρ γ a)
    (hWeight : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      w z = -(Definitions.RieszRepresenter P extension : Z → ℝ) z / a z)
    (hD : MemLp (fun z => γhat z-γ z) 2 (trainingMarginal P : Measure Z))
    (hErr : MemLp (fun z => ahat z-w z) 2 (trainingMarginal P : Measure Z))
    (εd εa : ℝ≥0)
    (hRadius : (εd : ℝ) ≤ r2)
    (hDB : eLpNorm (fun z => γhat z-γ z) 2
      (trainingMarginal P : Measure Z) ≤ (εd : ℝ≥0∞))
    (hErrB : eLpNorm (fun z => ahat z-w z) 2
      (trainingMarginal P : Measure Z) ≤ (εa : ℝ≥0∞))
    (hTrueDomain : γ ∈ domain) (hFitDomain : γhat ∈ domain)
    (hExt : ∀ f ∈ domain, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z),
      extension (hf.toLp f) = ∫ z, m₁ z f ∂(Q : Measure Z))
    (hMeas : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable ahat ∧
      Measurable (fun z => m₁ z γhat))
    (hU : Assumptions.UpperUniformBounds m₁ γhat ahat w A Cm)
    (hM : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ)
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    let Cδ := Real.sqrt (2/δ)
    0 < Cδ ∧ (jointSampleLaw P Q n).real {sample |
      |Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2 -
        (∫ z, m₁ z γ ∂(Q : Measure Z))| ≤
      Cδ * (C*(εa : ℝ)*(εd : ℝ) + A*C2*(εd : ℝ)^2 +
        (Cm+A*Cρ)*(Real.sqrt n)⁻¹)} ≥ 1-δ := by
  obtain ⟨hFitLp,_⟩ := hExt γhat hFitDomain
  have hRem := source_kernel_remainder_at_fit P κ ρ γ γhat a domain C2 r2 εd
    hR hFitDomain hFitLp hDB hRadius
  exact upper_fixed_kernel_probability μZ μW P Q m₁ extension domain p κ ρ γ γhat a ahat w
    mean A C C2 Cm Cρ hA hC2 hp hMoment hLip hRem.1 hHat hw hHatB hwB
    hDerivative hWeight hD hErr εd εa hDB hErrB hRem.2 hTrueDomain hFitDomain hExt
    hMeas hU hM n hn δ hδ

/-- [The score-moment condition is finite conditional score integrability and zero mean for the actual fixed source kernel.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ). -/
-- @node: def:score-moment
def FixedKernelScoreMoment (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ) : Prop := KernelScoreMoment P κ ρ γ

/-- [A measurable version of the derivative of the actual conditional score family exists on its genuine local domain and is nonzero almost everywhere. The same witness is used by subsequent quotient constructions.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ). -/
-- @node: ass:score-derivative-nonzero
def FixedKernelDerivativeNonzero (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ) : Prop :=
  ∃ νρ : Z → ℝ,
    KernelWeightedRieszSourceDraft.SourceKernelDerivative P κ ρ γ νρ

/-- [The source upper-score condition is the simultaneous interval Lipschitz property of the same well-defined fixed-kernel conditional family.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the chosen conditional score family](hyp:mean), [the conditional-mean Lipschitz constant](hyp:C). -/
-- @node: ass:upper-score-mean-lipschitz
def FixedKernelUpperLipschitz (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ γhat : Z → ℝ)
    (mean : Z → ℝ → ℝ) (C : ℝ) : Prop :=
  SharedKernelUpperLipschitz P κ ρ γ γhat mean C

/-- For [the training probability law](hyp:P), [the fixed conditional kernel](hyp:_κ), [the observation score](hyp:_ρ), [the true regression](hyp:γ), [the fitted regression](hyp:γhat), [the chosen conditional mean family](hyp:mean), and [a Lipschitz constant](hyp:C), [the pinned conditional Lipschitz condition](goal) requires [the constant to be nonnegative](step:1) and [the mean family to satisfy that Lipschitz bound simultaneously between any two values in the closed interval joining the true and fitted regressions, almost everywhere under the training marginal](step:2). The kernel and score are parameters of the interface; this condition imposes its bound directly on the chosen mean family. -/
-- @node: FixedKernelPin11
def FixedKernelPin11 (P : ProbabilityMeasure (Z × W)) (_κ : Kernel Z W)
    (_ρ : Z × W → ℝ → ℝ) (γ γhat : Z → ℝ)
    (mean : Z → ℝ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ᵐ z ∂(trainingMarginal P : Measure Z),
    ∀ a ∈ Set.uIcc (γ z) (γhat z), ∀ b ∈ Set.uIcc (γ z) (γhat z),
      |mean z a - mean z b| ≤ C * |a-b|

/-- [The actual source conditional distribution satisfies the full universal local Taylor-remainder condition with finite conditional sections and the stated expected absolute conditional-mean bound.](goal) Use [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the conditional-score derivative](hyp:νρ), [the nuisance function domain](hyp:domain), [the quadratic remainder bound](hyp:C2), [the conditional remainder radius](hyp:r2). -/
-- Saved legacy API; its statement and proof remain available for interface comparison.
def FixedKernelScoreRemainder (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ νρ : Z → ℝ)
    (domain : Set (Z → ℝ)) (C2 r2 : ℝ) : Prop :=
  ConditionalKernelOf P κ ∧ KernelScoreSecondOrderRemainder P κ ρ γ νρ domain C2 r2

end Papers.GeneralFunctional.FixedSourceKernelCompatibilityDraft







end MinimalGenericPart4
-- END formalization/checks/conditional_family_source_repair/FixedSourceKernelCompatibilityAddendum.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/fixed_kernel_uniform_addendum/FixedKernelUniformSource5.historical.fragment.lean
section MinimalGenericPart5
/-! ADDENDUM ONLY: append after stable fixed-source endpoint11 and kernel62. The source kernel family is explicitly supplied, training-law-indexed and fixed before Q/scalar/fitted substitutions. No historical cache or production dependency is installed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelUniformSourceDraft
open ConditionalFamilySourceDraft FixedSourceKernelCompatibilityDraft
section KernelUpperInputs
/-- [The bundle contains the substantive fixed-kernel score, derivative, target-extension, measurability, boundedness, remainder and nuisance-accuracy inputs of the upper probability theorem. It assumes no upper probability conclusion.](goal) Use [the reference spaces](hyp:Z,W), [the reference measures](hyp:μZ,μW), [the actual training and target laws](hyp:P,Q), [the nuisance error radii](hyp:εd,εa), [the actual fixed conditional kernel](hyp:κ), [the target moment map](hyp:m₁), [the certified bounded target extension](hyp:extension), [the nuisance function domain](hyp:domain), [the training density presentation](hyp:p), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the score-derivative version](hyp:a), [the fitted auxiliary version](hyp:ahat), [the bounded auxiliary version](hyp:w), [the chosen conditional score family](hyp:mean), [the auxiliary bound](hyp:A), [the conditional-mean Lipschitz constant](hyp:C), [the quadratic remainder bound](hyp:C2), [the target-moment bound](hyp:Cm), [the fitted-score L2 bound](hyp:Cρ), [the training density representation](hyp:hp), [the conditional remainder radius](hyp:r2). -/
structure FixedKernelUpperSourceInputs {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z)
    (μW : Measure W)
    [SigmaFinite μZ]
    [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W))
    (κ : Kernel Z W)
    (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ)
    (extension : StrongDual ℝ (PopulationL2 P))
    (domain : Set (Z → ℝ))
    (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ)
    (γ γhat a ahat w : Z → ℝ)
    (mean : Z → ℝ → ℝ)
    (A C C2 Cm Cρ : ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (r2 : ℝ)
    (εd εa : ℝ≥0) : Prop where
  hA : 0 ≤ A
  hC2 : 0 ≤ C2
  hMoment : KernelScoreMoment P κ ρ γ
  hLip : SharedKernelUpperLipschitz P κ ρ γ γhat mean C
  hR : KernelScoreSecondOrderRemainder P κ
        ρ γ a domain C2 r2
  hHat : Measurable ahat
  hw : Measurable w
  hHatB : ∀ z, |ahat z| ≤ A
  hwB : ∀ z, |w z| ≤ A
  hSourceDerivative : KernelWeightedRieszSourceDraft.SourceKernelDerivative P κ ρ γ a
  hWeight : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
        w z = -(Definitions.RieszRepresenter P extension : Z → ℝ) z / a z
  hD : MemLp (fun z => γhat z-γ z) 2 (trainingMarginal P : Measure Z)
  hErr : MemLp (fun z => ahat z-w z) 2 (trainingMarginal P : Measure Z)
  hRadius : (εd : ℝ) ≤ r2
  hDB : eLpNorm (fun z => γhat z-γ z) 2
        (trainingMarginal P : Measure Z) ≤ (εd : ℝ≥0∞)
  hErrB : eLpNorm (fun z => ahat z-w z) 2
        (trainingMarginal P : Measure Z) ≤ (εa : ℝ≥0∞)
  hTrueDomain : γ ∈ domain
  hFitDomain : γhat ∈ domain
  hExt : ∀ f ∈ domain, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z),
        extension (hf.toLp f) = ∫ z, m₁ z f ∂(Q : Measure Z)
  hMeas : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable ahat ∧
        Measurable (fun z => m₁ z γhat)
  hU : Assumptions.UpperUniformBounds m₁ γhat ahat w A Cm
  hM : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ

/-- [These supplying inputs imply the original debiased-estimator probability bound at the stated sample count and tail level.](goal) Use [the reference spaces](hyp:Z,W), [the reference measures](hyp:μZ,μW), [the actual training and target laws](hyp:P,Q), [the nuisance error radii](hyp:εd,εa), [the actual fixed conditional kernel](hyp:κ), [the target moment map](hyp:m₁), [the certified bounded target extension](hyp:extension), [the nuisance function domain](hyp:domain), [the training density presentation](hyp:p), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the score-derivative version](hyp:a), [the fitted auxiliary version](hyp:ahat), [the bounded auxiliary version](hyp:w), [the chosen conditional score family](hyp:mean), [the auxiliary bound](hyp:A), [the conditional-mean Lipschitz constant](hyp:C), [the quadratic remainder bound](hyp:C2), [the target-moment bound](hyp:Cm), [the fitted-score L2 bound](hyp:Cρ), [the training density representation](hyp:hp), [the conditional remainder radius](hyp:r2), [the substantive upper inputs](hyp:I), [the sample count](hyp:n), [the positive sample count](hyp:hn), [the probability tail level](hyp:δ), [the positive tail level](hyp:hδ). -/
lemma fixed_kernel_upper_inputs_probability {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z)
    (μW : Measure W)
    [SigmaFinite μZ]
    [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W))
    (κ : Kernel Z W)
    (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ)
    (extension : StrongDual ℝ (PopulationL2 P))
    (domain : Set (Z → ℝ))
    (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ)
    (γ γhat a ahat w : Z → ℝ)
    (mean : Z → ℝ → ℝ)
    (A C C2 Cm Cρ : ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (r2 : ℝ)
    (εd εa : ℝ≥0)
    (I : FixedKernelUpperSourceInputs
      (κ := κ)
      (μZ := μZ)
      (μW := μW)
      (P := P)
      (Q := Q)
      (m₁ := m₁)
      (extension := extension)
      (domain := domain)
      (p := p)
      (ρ := ρ)
      (γ := γ)
      (γhat := γhat)
      (a := a)
      (ahat := ahat)
      (w := w)
      (mean := mean)
      (A := A)
      (C := C)
      (C2 := C2)
      (Cm := Cm)
      (Cρ := Cρ)
      (hp := hp)
      (r2 := r2)
      (εd := εd)
      (εa := εa))
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    let Cδ := Real.sqrt (2/δ)
    0 < Cδ ∧ (jointSampleLaw P Q n).real {sample |
      |Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2 -
        (∫ z, m₁ z γ ∂(Q : Measure Z))| ≤
      Cδ * (C*(εa : ℝ)*(εd : ℝ) + A*C2*(εd : ℝ)^2 +
        (Cm+A*Cρ)*(Real.sqrt n)⁻¹)} ≥ 1-δ := by
  exact upper_from_fixed_kernel_source_remainder
    (κ := κ)
    (μZ := μZ)
    (μW := μW)
    (P := P)
    (Q := Q)
    (m₁ := m₁)
    (extension := extension)
    (domain := domain)
    (p := p)
    (ρ := ρ)
    (γ := γ)
    (γhat := γhat)
    (a := a)
    (ahat := ahat)
    (w := w)
    (mean := mean)
    (A := A)
    (C := C)
    (C2 := C2)
    (Cm := Cm)
    (Cρ := Cρ)
    (hA := I.hA)
    (hC2 := I.hC2)
    (hp := hp)
    (hMoment := I.hMoment)
    (hLip := I.hLip)
    (r2 := r2)
    (hR := I.hR)
    (hHat := I.hHat)
    (hw := I.hw)
    (hHatB := I.hHatB)
    (hwB := I.hwB)
    (hDerivative := I.hSourceDerivative.2)
    (hWeight := I.hWeight)
    (hD := I.hD)
    (hErr := I.hErr)
    (εd := εd)
    (εa := εa)
    (hRadius := I.hRadius)
    (hDB := I.hDB)
    (hErrB := I.hErrB)
    (hTrueDomain := I.hTrueDomain)
    (hFitDomain := I.hFitDomain)
    (hExt := I.hExt)
    (hMeas := I.hMeas)
    (hU := I.hU)
    (hM := I.hM)
    (n := n) (hn := hn) (δ := δ) (hδ := hδ)
end KernelUpperInputs
end Papers.GeneralFunctional.FixedKernelUniformSourceDraft

namespace Papers.GeneralFunctional.FixedKernelUniformSourceDraft
open ConditionalFamilySourceDraft FixedSourceKernelCompatibilityDraft
section KernelCandidateInputs
/-- [One tuple of six constants and law-indexed source functions supplies the complete upper inputs uniformly over actual candidate laws. The conditional kernel is fixed by the training law before target laws and fitted substitutions.](goal) Use [the reference spaces](hyp:Z,W), [the reference measures](hyp:μZ,μW), [the nuisance error radii](hyp:εd,εa), [the actual candidate laws](hyp:candidates), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the target moment map](hyp:m₁), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the fitted auxiliary version](hyp:ahat), [the nuisance function domain](hyp:domain). -/
structure FixedKernelCandidateUniformInputs {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (candidates : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (γhat ahat : Z → ℝ) (domain : Set (Z → ℝ)) (εd εa : ℝ≥0) where
  A : ℝ
  Cm : ℝ
  Cρ : ℝ
  C : ℝ
  C2 : ℝ
  r2 : ℝ
  density : ∀ PQ ∈ candidates, RepresentsDensity (μZ.prod μW) PQ.1 (p PQ.1)
  extension : ∀ PQ : ProbabilityMeasure (Z × W) × ProbabilityMeasure Z,
    StrongDual ℝ (PopulationL2 PQ.1)
  derivative : ProbabilityMeasure (Z × W) → Z → ℝ
  weight : (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) → Z → ℝ
  mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ
  per_candidate : ∀ PQ, ∀ hPQ : PQ ∈ candidates,
    FixedKernelUpperSourceInputs μZ μW PQ.1 (κ PQ.1) PQ.2 m₁ (extension PQ) domain (p PQ.1) ρ
      (γ PQ.1) γhat (derivative PQ.1) ahat (weight PQ) (mean PQ.1)
      A C C2 Cm Cρ (density PQ hPQ) r2 εd εa

/-- [The independent two-sample probability guarantee holds for every candidate with the same six source constants and the original estimator and target.](goal) Use [the reference spaces](hyp:Z,W), [the reference measures](hyp:μZ,μW), [the nuisance error radii](hyp:εd,εa), [the actual candidate laws](hyp:candidates), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the target moment map](hyp:m₁), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the fitted auxiliary version](hyp:ahat), [the nuisance function domain](hyp:domain), [the candidate-uniform upper inputs](hyp:U). -/
theorem fixed_kernel_candidate_uniform_probability
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (candidates : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (γhat ahat : Z → ℝ) (domain : Set (Z → ℝ)) (εd εa : ℝ≥0)
    (U : FixedKernelCandidateUniformInputs μZ μW candidates p κ ρ m₁ γ γhat ahat domain εd εa) :
    ∀ PQ ∈ candidates, ∀ n : ℕ, ∀ hn : 0 < n, ∀ δ : ℝ, 0 < δ →
      let Cδ := Real.sqrt (2/δ)
      0 < Cδ ∧ (jointSampleLaw PQ.1 PQ.2 n).real {sample |
        |Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2 -
          (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z))| ≤
        Cδ * (U.C*(εa : ℝ)*(εd : ℝ) + U.A*U.C2*(εd : ℝ)^2 +
          (U.Cm+U.A*U.Cρ)*(Real.sqrt n)⁻¹)} ≥ 1-δ := by
  intro PQ hPQ n hn δ hδ
  exact fixed_kernel_upper_inputs_probability
    (μZ := μZ) (μW := μW) (P := PQ.1) (κ := κ PQ.1) (Q := PQ.2)
    (m₁ := m₁) (extension := U.extension PQ) (domain := domain)
    (p := p PQ.1) (ρ := ρ) (γ := γ PQ.1) (γhat := γhat)
    (a := U.derivative PQ.1) (ahat := ahat) (w := U.weight PQ) (mean := U.mean PQ.1)
    (A := U.A) (C := U.C) (C2 := U.C2) (Cm := U.Cm) (Cρ := U.Cρ)
    (hp := U.density PQ hPQ) (r2 := U.r2) (εd := εd) (εa := εa)
    (I := U.per_candidate PQ hPQ) n hn δ hδ

/-- [The corresponding absolute-error quantile is bounded uniformly over candidates by the same product-plus-quadratic-plus-sample rate and the same constants.](goal) Use [the reference spaces](hyp:Z,W), [the reference measures](hyp:μZ,μW), [the nuisance error radii](hyp:εd,εa), [the actual candidate laws](hyp:candidates), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the target moment map](hyp:m₁), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the fitted auxiliary version](hyp:ahat), [the nuisance function domain](hyp:domain), [the candidate-uniform upper inputs](hyp:U), [the quantile level](hyp:ξ), [the required quantile interval](hyp:hξ), [the quantile’s upper bound](hyp:hξ1). -/
theorem fixed_kernel_candidate_uniform_quantile
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (candidates : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (γhat ahat : Z → ℝ) (domain : Set (Z → ℝ)) (εd εa : ℝ≥0)
    (U : FixedKernelCandidateUniformInputs μZ μW candidates p κ ρ m₁ γ γhat ahat domain εd εa)
    (ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ PQ ∈ candidates, ∀ n : ℕ, ∀ hn : 0 < n,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (U.C*(εa : ℝ)*(εd : ℝ) + U.A*U.C2*(εd : ℝ)^2 +
          (U.Cm+U.A*U.Cρ)*(Real.sqrt n)⁻¹)) := by
  intro PQ hPQ n hn
  have hcut := (fixed_kernel_candidate_uniform_probability μZ μW candidates p κ ρ m₁ γ γhat ahat domain
    εd εa U PQ hPQ n hn (1-ξ) (sub_pos.mpr hξ1)).2
  have hc : (1-(1-ξ) : ℝ) = ξ := by ring
  rw [hc] at hcut
  exact ENNReal.ofReal_le_ofReal
    (UpperQuantileComponents.absolute_error_quantile_le_of_cdf_ge _ _ _ ξ _ hξ hcut)
end KernelCandidateInputs
end Papers.GeneralFunctional.FixedKernelUniformSourceDraft

end MinimalGenericPart5
-- END formalization/checks/grounded_statement_source_repairs/fixed_kernel_uniform_addendum/FixedKernelUniformSource5.historical.fragment.lean


section Pin70SourcePart0
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ

/-- [This legacy bundle records the complete supplying hypotheses of the mixed-bias lower theorem, with no lower-rate conclusion assumed. It remains a conditional component, not the final source-rebased overview interface.](goal) -/
structure MixedBiasSupplyingHypotheses : Prop where
  h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
  h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG
  h_normK : IsDirectionNorm (μ₁.prod μ₂) normK
  h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
        → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
        o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)
  h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
        Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
        ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)
  h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
        Phat) (q Qhat)
  h_nontrivial : Assumptions.CondSpaceNontrivial μ₁
  h_convex : Assumptions.SliceClassConvex μ₂ μW M
  h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
        valueγ valueα
  h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain
  h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain
  h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ
  h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
        Qhat) normG normK r Φ
  h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃
  h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
        normG normK r valueγ valueα
  h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
        Qhat) normG normK r valueγ valueα L₁ L₂
  h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
        normG normK r ct valueγ valueα L₂
  h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
        normK r ct valueγ valueα L₁
  h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
        normK χ r
  h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
        χ r ct Lχ₂ Lχ₃
  h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
        (p Phat) (q Qhat) normG normK χ γClass αClass true false
  h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q
  h_quantile : 1 / 2 < ξ ∧ ξ < 1
  h_floorConstant : 0 < cmin
  h_affine : Assumptions.MixedBiasAffineScore ρ
  h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ

end Papers.GeneralFunctional

end Pin70SourcePart0

section Pin70SourcePart1
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ

/-- [This legacy bundle records the complete supplying hypotheses of the non-affine lower theorem, including its additional curvature condition and no assumed rate conclusion.](goal) -/
structure NonaffineSupplyingHypotheses : Prop where
  h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
  h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG
  h_normK : IsDirectionNorm (μ₁.prod μ₂) normK
  h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
        → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
        o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)
  h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
        Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
        ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)
  h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
        Phat) (q Qhat)
  h_nontrivial : Assumptions.CondSpaceNontrivial μ₁
  h_convex : Assumptions.SliceClassConvex μ₂ μW M
  h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
        valueγ valueα
  h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain
  h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain
  h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ
  h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
        Qhat) normG normK r Φ
  h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃
  h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
        normG normK r valueγ valueα
  h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
        Qhat) normG normK r valueγ valueα L₁ L₂
  h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
        normG normK r ct valueγ valueα L₂
  h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
        normK r ct valueγ valueα L₁
  h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
        normK χ r
  h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
        χ r ct Lχ₂ Lχ₃
  h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
        (p Phat) (q Qhat) normG normK χ γClass αClass true true
  h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q
  h_quantile : 1 / 2 < ξ ∧ ξ < 1
  h_floorConstant : 0 < cmin

end Papers.GeneralFunctional

end Pin70SourcePart1

section Pin70SourcePart2
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelAffineSourceDraft
open ConditionalFamilySourceDraft FixedKernelUniformSourceDraft

/-- [On one marginal full-measure set, every scalar comparison score has an integrable conditional section and its conditional Taylor remainder has mean zero. The individual random remainder need not vanish pointwise.](goal) Use [the reference spaces](hyp:Z,W), [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the score-derivative version](hyp:a), [the finite-fibre zero kernel score moment](hyp:hMoment), [the genuine local kernel derivative domain](hyp:hDerivative), [the affine-score representation](hyp:hAffine). -/
lemma affine_kernel_fibre_remainder_zero
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ a : Z → ℝ)
    (hMoment : KernelScoreMoment P κ ρ γ)
    (hDerivative : SharedKernelDerivativeDomain P κ ρ γ a)
    (hAffine : Assumptions.UpperAffineSubcase ρ) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z), ∀ g : ℝ,
      Integrable (fun w => ρ (z,w) g) (κ z) ∧
      Integrable (fun w => ρ (z,w) g - ρ (z,w) (γ z) - a z * (g-γ z)) (κ z) ∧
      (∫ w, ρ (z,w) g - ρ (z,w) (γ z) - a z * (g-γ z) ∂κ z) = 0 := by
  let : IsMarkovKernel κ := hMoment.1.1
  filter_upwards [hMoment.2,hDerivative.2] with z hzM hzD
  obtain ⟨δ,hδ,hLocal⟩ := hzD.1
  let s := δ/2
  have hs : s ≠ 0 := ne_of_gt (half_pos hδ)
  have hShift : Integrable (fun w => ρ (z,w) (γ z+s)) (κ z) :=
    hLocal s ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
  have hSlope : Integrable (fun w => ρ (z,w) 1-ρ (z,w) 0) (κ z) := by
    apply ((hShift.sub hzM.1).div_const s).congr
    exact Filter.Eventually.of_forall (fun w => by
      change (ρ (z,w) (γ z+s)-ρ (z,w) (γ z))/s = ρ (z,w) 1-ρ (z,w) 0
      rw [GeneralUpperBiasComponents.affine_difference _ (hAffine (z,w))]
      field_simp [hs]
      ring)
  intro g
  have hScore : Integrable (fun w => ρ (z,w) g) (κ z) := by
    apply (hzM.1.add (hSlope.const_mul (g-γ z))).congr
    exact Filter.Eventually.of_forall (fun w => by
      change ρ (z,w) (γ z)+(g-γ z)*(ρ (z,w) 1-ρ (z,w) 0) = ρ (z,w) g
      have h := GeneralUpperBiasComponents.affine_difference _ (hAffine (z,w)) g (γ z)
      nlinarith)
  have hRem : Integrable
      (fun w => ρ (z,w) g-ρ (z,w) (γ z)-a z*(g-γ z)) (κ z) :=
    (hScore.sub hzM.1).sub (integrable_const _)
  have hTrue1 : Integrable (fun w => ρ (z,w) (γ z)*(1 : ℝ)) (κ z) := by
    simpa only [mul_one] using hzM.1
  have hD1 : HasDerivAt
      (fun t => (∫ w, ρ (z,w) (γ z+t)*(1 : ℝ) ∂κ z)/(∫ _w, (1 : ℝ) ∂κ z))
      (a z) 0 := by
    simpa [kernelScoreMean] using hzD.2.1
  refine ⟨hScore,hRem,?_⟩
  have hZero := GeneralUpperBiasComponents.affine_fiber_remainder_zero (κ z)
    (fun _ => (1 : ℝ)) (fun w t => ρ (z,w) t) (γ z) g (a z)
    (integrable_const _) hTrue1 (by simpa only [mul_one] using hRem)
    (by simp) hD1 (fun w => hAffine (z,w))
  simpa only [mul_one] using hZero

/-- [Affine scores satisfy the universal local conditional remainder condition with coefficient zero, on the same source kernel and comparison domain.](goal) Use [the reference spaces](hyp:Z,W), [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the score-derivative version](hyp:a), [the nuisance function domain](hyp:domain), [the conditional remainder radius](hyp:r2), [the positive comparison radius](hyp:hr2), [the finite-fibre zero kernel score moment](hyp:hMoment), [the genuine local kernel derivative domain](hyp:hDerivative), [the affine-score representation](hyp:hAffine). -/
lemma affine_kernel_source_remainder_coefficient_zero
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ a : Z → ℝ)
    (domain : Set (Z → ℝ)) (r2 : ℝ) (hr2 : 0 < r2)
    (hMoment : KernelScoreMoment P κ ρ γ)
    (hDerivative : SharedKernelDerivativeDomain P κ ρ γ a)
    (hAffine : Assumptions.UpperAffineSubcase ρ) :
    KernelScoreSecondOrderRemainder P κ ρ γ a domain 0 r2 := by
  have hAll := affine_kernel_fibre_remainder_zero P κ ρ γ a hMoment hDerivative hAffine
  refine ⟨le_rfl,hr2,?_⟩
  intro g _hg _hLp _hRadius
  have hFibre : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      Integrable (fun w => ρ (z,w) (g z)-ρ (z,w) (γ z)-a z*(g z-γ z)) (κ z) :=
    hAll.mono (fun z hz => (hz (g z)).2.1)
  have hZero : kernelRemainder κ ρ γ g a =ᵐ[(trainingMarginal P : Measure Z)] 0 :=
    hAll.mono (fun z hz => (hz (g z)).2.2)
  have hInt : Integrable (kernelRemainder κ ρ γ g a) (trainingMarginal P : Measure Z) :=
    (integrable_zero Z ℝ (trainingMarginal P : Measure Z)).congr hZero.symm
  refine ⟨hFibre,hInt,?_⟩
  have hAbsZero : (fun z => |kernelRemainder κ ρ γ g a z|) =ᵐ[(trainingMarginal P : Measure Z)] 0 :=
    hZero.mono (fun z hz => by simp only [hz,Pi.zero_apply,abs_zero])
  simpa using (le_of_eq (integral_congr_ae hAbsZero))

/-- [For every scalar comparison on one common full-measure covariate set, the conditional score mean equals its actual derivative times the nuisance difference.](goal) Use [the reference spaces](hyp:Z,W), [the training probability law](hyp:P), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the score-derivative version](hyp:a), [the finite-fibre zero kernel score moment](hyp:hMoment), [the genuine local kernel derivative domain](hyp:hDerivative), [the affine-score representation](hyp:hAffine). -/
lemma affine_kernel_mean_difference
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ a : Z → ℝ)
    (hMoment : KernelScoreMoment P κ ρ γ)
    (hDerivative : SharedKernelDerivativeDomain P κ ρ γ a)
    (hAffine : Assumptions.UpperAffineSubcase ρ) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z), ∀ g : ℝ,
      kernelScoreMean κ ρ z g = a z * (g-γ z) := by
  let : IsMarkovKernel κ := hMoment.1.1
  have hAll := affine_kernel_fibre_remainder_zero P κ ρ γ a hMoment hDerivative hAffine
  filter_upwards [hAll,hMoment.2] with z hz hm
  intro g
  have hZero := (hz g).2.2
  have hConstInt : Integrable (fun _w : W => a z*(g-γ z)) (κ z) := integrable_const _
  have hSub := integral_sub ((hz g).1.sub hm.1) hConstInt
  have hDiff := integral_sub (hz g).1 hm.1
  simp only [Pi.sub_apply] at hSub hDiff
  rw [hSub,hDiff] at hZero
  have hRoot : (∫ w, ρ (z,w) (γ z) ∂κ z) = 0 := hm.2
  simp only [hRoot,sub_zero] at hZero
  have hConst : (∫ _w, a z*(g-γ z) ∂κ z) = a z*(g-γ z) := by simp
  rw [hConst] at hZero
  exact sub_eq_zero.mp hZero

end Papers.GeneralFunctional.FixedKernelAffineSourceDraft

end Pin70SourcePart2

section Pin70SourcePart3
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelAffineSourceDraft
open ConditionalFamilySourceDraft FixedKernelUniformSourceDraft
/-- [The same candidate-uniform upper inputs can use quadratic remainder constant zero when the score is affine, retaining the actual kernel, target extension and all other source constants.](goal) Use [the reference spaces](hyp:Z,W), [the reference measures](hyp:μZ,μW), [the nuisance error radii](hyp:εd,εa), [the actual candidate laws](hyp:candidates), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the target moment map](hyp:m₁), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the fitted auxiliary version](hyp:ahat), [the nuisance function domain](hyp:domain), [the candidate-uniform upper inputs](hyp:U), [the affine-score representation](hyp:hAffine). -/
def affine_zero_uniform_inputs
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (candidates : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (γhat ahat : Z → ℝ) (domain : Set (Z → ℝ)) (εd εa : ℝ≥0)
    (U : FixedKernelCandidateUniformInputs μZ μW candidates p κ ρ m₁ γ γhat ahat domain εd εa)
    (hAffine : Assumptions.UpperAffineSubcase ρ) :
    FixedKernelCandidateUniformInputs μZ μW candidates p κ ρ m₁ γ γhat ahat domain εd εa where
  A := U.A
  Cm := U.Cm
  Cρ := U.Cρ
  C := U.C
  C2 := 0
  r2 := U.r2
  density := U.density
  extension := U.extension
  derivative := U.derivative
  weight := U.weight
  mean := U.mean
  per_candidate := by
    intro PQ hPQ
    let I := U.per_candidate PQ hPQ
    exact {
      hA := I.hA
      hC2 := le_rfl
      hMoment := I.hMoment
      hLip := I.hLip
      hR := affine_kernel_source_remainder_coefficient_zero PQ.1 (κ PQ.1) ρ (γ PQ.1) (U.derivative PQ.1) domain U.r2 I.hR.2.1 I.hMoment I.hSourceDerivative.2 hAffine
      hHat := I.hHat
      hw := I.hw
      hHatB := I.hHatB
      hwB := I.hwB
      hSourceDerivative := I.hSourceDerivative
      hWeight := I.hWeight
      hD := I.hD
      hErr := I.hErr
      hRadius := I.hRadius
      hDB := I.hDB
      hErrB := I.hErrB
      hTrueDomain := I.hTrueDomain
      hFitDomain := I.hFitDomain
      hExt := I.hExt
      hMeas := I.hMeas
      hU := I.hU
      hM := I.hM
    }

/-- [For affine scores the uniform quantile bound has only the mixed product and inverse-square-root sample terms, using the derived zero conditional remainder.](goal) Use [the reference spaces](hyp:Z,W), [the reference measures](hyp:μZ,μW), [the nuisance error radii](hyp:εd,εa), [the actual candidate laws](hyp:candidates), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the target moment map](hyp:m₁), [the true regression version](hyp:γ), [the fitted regression](hyp:γhat), [the fitted auxiliary version](hyp:ahat), [the nuisance function domain](hyp:domain), [the candidate-uniform upper inputs](hyp:U), [the affine-score representation](hyp:hAffine), [the quantile level](hyp:ξ), [the required quantile interval](hyp:hξ), [the quantile’s upper bound](hyp:hξ1). -/
theorem affine_fixed_kernel_candidate_quantile
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (candidates : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (γhat ahat : Z → ℝ) (domain : Set (Z → ℝ)) (εd εa : ℝ≥0)
    (U : FixedKernelCandidateUniformInputs μZ μW candidates p κ ρ m₁ γ γhat ahat domain εd εa)
    (hAffine : Assumptions.UpperAffineSubcase ρ)
    (ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ PQ ∈ candidates, ∀ n : ℕ, ∀ hn : 0 < n,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (U.C*(εa : ℝ)*(εd : ℝ) +
          (U.Cm+U.A*U.Cρ)*(Real.sqrt n)⁻¹)) := by
  have h := fixed_kernel_candidate_uniform_quantile μZ μW candidates p κ ρ m₁ γ γhat ahat domain
    εd εa (affine_zero_uniform_inputs μZ μW candidates p κ ρ m₁ γ γhat ahat domain εd εa U hAffine)
    ξ hξ hξ1
  simpa only [affine_zero_uniform_inputs, mul_zero, zero_mul, add_zero] using h
end Papers.GeneralFunctional.FixedKernelAffineSourceDraft

end Pin70SourcePart3

section Pin70SourcePart4
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelPin70SourceDraft
open ConditionalFamilySourceDraft FixedKernelUniformSourceDraft

/-- [One envelope fixes all six upper constants and the source functions before nuisance radii and candidate laws, with the conditional kernel depending only on the training law.](goal) Use [the reference spaces](hyp:Z,W), [the reference measures](hyp:μZ,μW), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the score-derivative version](hyp:a), [the chosen conditional score family](hyp:mean), [the target moment map](hyp:m₁), [the nuisance function domain](hyp:domain), [the fitted regression](hyp:γhat), [the fitted auxiliary version](hyp:ahat). -/
structure SixConstantKernelEnvelope
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (domain : Set (Z → ℝ))
    (γhat ahat : Z → ℝ) where
  A : ℝ
  Cm : ℝ
  Cρ : ℝ
  C : ℝ
  C2 : ℝ
  r2 : ℝ
  radius_positive : 0 < r2
  density : ∀ PQ ∈ model, RepresentsDensity (μZ.prod μW) PQ.1 (p PQ.1)
  extension : ∀ PQ : ProbabilityMeasure (Z × W) × ProbabilityMeasure Z,
    StrongDual ℝ (PopulationL2 PQ.1)
  target_extension : ∀ PQ ∈ model,
    RieszMomentComponents.IsTargetMomentExtension PQ.1 PQ.2 m₁ domain (extension PQ)
  weight : (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) → Z → ℝ
  per_radii : ∀ εd εa : ℝ≥0, (εd : ℝ) ≤ r2 →
    ∀ PQ, ∀ hPQ : PQ ∈ fittedUncertaintyClass model γ α γhat ahat εd εa,
      FixedKernelUpperSourceInputs μZ μW PQ.1 (κ PQ.1) PQ.2 m₁
        (extension PQ) domain (p PQ.1) ρ (γ PQ.1) γhat (a PQ.1) ahat (weight PQ) (mean PQ.1)
        A C C2 Cm Cρ (density PQ hPQ.1) r2 εd εa

/-- [At any admitted pair of error radii, the same envelope supplies the candidate-uniform upper inputs with its constants unchanged.](goal) Use [the reference spaces](hyp:Z,W,E), [the reference measures](hyp:μZ,μW), [the nuisance error radii](hyp:εd,εa), [the law-pair model](hyp:model), [the training density presentation](hyp:p), [the actual fixed conditional kernel](hyp:κ), [the observation score](hyp:ρ), [the true regression version](hyp:γ), [the auxiliary version](hyp:α), [the score-derivative version](hyp:a), [the chosen conditional score family](hyp:mean), [the target moment map](hyp:m₁), [the nuisance function domain](hyp:domain), [the fitted regression](hyp:γhat), [the fitted auxiliary version](hyp:ahat), [the fitted error’s inclusion in the remainder radius](hyp:hRadius). -/
def envelope_at_radii
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (domain : Set (Z → ℝ)) (γhat ahat : Z → ℝ)
    (E : SixConstantKernelEnvelope μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat)
    (εd εa : ℝ≥0) (hRadius : (εd : ℝ) ≤ E.r2) :
    FixedKernelCandidateUniformInputs μZ μW
      (fittedUncertaintyClass model γ α γhat ahat εd εa) p κ ρ m₁ γ γhat ahat domain εd εa where
  A := E.A
  Cm := E.Cm
  Cρ := E.Cρ
  C := E.C
  C2 := E.C2
  r2 := E.r2
  density := fun PQ hPQ => E.density PQ hPQ.1
  extension := E.extension
  derivative := a
  weight := E.weight
  mean := mean
  per_candidate := E.per_radii εd εa hRadius
end Papers.GeneralFunctional.FixedKernelPin70SourceDraft

end Pin70SourcePart4

section Pin70SourcePart5
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelPin70SourceDraft
open FixedKernelUniformSourceDraft FixedKernelAffineSourceDraft
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


variable
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)
  (a : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (mean : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ → ℝ)

/-- [The legacy overview inputs combine the appropriate conditional lower-theorem bundle and one uniform upper envelope. They contain no assumed rate conclusion and are distinct from the final source-rebased lower inputs.](goal) -/
structure FixedKernelPin70SupplyingInputs where
  lower : MixedBiasSupplyingHypotheses (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) ∨ NonaffineSupplyingHypotheses (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)
  upper : SixConstantKernelEnvelope (μ₁.prod μ₂) μW model p κ ρ γ α a mean m₁ domain
    (γ Phat) (α Phat Qhat)

/-- [Either supplying lower branch implies the required quantile interval.](goal) Use [the legacy conditional overview inputs](hyp:S). -/
lemma supplying_inputs_quantile (S : FixedKernelPin70SupplyingInputs (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) κ a mean) : 1 / 2 < ξ ∧ ξ < 1 := by
  rcases S.lower with H | H
  · exact H.h_quantile
  · exact H.h_quantile

-- keep: Currently unused saved-checkpoint/API compatibility endpoint fixed_kernel_pin70_supplied_overview in FixedKernelSourceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The legacy supplying inputs give the appropriate lower rate together with candidate-uniform attainability. The affine branch has no squared-regression term. This is a conditional legacy composition, not the final source-rebased lower interface.](goal) Use [the legacy conditional overview inputs](hyp:S). -/
theorem fixed_kernel_pin70_supplied_overview (S : FixedKernelPin70SupplyingInputs (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) κ a mean) :
    ((∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) (supplying_inputs_quantile (S := S)).1, (supplying_inputs_quantile (S := S)).2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))) ∧ (∀ εg εa : ℝ≥0, (εg : ℝ) ≤ S.upper.r2 →
      ∀ PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa,
      ∀ N : ℕ, ∀ hN : 0 < N,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 N)
        (fun sample => Definitions.DmlEstimator N hN m₁ ρ (γ Phat) (α Phat Qhat) sample.1 sample.2)
        (Definitions.CsTargetFunctional m₁ γ PQ.1 PQ.2) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (S.upper.C*(εa : ℝ)*(εg : ℝ) +
          (S.upper.Cm+S.upper.A*S.upper.Cρ)*(Real.sqrt N)⁻¹)))) ∨ ((∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) (supplying_inputs_quantile (S := S)).1, (supplying_inputs_quantile (S := S)).2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))) ∧ (∀ εg εa : ℝ≥0, (εg : ℝ) ≤ S.upper.r2 →
      ∀ PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa,
      ∀ N : ℕ, ∀ hN : 0 < N,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 N)
        (fun sample => Definitions.DmlEstimator N hN m₁ ρ (γ Phat) (α Phat Qhat) sample.1 sample.2)
        (Definitions.CsTargetFunctional m₁ γ PQ.1 PQ.2) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (S.upper.C*(εa : ℝ)*(εg : ℝ) + S.upper.A*S.upper.C2*(εg : ℝ)^2 +
          (S.upper.Cm+S.upper.A*S.upper.Cρ)*(Real.sqrt N)⁻¹)))) := by
  rcases S.lower with H | H
  · left
    constructor
    · exact MainMixedBiasLaw
        (μ₁ := μ₁)
        (μ₂ := μ₂)
        (μW := μW)
        (M := M)
        (p := p)
        (q := q)
        (coupling := coupling)
        (Phat := Phat)
        (Qhat := Qhat)
        (normG := normG)
        (normK := normK)
        (m₁ := m₁)
        (ρ := ρ)
        (νm := νm)
        (νρ := νρ)
        (domain := domain)
        (γClass := γClass)
        (αClass := αClass)
        (Γγ := Γγ)
        (Γα := Γα)
        (valueγ := valueγ)
        (valueα := valueα)
        (Φ := Φ)
        (r := r)
        (ct := ct)
        (L₁ := L₁)
        (L₂ := L₂)
        (Lχ₂ := Lχ₂)
        (Lχ₃ := Lχ₃)
        (cmin := cmin)
        (ξ := ξ)
        (h_anchor := H.h_anchor)
        (h_normG := H.h_normG)
        (h_normK := H.h_normK)
        (h_normModG := H.h_normModG)
        (h_normModK := H.h_normModK)
        (h_density := H.h_density)
        (h_nontrivial := H.h_nontrivial)
        (h_convex := H.h_convex)
        (h_slice := H.h_slice)
        (h_riesz := H.h_riesz)
        (h_integrable := H.h_integrable)
        (h_representation := H.h_representation)
        (h_dominated := H.h_dominated)
        (h_neighborhood := H.h_neighborhood)
        (h_nuisanceC2 := H.h_nuisanceC2)
        (h_nuisanceBounds := H.h_nuisanceBounds)
        (h_remainder := H.h_remainder)
        (h_change := H.h_change)
        (h_targetC2 := H.h_targetC2)
        (h_hessian := H.h_hessian)
        (h_directions := H.h_directions)
        (h_owner := H.h_owner)
        (h_quantile := H.h_quantile)
        (h_floorConstant := H.h_floorConstant)
        (h_affine := H.h_affine)
        (h_score := H.h_score)
    · intro εg εa hRadius
      let U := envelope_at_radii (μ₁.prod μ₂) μW model p κ ρ γ α a mean m₁ domain
        (γ Phat) (α Phat Qhat) S.upper εg εa hRadius
      have hQuant := supplying_inputs_quantile (S := S)
      have hAffine : Assumptions.UpperAffineSubcase ρ := H.h_affine
      simpa only [U, envelope_at_radii, Definitions.CsTargetFunctional] using
        affine_fixed_kernel_candidate_quantile (μ₁.prod μ₂) μW
          (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa)
          p κ ρ m₁ γ (γ Phat) (α Phat Qhat) domain εg εa U hAffine ξ
          (lt_trans (by norm_num) hQuant.1) hQuant.2
  · right
    constructor
    · exact MainLaw
        (μ₁ := μ₁)
        (μ₂ := μ₂)
        (μW := μW)
        (M := M)
        (p := p)
        (q := q)
        (coupling := coupling)
        (Phat := Phat)
        (Qhat := Qhat)
        (normG := normG)
        (normK := normK)
        (m₁ := m₁)
        (ρ := ρ)
        (νm := νm)
        (νρ := νρ)
        (domain := domain)
        (γClass := γClass)
        (αClass := αClass)
        (Γγ := Γγ)
        (Γα := Γα)
        (valueγ := valueγ)
        (valueα := valueα)
        (Φ := Φ)
        (r := r)
        (ct := ct)
        (L₁ := L₁)
        (L₂ := L₂)
        (Lχ₂ := Lχ₂)
        (Lχ₃ := Lχ₃)
        (cmin := cmin)
        (ξ := ξ)
        (h_anchor := H.h_anchor)
        (h_normG := H.h_normG)
        (h_normK := H.h_normK)
        (h_normModG := H.h_normModG)
        (h_normModK := H.h_normModK)
        (h_density := H.h_density)
        (h_nontrivial := H.h_nontrivial)
        (h_convex := H.h_convex)
        (h_slice := H.h_slice)
        (h_riesz := H.h_riesz)
        (h_integrable := H.h_integrable)
        (h_representation := H.h_representation)
        (h_dominated := H.h_dominated)
        (h_neighborhood := H.h_neighborhood)
        (h_nuisanceC2 := H.h_nuisanceC2)
        (h_nuisanceBounds := H.h_nuisanceBounds)
        (h_remainder := H.h_remainder)
        (h_change := H.h_change)
        (h_targetC2 := H.h_targetC2)
        (h_hessian := H.h_hessian)
        (h_directions := H.h_directions)
        (h_owner := H.h_owner)
        (h_quantile := H.h_quantile)
        (h_floorConstant := H.h_floorConstant)
    · intro εg εa hRadius
      let U := envelope_at_radii (μ₁.prod μ₂) μW model p κ ρ γ α a mean m₁ domain
        (γ Phat) (α Phat Qhat) S.upper εg εa hRadius
      have hQuant := supplying_inputs_quantile (S := S)
      simpa only [U, envelope_at_radii, Definitions.CsTargetFunctional] using
        fixed_kernel_candidate_uniform_quantile (μ₁.prod μ₂) μW
          (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa)
          p κ ρ m₁ γ (γ Phat) (α Phat Qhat) domain εg εa U ξ
          (lt_trans (by norm_num) hQuant.1) hQuant.2
end Papers.GeneralFunctional.FixedKernelPin70SourceDraft

end Pin70SourcePart5

