module

public import Papers.GeneralFunctional.Helpers.EQDPlanObjects
public import Papers.GeneralFunctional.EqdSmoothDirectionComponents
public import Papers.GeneralFunctional.EqdExponentialComponents
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Papers.GeneralFunctional.Case1FeasibilityComponents
public import Papers.GeneralFunctional.Helpers.NuisanceRegularity
public import Papers.GeneralFunctional.Helpers.TargetRegularity
public import Papers.GeneralFunctional.Helpers.Representation
public import Papers.GeneralFunctional.BumpedSliceL2ReviewProposal
public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Papers.GeneralFunctional.EqdVerificationComponents

/-!
# EqdJointFamilyComponents

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

/-!
checked source, UNAPPLIED SOURCE-SCOPE PROPOSAL.
The existing separate-section domain, EqdSliceClass, all proofs and the full weak
candidate class remain unchanged. This new domain records the usual joint-map
reading of the three continuous partial derivatives stated for the slice h.
It requires NO new mixed derivative, no third slice outcome derivative and no
topology on the outer covariate type. The canonical source binding is undecided.
-/

open MeasureTheory Set

namespace Papers.GeneralFunctional.EqdJointSliceScopeProposal

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the raw real physical slice](hyp:h), [the slice satisfies the original positive integrable EQD domain, its almost-everywhere density bounds and doubled derivative budgets, with C1 dose/C2 outcome sections and joint continuity on the physical square of the dose, first-outcome and second-outcome within-derivative maps](goal). -/
def sourceCanonicalJointSliceDomain
    (l u CX CY₁ CY₂ : ℝ) (h : ℝ × ℝ → ℝ) : Prop :=
  eqdPlanSliceDomain l u CX CY₁ CY₂ h ∧
  ContinuousOn
    (fun ty : ℝ × ℝ =>
      derivWithin (fun v => h (v, ty.2)) (Icc (0 : ℝ) 1) ty.1)
    ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) ∧
  ContinuousOn
    (fun ty : ℝ × ℝ =>
      derivWithin (fun v => h (ty.1, v)) (Icc (0 : ℝ) 1) ty.2)
    ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) ∧
  ContinuousOn
    (fun ty : ℝ × ℝ =>
      derivWithin
        (fun v => derivWithin (fun z => h (ty.1, z)) (Icc (0 : ℝ) 1) v)
        (Icc (0 : ℝ) 1) ty.2)
    ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint jointSliceDomain_implies_existing in EqdJointFamilyComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the raw real physical slice](hyp:h), [the complete positive integrable joint source slice condition](hyp:hJoint), [the joint source slice retains the entire original positive integrable EQD slice-domain certificate](goal). -/
lemma jointSliceDomain_implies_existing
    (l u CX CY₁ CY₂ : ℝ) (h : ℝ × ℝ → ℝ)
    (hJoint : sourceCanonicalJointSliceDomain l u CX CY₁ CY₂ h) :
    eqdPlanSliceDomain l u CX CY₁ CY₂ h :=
  hJoint.1

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the carrier consists of real unit-square slices positive at every physical point and integrable under the product interval reference, with almost-everywhere bounds l/2 and 2u, C1 dose/C2 outcome sections, pointwise doubled derivative budgets and joint continuity of the three prescribed within-derivative maps](goal). -/
def SourceJointSliceCarrier (l u CX CY₁ CY₂ : ℝ) :=
  {h : ℝ × ℝ → ℝ // sourceCanonicalJointSliceDomain l u CX CY₁ CY₂ h}

-- keep: Currently unused saved-checkpoint/API compatibility endpoint forgetJointSlice in EqdJointFamilyComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the actual constrained joint slice](hyp:h), [forgetting the extra joint-continuity fields returns the same real slice with its complete original positive integrable EQD-domain certificate](goal). -/
def forgetJointSlice (l u CX CY₁ CY₂ : ℝ)
    (h : SourceJointSliceCarrier l u CX CY₁ CY₂) :
    {h : ℝ × ℝ → ℝ // eqdPlanSliceDomain l u CX CY₁ CY₂ h} :=
  ⟨h.val,h.property.1⟩

end Papers.GeneralFunctional.EqdJointSliceScopeProposal


/-!
checked source compositional proof candidates for the approved joint slice scope.
No actual family endpoint is claimed until its input jet certificates are
derived from that family's explicit recipe. All old domain/bound proofs remain.
-/

open MeasureTheory Set
open scoped Topology

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- [the physical interval is the closed real unit interval](goal). -/
abbrev interval : Set ℝ := Icc (0 : ℝ) 1
/-- [the physical square is the product of two closed real unit intervals](goal). -/
abbrev square : Set (ℝ × ℝ) := interval ×ˢ interval

/-- For [the raw real physical slice](hyp:h), [the real slice has C1 treatment sections and C2 outcome sections on the closed unit intervals, and its dose, first-outcome and second-outcome within-derivative maps are jointly continuous on the physical square](goal). -/
def PhysicalJointRegularity (h : ℝ × ℝ → ℝ) : Prop :=
  (∀ y ∈ interval, ContDiffOn ℝ 1 (fun t => h (t,y)) interval) ∧
  (∀ t ∈ interval, ContDiffOn ℝ 2 (fun y => h (t,y)) interval) ∧
  ContinuousOn (fun z : ℝ × ℝ =>
    derivWithin (fun v => h (v,z.2)) interval z.1) square ∧
  ContinuousOn (fun z : ℝ × ℝ =>
    derivWithin (fun v => h (z.1,v)) interval z.2) square ∧
  ContinuousOn (fun z : ℝ × ℝ =>
    derivWithin (fun v => derivWithin (fun w => h (z.1,w)) interval v)
      interval z.2) square

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the raw real physical slice](hyp:h), [the full joint source slice condition](hyp:hh), [membership in the complete joint source slice domain supplies the physical section smoothness and joint continuity of all three prescribed derivative maps](goal). -/
lemma joint_domain_regular (l u CX CY CYY : ℝ) (h : ℝ × ℝ → ℝ)
    (hh : EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY h) :
    PhysicalJointRegularity h :=
  ⟨hh.1.2.2.2.1,hh.1.2.2.2.2.1,hh.2.1,hh.2.2.1,hh.2.2.2⟩

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the raw real physical slice](hyp:h), [the original positive integrable smooth physical slice certificate](hyp:hOld), [the C1/C2 physical sections and joint continuity of their three prescribed derivative maps](hyp:hJoint), [the original positive integrable slice constraints and the three physical joint derivative fields together give the complete joint source slice condition](goal). -/
lemma joint_domain_of_existing_and_regular
    (l u CX CY CYY : ℝ) (h : ℝ × ℝ → ℝ)
    (hOld : eqdPlanSliceDomain l u CX CY CYY h)
    (hJoint : PhysicalJointRegularity h) :
    EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY h :=
  ⟨hOld,hJoint.2.2.1,hJoint.2.2.2.1,hJoint.2.2.2.2⟩

/-- For [the first real physical function](hyp:f), [the second real physical function](hyp:g), [the physical joint regularity of the first slice](hyp:hf), [the physical joint regularity of the second slice](hyp:hg), [the sum of the two slices has the same physical section smoothness and three joint derivative-continuity fields](goal). -/
lemma physical_joint_add (f g : ℝ × ℝ → ℝ)
    (hf : PhysicalJointRegularity f) (hg : PhysicalJointRegularity g) :
    PhysicalJointRegularity (fun z => f z+g z) := by
  have hT (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (fun v => f (v,y)+g (v,y)) interval t =
        derivWithin (fun v => f (v,y)) interval t+
          derivWithin (fun v => g (v,y)) interval t := by
    exact ((((hf.1 y hy).differentiableOn (by norm_num)) t ht).hasDerivWithinAt.add
      (((hg.1 y hy).differentiableOn (by norm_num)) t ht).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)
  have hY (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (fun v => f (t,v)+g (t,v)) interval y =
        derivWithin (fun v => f (t,v)) interval y+
          derivWithin (fun v => g (t,v)) interval y := by
    exact ((((hf.2.1 t ht).differentiableOn (by norm_num)) y hy).hasDerivWithinAt.add
      (((hg.2.1 t ht).differentiableOn (by norm_num)) y hy).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc_zero_one y hy)
  have hYY (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (fun v => derivWithin (fun w => f (t,w)+g (t,w)) interval v)
        interval y =
      derivWithin (derivWithin (fun w => f (t,w)) interval) interval y+
        derivWithin (derivWithin (fun w => g (t,w)) interval) interval y := by
    rw [derivWithin_congr (fun v hv => hY t v ht hv) (hY t y ht hy)]
    have hf1 : ContDiffOn ℝ 1 (derivWithin (fun w => f (t,w)) interval) interval :=
      (hf.2.1 t ht).derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
    have hg1 : ContDiffOn ℝ 1 (derivWithin (fun w => g (t,w)) interval) interval :=
      (hg.2.1 t ht).derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
    exact ((((hf1.differentiableOn (by norm_num)) y hy).hasDerivWithinAt).add
      (((hg1.differentiableOn (by norm_num)) y hy).hasDerivWithinAt)).derivWithin
      (uniqueDiffOn_Icc_zero_one y hy)
  refine ⟨fun y hy => (hf.1 y hy).add (hg.1 y hy),
    fun t ht => (hf.2.1 t ht).add (hg.2.1 t ht),?_,?_,?_⟩
  · exact (hf.2.2.1.add hg.2.2.1).congr (fun z hz => hT z.1 z.2 hz.1 hz.2)
  · exact (hf.2.2.2.1.add hg.2.2.2.1).congr (fun z hz => hY z.1 z.2 hz.1 hz.2)
  · exact (hf.2.2.2.2.add hg.2.2.2.2).congr (fun z hz => hYY z.1 z.2 hz.1 hz.2)

/-- For [the first real physical function](hyp:f), [the scalar multiplier](hyp:c), [the physical joint regularity of the first slice](hyp:hf), [multiplying the physical slice by the fixed scalar preserves its physical section smoothness and three joint derivative-continuity fields](goal). -/
lemma physical_joint_const_mul (f : ℝ × ℝ → ℝ) (c : ℝ)
    (hf : PhysicalJointRegularity f) :
    PhysicalJointRegularity (fun z => c*f z) := by
  have hT (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (fun v => c*f (v,y)) interval t =
        c*derivWithin (fun v => f (v,y)) interval t := by
    exact ((((hf.1 y hy).differentiableOn (by norm_num)) t ht).hasDerivWithinAt.const_mul c).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)
  have hY (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (fun v => c*f (t,v)) interval y =
        c*derivWithin (fun v => f (t,v)) interval y := by
    exact ((((hf.2.1 t ht).differentiableOn (by norm_num)) y hy).hasDerivWithinAt.const_mul c).derivWithin
      (uniqueDiffOn_Icc_zero_one y hy)
  have hYY (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (fun v => derivWithin (fun w => c*f (t,w)) interval v) interval y =
        c*derivWithin (derivWithin (fun w => f (t,w)) interval) interval y := by
    rw [derivWithin_congr (fun v hv => hY t v ht hv) (hY t y ht hy)]
    have hf1 : ContDiffOn ℝ 1 (derivWithin (fun w => f (t,w)) interval) interval :=
      (hf.2.1 t ht).derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
    exact (((hf1.differentiableOn (by norm_num)) y hy).hasDerivWithinAt.const_mul c).derivWithin
      (uniqueDiffOn_Icc_zero_one y hy)
  refine ⟨fun y hy => contDiffOn_const.mul (hf.1 y hy),
    fun t ht => contDiffOn_const.mul (hf.2.1 t ht),?_,?_,?_⟩
  · exact (continuousOn_const.mul hf.2.2.1).congr (fun z hz => hT z.1 z.2 hz.1 hz.2)
  · exact (continuousOn_const.mul hf.2.2.2.1).congr (fun z hz => hY z.1 z.2 hz.1 hz.2)
  · exact (continuousOn_const.mul hf.2.2.2.2).congr (fun z hz => hYY z.1 z.2 hz.1 hz.2)

/-- For [the raw training density](hyp:p), [the first raw physical direction](hyp:g), [the second raw physical direction](hyp:h), [the first coefficient depending only on the outer covariate](hyp:a), [the second coefficient depending only on the outer covariate](hyp:b), [physical joint regularity of every baseline outer fibre](hyp:hp), [physical joint regularity of every first-direction outer fibre](hyp:hg), [physical joint regularity of every second-direction outer fibre](hyp:hh), [each outer-covariate physical slice of the baseline plus its two outer-coefficient-weighted directions has physical joint regularity](goal). -/
lemma modulated_rectangle_regular {X : Type*}
    (p g h : (X × ℝ) × ℝ → ℝ) (a b : X → ℝ)
    (hp : ∀ x, PhysicalJointRegularity (fun z => p ((x,z.1),z.2)))
    (hg : ∀ x, PhysicalJointRegularity (fun z => g ((x,z.1),z.2)))
    (hh : ∀ x, PhysicalJointRegularity (fun z => h ((x,z.1),z.2))) :
    ∀ x, PhysicalJointRegularity
      (fun z => p ((x,z.1),z.2)+a x*g ((x,z.1),z.2)+b x*h ((x,z.1),z.2)) := by
  intro x
  exact physical_joint_add _ _
    (physical_joint_add _ _ (hp x) (physical_joint_const_mul _ (a x) (hg x)))
    (physical_joint_const_mul _ (b x) (hh x))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint modulated_rectangle_joint_domain in EqdJointFamilyComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the raw training density](hyp:p), [the first raw physical direction](hyp:g), [the second raw physical direction](hyp:h), [the first coefficient depending only on the outer covariate](hyp:a), [the second coefficient depending only on the outer covariate](hyp:b), [physical joint regularity of every baseline outer fibre](hyp:hp), [physical joint regularity of every first-direction outer fibre](hyp:hg), [physical joint regularity of every second-direction outer fibre](hyp:hh), [the original positive integrable/budget slice constraints for the same combined direction at every outer fibre](hyp:hOld), [each physical slice of that same two-direction combination belongs to the complete joint source slice domain, with the original positivity, integrability and budget bounds retained](goal). -/
lemma modulated_rectangle_joint_domain {X : Type*}
    (l u CX CY CYY : ℝ) (p g h : (X × ℝ) × ℝ → ℝ) (a b : X → ℝ)
    (hp : ∀ x, PhysicalJointRegularity (fun z => p ((x,z.1),z.2)))
    (hg : ∀ x, PhysicalJointRegularity (fun z => g ((x,z.1),z.2)))
    (hh : ∀ x, PhysicalJointRegularity (fun z => h ((x,z.1),z.2)))
    (hOld : ∀ x, eqdPlanSliceDomain l u CX CY CYY
      (fun z => p ((x,z.1),z.2)+a x*g ((x,z.1),z.2)+b x*h ((x,z.1),z.2))) :
    ∀ x, EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY
      (fun z => p ((x,z.1),z.2)+a x*g ((x,z.1),z.2)+b x*h ((x,z.1),z.2)) := by
  intro x
  exact joint_domain_of_existing_and_regular _ _ _ _ _ _ (hOld x)
    (modulated_rectangle_regular p g h a b hp hg hh x)

/-- For [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the original globally sectionwise smooth density and budget certificate](hyp:hp), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hm), [the fixed outer covariate](hyp:x), [each physical slice of the same smooth anchor density has all three required joint derivative-continuity fields](goal). -/
lemma anchor_joint_regularity {X : Type*}
    (p : (X × ℝ) × ℝ → ℝ) (l u CX CY CYY : ℝ)
    (hp : EqdSmoothDomain l u CX CY CYY p)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (x : X) :
    PhysicalJointRegularity (fun z => p ((x,z.1),z.2)) := by
  have hJ := EqdAnchorComponents.mixed_basic_continuity p hm x
  exact ⟨(hp x).1,(hp x).2.1,hJ.2.1,hJ.2.2.1,hJ.2.2.2⟩

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source. These compositional identities do not replace the missing
actual core-extension joint jets by an assumption in a source theorem. -/

open MeasureTheory Set
open scoped Topology

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the dose factor](hyp:A), [the outcome factor](hyp:B), [C1 treatment regularity of the dose amplitude](hyp:hA), [C2 regularity of the outcome factor](hyp:hB), [the separable product of the dose coefficient and outcome function has physical joint regularity](goal). -/
lemma physical_joint_separable_product (A B : ℝ → ℝ)
    (hA : ContDiffOn ℝ 1 A interval) (hB : ContDiffOn ℝ 2 B interval) :
    PhysicalJointRegularity (fun z => A z.1*B z.2) := by
  have hA1 : ContinuousOn (derivWithin A interval) interval :=
    ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hA).2
  have hBC1 : ContDiffOn ℝ 1 B interval := hB.of_le (by norm_num)
  have hB1 : ContDiffOn ℝ 1 (derivWithin B interval) interval :=
    hB.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hB2 : ContinuousOn (derivWithin (derivWithin B interval) interval) interval :=
    ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hB1).2
  have hT (t y : ℝ) (ht : t ∈ interval) :
      derivWithin (fun v => A v*B y) interval t = derivWithin A interval t*B y := by
    exact (((hA.differentiableOn (by norm_num)) t ht).hasDerivWithinAt.mul_const (B y)).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)
  have hY (t y : ℝ) (hy : y ∈ interval) :
      derivWithin (fun v => A t*B v) interval y = A t*derivWithin B interval y := by
    exact (((hB.differentiableOn (by norm_num)) y hy).hasDerivWithinAt.const_mul (A t)).derivWithin
      (uniqueDiffOn_Icc_zero_one y hy)
  have hYY (t y : ℝ) (hy : y ∈ interval) :
      derivWithin (fun v => derivWithin (fun w => A t*B w) interval v) interval y =
        A t*derivWithin (derivWithin B interval) interval y := by
    rw [derivWithin_congr (fun v hv => hY t v hv) (hY t y hy)]
    exact (((hB1.differentiableOn (by norm_num)) y hy).hasDerivWithinAt.const_mul (A t)).derivWithin
      (uniqueDiffOn_Icc_zero_one y hy)
  have hAc : ContinuousOn (fun z : ℝ × ℝ => A z.1) square :=
    hA.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hBc : ContinuousOn (fun z : ℝ × ℝ => B z.2) square :=
    hB.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hAP : ContinuousOn (fun z : ℝ × ℝ => derivWithin A interval z.1) square :=
    hA1.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hBP : ContinuousOn (fun z : ℝ × ℝ => derivWithin B interval z.2) square :=
    hB1.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hBPP : ContinuousOn
      (fun z : ℝ × ℝ => derivWithin (derivWithin B interval) interval z.2) square :=
    hB2.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  refine ⟨fun y _ => hA.mul
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => B y) interval),
    fun t _ => (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : ℝ => A t) interval).mul hB,
    ?_,?_,?_⟩
  · exact (hAP.mul hBc).congr (fun z hz => hT z.1 z.2 hz.1)
  · exact (hAc.mul hBP).congr (fun z hz => hY z.1 z.2 hz.2)
  · exact (hAc.mul hBPP).congr (fun z hz => hYY z.1 z.2 hz.2)

/-- For [the extension slice being corrected](hyp:e), [the prescribed partial-integral correction](hyp:dLeft), [the left correction bump](hyp:ηL), [the right correction bump](hyp:ηR), [the partial-outcome integration cutoff](hyp:r), [the physical joint regularity of the extension slice](hyp:he), [C1 treatment regularity of dLeft minus the e-integral from zero to r](hyp:hA), [C1 treatment regularity of the compensating negative full e-integral minus the first correction coefficient](hyp:hB), [C2 regularity of the left outcome correction bump](hyp:hL), [C2 regularity of the right outcome correction bump](hyp:hR), [the explicit two-bump moment correction has physical joint regularity with its original prescribed partial-integral and total-integral correction coefficients](goal). -/
lemma momentCorrection_joint_from_coefficients
    (e : ℝ × ℝ → ℝ) (dLeft ηL ηR : ℝ → ℝ) (r : ℝ)
    (he : PhysicalJointRegularity e)
    (hA : ContDiffOn ℝ 1
      (fun t => dLeft t-∫ y in (0 : ℝ)..r, e (t,y)) interval)
    (hB : ContDiffOn ℝ 1
      (fun t => -(∫ y in (0 : ℝ)..1, e (t,y))-
        (dLeft t-∫ y in (0 : ℝ)..r, e (t,y))) interval)
    (hL : ContDiffOn ℝ 2 ηL interval) (hR : ContDiffOn ℝ 2 ηR interval) :
    PhysicalJointRegularity (fun z => EqdInvariantExtensionComponents.momentCorrection
      (fun y => e (z.1,y)) (dLeft z.1) r ηL ηR z.2) := by
  exact physical_joint_add _ _
    (physical_joint_add _ _ he (physical_joint_separable_product _ ηL hA hL))
    (physical_joint_separable_product _ ηR hB hR)

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source actual-anchor formula proof candidate. This uses only the
existing mixed anchor hypothesis, an existing continuous interior quantile
curve and existing positive density bound. It adds no regularity premise for
the derivative maps being proved continuous. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the raw training density](hyp:p), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hm), [the fixed outer covariate](hyp:x), [the moving quantile curve](hyp:γ), [continuity of the quantile curve on the treatment interval](hyp:hγ), [the moving quantile staying strictly inside the physical outcome interval](hyp:hBand), [the inner outcome-window lower endpoint](hyp:a), [the inner outcome-window upper endpoint](hyp:b), [the lower density parameter](hyp:l), [strict positivity of the inner outcome-window lower endpoint](hyp:ha), [the inner upper outcome endpoint strictly below one](hyp:hb), [strict positivity of the density lower parameter](hyp:hl), [the original strictly positive pointwise density lower bound on this physical square](hyp:hLower), [the first and second ordinary outcome derivatives of the actual alpha-invariant lambda expression are jointly continuous in dose and outcome on the prescribed closed inner outcome window](goal). -/
lemma mixed_lambda_outcome_joint_continuity {X : Type*}
    (p : (X × ℝ) × ℝ → ℝ)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (x : X)
    (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hBand : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ioo (0 : ℝ) 1)
    (a b l : ℝ) (ha : 0 < a) (hb : b < 1) (hl : 0 < l)
    (hLower : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      l ≤ p ((x,t),y)) :
    ContinuousOn (fun z : ℝ × ℝ =>
      deriv (Definitions.AlphaInvariantLambda (fun y => p ((x,z.1),y)) (γ z.1)) z.2)
      ((Icc (0 : ℝ) 1) ×ˢ Icc a b) ∧
    ContinuousOn (fun z : ℝ × ℝ =>
      deriv (deriv (Definitions.AlphaInvariantLambda (fun y => p ((x,z.1),y)) (γ z.1))) z.2)
      ((Icc (0 : ℝ) 1) ×ˢ Icc a b) := by
  let S := Icc (0 : ℝ) 1
  let T := S ×ˢ Icc a b
  let F := fun (n : ℕ) (z : ℝ × ℝ) =>
    iteratedDerivWithin n (fun y => p ((x,z.1),y)) S z.2
  let avg := fun (n : ℕ) (w : ℝ → ℝ) (z : ℝ × ℝ) =>
    ∫ s in (0 : ℝ)..1, w s*F n (z.1,γ z.1+s*(z.2-γ z.1))
  let A := avg 1 (fun _ => 1)
  let B := avg 0 (fun _ => 1)
  let A1 := avg 2 (fun s => s)
  let B1 := avg 1 (fun s => s)
  let A2 := avg 3 (fun s => s*s)
  let B2 := avg 2 (fun s => s*s)
  have hcF (n : ℕ) (hn : n < 4) : ContinuousOn (F n) (S ×ˢ S) := by
    simpa only [F,S,Fin.val_zero,iteratedDerivWithin_zero] using
      EqdAnchorComponents.mixed_continuity p hm x (0 : Fin 2) (⟨n,hn⟩ : Fin 4)
  have hcAvg (n : ℕ) (hn : n < 4) (w : ℝ → ℝ)
      (hw : ContinuousOn w S) : ContinuousOn (avg n w) T := by
    exact EqdExponentialComponents.segment_average_joint_continuous
      (F n) 0 1 (hcF n hn) γ hγ
      (fun t ht => Ioo_subset_Icc_self (hBand t ht)) w hw a b ha.le hb.le
  have hAc : ContinuousOn A T := hcAvg 1 (by decide) _ continuousOn_const
  have hBc : ContinuousOn B T := hcAvg 0 (by decide) _ continuousOn_const
  have hA1c : ContinuousOn A1 T := hcAvg 2 (by decide) _ continuous_id.continuousOn
  have hB1c : ContinuousOn B1 T := hcAvg 1 (by decide) _ continuous_id.continuousOn
  have hA2c : ContinuousOn A2 T := hcAvg 3 (by decide) _
    (continuous_id.mul continuous_id).continuousOn
  have hB2c : ContinuousOn B2 T := hcAvg 2 (by decide) _
    (continuous_id.mul continuous_id).continuousOn
  have hPos (t v : ℝ) (ht : t ∈ S) (hv : v ∈ Ioo (0 : ℝ) 1) :
      0 < B (t,v) := by
    have hpC := EqdInvariantMeasurableComponents.mixed_y_C3 p hm x t ht
    have h := EqdInvariantBoundsComponents.segment_average_lower
      (fun y => p ((x,t),y)) (γ t) v l hpC.continuousOn
      (Ioo_subset_Icc_self (hBand t ht)) (Ioo_subset_Icc_self hv) (hLower t ht)
    apply hl.trans_le
    simpa only [B,avg,F,S,iteratedDerivWithin_zero,one_mul] using h
  have hY (y : ℝ) (hy : y ∈ Icc a b) : y ∈ Ioo (0 : ℝ) 1 :=
    ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩
  have hPosT (z : ℝ × ℝ) (hz : z ∈ T) : B z ≠ 0 :=
    (hPos z.1 z.2 hz.1 (hY z.2 hz.2)).ne'
  have hFormulas (t y : ℝ) (ht : t ∈ S) (hy : y ∈ Ioo (0 : ℝ) 1) :
      deriv (Definitions.AlphaInvariantLambda (fun v => p ((x,t),v)) (γ t)) y =
        (A1 (t,y)*B (t,y)-A (t,y)*B1 (t,y))/(B (t,y))^2 ∧
      deriv (deriv (Definitions.AlphaInvariantLambda (fun v => p ((x,t),v)) (γ t))) y =
        ((A2 (t,y)*B (t,y)-A (t,y)*B2 (t,y))*(B (t,y))^2-
          (A1 (t,y)*B (t,y)-A (t,y)*B1 (t,y))*(2*B (t,y)*B1 (t,y)))/
          ((B (t,y))^2)^2 := by
    have hDA (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (fun y => A (t,y)) (A1 (t,v)) v := by
      simpa only [A,A1,avg,F,S,one_mul] using
        EqdLambdaBoundsComponents.mixed_weighted_average_outcome_derivative
          p hm x t ht 1 (by decide) (γ t) v (hBand t ht) hv
          (fun _ : ℝ => 1) continuousOn_const
    have hDB (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (fun y => B (t,y)) (B1 (t,v)) v := by
      simpa only [B,B1,avg,F,S,one_mul] using
        EqdLambdaBoundsComponents.mixed_weighted_average_outcome_derivative
          p hm x t ht 0 (by decide) (γ t) v (hBand t ht) hv
          (fun _ : ℝ => 1) continuousOn_const
    have hDA1 : HasDerivAt (fun y => A1 (t,y)) (A2 (t,y)) y :=
      EqdLambdaBoundsComponents.mixed_weighted_average_outcome_derivative
        p hm x t ht 2 (by decide) (γ t) y (hBand t ht) hy
        (fun s => s) continuous_id.continuousOn
    have hDB1 : HasDerivAt (fun y => B1 (t,y)) (B2 (t,y)) y :=
      EqdLambdaBoundsComponents.mixed_weighted_average_outcome_derivative
        p hm x t ht 1 (by decide) (γ t) y (hBand t ht) hy
        (fun s => s) continuous_id.continuousOn
    have hQ := EqdLambdaBoundsComponents.quotient_second_derivative
      (fun y => A (t,y)) (fun y => B (t,y))
      (fun y => A1 (t,y)) (fun y => B1 (t,y))
      (fun y => A2 (t,y)) (fun y => B2 (t,y)) y hDA hDB hDA1 hDB1 hy
      (fun v hv => (hPos t v ht hv).ne')
    have hpC := EqdInvariantMeasurableComponents.mixed_y_C3 p hm x t ht
    have hEq : Definitions.AlphaInvariantLambda (fun v => p ((x,t),v)) (γ t)
        =ᶠ[𝓝 y] (fun v => A (t,v)/B (t,v)) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
      simpa only [A,B,avg,F,S,iteratedDerivWithin_zero,one_mul] using
        EqdLambdaBoundsComponents.lambda_eq_within_segment_ratio
          (fun z => p ((x,t),z)) (γ t) v l (hpC.of_le (by norm_num))
          (hBand t ht) hv hl (hLower t ht)
    rw [hEq.deriv_eq,hEq.deriv.deriv_eq,hQ.1,hQ.2]
    exact ⟨rfl,rfl⟩
  have hN := (hA1c.mul hBc).sub (hAc.mul hB1c)
  have hFirst := hN.div (hBc.pow 2) (fun z hz => pow_ne_zero _ (hPosT z hz))
  have hTwo : ContinuousOn (fun _ : ℝ × ℝ => (2 : ℝ)) T := continuousOn_const
  have hSecond := (((hA2c.mul hBc).sub (hAc.mul hB2c)).mul (hBc.pow 2)).sub
    (hN.mul ((hTwo.mul hBc).mul hB1c))
  refine ⟨hFirst.congr (fun z hz => (hFormulas z.1 z.2 hz.1 (hY z.2 hz.2)).1),?_⟩
  exact (hSecond.div ((hBc.pow 2).pow 2)
    (fun z hz => pow_ne_zero _ (pow_ne_zero _ (hPosT z hz)))).congr
      (fun z hz => (hFormulas z.1 z.2 hz.1 (hY z.2 hz.2)).2)

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source follow-on candidate: joint delta outcome jets from the SAME
explicit exponential formula. No parameterwise-C2-to-joint inference is used.
The lambda joint-jet inputs are to be supplied by LambdaOutcomeJointDraft,
and the exponential continuity by existing exponential_joint_regular. -/

open MeasureTheory Set

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the actual dose/outcome input function](hyp:F), [the moving quantile curve](hyp:γ), [the outer outcome-window lower endpoint](hyp:L), [the outer outcome-window upper endpoint](hyp:U), [the inner outcome-window lower endpoint](hyp:a), [the inner outcome-window upper endpoint](hyp:b), [strict ordering of the outer outcome interval endpoints](hyp:hLU), [the inner lower endpoint lying above the outer lower endpoint](hyp:hLa), [the inner upper endpoint lying below the outer upper endpoint](hyp:hbU), [the quantile curve lying in the prescribed outer outcome interval](hyp:hγ), [C2 outcome regularity of every section on the prescribed outer interval](hyp:hC2), [joint continuity of the physical input value](hyp:hF), [joint continuity of the first ordinary outcome derivative on the prescribed window](hyp:hF1), [joint continuity of the second ordinary outcome derivative on the prescribed window](hyp:hF2), [joint continuity of the explicit exponential integral factor](hyp:hExp), [the first and second ordinary outcome derivatives of F(t,y) times exp of its integral from γ(t) to y are jointly continuous on the prescribed closed dose/outcome window](goal). -/
lemma delta_outcome_joint_from_explicit_formula
    (F : ℝ × ℝ → ℝ) (γ : ℝ → ℝ) (L U a b : ℝ)
    (hLU : L < U) (hLa : L < a) (hbU : b < U)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Icc L U)
    (hC2 : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffOn ℝ 2 (fun y => F (t,y)) (Icc L U))
    (hF : ContinuousOn F ((Icc (0 : ℝ) 1) ×ˢ Icc a b))
    (hF1 : ContinuousOn (fun z : ℝ × ℝ => deriv (fun y => F (z.1,y)) z.2)
      ((Icc (0 : ℝ) 1) ×ˢ Icc a b))
    (hF2 : ContinuousOn (fun z : ℝ × ℝ => deriv (deriv (fun y => F (z.1,y))) z.2)
      ((Icc (0 : ℝ) 1) ×ˢ Icc a b))
    (hExp : ContinuousOn
      (fun z : ℝ × ℝ => Real.exp (∫ u in γ z.1..z.2, F (z.1,u)))
      ((Icc (0 : ℝ) 1) ×ˢ Icc a b)) :
    ContinuousOn (fun z : ℝ × ℝ => deriv
      (fun y => F (z.1,y)*Real.exp (∫ u in γ z.1..y, F (z.1,u))) z.2)
      ((Icc (0 : ℝ) 1) ×ˢ Icc a b) ∧
    ContinuousOn (fun z : ℝ × ℝ => deriv (deriv
      (fun y => F (z.1,y)*Real.exp (∫ u in γ z.1..y, F (z.1,u)))) z.2)
      ((Icc (0 : ℝ) 1) ×ˢ Icc a b) := by
  have hFormula (z : ℝ × ℝ) (hz : z ∈ (Icc (0 : ℝ) 1) ×ˢ Icc a b) :=
    EqdExponentialComponents.exponential_product_outcome_derivatives
      (fun y => F (z.1,y)) (γ z.1) L U hLU (hγ z.1 hz.1) (hC2 z.1 hz.1)
      z.2 ⟨hLa.trans_le hz.2.1,hz.2.2.trans_lt hbU⟩
  constructor
  · exact ((hF1.add (hF.pow 2)).mul hExp).congr
      (fun z hz => (hFormula z hz).1)
  · have hThree : ContinuousOn (fun _ : ℝ × ℝ => (3 : ℝ))
        ((Icc (0 : ℝ) 1) ×ˢ Icc a b) := continuousOn_const
    have hCoeff := (hF2.add ((hThree.mul hF).mul hF1)).add (hF.pow 3)
    exact (hCoeff.mul hExp).congr (fun z hz => (hFormula z hz).2)

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source localization helper for the actual compact-cutoff recipe.
The joint field need only be regular on the fixed interior bracket. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the real outcome cutoff](hyp:χ), [the actual dose/outcome input function](hyp:F), [the inner outcome-window lower endpoint](hyp:a), [the inner outcome-window upper endpoint](hyp:b), [continuity of the cutoff on the real line](hyp:hχ), [joint continuity of the physical input value](hyp:hF), [cutoff support strictly inside the prescribed outcome window](hyp:hsupp), [the outcome-cutoff product extends as a jointly continuous function on the full physical square](goal). -/
lemma cutoff_joint_continuous (χ : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (a b : ℝ)
    (hχ : Continuous χ)
    (hF : ContinuousOn F ((Icc (0 : ℝ) 1) ×ˢ Icc a b))
    (hsupp : tsupport χ ⊆ Ioo a b) :
    ContinuousOn (fun z : ℝ × ℝ => χ z.2*F z)
      ((Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) := by
  intro z hz
  by_cases hy : z.2 ∈ Ioo a b
  · have hNear : ∀ᶠ w : ℝ × ℝ in 𝓝 z, w.2 ∈ Icc a b :=
      continuous_snd.continuousAt.tendsto.eventually (Icc_mem_nhds hy.1 hy.2)
    have hDomain : (Icc (0 : ℝ) 1) ×ˢ Icc a b ∈
        𝓝[(Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1] z := by
      filter_upwards [self_mem_nhdsWithin,
        hNear.filter_mono nhdsWithin_le_nhds] with w hw hwy
      exact ⟨hw.1,hwy⟩
    have hLocal := (hF z ⟨hz.1,Ioo_subset_Icc_self hy⟩).mono_of_mem_nhdsWithin hDomain
    exact (hχ.comp continuous_snd).continuousWithinAt.mul hLocal
  · have hout : z.2 ∉ tsupport χ := fun h => hy (hsupp h)
    have hZero : χ =ᶠ[𝓝 z.2] (fun _ => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hout
    have hNear : ∀ᶠ w : ℝ × ℝ in 𝓝 z, χ w.2 = 0 :=
      continuous_snd.continuousAt.tendsto.eventually hZero
    apply (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
    · filter_upwards [hNear.filter_mono nhdsWithin_le_nhds] with w hw
      simp only [hw,zero_mul]
    · simp only [hZero.self_of_nhds,zero_mul]

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source actual canonical polynomial G0/G1 bridge. The quantile C1
and amplitude C1 inputs are existing construction outputs to instantiate,
not new source assumptions. No new mixed slice derivative is introduced. -/

open MeasureTheory Set
open scoped Topology

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the first real physical function](hyp:f), [the second real physical function](hyp:g), [the physical joint regularity of the first slice](hyp:hf), [g equaling f on the closed physical square](hyp:hEq), [the equal physical-square function inherits the original slice’s physical joint regularity](goal). -/
lemma physical_joint_congr_on (f g : ℝ × ℝ → ℝ)
    (hf : PhysicalJointRegularity f) (hEq : EqOn g f square) :
    PhysicalJointRegularity g := by
  have hT (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (fun v => g (v,y)) interval t =
        derivWithin (fun v => f (v,y)) interval t :=
    derivWithin_congr (fun v hv => hEq ⟨hv,hy⟩) (hEq ⟨ht,hy⟩)
  have hY (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (fun v => g (t,v)) interval y =
        derivWithin (fun v => f (t,v)) interval y :=
    derivWithin_congr (fun v hv => hEq ⟨ht,hv⟩) (hEq ⟨ht,hy⟩)
  have hYY (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (derivWithin (fun v => g (t,v)) interval) interval y =
        derivWithin (derivWithin (fun v => f (t,v)) interval) interval y :=
    derivWithin_congr (fun v hv => hY t v ht hv) (hY t y ht hy)
  refine ⟨fun y hy => (hf.1 y hy).congr (fun t ht => hEq ⟨ht,hy⟩),
    fun t ht => (hf.2.1 t ht).congr (fun y hy => hEq ⟨ht,hy⟩),?_,?_,?_⟩
  · exact hf.2.2.1.congr (fun z hz => hT z.1 z.2 hz.1 hz.2)
  · exact hf.2.2.2.1.congr (fun z hz => hY z.1 z.2 hz.1 hz.2)
  · exact hf.2.2.2.2.congr (fun z hz => hYY z.1 z.2 hz.1 hz.2)

/-- For [the moving quantile curve](hyp:γ), [C1 treatment regularity of the moving quantile curve](hyp:hγ), [the moving quantile staying strictly inside the physical outcome interval](hyp:hBand), [the original fixed-quantile polynomial direction along the interior C1 quantile curve has physical joint regularity](goal). -/
lemma fixed_polynomial_joint_regularity (γ : ℝ → ℝ)
    (hγ : ContDiffOn ℝ 1 γ interval)
    (hBand : ∀ t ∈ interval, 0 < γ t ∧ γ t < 1) :
    PhysicalJointRegularity
      (fun z => EqdPolynomialDirectionsDraft.fixedQuantileDirection (γ z.1) z.2) := by
  let D := fun t => 4*γ t*(1-γ t)
  have hD : ContDiffOn ℝ 1 D interval :=
    (contDiffOn_const.mul hγ).mul (contDiffOn_const.sub hγ)
  have hDn (t : ℝ) (ht : t ∈ interval) : D t ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hBand t ht).1.ne')
      (sub_pos.mpr (hBand t ht).2).ne'
  let C2 := fun t => 3/D t
  let C1 := fun t => -2*(1+γ t)/D t
  let C0 := fun t => γ t/D t
  have hC2 : ContDiffOn ℝ 1 C2 interval := contDiffOn_const.div hD hDn
  have hC1 : ContDiffOn ℝ 1 C1 interval :=
    (contDiffOn_const.mul (contDiffOn_const.add hγ)).div hD hDn
  have hC0 : ContDiffOn ℝ 1 C0 interval := hγ.div hD hDn
  have hY2 : ContDiffOn ℝ 2 (fun y : ℝ => y^2) interval := by fun_prop
  have hY1 : ContDiffOn ℝ 2 (fun y : ℝ => y) interval := contDiffOn_id
  have hY0 : ContDiffOn ℝ 2 (fun _ : ℝ => (1 : ℝ)) interval := contDiffOn_const
  have hSum := physical_joint_add _ _
    (physical_joint_add _ _ (physical_joint_separable_product C2 _ hC2 hY2)
      (physical_joint_separable_product C1 _ hC1 hY1))
    (physical_joint_separable_product C0 _ hC0 hY0)
  apply physical_joint_congr_on _ _ hSum
  intro z _
  dsimp only [C2,C1,C0,D,EqdPolynomialDirectionsDraft.fixedQuantileDirection]
  simp only [div_eq_mul_inv]
  ring

/-- For [the moving quantile curve](hyp:γ), [the dose amplitude](hyp:A), [C1 treatment regularity of the moving quantile curve](hyp:hγ), [C1 treatment regularity of the dose amplitude](hyp:hA), [the moving quantile staying strictly inside the physical outcome interval](hyp:hBand), [the original moving-quantile polynomial direction multiplied by the C1 dose amplitude has physical joint regularity](goal). -/
lemma moving_polynomial_amplitude_joint_regularity (γ A : ℝ → ℝ)
    (hγ : ContDiffOn ℝ 1 γ interval) (hA : ContDiffOn ℝ 1 A interval)
    (hBand : ∀ t ∈ interval, 0 < γ t ∧ γ t < 1) :
    PhysicalJointRegularity
      (fun z => A z.1*EqdPolynomialDirectionsDraft.movingQuantileDirection (γ z.1) z.2) := by
  let D := fun t => γ t*(γ t-1)
  have hD : ContDiffOn ℝ 1 D interval := hγ.mul (hγ.sub contDiffOn_const)
  have hDn (t : ℝ) (ht : t ∈ interval) : D t ≠ 0 :=
    mul_ne_zero (hBand t ht).1.ne' (sub_neg.mpr (hBand t ht).2).ne
  have hCoeff : ContDiffOn ℝ 1 (fun t => A t/D t) interval := hA.div hD hDn
  have hOutcome : ContDiffOn ℝ 2 (fun y : ℝ => 2*y-1) interval := by fun_prop
  have hProduct := physical_joint_separable_product _ _ hCoeff hOutcome
  apply physical_joint_congr_on _ _ hProduct
  intro z _
  dsimp only [D,EqdPolynomialDirectionsDraft.movingQuantileDirection]
  simp only [div_eq_mul_inv]
  ring

/-- For [the moving quantile curve](hyp:γ), [C1 treatment regularity of the moving quantile curve](hyp:hγ), [the moving quantile staying strictly inside the physical outcome interval](hyp:hBand), [every outer-covariate physical slice of the same canonical lifted fixed-quantile direction has physical joint regularity](goal). -/
lemma canonical_lifted_G0_joint {X : Type*} (γ : X × ℝ → ℝ)
    (hγ : ∀ x, ContDiffOn ℝ 1 (fun t => γ (x,t)) interval)
    (hBand : ∀ x t, t ∈ interval → 0 < γ (x,t) ∧ γ (x,t) < 1) :
    ∀ x, PhysicalJointRegularity (fun z => EqdPolynomialLiftDraft.liftedDirection
      EqdPolynomialDirectionsDraft.fixedQuantileDirection γ ((x,z.1),z.2)) := by
  intro x
  apply physical_joint_congr_on _ _ (fixed_polynomial_joint_regularity
    (fun t => γ (x,t)) (hγ x) (hBand x))
  intro z hz
  simp only [EqdPolynomialLiftDraft.liftedDirection,if_pos hz.1]

/-- For [the moving quantile curve](hyp:γ), [the dose amplitude](hyp:A), [C1 treatment regularity of the moving quantile curve](hyp:hγ), [C1 treatment regularity of the dose amplitude](hyp:hA), [the moving quantile staying strictly inside the physical outcome interval](hyp:hBand), [every outer-covariate physical slice of the same amplitude-weighted canonical moving-quantile direction has physical joint regularity](goal). -/
lemma canonical_lifted_G1_joint {X : Type*} (γ A : X × ℝ → ℝ)
    (hγ : ∀ x, ContDiffOn ℝ 1 (fun t => γ (x,t)) interval)
    (hA : ∀ x, ContDiffOn ℝ 1 (fun t => A (x,t)) interval)
    (hBand : ∀ x t, t ∈ interval → 0 < γ (x,t) ∧ γ (x,t) < 1) :
    ∀ x, PhysicalJointRegularity (fun z => A (x,z.1)*EqdPolynomialLiftDraft.liftedDirection
      EqdPolynomialDirectionsDraft.movingQuantileDirection γ ((x,z.1),z.2)) := by
  intro x
  apply physical_joint_congr_on _ _ (moving_polynomial_amplitude_joint_regularity
    (fun t => γ (x,t)) (fun t => A (x,t)) (hγ x) (hA x) (hBand x))
  intro z hz
  simp only [EqdPolynomialLiftDraft.liftedDirection,if_pos hz.1]

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source follow-on for SAME marginal-scaled invariant direction and
SAME treatment-C1 diagonal cutoff amplitude. Joint value continuity is explicit
here and must be derived from the actual cutoff/moment recipe, never silently
inferred from separate regularity alone. -/

open MeasureTheory Set
open scoped Topology

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the first real physical function](hyp:f), [the dose amplitude](hyp:A), [the physical joint regularity of the first slice](hyp:hf), [joint continuity of the physical value map](hyp:hValue), [C1 treatment regularity of the dose amplitude](hyp:hA), [multiplying the jointly continuous physical slice by the C1 dose amplitude preserves all physical joint derivative fields](goal). -/
lemma physical_joint_treatment_mul (f : ℝ × ℝ → ℝ) (A : ℝ → ℝ)
    (hf : PhysicalJointRegularity f) (hValue : ContinuousOn f square)
    (hA : ContDiffOn ℝ 1 A interval) :
    PhysicalJointRegularity (fun z => A z.1*f z) := by
  have hA1 : ContinuousOn (derivWithin A interval) interval :=
    ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hA).2
  have hAc : ContinuousOn (fun z : ℝ × ℝ => A z.1) square :=
    hA.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hA1c : ContinuousOn (fun z : ℝ × ℝ => derivWithin A interval z.1) square :=
    hA1.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hT (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (fun v => A v*f (v,y)) interval t =
        derivWithin A interval t*f (t,y)+A t*derivWithin (fun v => f (v,y)) interval t := by
    exact ((((hA.differentiableOn (by norm_num)) t ht).hasDerivWithinAt).mul
      (((hf.1 y hy).differentiableOn (by norm_num)) t ht).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)
  have hY (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (fun v => A t*f (t,v)) interval y =
        A t*derivWithin (fun v => f (t,v)) interval y := by
    exact ((((hf.2.1 t ht).differentiableOn (by norm_num)) y hy).hasDerivWithinAt.const_mul (A t)).derivWithin
      (uniqueDiffOn_Icc_zero_one y hy)
  have hYY (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (fun v => derivWithin (fun w => A t*f (t,w)) interval v) interval y =
        A t*derivWithin (derivWithin (fun w => f (t,w)) interval) interval y := by
    rw [derivWithin_congr (fun v hv => hY t v ht hv) (hY t y ht hy)]
    have hf1 : ContDiffOn ℝ 1 (derivWithin (fun w => f (t,w)) interval) interval :=
      (hf.2.1 t ht).derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
    exact (((hf1.differentiableOn (by norm_num)) y hy).hasDerivWithinAt.const_mul (A t)).derivWithin
      (uniqueDiffOn_Icc_zero_one y hy)
  refine ⟨fun y hy => hA.mul (hf.1 y hy),
    fun t ht => (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : ℝ => A t) interval).mul
      (hf.2.1 t ht),?_,?_,?_⟩
  · exact ((hA1c.mul hValue).add (hAc.mul hf.2.2.1)).congr
      (fun z hz => hT z.1 z.2 hz.1 hz.2)
  · exact (hAc.mul hf.2.2.2.1).congr (fun z hz => hY z.1 z.2 hz.1 hz.2)
  · exact (hAc.mul hf.2.2.2.2).congr (fun z hz => hYY z.1 z.2 hz.1 hz.2)

/-- For [the extension slice being corrected](hyp:e), [the first dose correction coefficient](hyp:A), [the second dose correction coefficient](hyp:B), [the left correction bump](hyp:ηL), [the right correction bump](hyp:ηR), [joint continuity of the extension value on the physical square](hyp:he), [continuity of the first dose coefficient](hyp:hA), [continuity of the second dose coefficient](hyp:hB), [continuity of the left outcome correction bump](hyp:hL), [continuity of the right outcome correction bump](hyp:hR), [the original slice plus its two separable correction terms is jointly continuous on the physical square](goal). -/
lemma momentCorrection_joint_value (e : ℝ × ℝ → ℝ) (A B ηL ηR : ℝ → ℝ)
    (he : ContinuousOn e square) (hA : ContinuousOn A interval)
    (hB : ContinuousOn B interval) (hL : ContinuousOn ηL interval)
    (hR : ContinuousOn ηR interval) :
    ContinuousOn (fun z : ℝ × ℝ => e z+A z.1*ηL z.2+B z.1*ηR z.2) square := by
  have hAc : ContinuousOn (fun z : ℝ × ℝ => A z.1) square :=
    hA.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hBc : ContinuousOn (fun z : ℝ × ℝ => B z.1) square :=
    hB.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hLc : ContinuousOn (fun z : ℝ × ℝ => ηL z.2) square :=
    hL.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hRc : ContinuousOn (fun z : ℝ × ℝ => ηR z.2) square :=
    hR.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  exact (he.add (hAc.mul hLc)).add (hBc.mul hRc)

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source SAME compact-cutoff recipe: actual joint jets are derived by
Leibniz formulas and zero neighborhoods outside the cutoff support. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the real outcome cutoff](hyp:χ), [the raw physical direction](hyp:d), [the inner outcome-window lower endpoint](hyp:a), [the inner outcome-window upper endpoint](hyp:b), [C2 smoothness of the cutoff on the real line](hyp:hχ), [cutoff support strictly inside the prescribed outcome window](hyp:hsupp), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [joint continuity of the uncut physical value on the outcome window](hyp:hD0), [joint continuity of the first ordinary outcome derivative on that window](hyp:hD1), [joint continuity of the second ordinary outcome derivative on that window](hyp:hD2), [the first and second ordinary outcome derivatives of the same cutoff product are jointly continuous on the full physical square](goal). -/
lemma cutoff_outcome_joint_continuity (χ : ℝ → ℝ) (d : ℝ × ℝ → ℝ) (a b : ℝ)
    (hχ : ContDiff ℝ 2 χ) (hsupp : tsupport χ ⊆ Ioo a b)
    (hd : ∀ t ∈ interval, ContDiffOn ℝ 2 (fun y => d (t,y)) (Icc a b))
    (hD0 : ContinuousOn d (interval ×ˢ Icc a b))
    (hD1 : ContinuousOn (fun z : ℝ × ℝ => deriv (fun y => d (z.1,y)) z.2)
      (interval ×ˢ Icc a b))
    (hD2 : ContinuousOn (fun z : ℝ × ℝ => deriv (deriv (fun y => d (z.1,y))) z.2)
      (interval ×ˢ Icc a b)) :
    ContinuousOn (fun z : ℝ × ℝ => deriv (fun y => χ y*d (z.1,y)) z.2) square ∧
    ContinuousOn (fun z : ℝ × ℝ => deriv (deriv (fun y => χ y*d (z.1,y))) z.2) square := by
  have hχ1 : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  have hSupp1 : tsupport (deriv χ) ⊆ Ioo a b := tsupport_deriv_subset.trans hsupp
  have hSupp2 : tsupport (deriv (deriv χ)) ⊆ Ioo a b :=
    tsupport_deriv_subset.trans hSupp1
  have hFirst0 := cutoff_joint_continuous (deriv χ) d a b
    (hχ.continuous_deriv (by norm_num)) hD0 hSupp1
  have hFirst1 := cutoff_joint_continuous χ
    (fun z : ℝ × ℝ => deriv (fun y => d (z.1,y)) z.2) a b hχ.continuous hD1 hsupp
  have hSecond0 := cutoff_joint_continuous (deriv (deriv χ)) d a b
    (hχ1.continuous_deriv (by norm_num)) hD0 hSupp2
  have hSecond1 := cutoff_joint_continuous (deriv χ)
    (fun z : ℝ × ℝ => deriv (fun y => d (z.1,y)) z.2) a b
    (hχ.continuous_deriv (by norm_num)) hD1 hSupp1
  have hSecond2 := cutoff_joint_continuous χ
    (fun z : ℝ × ℝ => deriv (deriv (fun y => d (z.1,y))) z.2) a b
    hχ.continuous hD2 hsupp
  have hForm (t y : ℝ) (ht : t ∈ interval) :
      deriv (fun v => χ v*d (t,v)) y =
        deriv χ y*d (t,y)+χ y*deriv (fun v => d (t,v)) y ∧
      deriv (deriv (fun v => χ v*d (t,v))) y =
        deriv (deriv χ) y*d (t,y)+2*(deriv χ y*deriv (fun v => d (t,v)) y)+
          χ y*deriv (deriv (fun v => d (t,v))) y := by
    by_cases hy : y ∈ Ioo a b
    · have hdAt (v : ℝ) (hv : v ∈ Ioo a b) :
          ContDiffAt ℝ 2 (fun u => d (t,u)) v :=
        (hd t ht).contDiffAt (Icc_mem_nhds hv.1 hv.2)
      have hFirst (v : ℝ) (hv : v ∈ Ioo a b) :
          deriv (fun u => χ u*d (t,u)) v =
            deriv χ v*d (t,v)+χ v*deriv (fun u => d (t,u)) v :=
        (((hχ.differentiable (by norm_num) v).hasDerivAt).mul
          (((hdAt v hv).differentiableAt (by norm_num)).hasDerivAt)).deriv
      have hEq : deriv (fun v => χ v*d (t,v)) =ᶠ[𝓝 y]
          (fun v => deriv χ v*d (t,v)+χ v*deriv (fun u => d (t,u)) v) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
        exact hFirst v hv
      have hdPrime : DifferentiableAt ℝ (deriv (fun v => d (t,v))) y :=
        ((hdAt y hy).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hSecond :=
        (((hχ1.differentiable (by norm_num) y).hasDerivAt).mul
          (((hdAt y hy).differentiableAt (by norm_num)).hasDerivAt)).add
        (((hχ.differentiable (by norm_num) y).hasDerivAt).mul hdPrime.hasDerivAt)
      refine ⟨hFirst y hy,?_⟩
      rw [hEq.deriv_eq]
      have hSecondValue := hSecond.deriv
      change deriv (fun v => deriv χ v*d (t,v)+χ v*deriv (fun u => d (t,u)) v) y = _ at hSecondValue
      rw [hSecondValue]
      ring
    · have hout : y ∉ tsupport χ := fun h => hy (hsupp h)
      have hZero := notMem_tsupport_iff_eventuallyEq.mp hout
      have heZero : (fun v => χ v*d (t,v)) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hZero] with v hv
        change χ v = 0 at hv
        simp only [hv,zero_mul]
      have hχy : χ y = 0 := hZero.self_of_nhds
      have hχ1y : deriv χ y = 0 := deriv_of_notMem_tsupport hout
      have hχ2y : deriv (deriv χ) y = 0 :=
        deriv_of_notMem_tsupport (fun h => hout (tsupport_deriv_subset h))
      rw [heZero.deriv_eq,heZero.deriv.deriv_eq]
      simp only [deriv_const,hχy,hχ1y,hχ2y,zero_mul,zero_add]
      refine ⟨True.intro,?_⟩
      rw [deriv_const']
      simp only [deriv_const,mul_zero,add_zero]
  have hTwo : ContinuousOn (fun _ : ℝ × ℝ => (2 : ℝ)) square := continuousOn_const
  exact ⟨(hFirst0.add hFirst1).congr (fun z hz => (hForm z.1 z.2 hz.1).1),
    ((hSecond0.add (hTwo.mul hSecond1)).add hSecond2).congr
      (fun z hz => (hForm z.1 z.2 hz.1).2)⟩

/-- For [the real outcome cutoff](hyp:χ), [the raw physical direction](hyp:d), [the inner outcome-window lower endpoint](hyp:a), [the inner outcome-window upper endpoint](hyp:b), [C2 smoothness of the cutoff on the real line](hyp:hχ), [cutoff support strictly inside the prescribed outcome window](hyp:hsupp), [C1 dose regularity of each section across the cutoff window](hyp:hT), [C2 outcome regularity of each section across the cutoff window](hyp:hY), [joint continuity of the uncut physical value on the outcome window](hyp:hD0), [joint continuity of the dose within-derivative on that window](hyp:hDT), [joint continuity of the first ordinary outcome derivative on that window](hyp:hD1), [joint continuity of the second ordinary outcome derivative on that window](hyp:hD2), [the same cutoff product has C1 dose/C2 outcome sections and all three prescribed jointly continuous derivative maps on the physical square](goal). -/
lemma cutoff_physical_joint_regularity (χ : ℝ → ℝ) (d : ℝ × ℝ → ℝ) (a b : ℝ)
    (hχ : ContDiff ℝ 2 χ) (hsupp : tsupport χ ⊆ Ioo a b)
    (hT : ∀ y ∈ Icc a b, ContDiffOn ℝ 1 (fun t => d (t,y)) interval)
    (hY : ∀ t ∈ interval, ContDiffOn ℝ 2 (fun y => d (t,y)) (Icc a b))
    (hD0 : ContinuousOn d (interval ×ˢ Icc a b))
    (hDT : ContinuousOn (fun z : ℝ × ℝ =>
      derivWithin (fun t => d (t,z.2)) interval z.1) (interval ×ˢ Icc a b))
    (hD1 : ContinuousOn (fun z : ℝ × ℝ => deriv (fun y => d (z.1,y)) z.2)
      (interval ×ˢ Icc a b))
    (hD2 : ContinuousOn (fun z : ℝ × ℝ => deriv (deriv (fun y => d (z.1,y))) z.2)
      (interval ×ˢ Icc a b)) :
    PhysicalJointRegularity (fun z => χ z.2*d z) := by
  have hGlobal (t : ℝ) (ht : t ∈ interval) : ContDiff ℝ 2 (fun y => χ y*d (t,y)) :=
    EqdInvariantExtensionComponents.cutoff_C2 χ _ a b hχ (hY t ht) hsupp
  have hWithin1 (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (fun v => χ v*d (t,v)) interval y =
        deriv (fun v => χ v*d (t,v)) y :=
    ((hGlobal t ht).differentiable (by norm_num) y).derivWithin
      (uniqueDiffOn_Icc_zero_one y hy)
  have hWithin2 (t y : ℝ) (ht : t ∈ interval) (hy : y ∈ interval) :
      derivWithin (derivWithin (fun v => χ v*d (t,v)) interval) interval y =
        deriv (deriv (fun v => χ v*d (t,v))) y := by
    rw [derivWithin_congr (fun v hv => hWithin1 t v ht hv) (hWithin1 t y ht hy)]
    exact ((hGlobal t ht).differentiable_deriv_two y).derivWithin
      (uniqueDiffOn_Icc_zero_one y hy)
  have hJointY := cutoff_outcome_joint_continuity χ d a b hχ hsupp hY hD0 hD1 hD2
  refine ⟨fun y _ => EqdSmoothDirectionComponents.cutoff_treatment_C1 χ d a b hsupp hT y,
    fun t ht => (hGlobal t ht).contDiffOn,?_,?_,?_⟩
  · exact (cutoff_joint_continuous χ
      (fun z : ℝ × ℝ => derivWithin (fun t => d (t,z.2)) interval z.1)
      a b hχ.continuous hDT hsupp).congr (fun z hz =>
        EqdSmoothDirectionComponents.cutoff_treatment_derivative χ d a b hsupp hT z.1 z.2 hz.1)
  · exact hJointY.1.congr (fun z hz => hWithin1 z.1 z.2 hz.1 hz.2)
  · exact hJointY.2.congr (fun z hz => hWithin2 z.1 z.2 hz.1 hz.2)

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source actual anchor cutoff recipe, using existing source inputs only.
The arbitrary r/χ arguments are exactly the internal witnesses of the existing
anchor_cutoff_moments_regular construction. No desired joint output is assumed.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the conditional quantile level](hyp:q), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [the actual joint density representation](hyp:hp), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [the cutoff and quantile margin](hyp:r), [strict positivity of the radius or cutoff margin](hyp:hr), [the cutoff margin at most 1/16](hyp:hsmall), [the real outcome cutoff](hyp:χ), [C2 smoothness of the cutoff on the real line](hyp:hχ), [cutoff support strictly inside the prescribed outcome window](hyp:hSupp), [the moving quantile staying strictly inside the physical outcome interval](hyp:hBand), [the actual cutoff alpha-invariant-delta recipe, built from the same selected anchor and quantile, has both physical joint regularity and joint value continuity on every outer-covariate square](goal). -/
lemma anchor_cutoff_joint_from_recipe {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)
    (r : ℝ) (hr : 0 < r) (hsmall : r ≤ 1/16)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ)
    (hSupp : tsupport χ ⊆ Ioo (r/2) (1-r/2))
    (hBand : ∀ x t, t ∈ interval →
      eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (x,t)
        ∈ Icc (4*r) (1-4*r)) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x,
      let e := fun z : ℝ × ℝ => χ z.2*(Definitions.AlphaInvariantDelta
        (fun v => pa ((x,z.1),v)/eqdMarginal pa (x,z.1))
        (eqdQuantileRaw pa q (x,z.1))).2 z.2
      PhysicalJointRegularity e ∧ ContinuousOn e square := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,_hcpa,hmpa,hBounds⟩ := eqdAnchorDensity_regular
    μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hGamma := EqdTreatmentComponents.anchor_quantile_C1
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  change ∀ x,
    let e := fun z : ℝ × ℝ => χ z.2*(Definitions.AlphaInvariantDelta
      (fun v => pa ((x,z.1),v)/eqdMarginal pa (x,z.1))
      (eqdQuantileRaw pa q (x,z.1))).2 z.2
    PhysicalJointRegularity e ∧ ContinuousOn e square
  intro x
  let γ := fun t => eqdQuantileRaw pa q (x,t)
  let a := r/2
  let b := 1-r/2
  let L := r/4
  let U := 1-r/4
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hL : 0 < L := by dsimp only [L]; positivity
  have hU1 : U < 1 := by dsimp only [U]; linarith
  have hLa : L < a := by dsimp only [L,a]; linarith
  have hbU : b < U := by dsimp only [b,U]; linarith
  have hab : a < b := by dsimp only [a,b]; linarith
  have hLU : L < U := hLa.trans (hab.trans hbU)
  have hγ : ContDiffOn ℝ 1 γ interval := hGamma x
  have hγ01 (t : ℝ) (ht : t ∈ interval) : γ t ∈ Ioo (0 : ℝ) 1 := by
    have h := hBand x t ht
    constructor <;> dsimp only [γ] at * <;> linarith [h.1,h.2]
  have hγAB (t : ℝ) (ht : t ∈ interval) : γ t ∈ Ioo a b := by
    have h := hBand x t ht
    dsimp only [a,b,γ]
    constructor <;> linarith [h.1,h.2]
  have hγLU (t : ℝ) (ht : t ∈ interval) : γ t ∈ Ioo L U :=
    ⟨hLa.trans (hγAB t ht).1,(hγAB t ht).2.trans hbU⟩
  have hLower (t : ℝ) (ht : t ∈ interval) (y : ℝ) (hy : y ∈ interval) :
      l ≤ pa ((x,t),y) := (hBounds x t y ht hy).1
  let F := fun z : ℝ × ℝ =>
    Definitions.AlphaInvariantLambda (fun y => pa ((x,z.1),y)) (γ z.1) z.2
  let Ft := fun z : ℝ × ℝ => derivWithin (fun t => F (t,z.2)) interval z.1
  let d := fun z : ℝ × ℝ => F z*Real.exp (∫ v in γ z.1..z.2,F (z.1,v))
  have hJoint := EqdExponentialComponents.mixed_lambda_joint_regular
    pa hmpa x γ hγ hγ01 L U l hL hU1 hb.1 hLower
  have hT (y : ℝ) (hy : y ∈ Icc L U) : ContDiffOn ℝ 1 (fun t => F (t,y)) interval :=
    EqdTreatmentComponents.mixed_lambda_treatment_C1 pa hmpa x γ hγ hγ01 y l
      ⟨hL.trans_le hy.1,hy.2.trans_lt hU1⟩ hb.1 hLower
  have hD (t : ℝ) (ht : t ∈ interval) (y : ℝ) (hy : y ∈ Icc L U) :
      HasDerivWithinAt (fun v => F (v,y)) (Ft (t,y)) interval t :=
    ((hT y hy).differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hExp := EqdExponentialComponents.exponential_joint_regular F Ft L U hLU
    hJoint.1 hJoint.2 hD γ hγ hγLU
  have hFLU (t : ℝ) (ht : t ∈ interval) : ContDiffOn ℝ 2 (fun y => F (t,y)) (Icc L U) :=
    UnivariateAverageComponents.removable_ratio_C2 (fun y => pa ((x,t),y)) (γ t) L U l
      (EqdInvariantMeasurableComponents.mixed_y_C3 pa hmpa x t ht)
      hb.1 (hLower t ht) hL (hγLU t ht).1 (hγLU t ht).2 hU1
  have hSub : interval ×ˢ Icc a b ⊆ interval ×ˢ Icc L U :=
    fun z hz => ⟨hz.1,⟨hLa.le.trans hz.2.1,hz.2.2.trans hbU.le⟩⟩
  have hLambdaY := mixed_lambda_outcome_joint_continuity pa hmpa x γ hγ.continuousOn
    hγ01 a b l ha hb1 hb.1 hLower
  have hdY := delta_outcome_joint_from_explicit_formula F γ L U a b hLU hLa hbU
    (fun t ht => Ioo_subset_Icc_self (hγLU t ht)) hFLU
    (hJoint.1.mono hSub) hLambdaY.1 hLambdaY.2 (hExp.1.mono hSub)
  have hdT (y : ℝ) (hy : y ∈ Icc a b) : ContDiffOn ℝ 1 (fun t => d (t,y)) interval :=
    (EqdExponentialComponents.exponential_interval_regular F Ft L U hLU
      hJoint.1 hJoint.2 hD γ hγ hγLU y
      ⟨hLa.le.trans hy.1,hy.2.trans hbU.le⟩).2.1
  have hdC2 (t : ℝ) (ht : t ∈ interval) : ContDiffOn ℝ 2 (fun y => d (t,y)) (Icc a b) :=
    ((EqdInvariantExtensionComponents.exp_primitive_C2 (fun y => F (t,y))
      (γ t) L U hLU (Ioo_subset_Icc_self (hγLU t ht)) (hFLU t ht)).2).mono
      (Icc_subset_Icc hLa.le hbU.le)
  have hCutJoint := cutoff_physical_joint_regularity χ d a b hχ hSupp hdT hdC2
    (hExp.2.1.mono hSub) (hExp.2.2.2.mono hSub) hdY.1 hdY.2
  have hCutValue := cutoff_joint_continuous χ d a b hχ.continuous
    (hExp.2.1.mono hSub) hSupp
  have hMargPos (t : ℝ) (ht : t ∈ interval) : 0 < eqdMarginal pa (x,t) :=
    hb.1.trans_le (EqdInvariantBoundsComponents.section_marginal_bounds _ l u
      ((hs x).2.1 t ht).continuousOn (hBounds x t · ht ·)).1
  have hEq (z : ℝ × ℝ) (hz : z ∈ square) :
      χ z.2*(Definitions.AlphaInvariantDelta
        (fun v => pa ((x,z.1),v)/eqdMarginal pa (x,z.1)) (γ z.1)).2 z.2 =
      χ z.2*d z := by
    rw [EqdLambdaBoundsComponents.delta_div_const _ _ _ (hMargPos z.1 hz.1).ne']
    rfl
  exact ⟨physical_joint_congr_on _ _ hCutJoint hEq,hCutValue.congr hEq⟩

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-!
checked source strengthened return certificates for the SAME explicit production
moment-corrected extension and marginal-scaled alpha-invariant signed direction.
The source proof bodies are copied, with only added joint fields; no source
assumption, budget, moment constraint, support, quantile identity or bound changes.
No regularity is inferred for an arbitrary extension returned by the old theorem.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdJointFamilyBridge
open EqdSmoothDirectionComponents
set_option maxHeartbeats 1000000

/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the conditional quantile level](hyp:q), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [the actual joint density representation](hyp:hp), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [there are a positive quantile margin at most 1/16, finite nonnegative value/dose/outcome derivative bounds and one measurable alpha-invariant extension with the original C1/C2 and partial-integral-one conditions, now also having physical joint regularity and joint value continuity on every outer square](goal). -/
lemma anchor_bounded_regular_extension_joint {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ r C0 CT CY CYY : ℝ, 0 < r ∧ r ≤ 1/16 ∧
      0 ≤ C0 ∧ 0 ≤ CT ∧ 0 ≤ CY ∧ 0 ≤ CYY ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → eqdQuantileRaw pa q (x,t) ∈ Set.Icc (4*r) (1-4*r)) ∧
      ∃ bar : (X × ℝ) × ℝ → ℝ, Measurable bar ∧
        (∀ x y, ContDiffOn ℝ 1 (fun t => bar ((x,t),y)) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ContDiff ℝ 2 (fun y => bar ((x,t),y))) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y,
          |bar ((x,t),y)| ≤ C0 ∧
          |derivWithin (fun v => bar ((x,v),y)) (Set.Icc 0 1) t| ≤ CT ∧
          |deriv (fun v => bar ((x,t),v)) y| ≤ CY ∧
          |deriv (deriv (fun v => bar ((x,t),v))) y| ≤ CYY) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          Assumptions.AlphaInvariantExtension (fun y => pa ((x,t),y)/eqdMarginal pa (x,t))
            (fun y => bar ((x,t),y)) (eqdQuantileRaw pa q (x,t)) (2*r) (1-2*r) ∧
          (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), bar ((x,t),y)) = 1) ∧
        (∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => bar ((x,z.1),z.2))) ∧
        (∀ x, ContinuousOn (fun z : ℝ × ℝ => bar ((x,z.1),z.2)) square) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨r,CD,Ce,χ,hr,hsmall,hCD,hCe,hχ,hχcomp,hχrange,hχone,hχsupp,hBand,hReg⟩ :=
    anchor_cutoff_moments_regular μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨ηL,ηR,hL,hR,hLcomp,hRcomp,_hsL,_hsR,hL1,hR1,hLl,hRl,hzero⟩ :=
    EqdInvariantExtensionComponents.fixed_bumps r hr hsmall
  obtain ⟨L0,L1,L2,hL0,hL1n,hL2,hLB⟩ := compact_C2_jet_bounds ηL hL hLcomp
  obtain ⟨R0,R1,R2,hR0,hR1n,hR2,hRB⟩ := compact_C2_jet_bounds ηR hR hRcomp
  obtain ⟨E0,E1,E2,hE0,hE1,hE2,heB⟩ := anchor_cutoff_outcome_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed r hr χ hχ hχcomp hχsupp hBand
  let K := (CY₁/l)/(l/u)
  let A0 := Real.exp K+E0
  let B0 := E0+A0
  have hA0 : 0 ≤ A0 := add_nonneg (Real.exp_pos K).le hE0
  have hB0 : 0 ≤ B0 := add_nonneg hE0 hA0
  let C0 := E0+A0*L0+B0*R0
  let CT := Ce+(CD+Ce)*L0+(Ce+(CD+Ce))*R0
  let CY := E1+A0*L1+B0*R1
  let CYY := E2+A0*L2+B0*R2
  let e := fun (x : X) (z : ℝ × ℝ) => χ z.2*(Definitions.AlphaInvariantDelta
    (fun v => pa ((x,z.1),v)/eqdMarginal pa (x,z.1)) (eqdQuantileRaw pa q (x,z.1))).2 z.2
  let dl := fun (x : X) t => (Definitions.AlphaInvariantDelta
    (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t))).1 (2*r)
  let raw := fun (x : X) t y => EqdInvariantExtensionComponents.momentCorrection
    (fun v => e x (t,v)) (dl x t) (2*r) ηL ηR y
  have hRawT (x : X) (y : ℝ) : ContDiffOn ℝ 1 (fun t => raw x t y) (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin (fun v => raw x v y) (Set.Icc 0 1) t| ≤ CT := by
    rcases hReg x with ⟨heT,heC2,heYT,heTB,hdlT,hdlB,_hA,_hB,_hAB⟩
    exact momentCorrection_treatment_regular (e x) (dl x) ηL ηR (2*r) Ce CD L0 R0
      (by constructor <;> linarith) hCe hCD heT (fun t ht => (heC2 t ht).continuous) heYT heTB hdlT hdlB
      (fun y => (hLB y).1) (fun y => (hRB y).1) y
  have hZero := EqdInvariantBoundsComponents.normalized_anchor_formula_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hCoeff (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y)| ≤ A0 ∧
      |-(∫ y in (0 : ℝ)..1, e x (t,y))-(dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y))| ≤ B0 := by
    have hI2 := EqdInvariantBoundsComponents.signed_integral_abs_bound (fun y => e x (t,y)) 0 (2*r) E0
      (by norm_num) (by constructor <;> linarith) hE0 (fun y _hy => (heB x t ht y).1)
    have hI1 := EqdInvariantBoundsComponents.signed_integral_abs_bound (fun y => e x (t,y)) 0 1 E0
      (by norm_num) (by norm_num) hE0 (fun y _hy => (heB x t ht y).1)
    have hDl : |dl x t| ≤ Real.exp K := (hZero.2 x t ht (2*r) (by constructor <;> linarith)).2.1
    have hA : |dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y)| ≤ A0 :=
      (abs_sub _ _).trans (add_le_add hDl hI2)
    exact ⟨hA,(abs_sub _ _).trans (add_le_add (by simpa only [abs_neg] using hI1) hA)⟩
  have hRawY (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiff ℝ 2 (raw x t) ∧ ∀ y, |raw x t y| ≤ C0 ∧ |deriv (raw x t) y| ≤ CY ∧
        |deriv (deriv (raw x t)) y| ≤ CYY := by
    have heC2 := (hReg x).2.1 t ht
    exact linear_C2_jet_bounds (fun y => e x (t,y)) ηL ηR
      (dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y))
      (-(∫ y in (0 : ℝ)..1, e x (t,y))-(dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y))) A0 B0 E0 E1 E2 L0 L1 L2 R0 R1 R2
      heC2 hL hR (hCoeff x t ht) (heB x t ht) hLB hRB
  let eF : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ := fun z => e z.1.1 (z.1.2,z.2)
  let dlF : X × Set.Icc (0 : ℝ) 1 → ℝ := fun z => dl z.1 z.2
  have hMeas := EqdInvariantMeasurableComponents.measurable_anchor_exp_delta
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have heMeas : Measurable eF := (hχ.continuous.measurable.comp measurable_snd).mul hMeas.2
  have hEval : Measurable (fun z : X × Set.Icc (0 : ℝ) 1 => (z,(2*r : ℝ))) := measurable_id.prodMk measurable_const
  have hdlMeas := hMeas.1.comp hEval
  change Measurable dlF at hdlMeas
  let frame : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ := fun z =>
    EqdInvariantExtensionComponents.momentCorrection (fun v => eF (z.1,v)) (dlF z.1) (2*r) ηL ηR z.2
  have hFrame : Measurable frame := EqdInvariantExtensionComponents.measurable_momentCorrection eF heMeas dlF hdlMeas
    (2*r) ηL ηR hL.continuous.measurable hR.continuous.measurable
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 (by norm_num)
  have hClamp : Measurable clamp := continuous_projIcc.measurable
  let cmap : X × ℝ → X × Set.Icc (0 : ℝ) 1 := fun z => (z.1,clamp z.2)
  have hCmap : Measurable cmap := measurable_fst.prodMk (hClamp.comp measurable_snd)
  let bar : (X × ℝ) × ℝ → ℝ := fun z => frame (cmap z.1,z.2)
  have hBar : Measurable bar := hFrame.comp ((hCmap.comp measurable_fst).prodMk measurable_snd)
  have hOn (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (fun y => bar ((x,t),y)) = raw x t := by
    funext y
    simp only [bar,frame,eF,dlF,cmap,clamp,Set.projIcc_of_mem _ ht]
    rfl
  have hAt (x : X) (y t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : bar ((x,t),y) = raw x t y := congrFun (hOn x t ht) y

  have hRawJoint (x : X) :
      PhysicalJointRegularity (fun z : ℝ × ℝ => raw x z.1 z.2) ∧
      ContinuousOn (fun z : ℝ × ℝ => raw x z.1 z.2) square := by
    have he := anchor_cutoff_joint_from_recipe μX P p l u CX CY₁ CY₂ q
      hq hp hc hb hd hmixed r hr hsmall χ hχ hχsupp hBand x
    rcases hReg x with ⟨_heT,_heC2,_heYT,_heTB,_hdlT,_hdlB,hA,hBC,_hAB⟩
    constructor
    · exact momentCorrection_joint_from_coefficients (e x) (dl x) ηL ηR (2*r)
        he.1 hA hBC hL.contDiffOn hR.contDiffOn
    · exact momentCorrection_joint_value (e x)
        (fun t => dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y))
        (fun t => -(∫ y in (0 : ℝ)..1, e x (t,y))-
          (dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y))) ηL ηR
        he.2 hA.continuousOn hBC.continuousOn hL.continuous.continuousOn hR.continuous.continuousOn
  have hBarJoint (x : X) : PhysicalJointRegularity
      (fun z : ℝ × ℝ => bar ((x,z.1),z.2)) :=
    physical_joint_congr_on _ _ (hRawJoint x).1
      (fun z hz => hAt x z.2 z.1 hz.1)
  have hBarValue (x : X) : ContinuousOn
      (fun z : ℝ × ℝ => bar ((x,z.1),z.2)) square :=
    (hRawJoint x).2.congr (fun z hz => hAt x z.2 z.1 hz.1)

  refine ⟨r,C0,CT,CY,CYY,hr,hsmall,by dsimp only [C0]; positivity,
    by dsimp only [CT]; positivity,by dsimp only [CY]; positivity,by dsimp only [CYY]; positivity,hBand,bar,hBar,?_,?_,?_,?_,hBarJoint,hBarValue⟩
  · intro x y
    exact (hRawT x y).1.congr (fun t ht => hAt x y t ht)
  · intro x t ht
    rw [hOn x t ht]
    exact (hRawY x t ht).1
  · intro x t ht y
    have hY := (hRawY x t ht).2 y
    have hT := (hRawT x y).2 t ht
    change |bar ((x,t),y)| ≤ C0 ∧ _
    rw [hAt x y t ht]
    have hTVal := derivWithin_congr (fun v hv => hAt x y v hv) (hAt x y t ht)
    rw [hTVal,hOn x t ht]
    exact ⟨hY.1,hT,hY.2⟩
  · intro x t ht
    rw [hOn x t ht]
    let f := fun y => pa ((x,t),y)/eqdMarginal pa (x,t)
    let γ := eqdQuantileRaw pa q (x,t)
    have hΓ : 2*r < γ ∧ γ < 1-2*r := by
      have hh := hBand x t ht
      constructor <;> linarith [hh.1,hh.2]
    have heC2 := (hReg x).2.1 t ht
    have hmom := EqdInvariantExtensionComponents.momentCorrection_moments (fun y => e x (t,y)) ηL ηR
      (dl x t) (2*r) (by constructor <;> linarith) heC2.continuous.continuousOn.integrableOn_Icc
      hL.continuous.continuousOn.integrableOn_Icc hR.continuous.continuousOn.integrableOn_Icc hL1 hR1 hLl hRl
    have hmatch (y : ℝ) (hy : y ∈ Set.Icc (2*r) (1-2*r)) :
        raw x t y = (Definitions.AlphaInvariantDelta f γ).2 y := by
      change EqdInvariantExtensionComponents.momentCorrection _ _ _ _ _ y = _
      rw [EqdInvariantExtensionComponents.momentCorrection_matches _ ηL ηR _ _ _ hzero y hy]
      change χ y*(Definitions.AlphaInvariantDelta f γ).2 y = _
      rw [hχone y hy,one_mul]
    have hExt : Assumptions.AlphaInvariantExtension f (raw x t) γ (2*r) (1-2*r) :=
      ⟨(hRawY x t ht).1.contDiffOn,hmatch,hmom⟩
    have hN := EqdInvariantMeasurableComponents.normalized_anchor_sections
      μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
    have hLam := UnivariateAverageComponents.removable_ratio_C2 f γ (2*r) (1-2*r) (l/u) hN.2.1
      (div_pos hb.1 hb.2.1) hN.2.2 (by positivity) hΓ.1 hΓ.2 (by linarith)
    have hDer := UnivariateInvariantComponents.exp_primitive_within (Definitions.AlphaInvariantLambda f γ)
      γ (2*r) (1-2*r) (hΓ.1.trans hΓ.2) ⟨hΓ.1.le,hΓ.2.le⟩ hLam.continuousOn
    have hpref := UnivariateInvariantComponents.matching_extension_integral
      (Definitions.AlphaInvariantDelta f γ).1 (Definitions.AlphaInvariantDelta f γ).2 (raw x t)
      (2*r) (1-2*r) (by positivity) (by linarith) (hΓ.1.trans hΓ.2) hDer
      (hRawY x t ht).1.continuous.continuousOn hmatch hmom.1 γ ⟨hΓ.1.le,hΓ.2.le⟩
    exact ⟨hExt,hpref.trans (by simp [Definitions.AlphaInvariantDelta])⟩


/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the conditional quantile level](hyp:q), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [the actual joint density representation](hyp:hp), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [there are the same positive quantile margin and finite bounds and one represented bounded integrable signed direction whose outcome sections have zero total mass, whose partial integral to the quantile equals the positive anchor marginal and whose normalized sections satisfy the original alpha-invariant extension condition, with physical joint regularity and joint value continuity](goal). -/
lemma anchor_smooth_direction_joint {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    let ν := (μX.prod intervalReference).prod intervalReference
    ∃ r C0 CT CY CYY : ℝ, 0 < r ∧ r ≤ 1/16 ∧ 0 ≤ C0 ∧ 0 ≤ CT ∧ 0 ≤ CY ∧ 0 ≤ CYY ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → eqdQuantileRaw pa q (x,t) ∈ Set.Icc (4*r) (1-4*r)) ∧
      ∃ H : SignedMeasure ((X × ℝ) × ℝ), ∃ h : (X × ℝ) × ℝ → ℝ,
        Measurable h ∧ Integrable h ν ∧ ν.withDensityᵥ h = H ∧ eLpNorm h ⊤ ν < ⊤ ∧
        (∀ x y, ContDiffOn ℝ 1 (fun t => h ((x,t),y)) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ContDiff ℝ 2 (fun y => h ((x,t),y))) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y,
          |h ((x,t),y)| ≤ C0 ∧ |derivWithin (fun v => h ((x,v),y)) (Set.Icc 0 1) t| ≤ CT ∧
          |deriv (fun v => h ((x,t),v)) y| ≤ CY ∧ |deriv (deriv (fun v => h ((x,t),v))) y| ≤ CYY) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          Assumptions.AlphaInvariantExtension (fun y => pa ((x,t),y)/eqdMarginal pa (x,t))
            (fun y => h ((x,t),y)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t)) (2*r) (1-2*r)) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → (∫ y in (0 : ℝ)..1, h ((x,t),y)) = 0) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), h ((x,t),y)) = eqdMarginal pa (x,t) ∧
          0 < eqdMarginal pa (x,t)) ∧
        (∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => h ((x,z.1),z.2))) ∧
        (∀ x, ContinuousOn (fun z : ℝ × ℝ => h ((x,z.1),z.2)) square) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let ν := (μX.prod intervalReference).prod intervalReference
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference]; infer_instance
  obtain ⟨r,B0,BT,BY,BYY,hr,hsmall,hB0,hBT,hBY,hBYY,hBand,bar,hBar,hBarT,hBarY,hBarB,hExt,hBarJoint,hBarValue⟩ :=
    anchor_bounded_regular_extension_joint μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hpa := eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hmMeas : Measurable (eqdMarginal pa) := WeakIntervalComponents.measurable_interval_integral pa hpa.1
    (fun _ => 0) (fun _ => 1) measurable_const measurable_const (fun _ => by norm_num)
  have hmB (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : l ≤ eqdMarginal pa (x,t) ∧ eqdMarginal pa (x,t) ≤ u :=
    EqdInvariantBoundsComponents.section_marginal_bounds _ l u ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
  have hmPos (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < eqdMarginal pa (x,t) := hb.1.trans_le (hmB x t ht).1
  have hmReg (x : X) : ContDiffOn ℝ 1 (fun t => eqdMarginal pa (x,t)) (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin (fun v => eqdMarginal pa (x,v)) (Set.Icc 0 1) t| ≤ CX := by
    have hCont := EqdAnchorComponents.mixed_basic_continuity pa hmpa x
    have hPX (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContinuousOn
        (fun y => derivWithin (fun v => pa ((x,v),y)) (Set.Icc 0 1) t) (Set.Icc (0 : ℝ) 1) :=
      hCont.2.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
    have hXB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
        |derivWithin (fun v => pa ((x,v),y)) (Set.Icc 0 1) t| ≤ CX := by
      have hh := ((hs x).2.2 t ht y hy).2.2.1
      simpa only [show 2*(CX/2)=CX by ring] using hh
    have hP := prefix_treatment_regular (fun z => pa ((x,z.1),z.2)) 1 CX (by norm_num) hd.1.le
      (fun y hy => (hs x).1 y hy) (fun t ht => ((hs x).2.1 t ht).continuousOn) hPX hXB
    exact ⟨hP.1,fun t ht => (hP.2 t ht).2⟩
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 (by norm_num)
  have hClamp : Measurable clamp := continuous_projIcc.measurable
  let cmap : X × ℝ → X × ℝ := fun z => (z.1,clamp z.2)
  have hCmap : Measurable cmap := measurable_fst.prodMk ((measurable_subtype_coe.comp hClamp).comp measurable_snd)
  let h : (X × ℝ) × ℝ → ℝ := fun z => eqdMarginal pa (cmap z.1)*bar (cmap z.1,z.2)
  have hMeas : Measurable h := ((hmMeas.comp hCmap).comp measurable_fst).mul
    (hBar.comp ((hCmap.comp measurable_fst).prodMk measurable_snd))
  have hBound (z : (X × ℝ) × ℝ) : |h z| ≤ u*B0 := by
    dsimp only [h]
    rw [abs_mul,abs_of_pos (hmPos z.1.1 (clamp z.1.2) (clamp z.1.2).property)]
    exact mul_le_mul (hmB z.1.1 (clamp z.1.2) (clamp z.1.2).property).2
      (hBarB z.1.1 (clamp z.1.2) (clamp z.1.2).property z.2).1 (abs_nonneg _) hb.2.1.le
  have hInt : Integrable h ν := (integrable_const (u*B0)).mono' hMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hBound z))
  have hNorm : eLpNorm h ⊤ ν ≤ ENNReal.ofReal (u*B0) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall
      (fun z => by simpa only [Real.norm_eq_abs] using hBound z))
  have hOn (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (fun y => h ((x,t),y)) = (fun y => eqdMarginal pa (x,t)*bar ((x,t),y)) := by
    funext y
    simp only [h,cmap,clamp,Set.projIcc_of_mem _ ht]
  have hAt (x : X) (y t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      h ((x,t),y) = eqdMarginal pa (x,t)*bar ((x,t),y) := congrFun (hOn x t ht) y
  have hu0 : 0 ≤ u := hb.2.1.le
  have hCX0 : 0 ≤ CX := hd.1.le

  have hJoint (x : X) : PhysicalJointRegularity
      (fun z : ℝ × ℝ => h ((x,z.1),z.2)) := by
    have hProduct := physical_joint_treatment_mul
      (fun z : ℝ × ℝ => bar ((x,z.1),z.2)) (fun t => eqdMarginal pa (x,t))
      (hBarJoint x) (hBarValue x) (hmReg x).1
    exact physical_joint_congr_on _ _ hProduct
      (fun z hz => hAt x z.2 z.1 hz.1)
  have hJointValue (x : X) : ContinuousOn
      (fun z : ℝ × ℝ => h ((x,z.1),z.2)) square := by
    have hmC : ContinuousOn (fun z : ℝ × ℝ => eqdMarginal pa (x,z.1)) square :=
      (hmReg x).1.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    exact (hmC.mul (hBarValue x)).congr (fun z hz => hAt x z.2 z.1 hz.1)

  refine ⟨r,u*B0,CX*B0+u*BT,u*BY,u*BYY,hr,hsmall,by positivity,by positivity,by positivity,by positivity,
    hBand,ν.withDensityᵥ h,h,hMeas,hInt,rfl,hNorm.trans_lt ENNReal.ofReal_lt_top,?_,?_,?_,?_,?_,?_,hJoint,hJointValue⟩
  · intro x y
    exact ((hmReg x).1.mul (hBarT x y)).congr (fun t ht => hAt x y t ht)
  · intro x t ht
    rw [hOn x t ht]
    exact contDiff_const.mul (hBarY x t ht)
  · intro x t ht y
    have hBase := hBarB x t ht y
    have hT := ((((hmReg x).1.differentiableOn (by norm_num)) t ht).hasDerivWithinAt).mul
      (((hBarT x y).differentiableOn (by norm_num)) t ht).hasDerivWithinAt
    have hTv : derivWithin (fun v => eqdMarginal pa (x,v)*bar ((x,v),y)) (Set.Icc 0 1) t =
        derivWithin (fun v => eqdMarginal pa (x,v)) (Set.Icc 0 1) t*bar ((x,t),y) +
        eqdMarginal pa (x,t)*derivWithin (fun v => bar ((x,v),y)) (Set.Icc 0 1) t :=
      hT.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
    refine ⟨hBound ((x,t),y),?_,?_,?_⟩
    · rw [derivWithin_congr (fun v hv => hAt x y v hv) (hAt x y t ht),hTv]
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul ((hmReg x).2 t ht) hBase.1 (abs_nonneg _) hd.1.le)
        (by rw [abs_mul,abs_of_pos (hmPos x t ht)]; exact mul_le_mul (hmB x t ht).2 hBase.2.1 (abs_nonneg _) hb.2.1.le))
    · rw [hOn x t ht,deriv_const_mul_field,abs_mul,abs_of_pos (hmPos x t ht)]
      exact mul_le_mul (hmB x t ht).2 hBase.2.2.1 (abs_nonneg _) hb.2.1.le
    · rw [hOn x t ht,deriv_const_mul_field',deriv_const_mul_field,abs_mul,abs_of_pos (hmPos x t ht)]
      exact mul_le_mul (hmB x t ht).2 hBase.2.2.2 (abs_nonneg _) hb.2.1.le
  · intro x t ht
    have hDiv : (fun y => h ((x,t),y)/eqdMarginal pa (x,t)) = (fun y => bar ((x,t),y)) := by
      funext y
      rw [hAt x y t ht]
      field_simp [(hmPos x t ht).ne']
    rw [hDiv]
    exact (hExt x t ht).1
  · intro x t ht
    rw [hOn x t ht,intervalIntegral.integral_const_mul,(hExt x t ht).1.2.2.2,mul_zero]
  · intro x t ht
    rw [hOn x t ht,intervalIntegral.integral_const_mul,(hExt x t ht).2,mul_one]
    exact ⟨rfl,hmPos x t ht⟩

end Papers.GeneralFunctional.EqdJointFamilyBridge

/-! checked source model restriction and old-selector compatibility helpers.
No minimax conclusion is inferred from a larger law class. No candidate-law
definition or production selector is modified by these scratch definitions. -/

open MeasureTheory Filter Set

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the raw training density](hyp:p), [every outer slice has C1 dose/C2 outcome sections, pointwise density bounds l/2 and 2u and the three doubled derivative budgets, together with joint continuity of the dose, first-outcome and second-outcome within-derivative maps](goal). -/
def jointSmoothDensityDomain {X : Type*}
    (l u CX CY CYY : ℝ) (p : (X × ℝ) × ℝ → ℝ) : Prop :=
  EqdSmoothDomain l u CX CY CYY p ∧
    ∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => p ((x,z.1),z.2))

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the class consists of product-interval-integrable real slices with C1 dose/C2 outcome sections, pointwise density bounds l/2 and 2u, the three doubled derivative budgets and joint continuity of all three prescribed within-derivative maps](goal). -/
def jointSmoothSliceClass (l u CX CY CYY : ℝ) : Set (ℝ × ℝ → ℝ) :=
  {h | h ∈ eqdSliceClass l u CX CY CYY ∧ PhysicalJointRegularity h}

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [every joint smooth slice remains in the original smooth EQD slice class](goal). -/
lemma joint_slice_subset_existing (l u CX CY CYY : ℝ) :
    jointSmoothSliceClass l u CX CY CYY ⊆ eqdSliceClass l u CX CY CYY :=
  fun _ h => h.1

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the joint smooth slice class retains the original convexity and integrability requirements under the two physical interval references](goal). -/
lemma joint_slice_class_convex (l u CX CY CYY : ℝ) :
    Assumptions.SliceClassConvex intervalReference intervalReference
      (jointSmoothSliceClass l u CX CY CYY) := by
  refine ⟨?_,fun h hh => hh.1.2⟩
  intro f hf g hg a b ha hb hab
  refine ⟨(EqdSliceConvexDraft.slice_class_convex l u CX CY CYY).1 hf.1 hg.1 ha hb hab,?_⟩
  exact physical_joint_add _ _ (physical_joint_const_mul f a hf.2)
    (physical_joint_const_mul g b hg.2)

/-- For [the outer covariate reference](hyp:μX), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the density-neighborhood radius](hyp:r), [the selected anchor density](hyp:pa), [each law in the joint smooth local class belongs to the original smooth local class at the identical anchor, radius and density box](goal). -/
lemma joint_application_laws_subset_existing {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (l u CX CY CYY r : ℝ) (pa : (X × ℝ) × ℝ → ℝ) :
    applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY CYY) pa r (l/2) (2*u) ⊆
    applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY CYY) pa r (l/2) (2*u) := by
  rintro P ⟨p,hRep,hRegular,hDistance,hBox⟩
  exact ⟨p,hRep,hRegular.1,hDistance,hBox⟩

/-- For [the outer covariate reference](hyp:μX), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the density-neighborhood radius](hyp:r), [the selected anchor density](hyp:pa), [each joint smooth no-shift law pair belongs to the original smooth no-shift model with the identical coupling, anchor, radius and density box](goal). -/
lemma joint_noShift_model_subset_existing {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (l u CX CY CYY r : ℝ) (pa : (X × ℝ) × ℝ → ℝ) :
    noShiftLocalModel (applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY CYY) pa r (l/2) (2*u)) ⊆
    noShiftLocalModel (applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY CYY) pa r (l/2) (2*u)) := by
  intro PQ hPQ
  exact ⟨joint_application_laws_subset_existing μX l u CX CY CYY r pa hPQ.1,hPQ.2⟩

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [strict positivity of the density lower parameter](hyp:hl), [the raw real physical slice](hyp:h), [membership in the actual joint smooth slice class](hyp:hh), [each joint smooth slice satisfies the literal complete joint source slice predicate](goal). -/
lemma joint_slice_member_source_plan (l u CX CY CYY : ℝ) (hl : 0 < l)
    (h : ℝ × ℝ → ℝ) (hh : h ∈ jointSmoothSliceClass l u CX CY CYY) :
    EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY h := by
  have hs := hh.1.1 ()
  have hPhysical : ∀ᵐ z ∂intervalReference.prod intervalReference,
      z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 := by
    have hI : ∀ᵐ t ∂intervalReference, t ∈ Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    have hF := (Measure.quasiMeasurePreserving_fst
      (μ := intervalReference) (ν := intervalReference)).ae hI
    have hS := (Measure.quasiMeasurePreserving_snd
      (μ := intervalReference) (ν := intervalReference)).ae hI
    filter_upwards [hF,hS] with z hzT hzY
    exact ⟨hzT,hzY⟩
  have hOld : eqdPlanSliceDomain l u CX CY CYY h := by
    refine ⟨hh.1.2,?_,?_,hs.1,hs.2.1,?_⟩
    · intro t ht y hy
      exact (div_pos hl (by norm_num : (0 : ℝ) < 2)).trans_le (hs.2.2 t ht y hy).1
    · filter_upwards [hPhysical] with z hz
      exact ⟨(hs.2.2 z.1 hz.1 z.2 hz.2).1,(hs.2.2 z.1 hz.1 z.2 hz.2).2.1⟩
    · intro t ht y hy
      exact (hs.2.2 t ht y hy).2.2
  exact joint_domain_of_existing_and_regular l u CX CY CYY h hOld hh.2

/-- For [the outer covariate reference](hyp:μX), [the raw training density](hyp:p), [the alternative represented raw density version](hyp:p'), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [original smooth sections of the first density on almost every outer fibre](hyp:hs), [original smooth sections of the second density on almost every outer fibre](hyp:hs'), [joint-reference almost-everywhere equality of the two density versions](hyp:hEq), [actual positive-radius signed affine law realizations inside the new model](hyp:hActual), [the original selected density version has physical joint regularity on almost every entire outer-covariate fibre, using equality of the two genuine smooth physical versions on their physical squares](goal). -/
lemma old_selector_joint_on_ae_fibres {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX]
    (p p' : (X × ℝ) × ℝ → ℝ) (l u CX CY CYY : ℝ)
    (hs : ∀ᵐ x ∂μX, EqdSmoothDomain l u CX CY CYY
      (fun o : (Unit × ℝ) × ℝ => p ((x,o.1.2),o.2)))
    (hs' : ∀ᵐ x ∂μX, EqdSmoothDomain l u CX CY CYY
      (fun o : (Unit × ℝ) × ℝ => p' ((x,o.1.2),o.2)))
    (hEq : p =ᵐ[(μX.prod intervalReference).prod intervalReference] p')
    (hActual : ∀ᵐ x ∂μX,
      PhysicalJointRegularity (fun z : ℝ × ℝ => p' ((x,z.1),z.2))) :
    ∀ᵐ x ∂μX, PhysicalJointRegularity (fun z : ℝ × ℝ => p ((x,z.1),z.2)) := by
  have hPhysical := EqdLawTargetPairingDraft.original_ae_smooth_square_versions
    μX p p' l u CX CY CYY hs hs' hEq
  filter_upwards [hPhysical,hActual] with x hx hJoint
  exact physical_joint_congr_on _ _ hJoint
    (fun z hz => hx z.1 hz.1 z.2 hz.2)

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source SAME signed direction and literal affine law path as production
T24, with its missing approved joint-membership field added. All original
identities, two signs, closed path endpoints and prefix-mass conclusion retained.
Not in the live39 or current fallback compiler packets. -/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdJointFamilyBridge
set_option maxHeartbeats 1000000
/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the conditional quantile level](hyp:q), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [the actual joint density representation](hyp:hp), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [one measurable integrable bounded signed density realizes the same signed measure and literal affine path on a positive closed time interval, with zero covariate marginal, genuine weak and smooth joint-domain path membership, the unchanged density-at-quantile invariance and partial-integral identity, and physical joint regularity and joint value continuity of that same direction](goal). -/
theorem CorEqdAlphaInvariantPerturbationJoint {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    -- @realizes \hat H_0(constructed feasible signed training measure)
    -- @realizes \hat h_0(single measurable signed density shared by all three conclusions)
    ∃ H : SignedMeasure ((X × ℝ) × ℝ), ∃ h : (X × ℝ) × ℝ → ℝ,
      Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧
      ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H ∧
      eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference) < ⊤ ∧
      ∃ ct : ℝ, 0 < ct ∧
      ∃ rawPath : ℝ → (X × ℝ) × ℝ → ℝ,
      Assumptions.NewPin63 pa h ct rawPath ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → (∫ y in (0 : ℝ)..1, h ((x, t), y)) = 0) ∧
      (∀ s : ℝ, |s| ≤ ct →
        RepresentsDensity ((μX.prod intervalReference).prod intervalReference)
          (signedPathLaw P H s) (rawPath s) ∧
        EqdWeakDomain μX l u CX CY₁ CY₂ (rawPath s) ∧
        EqdSmoothDomain l u CX CY₁ CY₂ (rawPath s) ∧
        jointSmoothDensityDomain l u CX CY₁ CY₂ (rawPath s) ∧
        ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          let γs := eqdQuantileRaw (rawPath s) q (x, t)
          rawPath s ((x, t), γs) = pa ((x, t), eqdQuantileRaw pa q (x, t))) ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
        (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x, t), h ((x, t), y)) =
          eqdMarginal pa (x, t) ∧ 0 < eqdMarginal pa (x, t)) ∧
      (∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => h ((x,z.1),z.2))) ∧
      (∀ x, ContinuousOn (fun z : ℝ × ℝ => h ((x,z.1),z.2)) square) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨r,C0,CT,CY,CYY,hr,hsmall,hC0,hCT,hCY,hCYY,hBand,H,h,hm,hi,hH,hnorm,hT,hY,hB,hExt,h0,hPref,hJoint,hValue⟩ :=
    anchor_smooth_direction_joint μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨hpa,_hcpa,hmpa,hpaB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hpaRep := eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨ct,hct,hStep⟩ := EqdInvariantPathComponents.common_step l u CX CY₁ CY₂ r C0 CT CY CYY
    hb.1 hb.2.1 hd.1 hd.2.1 hd.2.2.1 hr hC0 hCT hCY hCYY
  let rawPath := fun (s : ℝ) (o : (X × ℝ) × ℝ) => pa o+s*h o
  refine ⟨H,h,hm,hi,hH,hnorm,ct,hct,rawPath,?_,h0,?_,hPref,hJoint,hValue⟩
  · intro s _hs
    rfl
  · intro s hs
    have hstep := hStep s hs
    have hSmooth : EqdSmoothDomain l u CX CY₁ CY₂ (rawPath s) :=
      EqdInvariantPathComponents.affine_smooth_domain pa h l u CX CY₁ CY₂ C0 CT CY CYY s hpa (fun x t ht y hy => hpaB x t y ht hy) hT hY hB
        ⟨hstep.1,hstep.2.1,hstep.2.2.1,hstep.2.2.2.1,hstep.2.2.2.2.1⟩
    have hPos (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
        0 < rawPath s ((x,t),y) := by
      have hh := ((hSmooth x).2.2 t ht y hy).1
      linarith [hb.1]
    have hMeas : Measurable (rawPath s) := hpaRep.1.add (measurable_const.mul hm)
    have hLaw := EqdInvariantPathComponents.affine_actual_pathlaw μX P pa h H hpaRep hm hi hH h0 s (fun x t ht y hy => (hPos x t ht y hy).le)
    have hWeak := eqd_smooth_domain_subset_weak μX l u CX CY₁ CY₂ (rawPath s) hMeas hSmooth
    have hJointPath : ∀ x, PhysicalJointRegularity
        (fun z : ℝ × ℝ => rawPath s ((x,z.1),z.2)) := by
      intro x
      exact physical_joint_add _ _
        (anchor_joint_regularity pa l u (CX/2) (CY₁/2) (CY₂/2) hpa hmpa x)
        (physical_joint_const_mul _ s (hJoint x))
    refine ⟨hLaw,hWeak,hSmooth,⟨hSmooth,hJointPath⟩,?_⟩
    intro x t ht
    let m := eqdMarginal pa (x,t)
    let f := fun y => pa ((x,t),y)/m
    let bar := fun y => h ((x,t),y)/m
    have hmPos : 0 < m := (hPref x t ht).2
    have hN := EqdInvariantMeasurableComponents.normalized_anchor_sections
      μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
    have hBase : Assumptions.AlphaInvariantDensity f (l/u) :=
      ⟨hN.1,hN.2.1,div_pos hb.1 hb.2.1,hN.2.2⟩
    have hQ0 := EqdInvariantMeasurableComponents.normalized_quantile_eq pa (x,t) q hN.1 hq
    have hInterval : Assumptions.AlphaInvariantInterval (2*r)
        (Definitions.UnivariateQuantile f q hBase.1 hq) (1-2*r) := by
      rw [hQ0]
      have hh := hBand x t ht
      exact ⟨by positivity,by linarith [hh.1],by linarith [hh.2],by linarith⟩
    have hExtension : Assumptions.AlphaInvariantExtension f bar
        (Definitions.UnivariateQuantile f q hBase.1 hq) (2*r) (1-2*r) := by
      rw [hQ0]
      exact hExt x t ht
    have hBar0 : (∫ y in (0 : ℝ)..1, bar y) = 0 := by
      rw [intervalIntegral.integral_div,h0 x t ht,zero_div]
    have hAlg (y : ℝ) : f y+s*bar y = rawPath s ((x,t),y)/m := by
      dsimp only [f,bar,rawPath]
      rw [add_div,mul_div_assoc]
    have hPertC : ContinuousOn (fun y => f y+s*bar y) (Set.Icc (0 : ℝ) 1) :=
      hBase.2.1.continuousOn.add (continuousOn_const.mul hExtension.1.continuousOn)
    have hFi : IntervalIntegrable f volume 0 1 := hBase.2.1.continuousOn.intervalIntegrable_of_Icc (by norm_num)
    have hBi : IntervalIntegrable bar volume 0 1 := hExtension.1.continuousOn.intervalIntegrable_of_Icc (by norm_num)
    have hPert : unitIntervalDensity (fun y => f y+s*bar y) := by
      refine ⟨hPertC.integrableOn_Icc,?_,?_⟩
      · intro y hy
        change 0 ≤ f y+s*bar y
        rw [hAlg y]
        exact div_nonneg (hPos x t ht y hy).le hmPos.le
      · rw [intervalIntegral.integral_add hFi (hBi.const_mul s),intervalIntegral.integral_const_mul,
          hBase.1.2.2,hBar0,mul_zero,add_zero]
    have hMass : eqdMarginal (rawPath s) (x,t) = m := by
      change (∫ y in (0 : ℝ)..1, pa ((x,t),y)+s*h ((x,t),y)) = m
      rw [intervalIntegral.integral_add (((hpa x).2.1 t ht).continuousOn.intervalIntegrable_of_Icc (by norm_num))
        (((hY x t ht).continuous.continuousOn.intervalIntegrable_of_Icc (by norm_num)).const_mul s),
        intervalIntegral.integral_const_mul,h0 x t ht,mul_zero,add_zero]
      rfl
    have hNormFn : (fun y => f y+s*bar y) = (fun y => rawPath s ((x,t),y)/eqdMarginal (rawPath s) (x,t)) := by
      funext y
      rw [hMass]
      exact hAlg y
    have hUnit : unitIntervalDensity (fun y => rawPath s ((x,t),y)/eqdMarginal (rawPath s) (x,t)) := by
      rw [← hNormFn]
      exact hPert
    have hQpert : Definitions.AlphaInvariantPerturbedQuantile f bar s q hPert hq = eqdQuantileRaw (rawPath s) q (x,t) := by
      have hh := EqdInvariantMeasurableComponents.normalized_quantile_eq (rawPath s) (x,t) q hUnit hq
      unfold Definitions.UnivariateQuantile at hh
      rw [← hNormFn] at hh
      exact hh
    have hRootData := EqdAnchorComponents.positive_density_quantile_root ((hpa x).2.1 t ht).continuousOn
      (fun y hy => hb.1.trans_le (hpaB x t y ht hy).1) q hq
    have hRoot : (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), pa ((x,t),y)) = q*m := hRootData.2.1
    have hLoc : eqdQuantileRaw (rawPath s) q (x,t) ∈ Set.Icc (2*r) (1-2*r) :=
      EqdInvariantPathComponents.affine_quantile_location (fun y => pa ((x,t),y)) (fun y => h ((x,t),y)) q l r C0 s
        (eqdQuantileRaw pa q (x,t)) ((hpa x).2.1 t ht).continuousOn (hY x t ht).continuous.continuousOn
        hq hb.1 hr hsmall hC0 (fun y hy => (hpaB x t y ht hy).1) (fun y _hy => (hB x t ht y).1)
        (h0 x t ht) (hBand x t ht) hRoot hstep.2.2.2.2.2 (hPos x t ht)
    have hAlphaLoc : Assumptions.AlphaInvariantQuantileLocation
        (Definitions.AlphaInvariantPerturbedQuantile f bar s q hPert hq) (2*r) (1-2*r) := by
      rw [hQpert]
      exact hLoc
    have hInv := AlphaInvariantPerturbation f bar q (l/u) s (2*r) (1-2*r)
      hBase hq hInterval hExtension hPert hAlphaLoc
    rw [hQpert,hQ0] at hInv
    have hScaled := congrArg (fun v : ℝ => v*m) hInv
    dsimp only [f,bar] at hScaled
    field_simp [hmPos.ne'] at hScaled
    exact hScaled


end Papers.GeneralFunctional.EqdJointFamilyBridge

/-! checked source SAME production invariant base direction, amplitude test,
diagonal amplitude and target pairing. Only joint return fields are added.
No source input or nonzero conclusion is assumed anew. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdJointFamilyBridge
open EqdAmplitudeDataDraft EqdModulatedRectanglesDraft EqdPolynomialSourceNormDraft
open EqdPolynomialLiftDraft EqdActualTargetPairingsDraft
set_option maxHeartbeats 1000000
/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY1), [the second outcome-derivative budget](hyp:CY2), [the conditional quantile level](hyp:q), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [the actual joint density representation](hyp:hp), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [the same nonzero partial-integral-normalized alpha-invariant witness has bounded physical direction data, finite weak training gauge and physical joint/value regularity, and every admitted C1 dose amplitude retains its physical bounds and alpha invariance on a positive interval for each score weight](goal). -/
lemma alpha_invariant_witness_data_joint {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY1 CY2 q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p) (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY1 CY2)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY1 CY2
    let ν := (μX.prod intervalReference).prod intervalReference
    ∃ M : ℝ,0 < M ∧ ∃ h : (X × ℝ) × ℝ → ℝ,
      PhysicalDirectionData μX M h ∧ WeakTrainingNormDraft.weakTrainingGauge μX (ν.withDensityᵥ h) < ⊤ ∧
      (∀ x t,t ∈ Icc (0 : ℝ) 1 →
        (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t),h ((x,t),y))=eqdMarginal pa (x,t) ∧ 0 < eqdMarginal pa (x,t)) ∧
      (∀ A : X × ℝ → ℝ,∀ B : ℝ,DoseAmplitudeData B A →
        let hA := fun o : (X × ℝ) × ℝ => A o.1*h o
        PhysicalDirectionData μX (2*B*M) hA ∧ ∃ c : ℝ,0 < c ∧
          ∀ w : X × ℝ → ℝ,∀ s : ℝ,|s| ≤ c → ∀ z : X × ℝ,
            eqdAlphaRaw (Definitions.affineDensity pa hA s) q w z=eqdAlphaRaw pa q w z) ∧
      (∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => h ((x,z.1),z.2))) ∧
      (∀ x, ContinuousOn (fun z : ℝ × ℝ => h ((x,z.1),z.2)) square) := by
  dsimp only
  let pa := eqdAnchorDensity μX P l u CX CY1 CY2
  obtain ⟨_H,h,hm,hi,_hH,hN,ct,hct,rawPath,hPin,h0,hPaths,hPref,hJoint,hValue⟩ :=
    CorEqdAlphaInvariantPerturbationJoint μX P p l u CX CY1 CY2 q hq hp hc hb hd hmixed
  have hPa := eqdAnchorDensity_represents μX P p l u CX CY1 CY2 hp hc hb hd hmixed
  have hHalf := (eqdAnchorDensity_regular μX P p l u CX CY1 CY2 hp hc hb hd hmixed).1
  have hPathSmooth (s : ℝ) (hs : |s| ≤ ct) : EqdSmoothDomain l u CX CY1 CY2 (Definitions.affineDensity pa h s) := by
    have hSmooth := (hPaths s hs).2.2.1
    have hEq : rawPath s=Definitions.affineDensity pa h s := hPin s hs
    rw [hEq] at hSmooth
    exact hSmooth
  have hDensity : ∀ s : ℝ,|s| ≤ ct → ∀ x t,t ∈ Icc (0 : ℝ) 1 →
      Definitions.affineDensity pa h s ((x,t),eqdQuantileRaw (Definitions.affineDensity pa h s) q (x,t))=
        pa ((x,t),eqdQuantileRaw pa q (x,t)) := by
    intro s hs
    have hD := (hPaths s hs).2.2.2.2
    have hEq : rawPath s=Definitions.affineDensity pa h s := hPin s hs
    rw [hEq] at hD
    exact hD
  have hAffZero : Definitions.affineDensity pa h 0=pa := by funext o;change pa o+0*h o=pa o;ring
  have hBase : EqdSmoothDomain l u CX CY1 CY2 pa := by
    have hBase0 := hPathSmooth 0 (by simpa using hct.le)
    rw [hAffZero] at hBase0
    exact hBase0
  obtain ⟨M,hM,hData⟩ := direction_data_of_smooth_endpoint μX pa h l u CX CY1 CY2 ct hb.1 hct hPa.1 hm hi hBase
    (hPathSmooth ct (le_of_eq (abs_of_pos hct))) h0
  have hGauge := source_gauge_finite_of_smooth_endpoint μX pa h l u CX CY1 CY2 ct hct hd.1.le hd.2.1.le hd.2.2.1.le
    hPa.1 hm hi hN hHalf (hPathSmooth ct (le_of_eq (abs_of_pos hct)))
  refine ⟨M,hM,h,hData,hGauge,hPref,?_,hJoint,hValue⟩
  intro A B hA
  have hProduct := direction_mul_amplitude μX M B h A hData hA
  obtain ⟨c,hcPos,hDC⟩ := moving_density_invariant_mul_amplitude pa h q ct B hct A hA hDensity
  refine ⟨hProduct,c,hcPos,?_⟩
  exact raw_alpha_invariant_of_moving_density μX pa _ q c (2*B*M) l u CX CY1 CY2 hBase hProduct hDC


/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY1), [the second outcome-derivative budget](hyp:CY2), [the weight magnitude bound](hyp:W), [the positive dose derivative bound for the weight](hyp:CW), [the conditional quantile level](hyp:q), [the density-neighborhood radius](hyp:r), [the covariate-and-dose weight](hyp:w), [strict positivity of the radius or cutoff margin](hyp:hr), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [the actual joint density representation](hyp:hp), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [C1 treatment sections of the weight with its original value and derivative bounds](hyp:hw), [joint measurability of the weight on the physical covariate-dose domain](hyp:hwm), [the weight vanishing at both treatment endpoints](hyp:hwb), [the actual anchor auxiliary being nonzero on a positive-reference-measure set](hyp:hAlpha), [positive-reference mass of nonzero auxiliary times conditional density slope at the quantile](hyp:hCurv), [the actual bounded alpha-invariant direction with nonzero diagonal target curvature also has physical joint regularity and joint value continuity, retaining its original positive invariance interval](goal). -/
lemma original_diagonal_curvature_witness_joint {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY1 CY2 W CW q r : ℝ) (w : X × ℝ → ℝ) (hr : 0 < r) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p) (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY1 CY2)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW) (hwm : Assumptions.EqdWeightJointMeasurable w)
    (hwb : Assumptions.EqdWeightBoundary w) (hAlpha : Assumptions.EqdAlphaNonzero μX p q w)
    (hCurv : Assumptions.EqdCurvatureMass μX p q w) :
    let pa := eqdAnchorDensity μX P l u CX CY1 CY2
    ∃ M : ℝ,0 < M ∧ ∃ g : (X × ℝ) × ℝ → ℝ,PhysicalDirectionData μX M g ∧
      ∃ c : ℝ,0 < c ∧
        (∀ s : ℝ,|s| ≤ c → ∀ z : X × ℝ,
          eqdAlphaRaw (Definitions.affineDensity pa g s) q w z=eqdAlphaRaw pa q w z) ∧
        targetSecondRaw μX intervalReference intervalReference P (trainingMarginal P)
          (fun R _ => Definitions.EqdTarget μX R q w) (g,(0 : X × ℝ → ℝ)) (g,0) ≠ 0 ∧
      (∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => g ((x,z.1),z.2))) ∧
      (∀ x, ContinuousOn (fun z : ℝ × ℝ => g ((x,z.1),z.2)) square) := by
  dsimp only
  let pa := eqdAnchorDensity μX P l u CX CY1 CY2
  have hCoeff := EqdAnchorNondegeneracyDraft.original_anchor_coefficients μX P p l u CX CY1 CY2 W CW q w hq hp hc hb hd hmixed hw hwm hAlpha hCurv
  obtain ⟨B,hB,A,hA,hPair⟩ := quadratic_amplitude_exists μX _ hCoeff.2.2.1 hCoeff.2.2.2.1 hCoeff.2.2.2.2
  obtain ⟨M,hM,h,hH,_hGauge,hPrefix,hTest,hJoint,hValue⟩ := alpha_invariant_witness_data_joint μX P p l u CX CY1 CY2 q hq hp hc hb hd hmixed
  obtain ⟨hG,c,hcPos,hInv⟩ := hTest A B hA
  let g := fun o : (X × ℝ) × ℝ => A o.1*h o
  have hGP : ∀ z : X × ℝ,z.2 ∈ Icc (0 : ℝ) 1 →
      (∫ y in (0 : ℝ)..eqdQuantileRaw pa q z,g (z,y))=A z*eqdMarginal pa z := by
    intro z hz
    change (∫ y in (0 : ℝ)..eqdQuantileRaw pa q z,A z*h (z,y))=A z*eqdMarginal pa z
    rw [intervalIntegral.integral_const_mul,(hPrefix z.1 z.2 hz).1]
  have hGJoint (x : X) : PhysicalJointRegularity
      (fun z : ℝ × ℝ => g ((x,z.1),z.2)) :=
    physical_joint_treatment_mul _ _ (hJoint x) (hValue x) (hA.smooth x)
  have hGValue (x : X) : ContinuousOn
      (fun z : ℝ × ℝ => g ((x,z.1),z.2)) square := by
    have hAc : ContinuousOn (fun z : ℝ × ℝ => A (x,z.1)) square :=
      (hA.smooth x).continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    exact hAc.mul (hValue x)
  refine ⟨2*B*M,by positivity,g,hG,c,hcPos,hInv w,?_,hGJoint,hGValue⟩
  rw [anchor_invariant_diagonal_target_second_pairing μX P p l u CX CY1 CY2 W CW q r w hr hq hp hc hb hd hmixed hw hwm hwb
    (2*B*M) g hG A hGP c hcPos (hInv w)]
  exact hPair


end Papers.GeneralFunctional.EqdJointFamilyBridge

/-! checked source SAME production parametric amplitude/density witness and
nonzero first target derivative, with an additional joint certificate. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdJointFamilyBridge
open EqdAmplitudeDataDraft EqdModulatedRectanglesDraft EqdActualTargetPairingsDraft
open EqdPolynomialDirectionsDraft EqdPolynomialLiftDraft
set_option maxHeartbeats 1000000
/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY1), [the second outcome-derivative budget](hyp:CY2), [the weight magnitude bound](hyp:W), [the positive dose derivative bound for the weight](hyp:CW), [the conditional quantile level](hyp:q), [the density-neighborhood radius](hyp:r), [the covariate-and-dose weight](hyp:w), [strict positivity of the radius or cutoff margin](hyp:hr), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [the actual joint density representation](hyp:hp), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [C1 treatment sections of the weight with its original value and derivative bounds](hyp:hw), [joint measurability of the weight on the physical covariate-dose domain](hyp:hwm), [the weight vanishing at both treatment endpoints](hyp:hwb), [the actual anchor auxiliary being nonzero on a positive-reference-measure set](hyp:hAlpha), [positive-reference mass of nonzero auxiliary times conditional density slope at the quantile](hyp:hCurv), [an actual bounded physical direction with nonzero first target derivative also has physical joint regularity on every outer square](goal). -/
lemma original_parametric_physical_witness_joint {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY1 CY2 W CW q r : ℝ) (w : X × ℝ → ℝ) (hr : 0 < r) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p) (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY1 CY2)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW) (hwm : Assumptions.EqdWeightJointMeasurable w)
    (hwb : Assumptions.EqdWeightBoundary w) (hAlpha : Assumptions.EqdAlphaNonzero μX p q w)
    (hCurv : Assumptions.EqdCurvatureMass μX p q w) :
    ∃ M : ℝ,0 < M ∧ ∃ g : (X × ℝ) × ℝ → ℝ,PhysicalDirectionData μX M g ∧
      targetFirstRaw μX intervalReference intervalReference P (trainingMarginal P)
        (fun R _ => Definitions.EqdTarget μX R q w) (g,(0 : X × ℝ → ℝ)) ≠ 0 ∧
      (∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => g ((x,z.1),z.2))) := by
  have hCoeff := EqdAnchorNondegeneracyDraft.original_anchor_coefficients μX P p l u CX CY1 CY2 W CW q w hq hp hc hb hd hmixed hw hwm hAlpha hCurv
  obtain ⟨B,hB,A,hA,hPair⟩ := linear_amplitude_exists μX _ hCoeff.1.1 hCoeff.1.2.1 hCoeff.1.2.2
  obtain ⟨M,hM,hData⟩ := anchor_physical_direction_data μX P p l u CX CY1 CY2 q hq hp hc hb hd hmixed
  let pa := eqdAnchorDensity μX P l u CX CY1 CY2
  let v := liftedDirection movingQuantileDirection (eqdQuantileRaw pa q)
  let g := fun o : (X × ℝ) × ℝ => A o.1*v o
  have hG : PhysicalDirectionData μX (2*B*M) g := direction_mul_amplitude μX M B v A (hData movingQuantileDirection (by simp)) hA
  have hGamma := EqdTreatmentComponents.anchor_quantile_C1
    μX P p l u CX CY1 CY2 q hq hp hc hb hd hmixed
  obtain ⟨ρ,hρ,_hρsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY1 CY2 q hq hp hc hb hd hmixed
  have hInterior : ∀ x t, t ∈ interval →
      0 < eqdQuantileRaw pa q (x,t) ∧ eqdQuantileRaw pa q (x,t) < 1 := by
    intro x t ht
    have h := hBand x t ht
    constructor <;> linarith [h.1,h.2]
  have hJoint (x : X) : PhysicalJointRegularity
      (fun z : ℝ × ℝ => g ((x,z.1),z.2)) :=
    canonical_lifted_G1_joint (eqdQuantileRaw pa q) A hGamma hA.smooth hInterior x
  refine ⟨2*B*M,by positivity,g,hG,?_,hJoint⟩
  rw [anchor_moving_target_first_pairing μX P p l u CX CY1 CY2 W CW q r w hr hq hp hc hb hd hmixed hw hwm hwb B A hA]
  exact hPair


end Papers.GeneralFunctional.EqdJointFamilyBridge

/-! checked source SAME physical probability-law rectangle proof, common radius,
budgets and density distances, now with actual joint-slice/model membership.
The extra analytic direction certificates are produced by actual source
witness-return lemmas; they are not new source assumptions. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdJointFamilyBridge
open EqdModulatedRectanglesDraft EqdPolynomialFeasibleDraft EqdPolynomialSourceNormDraft
set_option maxHeartbeats 1000000
/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the selected anchor density](hyp:pa), [the raw density of the anchor covariate marginal](hyp:qraw), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the density-neighborhood radius](hyp:r), [the common physical direction bound](hyp:M), [strict positivity of the density lower parameter](hyp:hl), [strict positivity of the density upper parameter](hyp:hu), [strict positivity of the dose-derivative budget](hyp:hCX), [strict positivity of the first outcome-derivative budget](hyp:hCY), [strict positivity of the second outcome-derivative budget](hyp:hCYY), [strict positivity of the radius or cutoff margin](hyp:hr), [nonnegativity of the common physical direction bound](hyp:hM), [representation of the anchor law by the supplied selected density](hyp:hpa), [representation of the actual covariate marginal by the supplied target density](hyp:hQ), [the original smooth anchor condition at half the three derivative budgets](hyp:hBase), [the original pointwise anchor density box on every physical square](hyp:hBox), [physical joint regularity of the same anchor on every outer fibre](hyp:hBaseJoint), [one positive common radius realizes complete represented rectangles in the actual joint smooth no-shift model for every two admitted physical joint directions and every measurable outer modulation bounded by one, retaining both original reference density-distance caps on the full closed rectangle](goal). -/
lemma physical_joint_modulated_rectangles {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (pa : (X × ℝ) × ℝ → ℝ) (qraw : X × ℝ → ℝ)
    (l u CX CY CYY r M : ℝ) (hl : 0 < l) (hu : 0 < u) (hCX : 0 < CX) (hCY : 0 < CY) (hCYY : 0 < CYY)
    (hr : 0 < r) (hM : 0 ≤ M)
    (hpa : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P pa)
    (hQ : RepresentsDensity (μX.prod intervalReference) (trainingMarginal P) qraw)
    (hBase : EqdSmoothDomain l u (CX/2) (CY/2) (CYY/2) pa)
    (hBox : ∀ x t,t ∈ Icc (0 : ℝ) 1 → ∀ y ∈ Icc (0 : ℝ) 1,l ≤ pa ((x,t),y) ∧ pa ((x,t),y) ≤ u)
    (hBaseJoint : ∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => pa ((x,z.1),z.2))) :
    let ν := (μX.prod intervalReference).prod intervalReference
    let μZ := μX.prod intervalReference
    let Q := trainingMarginal P
    let laws := applicationLawClass ν (jointSmoothDensityDomain l u CX CY CYY) pa r (l/2) (2*u)
    ∃ ct : ℝ,0 < ct ∧ ∀ g h : (X × ℝ) × ℝ → ℝ,
      PhysicalDirectionData μX M g → PhysicalDirectionData μX M h →
      (∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => g ((x,z.1),z.2))) →
      (∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => h ((x,z.1),z.2))) →
      ∀ ψ : X → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
      let d : RawDirection (X × ℝ) ℝ := (fun o => ψ o.1.1*g o,0)
      let e : RawDirection (X × ℝ) ℝ := (fun o => ψ o.1.1*h o,0)
      PresentedRectangle μX intervalReference intervalReference (jointSmoothSliceClass l u CX CY CYY) (noShiftLocalModel laws) P Q pa qraw d e ct ct ∧
      ∀ s t : ℝ,|s| ≤ ct → |t| ≤ ct →
        densityDistance ν (Definitions.twoParameterDensity pa d.1 e.1 s t) pa ≤ ENNReal.ofReal r ∧
        densityDistance μZ (Definitions.twoParameterDensity qraw d.2 e.2 s t) qraw ≤ ENNReal.ofReal r := by
  let : IsProbabilityMeasure intervalReference := by constructor;simp [intervalReference]
  dsimp only
  let ν := (μX.prod intervalReference).prod intervalReference
  let μZ := μX.prod intervalReference
  let Q := trainingMarginal P
  let laws := applicationLawClass ν (jointSmoothDensityDomain l u CX CY CYY) pa r (l/2) (2*u)
  obtain ⟨ct,hct,hStep⟩ := EqdInvariantPathComponents.common_step l u CX CY CYY (r/l) (2*M) (2*M) (2*M) (2*M)
    hl hu hCX hCY hCYY (div_pos hr hl) (by positivity) (by positivity) (by positivity) (by positivity)
  have hS := hStep ct (le_of_eq (abs_of_pos hct))
  rw [abs_of_pos hct] at hS
  have hLast : ct*(2*M) ≤ r := by simpa only [div_mul_cancel₀ r hl.ne'] using hS.2.2.2.2.2
  refine ⟨ct,hct,?_⟩
  intro g h hg hh hgJoint hhJoint ψ hψ hψB
  let gψ := fun o : (X × ℝ) × ℝ => ψ o.1.1*g o
  let hψraw := fun o : (X × ℝ) × ℝ => ψ o.1.1*h o
  let d : RawDirection (X × ℝ) ℝ := (gψ,0)
  let e : RawDirection (X × ℝ) ℝ := (hψraw,0)
  have hgMod := hg.modulate μX M g ψ hψ hψB
  have hhMod := hh.modulate μX M h ψ hψ hψB
  have hAll : ∀ s t : ℝ,|s| ≤ ct → |t| ≤ ct →
      ∃ R : ProbabilityMeasure ((X × ℝ) × ℝ),∃ S : ProbabilityMeasure (X × ℝ),
        (R : Measure ((X × ℝ) × ℝ)).toSignedMeasure=(P : Measure ((X × ℝ) × ℝ)).toSignedMeasure+
          s • ν.withDensityᵥ d.1+t • ν.withDensityᵥ e.1 ∧
        (S : Measure (X × ℝ)).toSignedMeasure=(Q : Measure (X × ℝ)).toSignedMeasure+
          s • μZ.withDensityᵥ d.2+t • μZ.withDensityᵥ e.2 ∧
        Assumptions.AdmissiblePresentation μX intervalReference intervalReference (jointSmoothSliceClass l u CX CY CYY)
          (noShiftLocalModel laws) R S (Definitions.twoParameterDensity pa d.1 e.1 s t) (Definitions.twoParameterDensity qraw d.2 e.2 s t) ∧
        densityDistance ν (Definitions.twoParameterDensity pa d.1 e.1 s t) pa ≤ ENNReal.ofReal r ∧
        densityDistance μZ (Definitions.twoParameterDensity qraw d.2 e.2 s t) qraw ≤ ENNReal.ofReal r := by
    intro s t hs ht
    let w := fun o : (X × ℝ) × ℝ => s*gψ o+t*hψraw o
    let B := (|s|+|t|)*M
    have hW : PhysicalDirectionData μX B w := hgMod.linear μX M gψ hψraw hhMod s t
    have hB : B ≤ ct*(2*M) := by
      dsimp only [B]
      exact (mul_le_mul_of_nonneg_right (add_le_add hs ht) hM).trans_eq (by ring)
    have hFive : B ≤ l/2 ∧ B ≤ u ∧ B ≤ CX ∧ B ≤ CY ∧ B ≤ CYY :=
      ⟨hB.trans hS.1,hB.trans hS.2.1,hB.trans hS.2.2.1,hB.trans hS.2.2.2.1,hB.trans hS.2.2.2.2.1⟩
    have hSmooth := physical_affine_smooth_domain pa w l u CX CY CYY B 1 hBase hBox hW.treatment hW.outcome hW.bounds
      (by simpa only [abs_one,one_mul] using hFive)
    have hRaw : Definitions.affineDensity pa w 1=Definitions.twoParameterDensity pa d.1 e.1 s t := by
      funext o
      change pa o+1*(s*gψ o+t*hψraw o)=pa o+s*gψ o+t*hψraw o
      ring
    rw [hRaw] at hSmooth
    have hPoints := EqdInvariantPathComponents.reference_points_ae μX
    have hNonneg : ∀ᵐ o ∂ν,0 ≤ pa o+1*w o := by
      filter_upwards [hPoints] with o ho
      change 0 ≤ Definitions.affineDensity pa w 1 o
      rw [hRaw]
      exact ((half_pos hl).trans_le ((hSmooth o.1.1).2.2 o.1.2 ho.1 o.2 ho.2).1).le
    have hZero := EqdInvariantPathComponents.integral_zero_of_outcome_mass_zero μX w hW.integrable hW.row_zero
    obtain ⟨R,hSigned,hRep⟩ := EqdFeasibilityComponents.affine_probability ν P pa w hpa hW.measurable hW.integrable hZero 1 hNonneg
    have hMarg := probability_marginal_fixed_of_zero_row_path μX P R w hW.integrable hW.row_zero 1 hSigned
    have hLinear : ν.withDensityᵥ w=s • ν.withDensityᵥ d.1+t • ν.withDensityᵥ e.1 := by
      change ν.withDensityᵥ (s • gψ+t • hψraw)=s • ν.withDensityᵥ gψ+t • ν.withDensityᵥ hψraw
      rw [withDensityᵥ_add (hgMod.integrable.smul s) (hhMod.integrable.smul t),withDensityᵥ_smul,withDensityᵥ_smul]
    have hR : (R : Measure ((X × ℝ) × ℝ)).toSignedMeasure=(P : Measure ((X × ℝ) × ℝ)).toSignedMeasure+
        s • ν.withDensityᵥ d.1+t • ν.withDensityᵥ e.1 := by
      rw [hSigned,one_smul,hLinear]
      exact (add_assoc _ _ _).symm
    change RepresentsDensity ν R (Definitions.affineDensity pa w 1) at hRep
    rw [hRaw] at hRep
    have hDist : densityDistance ν (Definitions.twoParameterDensity pa d.1 e.1 s t) pa ≤ ENNReal.ofReal r := by
      apply EqdFeasibilityComponents.infty_bound_of_ae_abs
      filter_upwards [hPoints] with o ho
      change |(pa o+s*gψ o+t*hψraw o)-pa o| ≤ r
      rw [show (pa o+s*gψ o+t*hψraw o)-pa o=w o by dsimp only [w];ring]
      exact ((hW.bounds o.1.1 o.1.2 ho.1 o.2 ho.2).1.trans hB).trans hLast
    have hBounds : ∀ᵐ o ∂ν,l/2 ≤ Definitions.twoParameterDensity pa d.1 e.1 s t o ∧
        Definitions.twoParameterDensity pa d.1 e.1 s t o ≤ 2*u :=
      hPoints.mono fun o ho => ⟨((hSmooth o.1.1).2.2 o.1.2 ho.1 o.2 ho.2).1,((hSmooth o.1.1).2.2 o.1.2 ho.1 o.2 ho.2).2.1⟩
    have hRawJoint : ∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ =>
        Definitions.twoParameterDensity pa d.1 e.1 s t ((x,z.1),z.2)) := by
      intro x
      have hReg := modulated_rectangle_regular pa g h
        (fun x => s*ψ x) (fun x => t*ψ x) hBaseJoint hgJoint hhJoint x
      apply physical_joint_congr_on _ _ hReg
      intro z _hz
      change pa ((x,z.1),z.2)+s*(ψ x*g ((x,z.1),z.2))+t*(ψ x*h ((x,z.1),z.2)) =
        pa ((x,z.1),z.2)+(s*ψ x)*g ((x,z.1),z.2)+(t*ψ x)*h ((x,z.1),z.2)
      ring
    have hClass : R ∈ laws := ⟨_,hRep,⟨hSmooth,hRawJoint⟩,hDist,hBounds⟩
    have hModel : (R,Q) ∈ noShiftLocalModel laws := ⟨hClass,hMarg.symm⟩
    have hQT : Definitions.twoParameterDensity qraw d.2 e.2 s t=qraw := by
      funext z
      change qraw z+s*0+t*0=qraw z
      ring
    have hAdOld := raw_smooth_admissible μX (noShiftLocalModel laws) R Q _ qraw
      l u CX CY CYY hl hModel hRep hQ hSmooth
    have hAd : Assumptions.AdmissiblePresentation μX intervalReference intervalReference
        (jointSmoothSliceClass l u CX CY CYY) (noShiftLocalModel laws) R Q
        (Definitions.twoParameterDensity pa d.1 e.1 s t) qraw := by
      refine ⟨hAdOld.1,hAdOld.2.1,hAdOld.2.2.1,?_⟩
      filter_upwards [hAdOld.2.2.2] with x hx
      exact ⟨⟨hx.1,hRawJoint x⟩,hx.2⟩
    have hDQ : densityDistance μZ (Definitions.twoParameterDensity qraw d.2 e.2 s t) qraw ≤ ENNReal.ofReal r := by
      rw [hQT]
      have hFZero : (fun z : X × ℝ => qraw z-qraw z)=(0 : X × ℝ → ℝ) := by funext z;exact sub_self _
      change eLpNorm (fun z => qraw z-qraw z) ⊤ μZ ≤ ENNReal.ofReal r
      rw [hFZero,eLpNorm_zero]
      exact zero_le
    refine ⟨R,Q,hR,?_,?_,hDist,hDQ⟩
    · change (Q : Measure (X × ℝ)).toSignedMeasure=(Q : Measure (X × ℝ)).toSignedMeasure+
        s • μZ.withDensityᵥ (0 : X × ℝ → ℝ)+t • μZ.withDensityᵥ (0 : X × ℝ → ℝ)
      simp only [withDensityᵥ_zero,smul_zero,add_zero]
    · rw [hQT]
      exact hAd
  refine ⟨?_,?_⟩
  · intro s t hs ht
    obtain ⟨R,S,hR,hS,hAd,_hD,_hDQ⟩ := hAll s t hs ht
    exact ⟨R,S,hR,hS,hAd⟩
  · intro s t hs ht
    obtain ⟨_R,_S,_hR,_hS,_hAd,hD,hDQ⟩ := hAll s t hs ht
    exact ⟨hD,hDQ⟩


end Papers.GeneralFunctional.EqdJointFamilyBridge

/-! checked source internal bridge. Mass/density conditions are retained from the
old proved perturbation. Actual new-model signed paths are obtained from the
new joint rectangles; probability-law uniqueness transfers finite selected
density distances. This lemma does not transport existence by model inclusion.
-/

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the fixed reference for L2 classes](hyp:μ), [the covariate reference](hyp:μZ), [the law-indexed training raw density selector](hyp:p), [the law-indexed target raw density selector](hyp:q), [the original law-pair model](hyp:oldModel), [the actual new law-pair model](hyp:newModel), [the training law](hyp:P), [the target covariate law](hyp:Q), [the signed training direction](hyp:G), [the signed target direction](hyp:K), [the original complete signed-direction joint perturbation](hyp:hOld), [actual positive-radius signed affine law realizations inside the new model](hyp:hActual), [the same signed directions form a complete joint perturbation in the new model when their actual signed affine endpoint laws are supplied there, retaining the original mass/density/norm and distance clauses](goal). -/
lemma jointPerturbation_rebuild_on_actual_model
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (μZ : Measure Z)
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (q : ProbabilityMeasure Z → Z → ℝ)
    (oldModel newModel : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (G : SignedMeasure (Z × W)) (K : SignedMeasure Z)
    (hOld : Definitions.JointPerturbation μ μZ p q oldModel P Q G K)
    (hActual : ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
      ∃ R : ProbabilityMeasure (Z × W), ∃ S : ProbabilityMeasure Z,
        (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+t • G ∧
        (S : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure+t • K ∧
        (R,S) ∈ newModel) :
    Definitions.JointPerturbation μ μZ p q newModel P Q G K := by
  obtain ⟨a,ha,hOldPaths⟩ := hOld.path
  obtain ⟨b,hb,hNewPaths⟩ := hActual
  refine ⟨hOld.density,min a b,lt_min ha hb,?_⟩
  intro t ht
  obtain ⟨R₀,S₀,hR₀,hS₀,_hOldModel,hDistR,hDistS⟩ :=
    hOldPaths t (ht.trans (min_le_left a b))
  obtain ⟨R,S,hR,hS,hNewModel⟩ := hNewPaths t (ht.trans (min_le_right a b))
  have hEqR : R₀ = R := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hR₀.trans hR.symm)
  have hEqS : S₀ = S := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hS₀.trans hS.symm)
  subst R₀
  subst S₀
  exact ⟨R,S,hR,hS,hNewModel,hDistR,hDistS⟩

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source actual source main tuple in the approved smaller joint model.
Same five density witnesses, target pairings, norm gauges, invariance and common
rectangle radius. Actual joint-model paths are constructed, never assumed from
model inclusion. No source assumptions or rate conclusions are added. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdJointFamilyBridge
open EqdModulatedRectanglesDraft EqdAmplitudeDataDraft EqdActualTargetPairingsDraft
open EqdPolynomialDirectionsDraft EqdPolynomialLiftDraft EqdPolynomialSourceNormDraft
open WeakTrainingNormDraft
set_option maxHeartbeats 1000000
/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY1), [the second outcome-derivative budget](hyp:CY2), [the density-neighborhood radius](hyp:r), [strict positivity of the radius or cutoff margin](hyp:hr), [the actual joint density representation](hyp:hp), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [the common physical direction bound](hyp:M), [nonnegativity of the common physical direction bound](hyp:hM), [the same selected anchor and target density have one positive common represented rectangle radius for every two bounded physical joint directions and every measurable outer modulation bounded by one, in the actual joint no-shift model](goal). -/
lemma anchor_all_joint_physical_modulated_rectangles {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY1 CY2 r : ℝ) (hr : 0 < r)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p) (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY1 CY2)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) (M : ℝ) (hM : 0 ≤ M) :
    let pa := eqdAnchorDensity μX P l u CX CY1 CY2
    let qraw := applicationDensity (μX.prod intervalReference) (fun _ => True) (trainingMarginal P)
    let model := noShiftLocalModel (applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY1 CY2) pa r (l/2) (2*u))
    ∃ ct : ℝ,0 < ct ∧ ∀ g h : (X × ℝ) × ℝ → ℝ,
      PhysicalDirectionData μX M g → PhysicalDirectionData μX M h →
      (∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => g ((x,z.1),z.2))) →
      (∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => h ((x,z.1),z.2))) →
      ∀ ψ : X → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
      PresentedRectangle μX intervalReference intervalReference (jointSmoothSliceClass l u CX CY1 CY2) model P (trainingMarginal P) pa qraw
        (modulateRaw ψ (g,(0 : X × ℝ → ℝ))) (modulateRaw ψ (h,0)) ct ct := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  let pa := eqdAnchorDensity μX P l u CX CY1 CY2
  let qraw := applicationDensity (μX.prod intervalReference) (fun _ => True) (trainingMarginal P)
  have hpa := eqdAnchorDensity_represents μX P p l u CX CY1 CY2 hp hc hb hd hmixed
  obtain ⟨hHalf,_hcpa,hmpa,hBox⟩ := eqdAnchorDensity_regular μX P p l u CX CY1 CY2 hp hc hb hd hmixed
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference) intervalReference P pa hpa
  have hQ := ApplicationDensityComponents.application_density_represents (μX.prod intervalReference) (fun _ => True) (trainingMarginal P) _ hMarg
  obtain ⟨ct,hct,hRects⟩ := physical_joint_modulated_rectangles μX P pa qraw l u CX CY1 CY2 r M
    hb.1 hb.2.1 hd.1 hd.2.1 hd.2.2.1 hr hM hpa hQ hHalf (fun x t ht y hy => hBox x t y ht hy)
    (anchor_joint_regularity pa l u (CX/2) (CY1/2) (CY2/2) hHalf hmpa)
  refine ⟨ct,hct,?_⟩
  intro g h hg hh hgJoint hhJoint ψ hψ hψB
  have hRes := (hRects g h hg hh hgJoint hhJoint ψ hψ hψB).1
  have hMod (f : (X × ℝ) × ℝ → ℝ) :
      modulateRaw ψ (f,(0 : X × ℝ → ℝ))=((fun o => ψ o.1.1*f o),(0 : X × ℝ → ℝ)) := by
    apply Prod.ext
    · rfl
    · funext z
      change ψ z.1*0=0
      exact mul_zero _
  rw [hMod g,hMod h]
  exact hRes


/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY1), [the second outcome-derivative budget](hyp:CY2), [the weight magnitude bound](hyp:W), [the positive dose derivative bound for the weight](hyp:CW), [the conditional quantile level](hyp:q), [the density-neighborhood radius](hyp:r), [the covariate-and-dose weight](hyp:w), [strict positivity of the radius or cutoff margin](hyp:hr), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [the actual joint density representation](hyp:hp), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [C1 treatment sections of the weight with its original value and derivative bounds](hyp:hw), [joint measurability of the weight on the physical covariate-dose domain](hyp:hwm), [the weight vanishing at both treatment endpoints](hyp:hwb), [the actual anchor auxiliary being nonzero on a positive-reference-measure set](hyp:hAlpha), [positive-reference mass of nonzero auxiliary times conditional density slope at the quantile](hyp:hCurv), [the actual joint no-shift model has one full common tuple of finite feasible directions with nuisance invariance, mixed target curvature, parametric first-order variation, the original modulation identities and nonzero diagonal curvature](goal). -/
lemma original_shared_main_directions_joint {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY1 CY2 W CW q r : ℝ) (w : X × ℝ → ℝ) (hr : 0 < r) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p) (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY1 CY2)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW) (hwm : Assumptions.EqdWeightJointMeasurable w)
    (hwb : Assumptions.EqdWeightBoundary w) (hAlpha : Assumptions.EqdAlphaNonzero μX p q w)
    (hCurv : Assumptions.EqdCurvatureMass μX p q w) :
    let pa := eqdAnchorDensity μX P l u CX CY1 CY2
    let ν := (μX.prod intervalReference).prod intervalReference
    let μZ := μX.prod intervalReference
    let pSel := anchoredApplicationDensity ν (EqdSmoothDomain l u CX CY1 CY2) P pa
    let qSel := applicationDensity μZ (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass ν (jointSmoothDensityDomain l u CX CY1 CY2) pa r (l/2) (2*u))
    Assumptions.MainDirectionsWith μX intervalReference intervalReference (jointSmoothSliceClass l u CX CY1 CY2)
      model P (trainingMarginal P) pSel qSel pa (qSel (trainingMarginal P))
      (weakTrainingGauge μX) (WeakDoseNormDraft.weakDoseGauge μX) (fun R _ => Definitions.EqdTarget μX R q w)
      (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) true true := by
  classical
  let : IsFiniteMeasure intervalReference := by unfold intervalReference;infer_instance
  dsimp only
  let pa := eqdAnchorDensity μX P l u CX CY1 CY2
  let ν := (μX.prod intervalReference).prod intervalReference
  let μZ := μX.prod intervalReference
  let pSel := anchoredApplicationDensity ν (EqdSmoothDomain l u CX CY1 CY2) P pa
  let qSel := applicationDensity μZ (fun _ => True)
  let qraw := qSel (trainingMarginal P)
  let model := noShiftLocalModel (applicationLawClass ν (jointSmoothDensityDomain l u CX CY1 CY2) pa r (l/2) (2*u))
  let χ := fun R (_ : ProbabilityMeasure (X × ℝ)) => Definitions.EqdTarget μX R q w
  obtain ⟨B,hB,A,hA,hMix⟩ := original_mixed_curvature_amplitude_exists μX P p l u CX CY1 CY2 W CW q r w hr hq hp hc hb hd hmixed hw hwm hwb hAlpha hCurv
  obtain ⟨Me,hMe,ge,hGe,ce,hce,hAlphaInv,hDiag,hGeJoint,_hGeValue⟩ := original_diagonal_curvature_witness_joint μX P p l u CX CY1 CY2 W CW q r w hr hq hp hc hb hd hmixed hw hwm hwb hAlpha hCurv
  obtain ⟨Mc,hMc,gc,hGc,hParam,hGcJoint⟩ := original_parametric_physical_witness_joint μX P p l u CX CY1 CY2 W CW q r w hr hq hp hc hb hd hmixed hw hwm hwb hAlpha hCurv
  obtain ⟨M,hM,hData⟩ := anchor_physical_direction_data μX P p l u CX CY1 CY2 q hq hp hc hb hd hmixed
  let g0 := liftedDirection fixedQuantileDirection (eqdQuantileRaw pa q)
  let v1 := liftedDirection movingQuantileDirection (eqdQuantileRaw pa q)
  let g1 := fun o : (X × ℝ) × ℝ => A o.1*v1 o
  have hG0 : PhysicalDirectionData μX M g0 := hData fixedQuantileDirection (by simp)
  have hG1 : PhysicalDirectionData μX (2*B*M) g1 := direction_mul_amplitude μX M B v1 A (hData movingQuantileDirection (by simp)) hA
  have hGamma := EqdTreatmentComponents.anchor_quantile_C1
    μX P p l u CX CY1 CY2 q hq hp hc hb hd hmixed
  obtain ⟨ρ,hρ,_hρsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY1 CY2 q hq hp hc hb hd hmixed
  have hInterior : ∀ x t, t ∈ interval →
      0 < eqdQuantileRaw pa q (x,t) ∧ eqdQuantileRaw pa q (x,t) < 1 := by
    intro x t ht
    have h := hBand x t ht
    constructor <;> linarith [h.1,h.2]
  have hG0Joint := canonical_lifted_G0_joint (eqdQuantileRaw pa q) hGamma hInterior
  have hG1Joint := canonical_lifted_G1_joint (eqdQuantileRaw pa q) A hGamma hA.smooth hInterior

  let U := max M (max (2*B*M) (max Me Mc))
  have hU : 0 ≤ U := hM.le.trans (le_max_left _ _)
  have hG0U : PhysicalDirectionData μX U g0 := PhysicalDirectionData.mono μX M U g0 hG0 (le_max_left _ _)
  have hG1U : PhysicalDirectionData μX U g1 := PhysicalDirectionData.mono μX (2*B*M) U g1 hG1
    ((le_max_left _ _).trans (le_max_right _ _))
  have hGeU : PhysicalDirectionData μX U ge := PhysicalDirectionData.mono μX Me U ge hGe
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hGcU : PhysicalDirectionData μX U gc := PhysicalDirectionData.mono μX Mc U gc hGc
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨ct,hct,hRects⟩ := anchor_all_joint_physical_modulated_rectangles μX P p l u CX CY1 CY2 r hr hp hc hb hd hmixed U hU
  obtain ⟨cg,hcg,hGammaInv⟩ := EqdPolynomialFeasibleDraft.anchor_fixed_direction_global_gamma_invariant μX P p l u CX CY1 CY2 q r hr hq hp hc hb hd hmixed
  let ctMain := min ct (min cg ce)
  have hctMain : 0 < ctMain := lt_min hct (lt_min hcg hce)
  have hctBound : ctMain ≤ ct := min_le_left _ _
  have hcgBound : ctMain ≤ cg := (min_le_right _ _).trans (min_le_left _ _)
  have hceBound : ctMain ≤ ce := (min_le_right _ _).trans (min_le_right _ _)
  let oldModel := noShiftLocalModel (applicationLawClass ν (EqdSmoothDomain l u CX CY1 CY2) pa r (l/2) (2*u))
  have hJoint (g : (X × ℝ) × ℝ → ℝ) (hG : PhysicalDirectionData μX U g)
      (hGJoint : ∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => g ((x,z.1),z.2))) :
      FiniteRawDirection ν μZ (weakTrainingGauge μX) (WeakDoseNormDraft.weakDoseGauge μX) (g,(0 : X × ℝ → ℝ)) ∧
      Definitions.JointPerturbation ν μZ pSel qSel model P (trainingMarginal P)
        (ν.withDensityᵥ g) (μZ.withDensityᵥ (0 : X × ℝ → ℝ)) := by
    refine ⟨physical_finite_raw_direction μX P p l u CX CY1 CY2 hp hc hb hd hmixed U g hG,?_⟩
    apply jointPerturbation_rebuild_on_actual_model ν μZ pSel qSel oldModel model
      P (trainingMarginal P) (ν.withDensityᵥ g) (μZ.withDensityᵥ (0 : X × ℝ → ℝ))
      (physical_joint_perturbation μX P p l u CX CY1 CY2 r hr hp hc hb hd hmixed U g hG)
    refine ⟨ct,hct,?_⟩
    intro s hs
    obtain ⟨R,S,hR,hS,hAd⟩ := hRects g g hG hG hGJoint hGJoint
      (fun _ => (1 : ℝ)) measurable_const (fun _ => by norm_num) s 0 hs (by simpa using hct.le)
    exact ⟨R,S,by simpa only [modulateRaw,one_mul,zero_smul,add_zero] using hR,
      by simpa only [modulateRaw,one_mul,zero_smul,add_zero] using hS,hAd.1⟩
  have hMod (g : (X × ℝ) × ℝ → ℝ) (hG : PhysicalDirectionData μX U g)
      (hGJoint : ∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => g ((x,z.1),z.2))) :
      Assumptions.Z1ModulationPath μX intervalReference intervalReference model P (trainingMarginal P) g (0 : X × ℝ → ℝ) := by
    refine ⟨ct,hct,?_⟩
    intro ψ hψ hψB
    dsimp only
    intro _hG0 _hK0 s hs
    obtain ⟨R,S,hR,hS,hAd⟩ := hRects g g hG hG hGJoint hGJoint ψ hψ hψB s 0 hs (by simpa using hct.le)
    refine ⟨R,S,?_,?_,hAd.1⟩
    · simpa only [zero_smul,add_zero,modulateRaw] using hR
    · simpa only [zero_smul,add_zero,modulateRaw] using hS
  refine ⟨(g0,0),(g1,0),(ge,0),(ge,0),(gc,0),ctMain,⟨hctMain,?_⟩,?_,?_,⟨hMix,hDiag⟩,?_,?_,?_⟩
  · intro d hd
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hJoint g0 hG0U hG0Joint
    · exact hJoint g1 hG1U hG1Joint
    · exact hJoint ge hGeU hGeJoint
    · exact hJoint ge hGeU hGeJoint
  · intro s hs
    constructor
    · exact hGammaInv s (hs.trans hcgBound)
    · exact hAlphaInv s (hs.trans hceBound)
  · intro ψ hψ hψB
    constructor
    · intro _ _ s t hs ht
      exact hRects g0 g1 hG0U hG1U hG0Joint hG1Joint ψ hψ hψB s t (hs.trans hctBound) (ht.trans hctBound)
    · intro _ _ s t hs ht
      exact hRects ge ge hGeU hGeU hGeJoint hGeJoint ψ hψ hψB s t (hs.trans hctBound) (ht.trans hctBound)
  · exact ⟨(hJoint gc hGcU hGcJoint).1,(hJoint gc hGcU hGcJoint).2,hParam⟩
  · intro _ d hd
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact hMod g0 hG0U hG0Joint
    · exact hMod g1 hG1U hG1Joint
    · exact hMod ge hGeU hGeJoint
    · exact hMod ge hGeU hGeJoint
    · exact hMod gc hGcU hGcJoint
  · intro _
    exact hDiag


end Papers.GeneralFunctional.EqdJointFamilyBridge

/-! checked source actual-law membership bridge. Reuses the old neighborhood and
box certificates by same-law density uniqueness, while returning the SAME new
joint density presentation. No rate conclusion or reverse minimax inference.
Separate from the active39 check. -/

open MeasureTheory Filter Set
open scoped ENNReal

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the sigma-finite outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the selected anchor density](hyp:pa), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the density-neighborhood radius](hyp:r), [the same law’s original smooth local-class membership](hyp:hOld), [the actual density representation of the same training law](hyp:hRep), [the actual represented density satisfying the full joint smooth density domain](hyp:hJoint), [the same law belongs to the joint smooth local class when it has an actual jointly regular density representation, retaining the original selected-density distance and density box](goal). -/
lemma joint_application_member_of_actual_density {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p pa : (X × ℝ) × ℝ → ℝ)
    (l u CX CY CYY r : ℝ)
    (hOld : P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY CYY) pa r (l/2) (2*u))
    (hRep : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hJoint : jointSmoothDensityDomain l u CX CY CYY p) :
    P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY CYY) pa r (l/2) (2*u) := by
  let ν := (μX.prod intervalReference).prod intervalReference
  let : SigmaFinite intervalReference := by unfold intervalReference; infer_instance
  obtain ⟨pOld,hOldRep,_hOldRegular,hDistance,hBox⟩ := hOld
  have hEq : p =ᵐ[ν] pOld :=
    (ApplicationDensityComponents.density_rn_toReal_ae ν P p hRep).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae ν P pOld hOldRep)
  have hDistEq : densityDistance ν p pa = densityDistance ν pOld pa := by
    apply eLpNorm_congr_ae
    filter_upwards [hEq] with o ho
    exact congrArg (fun v : ℝ => v-pa o) ho
  refine ⟨p,hRep,hJoint,?_,?_⟩
  · rw [hDistEq]
    exact hDistance
  · filter_upwards [hEq,hBox] with o ho hb
    rw [ho]
    exact hb

-- keep: Currently unused saved-checkpoint/API compatibility endpoint joint_noShift_pair_of_actual_density in EqdJointFamilyComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the sigma-finite outer covariate reference](hyp:μX), [the training law](hyp:P), [the target covariate law](hyp:Q), [the raw training density](hyp:p), [the selected anchor density](hyp:pa), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the density-neighborhood radius](hyp:r), [the same law’s original smooth local-class membership](hyp:hOld), [the actual density representation of the same training law](hyp:hRep), [the actual represented density satisfying the full joint smooth density domain](hyp:hJoint), [the same no-shift pair belongs to the joint smooth local model when its training law has an actual jointly regular density representation, retaining its original coupling and neighborhood constraints](goal). -/
lemma joint_noShift_pair_of_actual_density {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SigmaFinite μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (Q : ProbabilityMeasure (X × ℝ))
    (p pa : (X × ℝ) × ℝ → ℝ) (l u CX CY CYY r : ℝ)
    (hOld : (P,Q) ∈ noShiftLocalModel
      (applicationLawClass ((μX.prod intervalReference).prod intervalReference)
        (EqdSmoothDomain l u CX CY CYY) pa r (l/2) (2*u)))
    (hRep : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hJoint : jointSmoothDensityDomain l u CX CY CYY p) :
    (P,Q) ∈ noShiftLocalModel
      (applicationLawClass ((μX.prod intervalReference).prod intervalReference)
        (jointSmoothDensityDomain l u CX CY CYY) pa r (l/2) (2*u)) := by
  exact ⟨joint_application_member_of_actual_density μX P p pa l u CX CY CYY r
    hOld.1 hRep hJoint,hOld.2⟩

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source universal analytic-domain restriction only.
This does NOT restrict model-dependent P-only implications, existence or
feasible main-witness statements. Those require concrete EQD proofs.
Separate file: not part of the live39 checker packet. -/

open MeasureTheory Set
open scoped ENNReal

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

section Admissibility
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (Msmall Mlarge : Set (Z₂ × W → ℝ))
  (small large : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
    ProbabilityMeasure (Z₁ × Z₂)))
  (hM : Msmall ⊆ Mlarge) (hModel : small ⊆ large)

include hM hModel in
/-- Under the fixed inclusions of raw slice classes and law-pair models, for [the training law](hyp:P), [the target covariate law](hyp:Q), [the raw training density](hyp:p), [the raw target density](hyp:q), [the complete admissible presentation in the smaller slice/model class](hyp:hAd), [the same admissible raw presentation is admissible in the containing slice class and law model](goal). -/
lemma admissiblePresentation_restrict
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW Msmall small P Q p q) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW Mlarge large P Q p q := by
  refine ⟨hModel hAd.1,hAd.2.1,hAd.2.2.1,?_⟩
  filter_upwards [hAd.2.2.2] with x hx
  exact ⟨hM hx.1,hx.2⟩

include hM hModel in
/-- Under the fixed inclusions of raw slice classes and law-pair models, for [the raw anchor training density](hyp:phat), [the raw anchor target density](hyp:qhat), [the density-neighborhood radius](hyp:r), [the training law](hyp:P), [the target covariate law](hyp:Q), [the raw training density](hyp:p), [the raw target density](hyp:q), [the original smooth anchor condition at half the three derivative budgets](hyp:hBase), [the same regular base lies in the containing slice class and model with the same anchor-density distance cap](goal). -/
lemma regularBase_restrict
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hBase : RegularBase μ₁ μ₂ μW Msmall small phat qhat r P Q p q) :
    RegularBase μ₁ μ₂ μW Mlarge large phat qhat r P Q p q :=
  ⟨admissiblePresentation_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel
    P Q p q hBase.1,hBase.2⟩

include hM hModel in
/-- Under the fixed inclusions of raw slice classes and law-pair models, for [the training law](hyp:P), [the target covariate law](hyp:Q), [the raw training density](hyp:p), [the raw target density](hyp:q), [the first actual raw direction](hyp:d₀), [the second actual raw direction](hyp:d₁), [the first rectangle radius cap](hyp:a), [the second rectangle radius cap](hyp:b), [the complete represented or regular rectangle in the smaller model](hyp:hRect), [the same represented signed-law rectangle and literal density identities remain valid in the containing slice/model class at exactly the same two radius caps](goal). -/
lemma presentedRectangle_restrict
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (a b : ℝ)
    (hRect : PresentedRectangle μ₁ μ₂ μW Msmall small P Q p q d₀ d₁ a b) :
    PresentedRectangle μ₁ μ₂ μW Mlarge large P Q p q d₀ d₁ a b := by
  intro s t hs ht
  obtain ⟨R,S,hR,hS,hAd⟩ := hRect s t hs ht
  exact ⟨R,S,hR,hS,admissiblePresentation_restrict μ₁ μ₂ μW Msmall Mlarge
    small large hM hModel _ _ _ _ hAd⟩

include hM hModel in
/-- Under the fixed inclusions of raw slice classes and law-pair models, for [the raw anchor training density](hyp:phat), [the raw anchor target density](hyp:qhat), [the density-neighborhood radius](hyp:r), [the training law](hyp:P), [the target covariate law](hyp:Q), [the raw training density](hyp:p), [the raw target density](hyp:q), [the actual raw training/target direction pair](hyp:d), [the inner outcome-window lower endpoint](hyp:a), [the regular one-direction segment in the smaller model](hyp:hSeg), [the same regular first-direction segment is valid in the containing slice/model class with the same radius and anchor cap](goal). -/
lemma regularSegment_restrict
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a : ℝ)
    (hSeg : RegularSegment μ₁ μ₂ μW Msmall small phat qhat r P Q p q d a) :
    RegularSegment μ₁ μ₂ μW Mlarge large phat qhat r P Q p q d a := by
  intro t ht
  obtain ⟨R,S,hR,hS,hBase⟩ := hSeg t ht
  exact ⟨R,S,hR,hS,regularBase_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel
    phat qhat r _ _ _ _ hBase⟩

include hM hModel in
/-- Under the fixed inclusions of raw slice classes and law-pair models, for [the raw anchor training density](hyp:phat), [the raw anchor target density](hyp:qhat), [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the density-neighborhood radius](hyp:r), [the training law](hyp:P), [the target covariate law](hyp:Q), [the raw training density](hyp:p), [the raw target density](hyp:q), [the actual raw training/target direction pair](hyp:d), [finite direction size and a positive feasible segment in the smaller model](hyp:hLocal), [the same finite-size locally feasible direction is admitted by the containing slice/model class](goal). -/
lemma localDirection_restrict
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W)
    (hLocal : LocalDirection μ₁ μ₂ μW Msmall small phat qhat normG normK r P Q p q d) :
    LocalDirection μ₁ μ₂ μW Mlarge large phat qhat normG normK r P Q p q d := by
  obtain ⟨a,ha,hSeg⟩ := hLocal.2
  exact ⟨hLocal.1,a,ha,regularSegment_restrict μ₁ μ₂ μW Msmall Mlarge small large
    hM hModel phat qhat r P Q p q d a hSeg⟩

include hM hModel in
/-- Under the fixed inclusions of raw slice classes and law-pair models, for [the raw anchor training density](hyp:phat), [the raw anchor target density](hyp:qhat), [the density-neighborhood radius](hyp:r), [the training law](hyp:P), [the target covariate law](hyp:Q), [the raw training density](hyp:p), [the raw target density](hyp:q), [the first actual raw direction](hyp:d₀), [the second actual raw direction](hyp:d₁), [the complete represented or regular rectangle in the smaller model](hyp:hRect), [the same regular mixed-direction rectangle is admitted by the containing slice/model class](goal). -/
lemma regularRectangle_restrict
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (hRect : RegularRectangle μ₁ μ₂ μW Msmall small phat qhat r P Q p q d₀ d₁) :
    RegularRectangle μ₁ μ₂ μW Mlarge large phat qhat r P Q p q d₀ d₁ := by
  obtain ⟨a,b,ha,hb,hPresented,hBounds⟩ := hRect
  exact ⟨a,b,ha,hb,presentedRectangle_restrict μ₁ μ₂ μW Msmall Mlarge small large
    hM hModel P Q p q d₀ d₁ a b hPresented,hBounds⟩
end Admissibility

/-- For [the smaller vector domain](hyp:small), [the containing vector domain](hyp:large), [inclusion of the smaller domain in the containing domain](hyp:hSet), [the map between the two real vector spaces](hyp:f), [linearity on the containing vector domain](hyp:hLinear), [linearity of the map on the containing vector domain restricts to the smaller vector domain](goal). -/
lemma linearOnDomain_restrict {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (small large : Set E) (hSet : small ⊆ large) (f : E → F)
    (hLinear : LinearOnDomain large f) : LinearOnDomain small f := by
  exact ⟨fun x hx y hy hxy => hLinear.1 x (hSet hx) y (hSet hy) (hSet hxy),
    fun a x hx hax => hLinear.2 a x (hSet hx) (hSet hax)⟩

/-- For [the fixed reference for L2 classes](hyp:μ), [the raw nuisance function map](hyp:η), [the raw training density](hyp:p), [the raw target density](hyp:q), [the smaller raw-direction set](hyp:small), [the containing raw-direction set](hyp:large), [inclusion of the smaller domain in the containing domain](hyp:hSet), [the smaller mixed-direction pair relation](hyp:Rsmall), [the containing mixed-direction pair relation](hyp:Rlarge), [each smaller admitted mixed pair also satisfying the containing pair relation](hyp:hRelation), [the containing-domain first and mixed L2 derivative regularity](hyp:hC2), [the same first and mixed L2 derivative regularity restricts to the smaller direction set and compatible mixed-pair relation](goal). -/
lemma rawC2At_restrict {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ)
    (small large : Set (RawDirection Z W)) (hSet : small ⊆ large)
    (Rsmall Rlarge : RawDirection Z W → RawDirection Z W → Prop)
    (hRelation : ∀ d₀ ∈ small, ∀ d₁ ∈ small, Rsmall d₀ d₁ → Rlarge d₀ d₁)
    (hC2 : RawC2At μ η p q large Rlarge) : RawC2At μ η p q small Rsmall := by
  refine ⟨hC2.1,fun d hd => hC2.2.1 d (hSet hd),?_,?_,?_,?_⟩
  · intro d₀ hd₀ d₁ hd₁ hR
    exact hC2.2.2.1 d₀ (hSet hd₀) d₁ (hSet hd₁) (hRelation d₀ hd₀ d₁ hd₁ hR)
  · exact linearOnDomain_restrict small large hSet _ hC2.2.2.2.1
  · intro d₀ hd₀
    apply linearOnDomain_restrict _ _ _ _ (hC2.2.2.2.2.1 d₀ (hSet hd₀))
    intro d₁ hd₁
    exact ⟨hSet hd₁.1,hRelation d₀ hd₀ d₁ hd₁.1 hd₁.2⟩
  · intro d₁ hd₁
    apply linearOnDomain_restrict _ _ _ _ (hC2.2.2.2.2.2 d₁ (hSet hd₁))
    intro d₀ hd₀
    exact ⟨hSet hd₀.1,hRelation d₀ hd₀.1 d₁ hd₁ hd₀.2⟩

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source explicit restriction of an existing universal calculus atom.
No main-witness feasibility or model-dependent independence implication is
transported by this lemma. Not part of the current39 compiler window. -/

open MeasureTheory Set
open scoped ENNReal

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the first-coordinate reference](hyp:μ₁), [the fibre-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the smaller raw slice class](hyp:Msmall), [the containing raw slice class](hyp:Mlarge), [the smaller vector domain](hyp:small), [the containing vector domain](hyp:large), [inclusion of the smaller raw slice class in the containing class](hyp:hM), [inclusion of the smaller law model in the containing model](hyp:hModel), [the raw anchor training density](hyp:phat), [the raw anchor target density](hyp:qhat), [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the density-neighborhood radius](hyp:r), [the fixed regression slice-value map](hyp:valueγ), [the fixed auxiliary slice-value map](hyp:valueα), [universal first and mixed nuisance L2 regularity on the containing model](hyp:hOld), [the universal first and mixed nuisance L2 derivative regularity restricts from the containing model and slice class to the smaller admitted model and slice class](goal). -/
lemma nuisance_twice_differentiable_restrict
    {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (Msmall Mlarge : Set (Z₂ × W → ℝ))
    (small large : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
      ProbabilityMeasure (Z₁ × Z₂)))
    (hM : Msmall ⊆ Mlarge) (hModel : small ⊆ large)
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOld : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW Mlarge large
      phat qhat normG normK r valueγ valueα) :
    Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW Msmall small
      phat qhat normG normK r valueγ valueα := by
  intro P Q p q hBase
  have hOldBase := regularBase_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel
    phat qhat r P Q p q hBase
  have hBoth := hOld P Q p q hOldBase
  let Ssmall := {d | LocalDirection μ₁ μ₂ μW Msmall small
    phat qhat normG normK r P Q p q d}
  let Slarge := {d | LocalDirection μ₁ μ₂ μW Mlarge large
    phat qhat normG normK r P Q p q d}
  let Rsmall := RegularRectangle μ₁ μ₂ μW Msmall small phat qhat r P Q p q
  let Rlarge := RegularRectangle μ₁ μ₂ μW Mlarge large phat qhat r P Q p q
  have hSet : Ssmall ⊆ Slarge := fun d hd =>
    localDirection_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel
      phat qhat normG normK r P Q p q d hd
  have hRel : ∀ d₀ ∈ Ssmall, ∀ d₁ ∈ Ssmall, Rsmall d₀ d₁ → Rlarge d₀ d₁ := by
    intro d₀ _hd₀ d₁ _hd₁ hRect
    exact regularRectangle_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel
      phat qhat r P Q p q d₀ d₁ hRect
  exact ⟨rawC2At_restrict (μ₁.prod μ₂) (rawGamma valueγ) p q
      Ssmall Slarge hSet Rsmall Rlarge hRel hBoth.1,
    rawC2At_restrict (μ₁.prod μ₂) (rawAlpha valueα) p q
      Ssmall Slarge hSet Rsmall Rlarge hRel hBoth.2⟩

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source explicit numeric/target restrictions. Only the established
universal bounds are restricted. Existence and P-only implications are handled
elsewhere by actual witnesses and concrete q-free formulas. -/

open MeasureTheory Set
open scoped ENNReal

namespace Papers.GeneralFunctional.EqdJointFamilyBridge
section
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (Msmall Mlarge : Set (Z₂ × W → ℝ))
  (small large : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (hM : Msmall ⊆ Mlarge) (hModel : small ⊆ large)
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r ct : ℝ)

local notation "rBase" => regularBase_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel phat qhat r
local notation "rLocal" => localDirection_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel phat qhat normG normK r
local notation "rSegment" => regularSegment_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel phat qhat r
local notation "rRectangle" => regularRectangle_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel phat qhat r

include hM hModel in
/-- Under the fixed inclusions of raw slice classes and law-pair models, for [the training law](hyp:P), [the target covariate law](hyp:Q), [the raw training density](hyp:p), [the raw target density](hyp:q), [the actual raw training/target direction pair](hyp:d), [the feasible-segment time cap](hyp:a), [the physical path time](hyp:t), [the actual smaller-model feasible-path domain certificate](hyp:h), [the same actual feasible-path domain certificate is valid in the containing slice/model class](goal). -/
lemma regularityFeasiblePathDomain_restrict
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a t : ℝ)
    (h : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW Msmall small
      phat qhat normG normK r ct P Q p q d a t) :
    Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW Mlarge large
      phat qhat normG normK r ct P Q p q d a t :=
  ⟨rLocal P Q p q d h.1,rSegment P Q p q d a h.2.1,h.2.2⟩

local notation "rPath" => regularityFeasiblePathDomain_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel phat qhat normG normK r ct

include hM hModel in
/-- Under the fixed inclusions of raw slice classes and law-pair models, for [the anchor training law](hyp:Phat), [the fixed regression slice-value map](hyp:valueγ), [the fixed auxiliary slice-value map](hyp:valueα), [the first-derivative bound coefficient](hyp:L₁), [the second-derivative or remainder bound coefficient](hyp:L₂), [the first and mixed nuisance derivative bounds on the containing model](hyp:hOld), [the original first and mixed nuisance derivative bounds hold on the smaller admitted model with the identical anchor norm and coefficients](goal). -/
lemma nuisance_bounds_restrict
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) (L₁ L₂ : ℝ)
    (hOld : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW Mlarge large Phat
      phat qhat normG normK r valueγ valueα L₁ L₂) :
    Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW Msmall small Phat
      phat qhat normG normK r valueγ valueα L₁ L₂ := by
  intro P Q p q hBase
  have h := hOld P Q p q (rBase P Q p q hBase)
  constructor
  · intro d hd
    exact h.1 d (rLocal P Q p q d hd)
  · intro d₀ d₁ hd₀ hd₁ hR
    exact h.2 d₀ d₁ (rLocal P Q p q d₀ hd₀) (rLocal P Q p q d₁ hd₁)
      (rRectangle P Q p q d₀ d₁ hR)

include hM hModel in
/-- Under the fixed inclusions of raw slice classes and law-pair models, for [the anchor training law](hyp:Phat), [the fixed regression slice-value map](hyp:valueγ), [the fixed auxiliary slice-value map](hyp:valueα), [the second-derivative or remainder bound coefficient](hyp:L₂), [the nuisance L2 Taylor-remainder bounds on the containing model](hyp:hOld), [the original nuisance L2 Taylor-remainder bounds hold on the smaller admitted model with identical time cap and coefficient](goal). -/
lemma nuisance_taylor_restrict
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) (L₂ : ℝ)
    (hOld : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW Mlarge large Phat
      phat qhat normG normK r ct valueγ valueα L₂) :
    Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW Msmall small Phat
      phat qhat normG normK r ct valueγ valueα L₂ := by
  intro P Q p q hBase d a t hPath
  exact hOld P Q p q (rBase P Q p q hBase) d a t (rPath P Q p q d a t hPath)

include hM hModel in
/-- Under the fixed inclusions of raw slice classes and law-pair models, for [the anchor training law](hyp:Phat), [the fixed regression slice-value map](hyp:valueγ), [the fixed auxiliary slice-value map](hyp:valueα), [the first-derivative bound coefficient](hyp:L₁), [the first-nuisance derivative variation bound on the containing model](hyp:hOld), [the original first-nuisance-derivative variation bounds hold on the smaller admitted model with identical norm, time cap and coefficient](goal). -/
lemma nuisance_first_changes_restrict
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) (L₁ : ℝ)
    (hOld : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW Mlarge large Phat
      phat qhat normG normK r ct valueγ valueα L₁) :
    Assumptions.FirstDerivativeChanges μ₁ μ₂ μW Msmall small Phat
      phat qhat normG normK r ct valueγ valueα L₁ := by
  intro P Q p q hBase d₀ d₁ a t hPath hd₁ hdShift
  exact hOld P Q p q (rBase P Q p q hBase) d₀ d₁ a t
    (rPath P Q p q d₀ a t hPath) (rLocal P Q p q d₁ hd₁)
    (rLocal _ _ _ _ d₁ hdShift)

include hM hModel in
/-- Under the fixed inclusions of raw slice classes and law-pair models, for [the actual target functional](hyp:χ), [first and mixed target differentiability on the containing model](hyp:hOld), [the universal first and mixed target derivative regularity holds on the smaller admitted model with the same functional and direction gauges](goal). -/
lemma target_twice_differentiable_restrict
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hOld : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW Mlarge large phat qhat normG normK χ r) :
    Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW Msmall small phat qhat normG normK χ r := by
  intro P Q p q hBase
  have h := hOld P Q p q (rBase P Q p q hBase)
  constructor
  · intro d hd
    exact h.1 d (rLocal P Q p q d hd)
  · intro d₀ hd₀ d₁ hd₁ hR
    exact h.2 d₀ (rLocal P Q p q d₀ hd₀) d₁ (rLocal P Q p q d₁ hd₁)
      (rRectangle P Q p q d₀ d₁ hR)

include hM hModel in
/-- Under the fixed inclusions of raw slice classes and law-pair models, for [the actual target functional](hyp:χ), [the second-derivative or remainder bound coefficient](hyp:L₂), [the target-Hessian variation coefficient](hyp:L₃), [the target-Hessian magnitude and variation bounds on the containing model](hyp:hOld), [the original target-Hessian magnitude and variation bounds hold on the smaller admitted model with identical coefficients and time cap](goal). -/
lemma target_hessian_bounds_restrict
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ) (L₂ L₃ : ℝ)
    (hOld : Assumptions.TargetHessianBounds μ₁ μ₂ μW Mlarge large phat qhat normG normK χ r ct L₂ L₃) :
    Assumptions.TargetHessianBounds μ₁ μ₂ μW Msmall small phat qhat normG normK χ r ct L₂ L₃ := by
  intro P Q p q hBase
  have h := hOld P Q p q (rBase P Q p q hBase)
  constructor
  · intro d₀ d₁ hd₀ hd₁ hR
    exact h.1 d₀ d₁ (rLocal P Q p q d₀ hd₀) (rLocal P Q p q d₁ hd₁)
      (rRectangle P Q p q d₀ d₁ hR)
  · intro d d₀ d₁ a t hPath hd₀ hd₁ hR
    dsimp only
    intro hRShift
    exact h.2 d d₀ d₁ a t (rPath P Q p q d a t hPath)
      (rLocal P Q p q d₀ hd₀) (rLocal P Q p q d₁ hd₁)
      (rRectangle P Q p q d₀ d₁ hR) (rRectangle _ _ _ _ d₀ d₁ hRShift)
end
end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source model/slice restriction with an ACTUAL new-model rectangle.
The old dominating-envelope proof's returned rectangle is NOT projected into a
smaller model. Instead intersect its positive radii with those of the input
new rectangle and retain the same integrable envelopes. -/

open MeasureTheory Set

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the first-coordinate reference](hyp:μ₁), [the fibre-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the smaller raw slice class](hyp:Msmall), [the containing raw slice class](hyp:Mlarge), [the smaller vector domain](hyp:small), [the containing vector domain](hyp:large), [inclusion of the smaller raw slice class in the containing class](hyp:hM), [inclusion of the smaller law model in the containing model](hyp:hModel), [the raw anchor training density](hyp:phat), [the raw anchor target density](hyp:qhat), [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the density-neighborhood radius](hyp:r), [the fixed target slice integrand](hyp:Φ), [dominated slice differentiation on the containing model](hyp:hOld), [the same dominated slice differentiation property holds on actual smaller-model rectangles, retaining Φ and the original density/direction norms while intersecting positive returned caps when needed](goal). -/
lemma sliceDifferentiationUnderIntegral_restrict
    {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (Msmall Mlarge : Set (Z₂ × W → ℝ))
    (small large : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) ×
      ProbabilityMeasure (Z₁ × Z₂)))
    (hM : Msmall ⊆ Mlarge) (hModel : small ⊆ large)
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (hOld : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW Mlarge large
      phat qhat normG normK r Φ) :
    Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW Msmall small
      phat qhat normG normK r Φ := by
  intro P Q p q hBase d₀ d₁ hd₀ hd₁ hRect
  have hBaseOld := regularBase_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel
    phat qhat r P Q p q hBase
  have hd₀Old := localDirection_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel
    phat qhat normG normK r P Q p q d₀ hd₀
  have hd₁Old := localDirection_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel
    phat qhat normG normK r P Q p q d₁ hd₁
  have hRectOld := regularRectangle_restrict μ₁ μ₂ μW Msmall Mlarge small large hM hModel
    phat qhat r P Q p q d₀ d₁ hRect
  obtain ⟨a,b,ha,hb,_hPresentedOld,B₀,B₁,B₂,hI₀,hI₁,hI₂,hMeas,hEnvelope⟩ :=
    hOld P Q p q hBaseOld d₀ d₁ hd₀Old hd₁Old hRectOld
  obtain ⟨a₀,b₀,ha₀,hb₀,hPresentedSmall,_hDistances⟩ := hRect
  refine ⟨min a a₀,min b b₀,lt_min ha ha₀,lt_min hb hb₀,?_,B₀,B₁,B₂,hI₀,hI₁,hI₂,?_,?_⟩
  · intro s t hs ht
    exact hPresentedSmall s t (hs.trans (min_le_right a a₀))
      (ht.trans (min_le_right b b₀))
  · intro s t hs ht
    exact hMeas s t (hs.trans (min_le_left a a₀)) (ht.trans (min_le_left b b₀))
  · filter_upwards [hEnvelope] with x hx
    intro s t hs ht
    exact hx s t (hs.trans (min_le_left a a₀)) (ht.trans (min_le_left b b₀))

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-!
checked source concrete repair for the NON-monotone P-only-on-model trigger.
The actual EQD raw maps ignore target slices on their full domain, so model
restriction does not require transporting a conditional independence premise.
This file is separate from the live39 compiler packet.
-/

open MeasureTheory

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

variable {X : Type*} [MeasurableSpace X]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint eqd_gamma_target_slice_independent in EqdJointFamilyComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
omit [MeasurableSpace X] in
/-- For [the conditional quantile level](hyp:q), [the fixed outer covariate](hyp:x), [the raw real physical slice](hyp:h), [the first target slice](hyp:k), [the second target slice](hyp:k'), [the literal quantile slice function is identical for the two target sections, because this formula does not use that section](goal). -/
lemma eqd_gamma_target_slice_independent (q : ℝ) (x : X)
    (h : ℝ × ℝ → ℝ) (k k' : ℝ → ℝ) :
    (fun (_k : ℝ → ℝ) => eqdGammaSlice x h q) k =
      (fun (_k : ℝ → ℝ) => eqdGammaSlice x h q) k' := rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint eqd_alpha_target_slice_independent in EqdJointFamilyComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
omit [MeasurableSpace X] in
/-- For [the conditional quantile level](hyp:q), [the covariate-and-dose weight](hyp:w), [the fixed outer covariate](hyp:x), [the raw real physical slice](hyp:h), [the first target slice](hyp:k), [the second target slice](hyp:k'), [the literal auxiliary slice function is identical for the two target sections, because its formula does not use that section](goal). -/
lemma eqd_alpha_target_slice_independent (q : ℝ) (w : X × ℝ → ℝ)
    (x : X) (h : ℝ × ℝ → ℝ) (k k' : ℝ → ℝ) :
    eqdAlphaSlice q w x h k = eqdAlphaSlice q w x h k' := rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint canonicalPin67_eqd_gamma in EqdJointFamilyComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
omit [MeasurableSpace X] in
/-- For [the raw training-slice class](hyp:M), [the conditional quantile level](hyp:q), [the actual EQD quantile slice map satisfies canonical target-section independence on the training-slice and integrable-target-section domain](goal). -/
lemma canonicalPin67_eqd_gamma (M : Set (ℝ × ℝ → ℝ)) (q : ℝ) :
    BumpedSliceL2ReviewProposal.CanonicalPin67 intervalReference M
      (fun (x : X) h (_k : ℝ → ℝ) => eqdGammaSlice x h q) := by
  intro x h k k' _ _
  rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint canonicalPin67_eqd_alpha in EqdJointFamilyComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
omit [MeasurableSpace X] in
/-- For [the raw training-slice class](hyp:M), [the conditional quantile level](hyp:q), [the covariate-and-dose weight](hyp:w), [the actual EQD auxiliary slice map satisfies canonical target-section independence on the same admitted slice domain](goal). -/
lemma canonicalPin67_eqd_alpha (M : Set (ℝ × ℝ → ℝ)) (q : ℝ)
    (w : X × ℝ → ℝ) :
    BumpedSliceL2ReviewProposal.CanonicalPin67 intervalReference M
      (eqdAlphaSlice q w) := by
  intro x h k k' _ _
  rfl

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source actual source framework on the smaller approved joint model.
Same statistical selectors, anchor, norm gauges, constants, domain, target and
Phi. Main witnesses/feasibility are constructed in the new model. Only genuinely
universal atoms restrict; slice domination intersects actual new rectangles.
The model-dependent P-only implication is handled by separate concrete q-free
EQD formulas, not projected from an old-model implication. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdJointFamilyBridge
set_option maxHeartbeats 2000000
/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY1), [the second outcome-derivative budget](hyp:CY2), [the weight magnitude bound](hyp:W), [the positive dose derivative bound for the weight](hyp:CW), [the conditional quantile level](hyp:q), [the density-neighborhood radius](hyp:r), [the covariate-and-dose weight](hyp:w), [strict positivity of the radius or cutoff margin](hyp:hr), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [the actual joint density representation](hyp:hp), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [C1 treatment sections of the weight with its original value and derivative bounds](hyp:hw), [joint measurability of the weight on the physical covariate-dose domain](hyp:hwm), [the weight vanishing at both treatment endpoints](hyp:hwb), [the actual anchor auxiliary being nonzero on a positive-reference-measure set](hyp:hAlpha), [positive-reference mass of nonzero auxiliary times conditional density slope at the quantile](hyp:hCurv), [the complete original quadratic application framework holds on the actual joint smooth no-shift model, with the same selected nuisances, weighted-derivative moment, strict quantile score and actual weak EQD target](goal). -/
lemma original_joint_application_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY1 CY2 W CW q r : ℝ) (w : X × ℝ → ℝ) (hr : 0 < r) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p) (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY1 CY2)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW) (hwm : Assumptions.EqdWeightJointMeasurable w)
    (hwb : Assumptions.EqdWeightBoundary w) (hAlpha : Assumptions.EqdAlphaNonzero μX p q w)
    (hCurv : Assumptions.EqdCurvatureMass μX p q w) :
    let pa := eqdAnchorDensity μX P l u CX CY1 CY2
    let pSel := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY1 CY2) P pa
    let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY1 CY2) pa r (l/2) (2*u))
    ApplicationFramework μX intervalReference intervalReference (jointSmoothSliceClass l u CX CY1 CY2)
      model P (trainingMarginal P) pSel qSel (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w)
      (eqdLinearMap w) (fun o a => (if o.2 < a then 1 else 0)-q)
      (fun R _ => Definitions.EqdTarget μX R q w) true := by
  classical
  let : IsProbabilityMeasure intervalReference := by constructor; simp [intervalReference]
  dsimp only
  let pa := eqdAnchorDensity μX P l u CX CY1 CY2
  let μZ := μX.prod intervalReference
  let ν := μZ.prod intervalReference
  let pSel := anchoredApplicationDensity ν (EqdSmoothDomain l u CX CY1 CY2) P pa
  let qSel := applicationDensity μZ (fun _ => True)
  let laws := applicationLawClass ν (jointSmoothDensityDomain l u CX CY1 CY2) pa r (l/2) (2*u)
  let model := noShiftLocalModel laws
  let oldModel := noShiftLocalModel (applicationLawClass ν
    (EqdSmoothDomain l u CX CY1 CY2) pa r (l/2) (2*u))
  let newM := jointSmoothSliceClass l u CX CY1 CY2
  let oldM := eqdSliceClass l u CX CY1 CY2
  have hMSubset : newM ⊆ oldM := joint_slice_subset_existing l u CX CY1 CY2
  have hModelSubset : model ⊆ oldModel :=
    joint_noShift_model_subset_existing μX l u CX CY1 CY2 r pa
  let adToOld := admissiblePresentation_restrict μX intervalReference intervalReference
    newM oldM model oldModel hMSubset hModelSubset
  let nG := WeakTrainingNormDraft.weakTrainingGauge μX
  let nK := WeakDoseNormDraft.weakDoseGauge μX
  have hAnchorData := EqdLawPopulationDraft.original_anchor_in_smooth_laws μX P p l u CX CY1 CY2 r hp hc hb hd hmixed
  have hpa : RepresentsDensity ν P pa := hAnchorData.1
  have hs : EqdSmoothDomain l u CX CY1 CY2 pa := hAnchorData.2.1
  have hSelf : pSel P=pa := by simp [pSel,anchoredApplicationDensity]
  have hAnchorRaw := (EqdActualTargetPairingsDraft.anchor_regular_base μX P p l u CX CY1 CY2 r hp hc hb hd hmixed).1
  have hAnchorJoint := anchor_joint_regularity pa l u CX CY1 CY2 hs
    (eqdAnchorDensity_regular μX P p l u CX CY1 CY2 hp hc hb hd hmixed).2.2.1
  have hNewLaw : P ∈ laws := joint_application_member_of_actual_density
    μX P pa pa l u CX CY1 CY2 r hAnchorData.2.2 hpa ⟨hs,hAnchorJoint⟩
  have hAnchor : Assumptions.AdmissiblePresentation μX intervalReference intervalReference
      newM model P (trainingMarginal P) (pSel P) (qSel (trainingMarginal P)) := by
    rw [hSelf]
    refine ⟨⟨hNewLaw,rfl⟩,hAnchorRaw.2.1,hAnchorRaw.2.2.1,?_⟩
    filter_upwards [hAnchorRaw.2.2.2] with x hx
    exact ⟨⟨hx.1,hAnchorJoint x⟩,hx.2⟩
  have hG := WeakTrainingNormDraft.gauge_isDirectionNorm μX
  have hK := WeakDoseNormDraft.gauge_isDirectionNorm μX
  have hModG : ∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ g : (X × ℝ) × ℝ → ℝ, Integrable g ν →
      nG (ν.withDensityᵥ (fun o => ψ o.1.1*g o)) ≤ ENNReal.ofReal C*nG (ν.withDensityᵥ g) := by
    intro ψ C hψ hBound g hg
    exact WeakTrainingNormDraft.gauge_modulation μX ψ hψ g hg C hBound
  have hModK : ∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ k : X × ℝ → ℝ, Integrable k μZ →
      nK (μZ.withDensityᵥ (fun z => ψ z.1*k z)) ≤ ENNReal.ofReal C*nK (μZ.withDensityᵥ k) := by
    intro ψ C hψ hBound k hk
    exact WeakDoseNormDraft.gauge_modulation μX ψ hψ k hk C hBound
  have hOwner := AEGeneration.EqdAEOwnerDraft.original_model_owner μX P pa hpa w l u CX CY1 CY2 r W CW q hs hb.1 hw hwm hq
  have hSlice := AEGeneration.EqdConditionalSlicesDraft.original_model_conditional_slice_dependence μX P pa hpa w l u CX CY1 CY2 r W CW q hs hb.1 hw hwm hq
  have hRiesz := EqdLawFullRieszDraft.original_model_linear_riesz_objects μX P pa hpa w l u CX CY1 CY2 r W CW q hs hb.1 hd.1.le hw hwm hwb hq
  have hInt := EqdLawTestDomainDraft.original_model_expectations_integrable μX P pa hpa w l u CX CY1 CY2 r W CW q hs hb.1 hw hwm hq
  have hRep := EqdLawWeakSliceTargetDraft.original_model_target_slice_integral μX P pa hpa w l u CX CY1 CY2 r W CW q hs hb.1 hd.1.le hw hwm hq
  have hChi := EqdLawWeakTargetDraft.original_model_actual_target_agreement μX P pa hpa w l u CX CY1 CY2 r W CW q hs hb.1 hd.1.le hw hwm hq
  have hMom := EqdLawScoreMomentDraft.original_model_score_moment μX P pa hpa l u CX CY1 CY2 r q hs hb.1 hq
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hMain,hInv,hTwo,hCurv,hParam,hMod,hPure⟩ :=
    original_shared_main_directions_joint μX P p l u CX CY1 CY2 W CW q r w hr hq hp hc hb hd hmixed hw hwm hwb hAlpha hCurv
  have hUniform := EqdFirstChangesDraft.original_uniform_nuisance_regularity μX w l u CX CY1 CY2 W CW q hb.1 hq hw hwm P pa hpa model (pSel P) (qSel (trainingMarginal P))
  obtain ⟨hC2,hDeriv,hTaylor,hChanges⟩ := hUniform.2 r ct
  have hDom := EqdWeakSliceTransferDraft.original_slice_differentiation_under_integral μX w l u CX CY1 CY2 W CW r q hb.1 hd.1.le hq hw hwm hwb laws (pSel P) (qSel (trainingMarginal P)) nG nK
  have hTargetC2 := EqdTargetMixedDraft.original_target_twice_differentiable μX P pa hpa w l u CX CY1 CY2 W CW r r q hs hb.1 hd.1.le hq hw hwm hwb (pSel P) (qSel (trainingMarginal P)) nG nK
  obtain ⟨hLχ₂,hLχ₃,hHess⟩ := AEGeneration.EqdHessianChangeDraft.original_target_hessian_bounds μX P pa hpa w l u CX CY1 CY2 W CW r q hs hb.1 hd.1.le hq hw hwm hwb (pSel P) (qSel (trainingMarginal P))
  have hC2New := nuisance_twice_differentiable_restrict μX intervalReference intervalReference
    newM oldM model model hMSubset (Subset.refl model) (pSel P) (qSel (trainingMarginal P))
    nG nK r (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) hC2
  have hBoundsNew := nuisance_bounds_restrict μX intervalReference intervalReference
    newM oldM model model hMSubset (Subset.refl model) (pSel P) (qSel (trainingMarginal P))
    nG nK r P (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) _ _ hDeriv
  have hTaylorNew := nuisance_taylor_restrict μX intervalReference intervalReference
    newM oldM model model hMSubset (Subset.refl model) (pSel P) (qSel (trainingMarginal P))
    nG nK r ct P (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) _ hTaylor
  have hChangesNew := nuisance_first_changes_restrict μX intervalReference intervalReference
    newM oldM model model hMSubset (Subset.refl model) (pSel P) (qSel (trainingMarginal P))
    nG nK r ct P (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) _ hChanges
  have hDomNew := sliceDifferentiationUnderIntegral_restrict μX intervalReference intervalReference
    newM oldM model model hMSubset (Subset.refl model) (pSel P) (qSel (trainingMarginal P))
    nG nK r _ hDom
  have hTargetNew := target_twice_differentiable_restrict μX intervalReference intervalReference
    newM oldM model oldModel hMSubset hModelSubset (pSel P) (qSel (trainingMarginal P))
    nG nK r (fun R _ => Definitions.EqdTarget μX R q w) hTargetC2
  have hHessNew := target_hessian_bounds_restrict μX intervalReference intervalReference
    newM oldM model oldModel hMSubset hModelSubset (pSel P) (qSel (trainingMarginal P))
    nG nK r ct (fun R _ => Definitions.EqdTarget μX R q w) _ _ (hHess r ct)

  refine ⟨nG,nK,EqdLawTestDomainDraft.boundedDoseDomain X,EqdLawWeakSliceTargetDraft.weakTargetSlice q w,
    r,ct,_,_,_,_,d₀,d₁,e₀,e₁,dc,hG,hK,hModG,hModK,hAnchor,joint_slice_class_convex l u CX CY1 CY2,
    ?_,?_,?_,?_,?_,?_,hDomNew,?_,⟨hr,hMain.1,hUniform.1,hUniform.1,hLχ₂,hLχ₃⟩,
    hC2New,hBoundsNew,hTaylorNew,hChangesNew,hTargetNew,hHessNew,hMain,?_,?_,hCurv,hParam,hMod rfl,hPure,?_⟩
  · constructor
    · intro R S f g hAd
      exact hOwner.raw R S f g (adToOld R S f g hAd)
    · intro R S hAd
      exact hOwner.selected_measurable R S (adToOld R S _ _ hAd)
  · intro R S f g hAd
    exact hSlice R S f g (adToOld R S f g hAd)
  · intro RS hRS
    exact hRiesz RS (hModelSubset hRS)
  · intro RS hRS
    have h := hInt RS (hModelSubset hRS)
    exact ⟨h.1,h.2.1,fun TU hTU => h.2.2 TU (hModelSubset hTU)⟩
  · intro R S f g hAd
    exact hRep R S f g (adToOld R S f g hAd)
  · intro RS hRS
    exact hChi RS (hModelSubset hRS)
  · exact le_min hUniform.1.le hUniform.1.le
  · change Assumptions.InvariantDirections (pSel P) (qSel (trainingMarginal P))
      (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) d₀ e₀ ct
    rw [hSelf]
    exact hInv
  · change Assumptions.TwoStepFeasibility μX intervalReference intervalReference (jointSmoothSliceClass l u CX CY1 CY2)
      model P (trainingMarginal P) (pSel P) (qSel (trainingMarginal P)) d₀ d₁ e₀ e₁ ct
    rw [hSelf]
    exact hTwo


  · intro RS hRS
    exact hMom RS (hModelSubset hRS)

end Papers.GeneralFunctional.EqdJointFamilyBridge

/-! checked source full-source EQD endpoint candidate.
The existing generic Main theorem is instantiated on the ACTUAL certified
smaller joint model. Its fitted class then includes outward into the SAME full
weak uncertainty class with unchanged selectors, target, errors and rate.
No old larger-class lower bound is used to infer a smaller-class bound.
All dependencies in owned scratch still require root's serial verification.
-/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdJointFamilyBridge
open AEGeneration
set_option maxHeartbeats 3000000
/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY1), [the second outcome-derivative budget](hyp:CY2), [the weight magnitude bound](hyp:W), [the positive dose derivative bound for the weight](hyp:CW), [the conditional quantile level](hyp:q), [the density-neighborhood radius](hyp:r), [the covariate-and-dose weight](hyp:w), [strict positivity of the radius or cutoff margin](hyp:hr), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [the actual joint density representation](hyp:hp), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [C1 treatment sections of the weight with its original value and derivative bounds](hyp:hw), [joint measurability of the weight on the physical covariate-dose domain](hyp:hwm), [the weight vanishing at both treatment endpoints](hyp:hwb), [the actual anchor auxiliary being nonzero on a positive-reference-measure set](hyp:hAlpha), [positive-reference mass of nonzero auxiliary times conditional density slope at the quantile](hyp:hCurv), [the probability outer reference with its given ten-function nondegenerate slicing family](hyp:hnondeg), [the minimax quantile level](hyp:ξ), [the common eventual radius-floor coefficient](hyp:cmin), [the minimax confidence level strictly between one half and one](hyp:hξ), [strict positivity of the common eventual nuisance-radius floor coefficient](hyp:hFloor), [the same actual weak EQD target has the complete quadratic-plus-product-plus-inverse-square-root minimax lower-rate property on the actual joint smooth model, with one positive constant before the permitted tolerance sequences and their eventual thresholds](goal). -/
lemma original_joint_smooth_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY1 CY2 W CW q r : ℝ) (w : X × ℝ → ℝ) (hr : 0 < r) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p) (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY1 CY2)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW) (hwm : Assumptions.EqdWeightJointMeasurable w)
    (hwb : Assumptions.EqdWeightBoundary w) (hAlpha : Assumptions.EqdAlphaNonzero μX p q w)
    (hCurv : Assumptions.EqdCurvatureMass μX p q w)
    (hnondeg : Assumptions.EqdSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let pa := eqdAnchorDensity μX P l u CX CY1 CY2
    let pSel := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY1 CY2) P pa
    let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY1 CY2) pa r (l/2) (2*u))
    let γ := fun R => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (pSel R)
    let α := fun R S => Definitions.selectedAlpha (eqdAlphaSlice q w) (pSel R) (qSel S)
    ConcreteLowerRate (fun R _ => Definitions.EqdTarget μX R q w) γ α model P (trainingMarginal P)
      ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ true := by
  classical
  let : IsProbabilityMeasure intervalReference := by constructor; simp [intervalReference]
  dsimp only
  let pa := eqdAnchorDensity μX P l u CX CY1 CY2
  let ν := (μX.prod intervalReference).prod intervalReference
  let μZ := μX.prod intervalReference
  let M := jointSmoothSliceClass l u CX CY1 CY2
  let pSel := anchoredApplicationDensity ν (EqdSmoothDomain l u CX CY1 CY2) P pa
  let qSel := applicationDensity μZ (fun _ => True)
  let γ := fun R => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (pSel R)
  let α := fun R S => Definitions.selectedAlpha (eqdAlphaSlice q w) (pSel R) (qSel S)
  let χA := fun R (_ : ProbabilityMeasure (X × ℝ)) => Definitions.EqdTarget μX R q w
  let χI := Definitions.CsTargetFunctional (eqdLinearMap w) γ
  let model := noShiftLocalModel (applicationLawClass ν (jointSmoothDensityDomain l u CX CY1 CY2) pa r (l/2) (2*u))
  let coupling := fun R S => (R,S) ∈ model
  let ρ := fun o : (X × ℝ) × ℝ => fun a => (if o.2 < a then (1 : ℝ) else 0)-q
  let νρ := fun R => conditionalScoreDerivative intervalReference (pSel R) ρ (γ R)
  let νm := fun R S z => -α R S z*νρ R z
  let γC := fun R => selectedFunctionClass μZ (γ R)
  let αC := fun R S => selectedFunctionClass μZ (α R S)
  let Γγ := fun (x : X) h => selectedFunctionClass intervalReference (eqdGammaSlice x h q)
  let Γα := fun (x : X) h k => selectedFunctionClass intervalReference (eqdAlphaSlice q w x h k)
  have hData := EqdLawPopulationDraft.original_anchor_in_smooth_laws μX P p l u CX CY1 CY2 r hp hc hb hd hmixed
  have hpa : RepresentsDensity ν P pa := hData.1
  have hs : EqdSmoothDomain l u CX CY1 CY2 pa := hData.2.1
  have hLawSubset := joint_application_laws_subset_existing μX l u CX CY1 CY2 r pa
  have hAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX intervalReference intervalReference M model
      PQ.1 PQ.2 (pSel PQ.1) (qSel PQ.2) := by
    intro PQ hPQ
    have hP := EqdLawPopulationDraft.selected_candidate μX P pa hpa l u CX CY1 CY2 r hs PQ.1
      (hLawSubset hPQ.1)
    have hMarg := GeneralUpperBiasComponents.marginal_represents μZ intervalReference PQ.1 (pSel PQ.1) hP.1
    have hQ : RepresentsDensity μZ PQ.2 (qSel PQ.2) := by
      rw [hPQ.2]
      exact ApplicationDensityComponents.application_density_represents μZ (fun _ => True) (trainingMarginal PQ.1) _ hMarg
    have hOldRaw := EqdModulatedRectanglesDraft.raw_smooth_admissible μX model PQ.1 PQ.2
      (pSel PQ.1) (qSel PQ.2) l u CX CY1 CY2 hb.1 hPQ hP.1 hQ hP.2.1
    obtain ⟨f,hfRep,hfJoint,_hfDistance,_hfBox⟩ := hPQ.1
    have hEq : pSel PQ.1 =ᵐ[ν] f :=
      (ApplicationDensityComponents.density_rn_toReal_ae ν PQ.1 (pSel PQ.1) hP.1).symm.trans
        (ApplicationDensityComponents.density_rn_toReal_ae ν PQ.1 f hfRep)
    have hSelectedFibres : ∀ᵐ x ∂μX, EqdSmoothDomain l u CX CY1 CY2
        (fun o : (Unit × ℝ) × ℝ => pSel PQ.1 ((x,o.1.2),o.2)) :=
      ae_of_all _ (fun x _unit => hP.2.1 x)
    have hActualFibres : ∀ᵐ x ∂μX, EqdSmoothDomain l u CX CY1 CY2
        (fun o : (Unit × ℝ) × ℝ => f ((x,o.1.2),o.2)) :=
      ae_of_all _ (fun x _unit => hfJoint.1 x)
    have hSelectedJoint := old_selector_joint_on_ae_fibres μX (pSel PQ.1) f l u CX CY1 CY2
      hSelectedFibres hActualFibres hEq (ae_of_all _ hfJoint.2)
    refine ⟨hOldRaw.1,hOldRaw.2.1,hOldRaw.2.2.1,?_⟩
    filter_upwards [hOldRaw.2.2.2,hSelectedJoint] with x hx hJoint
    exact ⟨⟨hx.1,hJoint⟩,hx.2⟩
  have hModelEq : feasibleModel μX intervalReference intervalReference M pSel qSel coupling=model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX intervalReference intervalReference M model pSel qSel hAll
  have hFrame := original_joint_application_framework μX P p l u CX CY1 CY2 W CW q r w hr hq hp hc hb hd hmixed hw hwm hwb hAlpha hCurv
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,hChi,hDom,_hFloorFrame,hNeigh,
    hC2,hBounds,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,hPure,_hScore⟩ := hFrame
  have hEq : ∀ PQ ∈ model,χI PQ.1 PQ.2=χA PQ.1 PQ.2 := fun PQ hPQ => (hChi PQ hPQ).symm
  have hIntegralC2 := DsTargetRegularityComponents.target_C2_congr_on_model μX intervalReference intervalReference M model
    (pSel P) (qSel (trainingMarginal P)) normG normK rReg χI χA hEq hTargetC2
  have hIntegralHess := FrameworkTargetCongruenceDraft.hessian_on_model μX intervalReference intervalReference M model χI χA
    (pSel P) (qSel (trainingMarginal P)) normG normK rReg ct Lχ₂ Lχ₃ hEq hHessian
  have hDirsA : Assumptions.MainDirectionsWith μX intervalReference intervalReference M model P (trainingMarginal P)
      pSel qSel (pSel P) (qSel (trainingMarginal P)) normG normK χA (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) true true :=
    ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hCurv,hParam,(fun _ => hMod),hPure⟩
  have hDirsI := FrameworkTargetCongruenceDraft.directions_on_model μX intervalReference intervalReference M model χI χA
    P (trainingMarginal P) pSel qSel (pSel P) (qSel (trainingMarginal P)) normG normK
    (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) true hEq hDirsA
  have hSelf : pSel P=pa := by simp [pSel,anchoredApplicationDensity]
  have hMarg := EqdLawPopulationDraft.actual_marginal_data μX P pa hpa l u CX CY1 CY2 hs
  have hQ := ApplicationDensityComponents.application_density_represents μZ (fun _ => True) (trainingMarginal P) _ hMarg.1
  have hQeq := ApplicationDensityComponents.application_density_ae μZ (fun _ => True) (trainingMarginal P) _ hMarg.1
  have hDensity : Assumptions.DensityBounded ν μZ P (trainingMarginal P) (pSel P) (qSel (trainingMarginal P)) := by
    rw [hSelf]
    refine ⟨l/2,max (l/2) (2*u),hpa,hQ,half_pos hb.1,le_max_left _ _,?_,?_⟩
    · exact (EqdLawPopulationDraft.smooth_ae_box μX pa l u CX CY1 CY2 hs).mono fun _ hx => ⟨hx.1,hx.2.trans (le_max_right _ _)⟩
    · filter_upwards [hQeq,hMarg.2] with z hz hbz
      have hz' : qSel (trainingMarginal P) z=eqdMarginal pa z := hz
      rw [hz']
      exact ⟨hbz.1,hbz.2.trans (le_max_right _ _)⟩
  have hNontriv : Assumptions.CondSpaceNontrivial μX := Classical.choice hnondeg.2
  obtain ⟨_δ,_hδ,C,hC,hRate⟩ := Main
    (μ₁ := μX) (μ₂ := intervalReference) (μW := intervalReference)
    (M := M) (p := pSel) (q := qSel) (coupling := coupling) (Phat := P) (Qhat := trainingMarginal P)
    (normG := normG) (normK := normK) (m₁ := eqdLinearMap w) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γC) (αClass := αC)
    (Γγ := Γγ) (Γα := Γα) (valueγ := fun x h => eqdGammaSlice x h q) (valueα := eqdAlphaSlice q w)
    (Φ := Φ) (r := rReg) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ)
    (h_anchor := by simpa only [hModelEq] using hAnchor)
    (h_normG := hG) (h_normK := hK) (h_normModG := hModG) (h_normModK := hModK)
    (h_density := hDensity) (h_nontrivial := hNontriv) (h_convex := hConv)
    (h_slice := by simpa only [hModelEq] using hSlice)
    (h_riesz := by simpa only [hModelEq] using hRiesz)
    (h_integrable := by simpa only [hModelEq] using hInt)
    (h_representation := by simpa only [hModelEq] using hRep)
    (h_dominated := by simpa only [hModelEq] using hDom)
    (h_neighborhood := hNeigh)
    (h_nuisanceC2 := by simpa only [hModelEq] using hC2)
    (h_nuisanceBounds := by simpa only [hModelEq] using hBounds)
    (h_remainder := by simpa only [hModelEq] using hTaylor)
    (h_change := by simpa only [hModelEq] using hChange)
    (h_targetC2 := by simpa only [hModelEq] using hIntegralC2)
    (h_hessian := by simpa only [hModelEq] using hIntegralHess)
    (h_directions := by simpa only [hModelEq] using hDirsI)
    (h_owner := by simpa only [hModelEq] using hOwner)
    (h_quantile := hξ) (h_floorConstant := hFloor)
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  have hReg := AteConcreteApplicationComponents.example_regime_main_floor cmin εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hReg.1 hReg.2
  refine ⟨N,?_⟩
  intro n hn hN
  have hBound := hLarge n hn hN
  simp only [hModelEq] at hBound
  have hRiskEq := AttRateTransportComponents.cs_minimax_congr_on_class χI χA n hN ξ
    ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ (fittedUncertaintyClass model γ α (γ P) (α P (trainingMarginal P)) (εγ n) (εα n))
    (fun PQ hPQ => hEq PQ hPQ.1)
  rw [hRiskEq] at hBound
  change ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+(εγ n : ℝ)^2+(Real.sqrt n)⁻¹)) ≤ _
  simpa only [csRiskAt,dif_pos hN] using hBound


-- The original Eqd_approved source declaration carries this same local unused
-- variable setting for preserved ambient dimension/slack inputs. Keep it local.
set_option linter.unusedVariables false in
/-- For [the original covariate dimension](hyp:K), [the original requirement K ≥ 2](hyp:hK), [the probability outer covariate reference](hyp:μX), [the anchor training law](hyp:Phat), [the raw anchor training density](hyp:phat), [the actual joint density representation](hyp:hp), [the covariate-and-dose weight](hyp:w), [the weight magnitude bound](hyp:W), [the positive dose derivative bound for the weight](hyp:CW), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the conditional quantile level](hyp:q), [the minimax quantile level](hyp:ξ), [the common eventual radius-floor coefficient](hyp:cmin), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [C1 treatment sections of the weight with its original value and derivative bounds](hyp:hw), [joint measurability of the weight on the physical covariate-dose domain](hyp:hwmeas), [the weight vanishing at both treatment endpoints](hyp:hboundary), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [strict essential-norm slack below each of the three fixed anchor derivative budgets](hyp:hslack), [the probability outer reference with its given ten-function nondegenerate slicing family](hyp:hnondeg), [the actual anchor auxiliary being nonzero on a positive-reference-measure set](hyp:hnonzero), [positive-reference mass of nonzero auxiliary times conditional density slope at the quantile](hyp:hcurvature), [the minimax confidence level strictly between one half and one](hyp:hξ), [strict positivity of the common eventual nuisance-radius floor coefficient](hyp:hfloor), [there is a positive local radius at most l/2 giving the complete actual joint-slice application framework and inclusion of its smooth laws in the unchanged full weak domain, and one positive constant gives the squared-regression plus radius-product plus inverse-square-root lower bound on that full weak uncertainty class eventually for every permitted radius sequence pair](goal). -/
theorem Eqd_approved_joint {X : Type*} [MeasurableSpace X]
    (K : ℕ) (hK : Assumptions.EqdDimensionSlicing K)
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × ℝ)) (phat : (X × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : X × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ cmin : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX phat CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1, t), o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1, y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1, v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : Assumptions.EqdSlicingNondegeneracy μX)
    (hnonzero : Assumptions.EqdAlphaNonzero μX phat q w)
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    ∃ r : ℝ, 0 < r ∧ r ≤ l / 2 ∧
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY₁ CY₂) pa r (l / 2) (2 * u)
    let model := noShiftLocalModel smooth
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.EqdTarget μX P q w
    ApplicationFramework μX intervalReference intervalReference (jointSmoothSliceClass l u CX CY₁ CY₂)
      model Phat (trainingMarginal Phat) p qdens
      (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) (eqdLinearMap w)
      (fun o a => (if o.2 < a then 1 else 0) - q) χ true ∧
    (∀ P ∈ smooth, P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdWeakDomain μX l u CX CY₁ CY₂) pa r (l / 2) (2 * u)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
          csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ n
            (noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂
              (εγ n) (εα n))) := by
  classical
  let : IsProbabilityMeasure intervalReference := by constructor; simp [intervalReference]
  dsimp only
  let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
  let r := l/2
  have hr : 0 < r := half_pos hb.1
  refine ⟨r,hr,le_rfl,?_⟩
  let pSel := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
    (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
  let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
    (jointSmoothDensityDomain l u CX CY₁ CY₂) pa r (l/2) (2*u)
  let model := noShiftLocalModel smooth
  let γ := fun P => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (pSel P)
  let α := fun P Q => Definitions.selectedAlpha (eqdAlphaSlice q w) (pSel P) (qSel Q)
  let χ := fun P (_ : ProbabilityMeasure (X × ℝ)) => Definitions.EqdTarget μX P q w
  have hData := EqdLawPopulationDraft.original_anchor_in_smooth_laws μX Phat phat l u CX CY₁ CY₂ r hp hc hb hd hmixed
  have hpa := hData.1
  have hs := hData.2.1
  have hFrame := original_joint_application_framework μX Phat phat l u CX CY₁ CY₂ W CW q r w hr hq hp hc hb hd hmixed hw hwmeas hboundary hnonzero hcurvature
  have hSubset : ∀ P ∈ smooth, P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdWeakDomain μX l u CX CY₁ CY₂) pa r (l/2) (2*u) := by
    intro P hP
    obtain ⟨p,hp,hs,hDist,hBox⟩ := hP
    exact ⟨p,hp,eqd_smooth_domain_subset_weak μX l u CX CY₁ CY₂ p hp.1 hs.1,hDist,hBox⟩
  refine ⟨hFrame,hSubset,?_⟩
  obtain ⟨C,hC,hRate⟩ := original_joint_smooth_lower_rate μX Phat phat l u CX CY₁ CY₂ W CW q r w hr hq hp hc hb hd hmixed hw hwmeas hboundary hnonzero hcurvature hnondeg ξ cmin hξ hfloor
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hN
  have hBound := hLarge n hn hN
  let small := fittedUncertaintyClass model γ α (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)
  let large := noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂ (εγ n) (εα n))
  have hSub : small ⊆ large := by
    intro PQ hPQ
    apply AEGeneration.EqdWeakClassDraft.smooth_fitted_subset_weak μX Phat pa hpa w
      l u CX CY₁ CY₂ W CW q r hs hb.1 hq hw hwmeas (εγ n) (εα n)
    exact ⟨joint_noShift_model_subset_existing μX l u CX CY₁ CY₂ r pa hPQ.1,hPQ.2⟩
  have hMono : csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n small ≤
      csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n large := by
    simp only [csRiskAt,dif_pos hN]
    exact MainRateComponents.cs_minimax_mono_class χ n hN ξ _ small large hSub
  apply le_trans _ hMono
  simpa only [ite_true,add_comm ((εγ n : ℝ)*(εα n : ℝ)) ((εγ n : ℝ)^2)] using hBound


end Papers.GeneralFunctional.EqdJointFamilyBridge

/-! checked source source-scope equivalence, not a smaller-class reinterpretation.
The source plan's AE density box becomes pointwise because its already-bounded
coordinate derivatives imply joint VALUE continuity. No extra mixed derivatives.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the raw real physical slice](hyp:h), [the complete original positive integrable smooth slice certificate](hyp:hh), [the original positive integrable smooth EQD slice domain already gives joint value continuity on the physical square](goal). -/
lemma plan_slice_joint_value (l u CX CY CYY : ℝ) (h : ℝ × ℝ → ℝ)
    (hh : eqdPlanSliceDomain l u CX CY CYY h) : ContinuousOn h square := by
  let C := |2*CY|
  have hC : 0 ≤ C := abs_nonneg _
  have hLip (t : ℝ) (ht : t ∈ interval) (y y' : ℝ)
      (hy : y ∈ interval) (hy' : y' ∈ interval) :
      |h (t,y')-h (t,y)| ≤ C*|y'-y| := by
    have hDiff := (hh.2.2.2.2.1 t ht).differentiableOn (by norm_num)
    have hBound : ∀ v ∈ interval,
        ‖derivWithin (fun y => h (t,y)) interval v‖ ≤ C := by
      intro v hv
      change |derivWithin (fun y => h (t,y)) interval v| ≤ |2*CY|
      exact (hh.2.2.2.2.2 t ht v hv).2.1.trans (le_abs_self _)
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_derivWithin_le hDiff hBound (convex_Icc 0 1) hy hy'
  intro z hz
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hT := (hh.2.2.2.1 z.2 hz.2).continuousOn z.1 hz.1
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousWithinAt_iff.mp hT (ε/2) (half_pos hε)
  have hDen : 0 < 2*(C+1) := by positivity
  refine ⟨min δ (ε/(2*(C+1))),lt_min hδ (div_pos hε hDen),?_⟩
  intro w hw hDistance
  rw [Prod.dist_eq] at hDistance
  have htNear : dist w.1 z.1 < δ :=
    (lt_of_le_of_lt (le_max_left _ _) hDistance).trans_le (min_le_left _ _)
  have hyNear : |w.2-z.2| < ε/(2*(C+1)) := by
    simpa only [Real.dist_eq] using
      (lt_of_le_of_lt (le_max_right _ _) hDistance).trans_le (min_le_right _ _)
  have hYsmall : C*|w.2-z.2| < ε/2 := by
    have hScaled := (lt_div_iff₀ hDen).mp hyNear
    nlinarith [abs_nonneg (w.2-z.2)]
  have hTsmall : |h (w.1,z.2)-h (z.1,z.2)| < ε/2 := by
    simpa only [Real.dist_eq] using hNear hw.1 htNear
  rw [Real.dist_eq]
  calc
    |h w-h z| = |(h (w.1,w.2)-h (w.1,z.2))+(h (w.1,z.2)-h (z.1,z.2))| := by
      congr 1
      ring
    _ ≤ |h (w.1,w.2)-h (w.1,z.2)|+|h (w.1,z.2)-h (z.1,z.2)| := abs_add_le _ _
    _ ≤ C*|w.2-z.2|+|h (w.1,z.2)-h (z.1,z.2)| :=
      add_le_add (hLip w.1 hw.1 z.2 w.2 hz.2 hw.2) (le_refl _)
    _ < ε := by linarith

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [strict positivity of the density lower parameter](hyp:hl), [the raw real physical slice](hyp:h), [the literal complete joint source slice predicate is equivalent to membership in the actual registered joint smooth slice class](goal). -/
lemma source_joint_slice_iff_registered (l u CX CY CYY : ℝ) (hl : 0 < l)
    (h : ℝ × ℝ → ℝ) :
    EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY h ↔
      h ∈ jointSmoothSliceClass l u CX CY CYY := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  constructor
  · intro hSource
    have hPlan := hSource.1
    have hValue := plan_slice_joint_value l u CX CY CYY h hPlan
    have hAE : ∀ᵐ z ∂intervalReference.prod intervalReference,
        l/2 ≤ h z ∧ h z ≤ 2*u := hPlan.2.2.1
    have hBox := EqdAnchorComponents.nested_interval_ae_bounds hValue (l/2) (2*u)
      (Measure.ae_ae_of_ae_prod hAE)
    refine ⟨⟨?_,hPlan.1⟩,joint_domain_regular l u CX CY CYY h hSource⟩
    intro _unit
    refine ⟨hPlan.2.2.2.1,hPlan.2.2.2.2.1,?_⟩
    intro t ht y hy
    exact ⟨(hBox t ht y hy).1,(hBox t ht y hy).2,hPlan.2.2.2.2.2 t ht y hy⟩
  · intro hRegistered
    exact joint_slice_member_source_plan l u CX CY CYY hl h hRegistered

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source source-class coverage: AE joint slices have an all-fibre joint
version of the SAME law, by measurable outer redirection to an EXISTING good
section. No constant filler or topology on X is introduced. This is a candidate
version bridge; the already supplied certified anchor remains unchanged. -/

open MeasureTheory Filter Set

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [strict positivity of the density lower parameter](hyp:hl), [the actual joint density representation](hyp:hp), [the literal joint source slice condition on almost every outer fibre](hyp:hSource), [the same law admits a jointly regular density version on every outer fibre, equal almost everywhere to the supplied represented density and retaining all original smooth-domain bounds](goal). -/
lemma law_with_ae_joint_slices_has_global_joint_version
    {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY CYY : ℝ) (hl : 0 < l)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hSource : ∀ᵐ x ∂μX,
      EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY
        (fun z : ℝ × ℝ => p ((x,z.1),z.2))) :
    ∃ p' : (X × ℝ) × ℝ → ℝ,
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p' ∧
      jointSmoothDensityDomain l u CX CY CYY p' ∧
      p' =ᵐ[(μX.prod intervalReference).prod intervalReference] p := by
  classical
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hGood : ∀ᵐ x ∂μX,
      (fun z : ℝ × ℝ => p ((x,z.1),z.2)) ∈ jointSmoothSliceClass l u CX CY CYY := by
    filter_upwards [hSource] with x hx
    exact (source_joint_slice_iff_registered l u CX CY CYY hl _).mp hx
  obtain ⟨s,hs,hsAE,hsub⟩ := EqdAnchorComponents.measurable_good_subset μX _ hGood
  obtain ⟨x₀,hx₀⟩ := hsAE.exists
  let ρ : X → X := s.piecewise id (fun _ => x₀)
  have hρ : Measurable ρ := measurable_id.piecewise hs measurable_const
  have hρGood (x : X) : ρ x ∈ s := by
    by_cases hx : x ∈ s
    · simpa only [ρ,Set.piecewise,if_pos hx,Function.id_def] using hx
    · simpa only [ρ,Set.piecewise,if_neg hx] using hx₀
  have hρAE : ρ =ᵐ[μX] id := by
    filter_upwards [hsAE] with x hx
    simp only [ρ,Set.piecewise,if_pos hx]
  let p' : (X × ℝ) × ℝ → ℝ := fun o => p ((ρ o.1.1,o.1.2),o.2)
  have hMeas : Measurable p' := hp.1.comp
    (((hρ.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)
  have hEq : p' =ᵐ[(μX.prod intervalReference).prod intervalReference] p := by
    have hOuter := ((Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).comp
      (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := intervalReference))).ae_eq hρAE
    filter_upwards [hOuter] with o ho
    change ρ o.1.1 = o.1.1 at ho
    change p ((ρ o.1.1,o.1.2),o.2) = p o
    rw [ho]
  refine ⟨p',⟨hMeas,?_,?_⟩,⟨?_,?_⟩,hEq⟩
  · filter_upwards [hEq,hp.2.1] with o ho hn
    rw [ho]
    exact hn
  · exact (withDensity_congr_ae (hEq.mono fun _ h => congrArg ENNReal.ofReal h)).trans hp.2.2
  · intro x
    exact (hsub (ρ x) (hρGood x)).1.1 ()
  · intro x
    exact (hsub (ρ x) (hρGood x)).2

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source exact source-model encoding. Global good-version regularity
does not exclude laws with only AE good outer fibres: measurable redirection
gives a SAME-law version, retaining essential distances and density bounds. -/

open MeasureTheory Filter Set
open scoped ENNReal

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the class consists exactly of integrable real unit-square slices positive at every physical point, satisfying the l/2 and 2u density bounds almost everywhere, the three doubled physical derivative budgets, C1 dose/C2 outcome sections and joint continuity of the three prescribed derivative maps](goal). -/
def sourceJointSliceClass (l u CX CY CYY : ℝ) : Set (ℝ × ℝ → ℝ) :=
  {h | EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY h}

/-- For [the outer reference used for the almost-everywhere slice requirement](hyp:μX), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the raw training density](hyp:p), [the source density condition requires that literal joint source predicate on almost every outer-covariate physical square](goal). -/
def sourceJointDensityDomain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (l u CX CY CYY : ℝ) (p : (X × ℝ) × ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂μX, (fun z : ℝ × ℝ => p ((x,z.1),z.2)) ∈ sourceJointSliceClass l u CX CY CYY

/-- For [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [strict positivity of the density lower parameter](hyp:hl), [the actual joint smooth slice class is exactly the literal joint source slice class](goal). -/
lemma joint_slice_class_eq_source (l u CX CY CYY : ℝ) (hl : 0 < l) :
    jointSmoothSliceClass l u CX CY CYY = sourceJointSliceClass l u CX CY CYY := by
  ext h
  exact (source_joint_slice_iff_registered l u CX CY CYY hl h).symm

/-- For [the probability outer covariate reference](hyp:μX), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY), [the second outcome-derivative budget](hyp:CYY), [the density-neighborhood radius](hyp:r), [strict positivity of the density lower parameter](hyp:hl), [the selected anchor density](hyp:pa), [the actual joint smooth local law class equals the local law class defined by almost-everywhere literal joint source slices, at the same anchor, radius and density box](goal). -/
lemma joint_application_laws_eq_source {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (l u CX CY CYY r : ℝ) (hl : 0 < l) (pa : (X × ℝ) × ℝ → ℝ) :
    applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY CYY) pa r (l/2) (2*u) =
    applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (sourceJointDensityDomain μX l u CX CY CYY) pa r (l/2) (2*u) := by
  ext P
  constructor
  · rintro ⟨p,hRep,hJoint,hDistance,hBox⟩
    refine ⟨p,hRep,?_,hDistance,hBox⟩
    apply ae_of_all
    intro x
    have hI := EqdPresentationSlicesDraft.smooth_slice_integrable p hRep.1
      l u CX CY CYY hJoint.1 hl x
    exact joint_slice_member_source_plan l u CX CY CYY hl _
      ⟨⟨fun _unit => hJoint.1 x,hI⟩,hJoint.2 x⟩
  · rintro ⟨p,hRep,hSource,hDistance,hBox⟩
    obtain ⟨p',hRep',hJoint,hEq⟩ := law_with_ae_joint_slices_has_global_joint_version
      μX P p l u CX CY CYY hl hRep hSource
    have hDistEq : densityDistance ((μX.prod intervalReference).prod intervalReference) p' pa =
        densityDistance ((μX.prod intervalReference).prod intervalReference) p pa := by
      apply eLpNorm_congr_ae
      filter_upwards [hEq] with o ho
      exact congrArg (fun v : ℝ => v-pa o) ho
    refine ⟨p',hRep',hJoint,?_,?_⟩
    · rw [hDistEq]
      exact hDistance
    · filter_upwards [hEq,hBox] with o ho hb
      rw [ho]
      exact hb

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source literal-source endpoint. The previous candidate instantiates Main
on the actual joint recipe model and sends its fitted alternatives into the
unchanged full weak candidate class. This wrapper identifies that model with the
approved source joint slice definition; it does not transfer a lower bound from
an old larger model to a new smaller one. Both class equalities are proved in the
separate version/slice bridges. All hypotheses, rates, and error norms are copied
from Eqd_approved_joint. No production declaration is replaced. -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdJointFamilyBridge
open AEGeneration

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Eqd_source_joint in EqdJointFamilyComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the original covariate dimension](hyp:K), [the original requirement K ≥ 2](hyp:hK), [the probability outer covariate reference](hyp:μX), [the anchor training law](hyp:Phat), [the raw anchor training density](hyp:phat), [the actual joint density representation](hyp:hp), [the covariate-and-dose weight](hyp:w), [the weight magnitude bound](hyp:W), [the positive dose derivative bound for the weight](hyp:CW), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the conditional quantile level](hyp:q), [the minimax quantile level](hyp:ξ), [the common eventual radius-floor coefficient](hyp:cmin), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [C1 treatment sections of the weight with its original value and derivative bounds](hyp:hw), [joint measurability of the weight on the physical covariate-dose domain](hyp:hwmeas), [the weight vanishing at both treatment endpoints](hyp:hboundary), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [strict essential-norm slack below each of the three fixed anchor derivative budgets](hyp:hslack), [the probability outer reference with its given ten-function nondegenerate slicing family](hyp:hnondeg), [the actual anchor auxiliary being nonzero on a positive-reference-measure set](hyp:hnonzero), [positive-reference mass of nonzero auxiliary times conditional density slope at the quantile](hyp:hcurvature), [the minimax confidence level strictly between one half and one](hyp:hξ), [strict positivity of the common eventual nuisance-radius floor coefficient](hyp:hfloor), [there is a positive radius at most l/2 at which the literal joint source slice class gives the full actual EQD application framework, its smooth laws lie in the unchanged full weak density domain, and the full weak-class minimax risk is eventually at least one fixed positive constant times squared regression tolerance plus the tolerance product plus inverse square-root sample size for every permitted sequence pair](goal). -/
theorem Eqd_source_joint {X : Type*} [MeasurableSpace X]
    (K : ℕ) (hK : Assumptions.EqdDimensionSlicing K)
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × ℝ)) (phat : (X × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : X × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ cmin : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX phat CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1, t), o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1, y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1, v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : Assumptions.EqdSlicingNondegeneracy μX)
    (hnonzero : Assumptions.EqdAlphaNonzero μX phat q w)
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    ∃ r : ℝ, 0 < r ∧ r ≤ l / 2 ∧
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (sourceJointDensityDomain μX l u CX CY₁ CY₂) pa r (l / 2) (2 * u)
    let model := noShiftLocalModel smooth
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.EqdTarget μX P q w
    ApplicationFramework μX intervalReference intervalReference (sourceJointSliceClass l u CX CY₁ CY₂)
      model Phat (trainingMarginal Phat) p qdens
      (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) (eqdLinearMap w)
      (fun o a => (if o.2 < a then 1 else 0) - q) χ true ∧
    (∀ P ∈ smooth, P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdWeakDomain μX l u CX CY₁ CY₂) pa r (l / 2) (2 * u)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
          csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ n
            (noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂
              (εγ n) (εα n))) := by
  have hResult := Eqd_approved_joint K hK μX Phat phat hp w W CW l u CX CY₁ CY₂ q ξ cmin
    hq hw hwmeas hboundary hc hb hd hmixed hslack hnondeg hnonzero hcurvature hξ hfloor
  dsimp only at hResult ⊢
  obtain ⟨r,hr,hrl,hOutput⟩ := hResult
  refine ⟨r,hr,hrl,?_⟩
  have hSlice := joint_slice_class_eq_source l u CX CY₁ CY₂ hb.1
  have hLaws := joint_application_laws_eq_source μX l u CX CY₁ CY₂ r hb.1
    (eqdAnchorDensity μX Phat l u CX CY₁ CY₂)
  simpa only [hSlice,hLaws] using hOutput

end Papers.GeneralFunctional.EqdJointFamilyBridge


/-! checked source actual existing mixed-curvature witness, with its joint fields
returned alongside original physical bounds and the SAME nonzero curvature.
Separate from the verified39 packet; no compiler is authorized for this file.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Papers.GeneralFunctional.EqdJointFamilyBridge

open EqdModulatedRectanglesDraft EqdAmplitudeDataDraft EqdActualTargetPairingsDraft
open EqdPolynomialDirectionsDraft EqdPolynomialLiftDraft

-- keep: Currently unused saved-checkpoint/API compatibility endpoint actual_mixed_polynomial_joint_witness in EqdJointFamilyComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the probability outer covariate reference](hyp:μX), [the training law](hyp:P), [the raw training density](hyp:p), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the dose-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the weight magnitude bound](hyp:W), [the positive dose derivative bound for the weight](hyp:CW), [the conditional quantile level](hyp:q), [the density-neighborhood radius](hyp:r), [the covariate-and-dose weight](hyp:w), [strict positivity of the radius or cutoff margin](hyp:hr), [the strict interior quantile-level condition 0 < q < 1](hyp:hq), [the actual joint density representation](hyp:hp), [the original genuine treatment and outcome differentiation conditions of the anchor density](hyp:hc), [positive anchor density bounds l and u almost everywhere under the product reference](hyp:hb), [positive budgets bounding the first dose and first two outcome derivatives almost everywhere](hyp:hd), [the original uniformly bounded continuous mixed density derivatives of dose orders zero/one and outcome orders zero through three](hyp:hmixed), [C1 treatment sections of the weight with its original value and derivative bounds](hyp:hw), [joint measurability of the weight on the physical covariate-dose domain](hyp:hwm), [the weight vanishing at both treatment endpoints](hyp:hwb), [the actual anchor auxiliary being nonzero on a positive-reference-measure set](hyp:hAlpha), [positive-reference mass of nonzero auxiliary times conditional density slope at the quantile](hyp:hCurv), [the unchanged canonical fixed/moving quantile polynomial directions admit a C1 dose amplitude and positive physical bounds, with physical joint regularity for both actual directions and a nonzero mixed target second derivative](goal). -/
lemma actual_mixed_polynomial_joint_witness {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ W CW q r : ℝ) (w : X × ℝ → ℝ)
    (hr : 0 < r) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW)
    (hwm : Assumptions.EqdWeightJointMeasurable w)
    (hwb : Assumptions.EqdWeightBoundary w)
    (hAlpha : Assumptions.EqdAlphaNonzero μX p q w)
    (hCurv : Assumptions.EqdCurvatureMass μX p q w) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    let g0 := liftedDirection fixedQuantileDirection (eqdQuantileRaw pa q)
    let v1 := liftedDirection movingQuantileDirection (eqdQuantileRaw pa q)
    ∃ B : ℝ, 0 < B ∧ ∃ A : X × ℝ → ℝ, DoseAmplitudeData B A ∧
      ∃ M : ℝ, 0 < M ∧
        PhysicalDirectionData μX M g0 ∧
        PhysicalDirectionData μX (2*B*M) (fun o => A o.1*v1 o) ∧
        (∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => g0 ((x,z.1),z.2))) ∧
        (∀ x, PhysicalJointRegularity (fun z : ℝ × ℝ => A (x,z.1)*v1 ((x,z.1),z.2))) ∧
        targetSecondRaw μX intervalReference intervalReference P (trainingMarginal P)
          (fun R _ => Definitions.EqdTarget μX R q w)
          (g0,(0 : X × ℝ → ℝ)) ((fun o => A o.1*v1 o),0) ≠ 0 := by
  dsimp only
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let γ := eqdQuantileRaw pa q
  obtain ⟨B,hB,A,hA,hMix⟩ := original_mixed_curvature_amplitude_exists
    μX P p l u CX CY₁ CY₂ W CW q r w hr hq hp hc hb hd hmixed hw hwm hwb hAlpha hCurv
  obtain ⟨M,hM,hData⟩ := anchor_physical_direction_data
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hγ := EqdTreatmentComponents.anchor_quantile_C1
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨ρ,hρ,_hρsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hInterior : ∀ x t, t ∈ interval → 0 < γ (x,t) ∧ γ (x,t) < 1 := by
    intro x t ht
    have h := hBand x t ht
    constructor <;> dsimp only [γ] at * <;> linarith [h.1,h.2]
  refine ⟨B,hB,A,hA,M,hM,hData fixedQuantileDirection (by simp),?_,?_,?_,hMix⟩
  · exact direction_mul_amplitude μX M B
      (liftedDirection movingQuantileDirection γ) A
      (hData movingQuantileDirection (by simp)) hA
  · exact canonical_lifted_G0_joint γ hγ hInterior
  · exact canonical_lifted_G1_joint γ A hγ hA.smooth hInterior

end Papers.GeneralFunctional.EqdJointFamilyBridge

