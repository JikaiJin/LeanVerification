import Papers.GeneralFunctional.T23
import Papers.GeneralFunctional.EqdJointFamilyComponents

/-!
# EQD feasibility with joint regular density versions

The approved forward repair retains the exact essential-slack radius and the
original weak feasibility helper. The complete proposition proves both source
directions; its regular-version premise occurs only inside the forward clause.
The source registration move is held for source acceptance and identifier rebase.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.EqdForwardRegularityProposal
open EqdJointFamilyBridge

/-- For [a real physical slice](hyp:h) with [C1 treatment sections, C2 outcome sections and joint continuity of its treatment, first-outcome and second-outcome derivative maps](hyp:hJ), [the slice value itself is jointly continuous on the closed unit square](goal). -/
lemma physical_joint_value (h : ℝ × ℝ → ℝ)
    (hJ : PhysicalJointRegularity h) : ContinuousOn h square := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hJ.2.2.2.1
  let C := |B|
  have hC : 0 ≤ C := abs_nonneg _
  have hLip (t : ℝ) (ht : t ∈ interval) (y y' : ℝ)
      (hy : y ∈ interval) (hy' : y' ∈ interval) :
      |h (t,y')-h (t,y)| ≤ C*|y'-y| := by
    have hDiff := (hJ.2.1 t ht).differentiableOn (by norm_num)
    have hBound : ∀ v ∈ interval,
        ‖derivWithin (fun y => h (t,y)) interval v‖ ≤ C := by
      intro v hv
      change |derivWithin (fun y => h (t,y)) interval v| ≤ |B|
      exact (hB (t,v) ⟨ht,hv⟩).trans (le_abs_self _)
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_derivWithin_le hDiff hBound (convex_Icc 0 1) hy hy'
  intro z hz
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hT := (hJ.1 z.2 hz.2).continuousOn z.1 hz.1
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

/-- For [the outer probability reference](hyp:μX), assume [measurability of the first training function](hyp:hf), [measurability of its replacement](hyp:hg), [their equality almost everywhere under the triple reference](hyp:hEq), and [the genuine treatment, outcome and iterated outcome weak derivative identities with the fixed three witnesses](hyp:hW). Then [the replacement has the same three genuine weak derivative witnesses](goal). -/
lemma weak_derivatives_congr_version {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    {f g dx dy dyy : (X × ℝ) × ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hEq : f =ᵐ[(μX.prod intervalReference).prod intervalReference] g)
    (hW : EqdWeakDerivatives μX f dx dy dyy) : EqdWeakDerivatives μX g dx dy dyy := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  refine ⟨hW.1,hW.2.1,hW.2.2.1,?_,?_⟩
  · have hDose := WeakTrainingJetDraft.dose_fibres_of_triple_ae μX hf hg hEq
    filter_upwards [hW.2.2.2.1,hDose] with x hx he
    filter_upwards [hx,he] with y hy hey
    exact WeakDensityVersionComponents.weak_congr hy hey Filter.EventuallyEq.rfl
  · have hY := Measure.ae_ae_of_ae_prod hEq
    filter_upwards [hW.2.2.2.2,hY] with z hz he
    exact ⟨WeakDensityVersionComponents.weak_congr hz.1 he Filter.EventuallyEq.rfl,hz.2⟩

/-- For [the outer probability reference](hyp:μX) and [the density and three derivative-budget parameters](hyp:l,u,CX,CY,CYY), assume [measurability of the original function](hyp:hf), [measurability of the replacement](hyp:hg), [their triple-reference almost-everywhere equality](hyp:hEq), and [the original function satisfies the full weak EQD domain](hyp:hW). Then [the replacement satisfies that weak domain with exactly the same five essential bounds](goal). -/
lemma weak_domain_congr_version {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    {f g : (X × ℝ) × ℝ → ℝ} (l u CX CY CYY : ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hEq : f =ᵐ[(μX.prod intervalReference).prod intervalReference] g)
    (hW : EqdWeakDomain μX l u CX CY CYY f) : EqdWeakDomain μX l u CX CY CYY g := by
  obtain ⟨dx,dy,dyy,hDer,hBound⟩ := hW
  refine ⟨dx,dy,dyy,weak_derivatives_congr_version μX hf hg hEq hDer,?_⟩
  filter_upwards [hEq,hBound] with o ho hb
  simpa only [← ho] using hb

/-- For [the outer probability reference](hyp:μX), [a real training function](hyp:f), and [the density and derivative-budget parameters](hyp:l,u,CX,CY,CYY), assume [measurability of the function](hyp:hf), [a positive lower density parameter](hyp:hl), [nonnegative treatment budget](hyp:hCX), [nonnegative first-outcome budget](hyp:hCY), [nonnegative second-outcome budget](hyp:hCYY), [the full weak EQD domain with its five essential constraints](hyp:hW), and [almost-every outer-fibre C1 treatment/C2 outcome sections with the three jointly continuous physical partial maps](hyp:hJoint). Then [almost every outer fibre belongs to the literal positive integrable joint source slice domain with the original density bounds and doubled derivative budgets](goal). -/
lemma weak_joint_source_domain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (f : (X × ℝ) × ℝ → ℝ) (l u CX CY CYY : ℝ)
    (hf : Measurable f)
    (hl : 0 < l) (hCX : 0 ≤ CX) (hCY : 0 ≤ CY) (hCYY : 0 ≤ CYY)
    (hW : EqdWeakDomain μX l u CX CY CYY f)
    (hJoint : ∀ᵐ x ∂μX, PhysicalJointRegularity (fun z : ℝ × ℝ => f ((x,z.1),z.2))) :
    ∀ᵐ x ∂μX, EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY
      (fun z : ℝ × ℝ => f ((x,z.1),z.2)) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  obtain ⟨dx,dy,dyy,hDer,hBound⟩ := hW
  have hNested := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hBound)
  have hOut := Measure.ae_ae_of_ae_prod hDer.2.2.2.2
  filter_upwards [hNested,hDer.2.2.2.1,hOut,hJoint] with x hb hx hy hJ
  have hV := physical_joint_value _ hJ
  have hfm : Measurable (fun z : ℝ × ℝ => f ((x,z.1),z.2)) :=
    hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hV
  have hIx : Integrable (fun z : ℝ × ℝ => f ((x,z.1),z.2))
      (intervalReference.prod intervalReference) := by
    apply (integrable_const C).mono' hfm.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hfm.norm measurable_const)).mpr
    exact (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      (ae_restrict_mem measurableSet_Icc).mono fun y hy => hC (t,y) ⟨ht,hy⟩
  have hBox := EqdAnchorComponents.nested_interval_ae_bounds hV (l/2) (2*u)
    (hb.mono fun _ h => h.mono fun _ h => ⟨h.1,h.2.1⟩)
  have hDxm : Measurable (fun z : ℝ × ℝ => dx ((x,z.1),z.2)) :=
    hDer.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hDxBounds := hb.mono fun _ h => h.mono fun _ h => h.2.2.1
  have hSwap := (Measure.ae_ae_comm (μ := intervalReference) (ν := intervalReference)
    (p := fun t y => |dx ((x,t),y)| ≤ 2*CX)
    (measurableSet_le hDxm.abs measurable_const)).mp hDxBounds
  have hDX : ∀ᵐ y ∂intervalReference, ∀ t ∈ interval,
      |derivWithin (fun v => f ((x,v),y)) interval t| ≤ 2*CX := by
    filter_upwards [hx,hSwap,ae_restrict_mem measurableSet_Icc] with y hy hby hyI
    exact WeakSectionBoundsDraft.weak_c1_derivative_abs_bound _ _ (2*CX) (by positivity)
      (hJ.1 y hyI) hy hby
  have hDXPoint (t : ℝ) (ht : t ∈ interval) : ∀ y ∈ interval,
      |derivWithin (fun v => f ((x,v),y)) interval t| ≤ 2*CX := by
    apply WeakSectionBoundsDraft.continuous_interval_abs_bound _ _ (by positivity)
    · exact hJ.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
    · exact hDX.mono fun _ h => h t ht
  have hYPoint : ∀ᵐ t ∂intervalReference, ∀ y ∈ interval,
      |derivWithin (fun v => f ((x,t),v)) interval y| ≤ 2*CY ∧
      |derivWithin (derivWithin (fun v => f ((x,t),v)) interval) interval y| ≤ 2*CYY := by
    filter_upwards [hy,hb,ae_restrict_mem measurableSet_Icc] with t ht hbt htI
    have hC1 := (hJ.2.1 t htI).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hEq := WeakIntervalComponents.weak_derivative_unique ht.1 (WeakSmoothComponents.c1_has_weak hC1)
    have hWeak2 := WeakDensityVersionComponents.weak_congr ht.2 hEq Filter.EventuallyEq.rfl
    have hD1 := WeakSectionBoundsDraft.weak_c1_derivative_abs_bound _ _ (2*CY) (by positivity)
      hC1 ht.1 (hbt.mono fun _ h => h.2.2.2.1)
    have hD2 := WeakSectionBoundsDraft.weak_c1_derivative_abs_bound _ _ (2*CYY) (by positivity)
      ((hJ.2.1 t htI).derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)) hWeak2
      (hbt.mono fun _ h => h.2.2.2.2)
    exact fun y hyI => ⟨hD1 y hyI,hD2 y hyI⟩
  have hDY := EqdAnchorComponents.nested_interval_ae_bounds hJ.2.2.2.1 (-(2*CY)) (2*CY)
    (hYPoint.mono fun _ h => (ae_restrict_mem measurableSet_Icc).mono fun y hyI => abs_le.mp (h y hyI).1)
  have hDYY := EqdAnchorComponents.nested_interval_ae_bounds hJ.2.2.2.2 (-(2*CYY)) (2*CYY)
    (hYPoint.mono fun _ h => (ae_restrict_mem measurableSet_Icc).mono fun y hyI => abs_le.mp (h y hyI).2)
  refine ⟨⟨?_,?_,?_,hJ.1,hJ.2.1,?_⟩,hJ.2.2.1,hJ.2.2.2.1,hJ.2.2.2.2⟩
  · exact hIx
  · intro t ht y hyI
    exact (half_pos hl).trans_le (hBox t ht y hyI).1
  · apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_le measurable_const hfm).inter (measurableSet_le hfm measurable_const))).mpr
    exact hb.mono fun _ h => h.mono fun _ h => ⟨h.1,h.2.1⟩
  · intro t ht y hyI
    exact ⟨hDXPoint t ht y hyI,abs_le.mpr (hDY t ht y hyI),abs_le.mpr (hDYY t ht y hyI)⟩

/-- For [a reference measure](hyp:μ) and [a probability law](hyp:P), assume [a real function represents that law as a density](hyp:hf), [a replacement function is measurable](hyp:hg), and [the two functions agree almost everywhere under the reference](hyp:hEq). Then [the replacement represents the same probability law](goal). -/
lemma represents_density_congr_version {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (P : ProbabilityMeasure E) {f g : E → ℝ}
    (hf : RepresentsDensity μ P f) (hg : Measurable g) (hEq : f =ᵐ[μ] g) :
    RepresentsDensity μ P g := by
  refine ⟨hg,?_,?_⟩
  · filter_upwards [hf.2.1,hEq] with o ho he
    rw [← he]
    exact ho
  · exact (withDensity_congr_ae (hEq.symm.mono fun _ h => congrArg ENNReal.ofReal h)).trans hf.2.2

/-- For [the outer probability reference](hyp:μX), [a base probability law](hyp:P), [its raw density and three base weak derivative witnesses](hyp:p,px,py,pyy), [density bounds, derivative budgets and the exact slack parameter](hyp:l,u,CX,CY,CYY,Δ), [a signed direction](hyp:H) and [its real density](hyp:h), assume [the base density certificate](hyp:hp), [the genuine base weak derivatives and positive exact essential infimum of the five slacks](hyp:hslack), [positive density and derivative parameters](hyp:hbudgets), and [a measurable integrable direction density representing the signed direction](hyp:hh). For [the two regular versions](hyp:p₀,h₀), assume [measurability of the base version](hyp:hp₀), [measurability of the signed direction version](hyp:hh₀), [base-version almost-everywhere agreement](hyp:hpEq), [direction-version almost-everywhere agreement](hyp:hhEq), [the base-version joint physical regularity on almost every outer fibre](hyp:hpJoint), and [the direction-version joint physical regularity on almost every outer fibre](hyp:hhJoint). Then [every centered finite weak direction jet with derivative budget LH gives the exact positive radius Δ/max(1,max(the real essential norm of h,LH)); every signed time within that radius has an actual probability endpoint with signed measure P+tH, the original literal weak density p+t h, and the joint source density version p₀+t h₀](goal). -/
theorem forward_joint_regular_versions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (p px py pyy : (X × ℝ) × ℝ → ℝ) (l u CX CY CYY Δ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hslack : Assumptions.EqdFeasibilitySlack μX p px py pyy l u CX CY CYY Δ)
    (hbudgets : 0 < l ∧ 0 < u ∧ 0 < CX ∧ 0 < CY ∧ 0 < CYY)
    (H : SignedMeasure ((X × ℝ) × ℝ)) (h : (X × ℝ) × ℝ → ℝ)
    (hh : Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧
      ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H)
    (p₀ h₀ : (X × ℝ) × ℝ → ℝ) (hp₀ : Measurable p₀) (hh₀ : Measurable h₀)
    (hpEq : p =ᵐ[(μX.prod intervalReference).prod intervalReference] p₀)
    (hhEq : h =ᵐ[(μX.prod intervalReference).prod intervalReference] h₀)
    (hpJoint : ∀ᵐ x ∂μX, PhysicalJointRegularity (fun z : ℝ × ℝ => p₀ ((x,z.1),z.2)))
    (hhJoint : ∀ᵐ x ∂μX, PhysicalJointRegularity (fun z : ℝ × ℝ => h₀ ((x,z.1),z.2))) :
    ∀ hx hy hyy LH, Assumptions.EqdDirectionDensity μX H h hx hy hyy LH →
    let MH := max 1 (max (eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference)).toReal LH)
    0 < Δ/MH ∧ ∀ t : ℝ, |t| ≤ Δ/MH →
      ∃ R : ProbabilityMeasure ((X × ℝ) × ℝ),
        (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+t • H ∧
        RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R (fun o => p o+t*h o) ∧
        EqdWeakDomain μX l u CX CY CYY (fun o => p o+t*h o) ∧
        RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R (fun o => p₀ o+t*h₀ o) ∧
        (∀ᵐ x ∂μX, EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY
          (fun z : ℝ × ℝ => p₀ ((x,z.1),z.2)+t*h₀ ((x,z.1),z.2))) := by
  intro hx hy hyy LH hDir
  obtain ⟨hr,hEnds⟩ := (EqdFeasiblePerturbation μX P p px py pyy l u CX CY CYY Δ hp hslack hbudgets H h hh).1 hx hy hyy LH hDir
  refine ⟨hr,?_⟩
  intro t ht
  obtain ⟨R,hSigned,hRep,hWeak⟩ := hEnds t ht
  have hEq : (fun o => p o+t*h o) =ᵐ[(μX.prod intervalReference).prod intervalReference]
      (fun o => p₀ o+t*h₀ o) := by
    filter_upwards [hpEq,hhEq] with o hpv hhv
    rw [hpv,hhv]
  have hMeas : Measurable (fun o => p₀ o+t*h₀ o) := hp₀.add (measurable_const.mul hh₀)
  have hWeak₀ := weak_domain_congr_version μX l u CX CY CYY hRep.1 hMeas hEq hWeak
  have hJoint : ∀ᵐ x ∂μX, PhysicalJointRegularity
      (fun z : ℝ × ℝ => p₀ ((x,z.1),z.2)+t*h₀ ((x,z.1),z.2)) := by
    filter_upwards [hpJoint,hhJoint] with x hpx hhx
    exact physical_joint_add _ _ hpx (physical_joint_const_mul _ t hhx)
  exact ⟨R,hSigned,hRep,hWeak,represents_density_congr_version _ R hRep hMeas hEq,
    weak_joint_source_domain μX _ l u CX CY CYY hMeas hbudgets.1 hbudgets.2.2.1.le
      hbudgets.2.2.2.1.le hbudgets.2.2.2.2.le hWeak₀ hJoint⟩

/-- For [the outer probability reference](hyp:μX), [the base law](hyp:P), [its raw density and fixed base weak jets](hyp:p,px,py,pyy), [density bounds, derivative budgets and exact slack](hyp:l,u,CX,CY,CYY,Δ), [the signed direction](hyp:H), and [its raw real density](hyp:h), assume [the represented base density](hyp:hp), [the original weak base identities and positive exact five-slack infimum](hyp:hslack), [positive density and derivative parameters](hyp:hbudgets), and [measurability, integrability and the signed-density representation of the direction](hyp:hh). Then [any positive radius whose every signed time has the actual affine probability law with literal density p+t h in the full weak EQD domain supplies genuine weak derivatives of h, with maximum essential derivative norm at most ofReal(4 r⁻¹ max(CX,max(CY,CYY)))](goal). -/
theorem unchanged_weak_converse {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (p px py pyy : (X × ℝ) × ℝ → ℝ) (l u CX CY CYY Δ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hslack : Assumptions.EqdFeasibilitySlack μX p px py pyy l u CX CY CYY Δ)
    (hbudgets : 0 < l ∧ 0 < u ∧ 0 < CX ∧ 0 < CY ∧ 0 < CYY)
    (H : SignedMeasure ((X × ℝ) × ℝ)) (h : (X × ℝ) × ℝ → ℝ)
    (hh : Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧
      ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H) :
    ∀ r : ℝ, 0 < r →
      (∀ t : ℝ, |t| ≤ r → ∃ R : ProbabilityMeasure ((X × ℝ) × ℝ),
        (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+t • H ∧
        RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R (fun o => p o+t*h o) ∧
        EqdWeakDomain μX l u CX CY CYY (fun o => p o+t*h o)) →
      ∃ hx hy hyy, EqdWeakDerivatives μX h hx hy hyy ∧
        max (eLpNorm hx ⊤ ((μX.prod intervalReference).prod intervalReference))
          (max (eLpNorm hy ⊤ ((μX.prod intervalReference).prod intervalReference))
            (eLpNorm hyy ⊤ ((μX.prod intervalReference).prod intervalReference))) ≤
          ENNReal.ofReal (4*r⁻¹*max CX (max CY CYY)) :=
  (EqdFeasiblePerturbation μX P p px py pyy l u CX CY CYY Δ hp hslack hbudgets H h hh).2

/-- For [the outer probability reference](hyp:μX), [density bounds and the three derivative budgets](hyp:l,u,CX,CY₁,CY₂), and [a real training density function](hyp:p), assume [its measurability](hyp:hp) and [almost-every outer-fibre membership in the literal positive integrable joint source slice domain](hyp:hSource). Then [the function has genuine measurable treatment and first two outcome weak derivatives and satisfies the original full weak EQD domain with the same five essential bounds](goal). -/
lemma source_joint_domain_weak {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u CX CY₁ CY₂ : ℝ)
    (p : (X × ℝ) × ℝ → ℝ) (hp : Measurable p)
    (hSource : ∀ᵐ x ∂μX, EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY₁ CY₂
      (fun z : ℝ × ℝ => p ((x,z.1),z.2))) : EqdWeakDomain μX l u CX CY₁ CY₂ p := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hsmooth : ∀ᵐ x ∂μX,
      (∀ y ∈ interval, ContDiffOn ℝ 1 (fun t => p ((x,t),y)) interval) ∧
      (∀ t ∈ interval, ContDiffOn ℝ 2 (fun y => p ((x,t),y)) interval) ∧
      ∀ t ∈ interval, ∀ y ∈ interval, l/2 ≤ p ((x,t),y) ∧ p ((x,t),y) ≤ 2*u ∧
        |derivWithin (fun v => p ((x,v),y)) interval t| ≤ 2*CX ∧
        |derivWithin (fun v => p ((x,t),v)) interval y| ≤ 2*CY₁ ∧
        |derivWithin (derivWithin (fun v => p ((x,t),v)) interval) interval y| ≤ 2*CY₂ := by
    filter_upwards [hSource] with x hx
    have hJ := joint_domain_regular l u CX CY₁ CY₂ _ hx
    have hV := physical_joint_value _ hJ
    have hBox := EqdAnchorComponents.nested_interval_ae_bounds hV (l/2) (2*u)
      (Measure.ae_ae_of_ae_prod hx.1.2.2.1)
    refine ⟨hJ.1,hJ.2.1,?_⟩
    intro t ht y hy
    exact ⟨(hBox t ht y hy).1,(hBox t ht y hy).2,hx.1.2.2.2.2.2 t ht y hy⟩
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  let dx : (X × ℝ) × ℝ → ℝ := fun o =>
    weakIntervalDerivative (fun t => p ((o.1.1,t),o.2)) o.1.2
  let dy : (X × ℝ) × ℝ → ℝ := fun o => weakIntervalDerivative (fun y => p (o.1,y)) o.2
  let dyy : (X × ℝ) × ℝ → ℝ := fun o => weakIntervalDerivative (fun y => dy (o.1,y)) o.2
  have hdx : Measurable dx := by
    have hraw : Measurable (fun z : (X × ℝ) × ℝ => p ((z.1.1,z.2),z.1.2)) :=
      hp.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
    have hker : Measurable (fun z : (X × ℝ) × ℝ =>
        weakIntervalDerivative (fun t => p ((z.1.1,t),z.1.2)) z.2) :=
      WeakSmoothComponents.measurable_operator (f := fun z : (X × ℝ) × ℝ => p ((z.1.1,z.2),z.1.2)) hraw
    have hmap : Measurable (fun o : (X × ℝ) × ℝ => ((o.1.1,o.2),o.1.2)) :=
      (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
    simpa only [Function.comp_def, dx] using hker.comp hmap
  have hdy : Measurable dy := WeakSmoothComponents.measurable_operator (f := p) hp
  have hdyy : Measurable dyy := WeakSmoothComponents.measurable_operator (f := dy) hdy
  have hi : ∀ᵐ t ∂intervalReference, t ∈ Set.Ioo (0 : ℝ) 1 := by
    change ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), t ∈ Set.Ioo (0 : ℝ) 1
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hzt : ∀ᵐ z ∂μX.prod intervalReference, z.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hi
  refine ⟨dx,dy,dyy, ⟨hdx,hdy,hdyy,?_,?_⟩, ?_⟩
  · filter_upwards [hsmooth] with x hx
    filter_upwards [hi] with y hy
    exact WeakSmoothComponents.c1_operator (hx.1 y (Set.Ioo_subset_Icc_self hy))
  · have hGoodZ := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hsmooth
    filter_upwards [hzt,hGoodZ] with z hz hg
    have h2 := hg.2.1 z.2 (Set.Ioo_subset_Icc_self hz)
    exact ⟨WeakSmoothComponents.c1_operator (h2.of_le (by norm_num)), (WeakSmoothComponents.c2_operator h2).1⟩
  · have ht : ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference, o.1.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := intervalReference)).ae hzt
    have hy : ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference, o.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := μX.prod intervalReference) (ν := intervalReference)).ae hi
    have hGoodO := ((Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).comp
      (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := intervalReference))).ae hsmooth
    filter_upwards [ht,hy,hGoodO] with o ht hy hg
    simp only [Function.comp_def] at hg
    have h1 := hg.1 o.2 (Set.Ioo_subset_Icc_self hy)
    have h2 := hg.2.1 o.1.2 (Set.Ioo_subset_Icc_self ht)
    have hDt := ((h1.differentiableOn (by norm_num)) o.1.2 (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    have hDy := (((h2.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).differentiableOn (by norm_num)) o.2
      (Set.Ioo_subset_Icc_self hy)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
    have hxeq := WeakSmoothComponents.operator_at_interior h1.continuousOn.integrableOn_Icc ht hDt
    have hyeq := WeakSmoothComponents.operator_at_interior h2.continuousOn.integrableOn_Icc hy hDy
    have hyyeq := (WeakSmoothComponents.c2_operator h2).2 o.2 hy
    change l / 2 ≤ p o ∧ p o ≤ 2 * u ∧ |dx o| ≤ 2 * CX ∧ |dy o| ≤ 2 * CY₁ ∧ |dyy o| ≤ 2 * CY₂
    dsimp only [dx,dy,dyy]
    rw [hxeq,hyeq,hyyeq]
    exact hg.2.2 o.1.2 (Set.Ioo_subset_Icc_self ht) o.2 (Set.Ioo_subset_Icc_self hy)

/-- For [the outer probability reference](hyp:μX), [base and endpoint probability laws](hyp:P,R), [the base density, signed direction density and endpoint source version](hyp:p,h,g), and [density bounds, derivative budgets and a signed time](hyp:l,u,CX,CY,CYY,t), assume [the base density certificate](hyp:hp), [direction-density measurability](hyp:hhm), [direction-density integrability](hyp:hhI), [the source version represents the endpoint law](hyp:hg), [the actual signed-law identity R=P+tH with H represented by h](hyp:hSigned), and [almost-every fibre membership of the endpoint version in the joint source slice domain](hyp:hSource). Then [the literal affine density p+t h represents the same endpoint law and satisfies the full weak EQD domain with unchanged density and derivative bounds](goal). -/
lemma joint_endpoint_weak {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P R : ProbabilityMeasure ((X × ℝ) × ℝ))
    (p h g : (X × ℝ) × ℝ → ℝ) (l u CX CY CYY t : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hhm : Measurable h) (hhI : Integrable h ((μX.prod intervalReference).prod intervalReference))
    (hg : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R g)
    (hSigned : (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+
      t • ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h)
    (hSource : ∀ᵐ x ∂μX, EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY
      (fun z : ℝ × ℝ => g ((x,z.1),z.2))) :
    RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R (fun o => p o+t*h o) ∧
      EqdWeakDomain μX l u CX CY CYY (fun o => p o+t*h o) := by
  have hRep := DensityPresentationComponents.affine_density_represents _ P R p g h hp hg hhm hhI t hSigned
  have hEq := DensityPresentationComponents.density_ae_eq_of_signed_affine _ P R p g h hp hg hhI t hSigned
  exact ⟨hRep,weak_domain_congr_version μX l u CX CY CYY hg.1 hRep.1 hEq
    (source_joint_domain_weak μX l u CX CY CYY g hg.1 hSource)⟩

/-- For [the outer probability reference](hyp:μX), [the base probability law](hyp:P), [the base raw density and three fixed weak derivative witnesses](hyp:p,px,py,pyy), [density bounds, derivative budgets and the exact slack parameter](hyp:l,u,CX,CY,CYY,Δ), [the signed direction](hyp:H), and [its real density](hyp:h), assume [the base density certificate](hyp:hp), [the genuine base weak identities and positive exact essential infimum of the five slacks](hyp:hslack), [positive density and derivative parameters](hyp:hbudgets), and [a measurable integrable density representing the signed direction](hyp:hh). Then [both source implications hold: a centered finite weak direction jet together with measurable joint regular versions of p and h gives the exact radius Δ/max(1,max(the real essential norm of h,LH)) and actual joint-source affine probability endpoints at every signed time within it; conversely, any positive radius of actual joint-source affine probability endpoints supplies genuine weak direction derivatives whose maximum essential norm is at most ofReal(4 r⁻¹ max(CX,max(CY,CYY))), with no regular-version premise in that converse](goal). -/
-- @node: prop:eqd-feasible-perturbation
theorem EqdFeasiblePerturbationJointBundle {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (p px py pyy : (X × ℝ) × ℝ → ℝ) (l u CX CY CYY Δ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hslack : Assumptions.EqdFeasibilitySlack μX p px py pyy l u CX CY CYY Δ)
    (hbudgets : 0 < l ∧ 0 < u ∧ 0 < CX ∧ 0 < CY ∧ 0 < CYY)
    (H : SignedMeasure ((X × ℝ) × ℝ)) (h : (X × ℝ) × ℝ → ℝ)
    (hh : Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧
      ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H) :
    (∀ hx hy hyy LH, Assumptions.EqdDirectionDensity μX H h hx hy hyy LH →
      (∃ p₀ h₀ : (X × ℝ) × ℝ → ℝ,
        Measurable p₀ ∧ Measurable h₀ ∧
        p =ᵐ[(μX.prod intervalReference).prod intervalReference] p₀ ∧
        h =ᵐ[(μX.prod intervalReference).prod intervalReference] h₀ ∧
        (∀ᵐ x ∂μX, PhysicalJointRegularity (fun z : ℝ × ℝ => p₀ ((x,z.1),z.2))) ∧
        (∀ᵐ x ∂μX, PhysicalJointRegularity (fun z : ℝ × ℝ => h₀ ((x,z.1),z.2)))) →
      let MH := max 1 (max (eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference)).toReal LH)
      0 < Δ/MH ∧ ∀ t : ℝ, |t| ≤ Δ/MH →
        ∃ R : ProbabilityMeasure ((X × ℝ) × ℝ),
          (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+t • H ∧
          ∃ g : (X × ℝ) × ℝ → ℝ,
            RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R g ∧
            (∀ᵐ x ∂μX, EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY
              (fun z : ℝ × ℝ => g ((x,z.1),z.2)))) ∧
    (∀ r : ℝ, 0 < r →
      (∀ t : ℝ, |t| ≤ r → ∃ R : ProbabilityMeasure ((X × ℝ) × ℝ),
        (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+t • H ∧
        ∃ g : (X × ℝ) × ℝ → ℝ,
          RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R g ∧
          (∀ᵐ x ∂μX, EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY
            (fun z : ℝ × ℝ => g ((x,z.1),z.2)))) →
      ∃ hx hy hyy, EqdWeakDerivatives μX h hx hy hyy ∧
        max (eLpNorm hx ⊤ ((μX.prod intervalReference).prod intervalReference))
          (max (eLpNorm hy ⊤ ((μX.prod intervalReference).prod intervalReference))
            (eLpNorm hyy ⊤ ((μX.prod intervalReference).prod intervalReference))) ≤
          ENNReal.ofReal (4*r⁻¹*max CX (max CY CYY))) := by
  constructor
  · intro hx hy hyy LH hDir hVersions
    obtain ⟨p₀,h₀,hp₀,hh₀,hpEq,hhEq,hpJoint,hhJoint⟩ := hVersions
    obtain ⟨hr,hEnds⟩ := forward_joint_regular_versions μX P p px py pyy l u CX CY CYY Δ
      hp hslack hbudgets H h hh p₀ h₀ hp₀ hh₀ hpEq hhEq hpJoint hhJoint hx hy hyy LH hDir
    refine ⟨hr,?_⟩
    intro t ht
    obtain ⟨R,hSigned,_hRep,_hWeak,hRep₀,hJoint₀⟩ := hEnds t ht
    exact ⟨R,hSigned,(fun o => p₀ o+t*h₀ o),hRep₀,hJoint₀⟩
  · intro r hr hEnds
    apply unchanged_weak_converse μX P p px py pyy l u CX CY CYY Δ hp hslack hbudgets H h hh r hr
    intro t ht
    obtain ⟨R,hSigned,g,hg,hSource⟩ := hEnds t ht
    have hSigned' : (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+
        t • ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h := by
      simpa only [hh.2.2] using hSigned
    obtain ⟨hRep,hWeak⟩ := joint_endpoint_weak μX P R p h g l u CX CY CYY t hp hh.1 hh.2.1 hg hSigned' hSource
    exact ⟨R,hSigned,hRep,hWeak⟩

end Papers.GeneralFunctional.EqdForwardRegularityProposal
