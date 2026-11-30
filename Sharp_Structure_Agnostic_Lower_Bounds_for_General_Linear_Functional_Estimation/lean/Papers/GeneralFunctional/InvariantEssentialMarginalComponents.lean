module
public import Papers.GeneralFunctional.InvariantRatioComponents
public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.InvariantEssentialMarginalComponents
open InvariantMomentDirectionDraft

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μZ.prod μW) P p`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μZ (trainingMarginal P) q`)](hyp:hq); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μZ, |q z| ≤ C`](hyp:hBound). Then [A represented marginal with an essentially bounded density gives the same bound for the raw marginal of any represented joint density](goal).

In notation: `∀ᵐ (z : Z) ∂μZ, |marginalDensity μW p z| ≤ C`. -/
lemma raw_marginal_essential_bound_of_selected {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (q : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hq : RepresentsDensity μZ (trainingMarginal P) q) (C : ℝ)
    (hBound : ∀ᵐ z ∂μZ, |q z| ≤ C) :
    ∀ᵐ z ∂μZ, |marginalDensity μW p z| ≤ C := by
  have hm := GeneralUpperBiasComponents.marginal_represents μZ μW P p hp
  have hEq : marginalDensity μW p =ᵐ[μZ] q := by
    apply (DensityPresentationComponents.represented_density_integrable μZ (trainingMarginal P) _ hm).ae_eq_of_withDensityᵥ_eq
      (DensityPresentationComponents.represented_density_integrable μZ (trainingMarginal P) q hq)
    rw [DensityPresentationComponents.represented_density_signed μZ (trainingMarginal P) _ hm,
      DensityPresentationComponents.represented_density_signed μZ (trainingMarginal P) q hq]
  filter_upwards [hEq,hBound] with z hz hb
  simpa only [hz] using hb

/-- Assume [the density representation `RepresentsDensity (μZ.prod μW) P p`](hyp:hp), and [measurability of `h`](hyp:hh), and [the quantified bounds and implications `∀ o,|h o| ≤ 1`](hyp:hBound), and [the quantified identities and implications `∀ z,(∫ w,h (z,w) ∂μW)=0`](hyp:hMass), and [the quantified identities and implications `∀ z,μW {w | h (z,w)=0}=0`](hyp:hZeroSet), and [the almost-everywhere bounds `∀ᵐ z ∂μZ,|marginalDensity μW p z| ≤ C`](hyp:hMarginalBound). Then [A represented joint law and normalized bounded centered conditional direction produce a nonzero integrable signed direction with zero marginal and finite essential norm under an essential marginal bound](goal).

The conclusion in notation is `have g := fun o => marginalDensity μW p o.1 * h o; Measurable g ∧ Integrable g (μZ.prod μW) ∧ ∫ (o : Z × W), g o ∂μZ.prod μW = 0 ∧ eLpNorm g ⊤ (μZ.prod μW) < ⊤ ∧ ((μZ.prod μW).withDensityᵥ g).map Prod.fst = 0 ∧ (μZ.prod μW).withDensityᵥ g ≠ 0`. -/
lemma marginal_weighted_joint_direction_data {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [IsProbabilityMeasure μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p)
    (h : Z × W → ℝ) (hh : Measurable h) (hBound : ∀ o,|h o| ≤ 1)
    (hMass : ∀ z,(∫ w,h (z,w) ∂μW)=0) (hZeroSet : ∀ z,μW {w | h (z,w)=0}=0)
    (C : ℝ) (hMarginalBound : ∀ᵐ z ∂μZ,|marginalDensity μW p z| ≤ C) :
    let g := fun o : Z × W => marginalDensity μW p o.1*h o
    Measurable g ∧ Integrable g (μZ.prod μW) ∧ (∫ o,g o ∂μZ.prod μW)=0 ∧
      eLpNorm g ⊤ (μZ.prod μW) < ⊤ ∧
      ((μZ.prod μW).withDensityᵥ g).map Prod.fst=0 ∧ (μZ.prod μW).withDensityᵥ g ≠ 0 := by
  dsimp only
  let m := marginalDensity μW p
  let g := fun o : Z × W => m o.1*h o
  have hMarg := GeneralUpperBiasComponents.marginal_represents μZ μW P p hp
  have hMI := DensityPresentationComponents.represented_density_integrable μZ (trainingMarginal P) m hMarg
  have hGM : Measurable g := (hMarg.1.comp measurable_fst).mul hh
  have hBase : Integrable (fun o : Z × W => m o.1) (μZ.prod μW) := by
    have hProd := hMI.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : W => (1 : ℝ)) μW)
    simpa only [mul_one] using hProd
  have hGI : Integrable g (μZ.prod μW) := by
    apply Integrable.mono hBase hGM.aestronglyMeasurable
    apply ae_of_all
    intro o
    simp only [Real.norm_eq_abs]
    change |m o.1*h o| ≤ |m o.1|
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hBound o) (abs_nonneg _)).trans (by simp)
  have hRow (z : Z) : (∫ w,g (z,w) ∂μW)=0 := by
    change (∫ w,m z*h (z,w) ∂μW)=0
    rw [integral_const_mul,hMass z,mul_zero]
  have hRowFun : (fun z => ∫ w,g (z,w) ∂μW)=(0 : Z → ℝ) := by
    funext z
    exact hRow z
  have hGMass : (∫ o,g o ∂μZ.prod μW)=0 := by
    rw [integral_prod g hGI,hRowFun]
    exact integral_zero _ _
  have hGNorm : eLpNorm g ⊤ (μZ.prod μW) < ⊤ := by
    apply lt_of_le_of_lt (b := ENNReal.ofReal C) ?_ ENNReal.ofReal_lt_top
    apply EqdFeasibilityComponents.infty_bound_of_ae_abs
    have hLift := (Measure.quasiMeasurePreserving_fst (μ := μZ) (ν := μW)).ae hMarginalBound
    filter_upwards [hLift] with o ho
    change |m o.1*h o| ≤ C
    calc
      |m o.1*h o| = |m o.1| *|h o| := abs_mul _ _
      _ ≤ |m o.1| *1 := mul_le_mul_of_nonneg_left (hBound o) (abs_nonneg _)
      _ ≤ C := by simpa only [mul_one] using ho
  have hMap : ((μZ.prod μW).withDensityᵥ g).map Prod.fst=0 := by
    rw [NoShiftComponents.density_marginal μZ μW g hGI,hRowFun,withDensityᵥ_zero]
  have hNonzero : (μZ.prod μW).withDensityᵥ g ≠ 0 := by
    intro hGZero
    have hZeroI : Integrable (0 : Z × W → ℝ) (μZ.prod μW) := integrable_zero _ _ _
    have hZeroAE : g=ᵐ[μZ.prod μW] 0 := hGI.ae_eq_of_withDensityᵥ_eq hZeroI (by simpa only [withDensityᵥ_zero] using hGZero)
    have hMZero : m=ᵐ[μZ] 0 := by
      filter_upwards [Measure.ae_ae_of_ae_prod hZeroAE] with z hz
      have hHNonzero : ∀ᵐ w ∂μW,h (z,w) ≠ 0 := by
        apply ae_iff.mpr
        simpa only [not_not] using hZeroSet z
      obtain ⟨w,hgw,hhw⟩ := (hz.and hHNonzero).exists
      change m z*h (z,w)=0 at hgw
      exact (mul_eq_zero.mp hgw).resolve_right hhw
    have hOne := GeneralUpperBiasComponents.represented_density_mass μZ (trainingMarginal P) m hMarg
    rw [integral_congr_ae hMZero] at hOne
    simp only [Pi.zero_apply,integral_zero] at hOne
    norm_num at hOne
  exact ⟨hGM,hGI,hGMass,hGNorm,hMap,hNonzero⟩

/-- Assume [the density representation `RepresentsDensity ν R pR`](hyp:hSelected), and [the density representation `RepresentsDensity ν R (fun o => p0 o+t*g o)`](hyp:hRaw), and [the almost-everywhere bounds `∀ᵐ o ∂ν,|g o| ≤ C`](hyp:hBound). Then [An essentially bounded signed density direction gives finite essential selected-density distance at every represented affine endpoint, without a pointwise raw direction bound](goal).

The conclusion in notation is `densityDistance ν pR p0 < ⊤`. -/
lemma selected_affine_density_distance_finite {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SigmaFinite ν] (R : ProbabilityMeasure Ω)
    (p0 pR g : Ω → ℝ) (t C : ℝ)
    (hSelected : RepresentsDensity ν R pR)
    (hRaw : RepresentsDensity ν R (fun o => p0 o+t*g o)) (hBound : ∀ᵐ o ∂ν,|g o| ≤ C) :
    densityDistance ν pR p0 < ⊤ := by
  have hAE : pR=ᵐ[ν] (fun o => p0 o+t*g o) :=
    (ApplicationDensityComponents.density_rn_toReal_ae ν R pR hSelected).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae ν R _ hRaw)
  apply lt_of_le_of_lt (b := ENNReal.ofReal (|t| *C)) ?_ ENNReal.ofReal_lt_top
  change eLpNorm (fun o => pR o-p0 o) ⊤ ν ≤ _
  apply EqdFeasibilityComponents.infty_bound_of_ae_abs
  filter_upwards [hAE,hBound] with o ho hg
  rw [ho]
  have hEq : p0 o+t*g o-p0 o=t*g o := by ring
  rw [hEq,abs_mul]
  exact mul_le_mul_of_nonneg_left hg (abs_nonneg t)

/-- With [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μ1 μ2 μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hAnchor); [the model being exactly the feasible no-shift model, fixed measurable L2 numerator and denominator integrands with a common finite pointwise bound, and a ratio identity holding almost everywhere at every certified model density with a common positive denominator margin and auxiliary bound](hyp:hRatio); [`μW` is a probability measure and there exists `C : ℝ` such that for almost every `z ∂(μ1.prod μ2)`, `|marginalDensity μW (p Phat) z|` is at most `C`](hyp:hMarginal); [an order-three outcome nondegeneracy object and positive ct, with every measurable zero-outcome-integral conditional direction bounded by one yielding represented model laws throughout the full closed time interval and preserving the anchor covariate marginal](hyp:hInterior), [A measurable conditional function h exists with absolute value at most one, zero outcome integral and null zero set on every covariate fibre. Multiplying h by the actual anchor marginal density gives a nonzero jointly feasible signed training direction H with zero target marginal, and its nuisance residual moment vanishes almost everywhere under the actual anchor marginal](goal).

The original anchor, ratio and conditional interior assumptions yield a nonzero jointly feasible direction using only an essential anchor marginal bound and the same original raw density. -/
lemma original_anchor_nonzero_joint_perturbation {Z1 Z2 W : Type*}
    [MeasurableSpace Z1] [MeasurableSpace Z2] [MeasurableSpace W]
    (μ1 : Measure Z1) (μ2 : Measure Z2) (μW : Measure W) [SigmaFinite μ1] [SigmaFinite μ2] [SigmaFinite μW]
    (M : Set (Z2 × W → ℝ))
    (p : ProbabilityMeasure ((Z1 × Z2) × W) → (Z1 × Z2) × W → ℝ)
    (q : ProbabilityMeasure (Z1 × Z2) → Z1 × Z2 → ℝ)
    (model : Set (ProbabilityMeasure ((Z1 × Z2) × W) × ProbabilityMeasure (Z1 × Z2)))
    (Phat : ProbabilityMeasure ((Z1 × Z2) × W))
    (α : ProbabilityMeasure ((Z1 × Z2) × W) → ProbabilityMeasure (Z1 × Z2) → Z1 × Z2 → ℝ)
    (F0 F1 : (Z1 × Z2) × W → ℝ) (ct : ℝ)
    (hAnchor : Assumptions.AdmissiblePresentation μ1 μ2 μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (hRatio : Assumptions.InvariantRatioRepresentation μ1 μ2 μW M p q model α F0 F1)
    (hMarginal : IsProbabilityMeasure μW ∧ ∃ C : ℝ, ∀ᵐ z ∂(μ1.prod μ2), |marginalDensity μW (p Phat) z| ≤ C)
    (hInterior : Assumptions.InvariantInteriorNondegeneracy (μ1.prod μ2) μW model Phat (p Phat) ct) :
    ∃ h : (Z1 × Z2) × W → ℝ,Measurable h ∧ (∀ o,|h o| ≤ 1) ∧
      (∀ z,(∫ w,h (z,w) ∂μW)=0) ∧ (∀ z,μW {w | h (z,w)=0}=0) ∧
      let g := fun o : (Z1 × Z2) × W => marginalDensity μW (p Phat) o.1*h o
      let H := (((μ1.prod μ2).prod μW).withDensityᵥ g)
      H ≠ 0 ∧ H.map Prod.fst=0 ∧
        Definitions.JointPerturbation ((μ1.prod μ2).prod μW) (μ1.prod μ2) p q model
          Phat (trainingMarginal Phat) H (H.map Prod.fst) ∧
        ∀ᵐ z ∂(trainingMarginal Phat : Measure (Z1 × Z2)),
          (∫ w,(F0 (z,w)-α Phat (trainingMarginal Phat) z*F1 (z,w))*h (z,w) ∂μW)=0 := by
  let : IsProbabilityMeasure μW := hMarginal.1
  obtain ⟨h,hh,hBound,hMass,hZeros,hMoment⟩ := original_anchor_conditional_moment_direction μ1 μ2 μW M p q model Phat α F0 F1 ct hAnchor hRatio hInterior
  obtain ⟨C,hMBound⟩ := hMarginal.2
  let μZ := μ1.prod μ2
  let ν := μZ.prod μW
  let g := fun o : (Z1 × Z2) × W => marginalDensity μW (p Phat) o.1*h o
  let H := ν.withDensityᵥ g
  obtain ⟨hGM,hGI,hGZero,hGNorm,hMap,hNonzero⟩ := marginal_weighted_joint_direction_data μZ μW Phat (p Phat) hAnchor.2.1 h hh hBound hMass hZeros C hMBound
  have hGBound : ∀ᵐ o ∂ν, |g o| ≤ C := by
    have hLift := (Measure.quasiMeasurePreserving_fst (μ := μZ) (ν := μW)).ae hMBound
    filter_upwards [hLift] with o ho
    change |marginalDensity μW (p Phat) o.1*h o| ≤ C
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_left (hBound o) (abs_nonneg _)).trans (by simpa only [mul_one] using ho))
  have hPI := DensityPresentationComponents.represented_density_integrable ν Phat (p Phat) hAnchor.2.1
  refine ⟨h,hh,hBound,hMass,hZeros,hNonzero,hMap,?_,hMoment⟩
  constructor
  · refine ⟨?_,?_,⟨g,hGM,hGI,rfl,hGNorm⟩,⟨(0 : Z1 × Z2 → ℝ),measurable_const,integrable_zero _ _ _,?_,?_⟩⟩
    · change (ν.withDensityᵥ g) univ=0
      rw [withDensityᵥ_apply hGI MeasurableSet.univ,Measure.restrict_univ,hGZero]
    · rw [hMap]
      rfl
    · rw [hMap,withDensityᵥ_zero]
    · rw [eLpNorm_zero]
      exact ENNReal.zero_lt_top
  · refine ⟨ct,hInterior.2.1,?_⟩
    intro t ht
    obtain ⟨R,hClass,hMarg,hRaw⟩ := hInterior.2.2 h hh hMass hBound t ht
    have hModelR : (R,trainingMarginal Phat) ∈ model := by
      rw [← hMarg]
      exact hClass
    have hRawFun : (fun o => p Phat o+t*marginalDensity μW (p Phat) o.1*h o)=(fun o => p Phat o+t*g o) := by
      funext o
      dsimp only [g]
      ring
    rw [hRawFun] at hRaw
    have hSelected := hModelR
    rw [hRatio.1] at hSelected
    obtain ⟨hSelR,_hSelQ,_hFeasible,_hCoupled⟩ := hSelected
    refine ⟨R,trainingMarginal Phat,?_,?_,hModelR,?_,?_⟩
    · rw [← DensityPresentationComponents.represented_density_signed ν R _ hRaw]
      change ν.withDensityᵥ ((p Phat)+t • g)=(Phat : Measure ((Z1 × Z2) × W)).toSignedMeasure+t • H
      rw [withDensityᵥ_add hPI (hGI.smul t),withDensityᵥ_smul,DensityPresentationComponents.represented_density_signed ν Phat (p Phat) hAnchor.2.1]
    · rw [hMap,smul_zero,add_zero]
    · exact selected_affine_density_distance_finite ν R (p Phat) (p R) g t C hSelR hRaw hGBound
    · change eLpNorm (fun z => q (trainingMarginal Phat) z-q (trainingMarginal Phat) z) ⊤ μZ < ⊤
      simp only [sub_self]
      change eLpNorm (0 : Z1 × Z2 → ℝ) ⊤ μZ < ⊤
      rw [eLpNorm_zero]
      exact ENNReal.zero_lt_top

/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ1 μ2 μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hAnchor), and [the no-shift feasible model and a common pair of bounded measurable square-integrable numerator and denominator functions representing the auxiliary, with a uniform nonzero conditional denominator and uniform auxiliary bound (`Assumptions.InvariantRatioRepresentation μ1 μ2 μW M p q model α F0 F1`)](hyp:hRatio), and [total measure equal to one (`IsProbabilityMeasure μW ∧ ∃ C : ℝ, ∀ᵐ z ∂(μ1.prod μ2), |marginalDensity μW (p Phat) z| ≤ C`)](hyp:hMarginal), and [outcome nondegeneracy and a positive common radius realizing every measurable uniformly bounded conditionally centered perturbation at the fixed training marginal (`Assumptions.InvariantInteriorNondegeneracy (μ1.prod μ2) μW model Phat (p Phat) ct`)](hyp:hInterior). Then [There is a nonzero training signed direction with zero covariate marginal, forming an actual joint perturbation with that zero target companion, along whose entire closed interval |t|≤ct the auxiliary remains equal to the anchor auxiliary almost everywhere under the actual anchor marginal](goal).

The original actual-marginal nuisance remains invariant along the same closed feasible signed path when the anchor marginal is essentially bounded.

The conclusion in notation is `∃ H, H ≠ 0 ∧ VectorMeasure.map H Prod.fst = 0 ∧ Definitions.JointPerturbation ((μ1.prod μ2).prod μW) (μ1.prod μ2) p q model Phat (trainingMarginal Phat) H (VectorMeasure.map H Prod.fst) ∧ ∀ (t : ℝ), |t| ≤ ct → α (signedPathLaw Phat H t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map H Prod.fst) t) =ᵐ[↑(trainingMarginal Phat)] α Phat (trainingMarginal Phat)`. -/
lemma original_actual_marginal_invariant_direction {Z1 Z2 W : Type*}
    [MeasurableSpace Z1] [MeasurableSpace Z2] [MeasurableSpace W]
    (μ1 : Measure Z1) (μ2 : Measure Z2) (μW : Measure W) [SigmaFinite μ1] [SigmaFinite μ2] [SigmaFinite μW]
    (M : Set (Z2 × W → ℝ))
    (p : ProbabilityMeasure ((Z1 × Z2) × W) → (Z1 × Z2) × W → ℝ)
    (q : ProbabilityMeasure (Z1 × Z2) → Z1 × Z2 → ℝ)
    (model : Set (ProbabilityMeasure ((Z1 × Z2) × W) × ProbabilityMeasure (Z1 × Z2)))
    (Phat : ProbabilityMeasure ((Z1 × Z2) × W))
    (α : ProbabilityMeasure ((Z1 × Z2) × W) → ProbabilityMeasure (Z1 × Z2) → Z1 × Z2 → ℝ)
    (F0 F1 : (Z1 × Z2) × W → ℝ) (ct : ℝ)
    (hAnchor : Assumptions.AdmissiblePresentation μ1 μ2 μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (hRatio : Assumptions.InvariantRatioRepresentation μ1 μ2 μW M p q model α F0 F1)
    (hMarginal : IsProbabilityMeasure μW ∧ ∃ C : ℝ, ∀ᵐ z ∂(μ1.prod μ2), |marginalDensity μW (p Phat) z| ≤ C)
    (hInterior : Assumptions.InvariantInteriorNondegeneracy (μ1.prod μ2) μW model Phat (p Phat) ct) :
    ∃ H : SignedMeasure ((Z1 × Z2) × W),H ≠ 0 ∧ H.map Prod.fst=0 ∧
      Definitions.JointPerturbation ((μ1.prod μ2).prod μW) (μ1.prod μ2) p q model
        Phat (trainingMarginal Phat) H (H.map Prod.fst) ∧
      ∀ t : ℝ,|t| ≤ ct →
        α (signedPathLaw Phat H t) (signedPathLaw (trainingMarginal Phat) (H.map Prod.fst) t)=ᵐ[(trainingMarginal Phat : Measure (Z1 × Z2))]
          α Phat (trainingMarginal Phat) := by
  let : IsProbabilityMeasure μW := hMarginal.1
  obtain ⟨h,hh,hBound,hMass,hZeros,hNonzero,hMap,hJoint,hMoment⟩ :=
    original_anchor_nonzero_joint_perturbation μ1 μ2 μW M p q model Phat α F0 F1 ct hAnchor hRatio hMarginal hInterior
  let μZ := μ1.prod μ2
  let ν := μZ.prod μW
  let g := fun o : (Z1 × Z2) × W => marginalDensity μW (p Phat) o.1*h o
  let H := ν.withDensityᵥ g
  obtain ⟨C,hMBound⟩ := hMarginal.2
  have hGI : Integrable g ν :=
    (marginal_weighted_joint_direction_data μZ μW Phat (p Phat) hAnchor.2.1 h hh hBound hMass hZeros C hMBound).2.1
  refine ⟨H,hNonzero,hMap,hJoint,?_⟩
  intro t ht
  obtain ⟨R,hClass,hMarg,hRaw⟩ := hInterior.2.2 h hh hMass hBound t ht
  have hModelR : (R,trainingMarginal Phat) ∈ model := by
    rw [← hMarg]
    exact hClass
  have hRawFun : (fun o => p Phat o+t*marginalDensity μW (p Phat) o.1*h o)=(fun o => p Phat o+t*g o) := by
    funext o
    dsimp only [g]
    ring
  have hRawAff := hRaw
  rw [hRawFun] at hRawAff
  have hTrain : signedPathLaw Phat H t=R :=
    signed_path_law_eq_of_affine_representation ν Phat R (p Phat) g t hAnchor.2.1 hGI hRawAff
  have hTarget : signedPathLaw (trainingMarginal Phat) (H.map Prod.fst) t=trainingMarginal Phat := by
    rw [hMap]
    exact Case1FeasibilityComponents.signedPathLaw_zero _ _
  rw [hTrain,hTarget]
  exact actual_endpoint_ratio_invariant μ1 μ2 μW M p q model Phat α F0 F1 hAnchor hRatio
    h hh hBound hMass hMoment t R hModelR hMarg hRaw

/-- With [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hanchor); [the model being exactly the feasible no-shift model, fixed measurable L2 numerator and denominator integrands with a common finite pointwise bound, and a ratio identity holding almost everywhere at every certified model density with a common positive denominator margin and auxiliary bound](hyp:hratio); [`μW` is a probability measure and there exists `C : ℝ` such that for almost every `z ∂(μ₁.prod μ₂)`, `|marginalDensity μW (p Phat) z|` is at most `C`](hyp:hmarginal); [a positive c strictly below the infimum over both affine coefficients of the total integrated squared residual at every covariate](hyp:hnonaffine); [an order-three outcome nondegeneracy object and positive ct, with every measurable zero-outcome-integral conditional direction bounded by one yielding represented model laws throughout the full closed time interval and preserving the anchor covariate marginal](hyp:hinterior); [absolute continuity of the covariate reference product with respect to the actual anchor training marginal](hyp:hSupport), [There is a nonzero jointly feasible signed training direction with its actual marginal direction and one positive time cap on which α is invariant almost everywhere under the reference covariate measure at each time. If γ has the same fixed-integrand ratio representation, a possibly different nonzero jointly feasible direction and positive cap give the corresponding timewise almost-everywhere invariance of γ](goal).

Reference absolute continuity transfers both full ratio-invariance conclusions from the actual anchor marginal, retaining joint feasibility and the original conditional interior assumption. -/
lemma MainAsmpSuffCond_of_reference_absolute_continuity {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (α γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (F₀ F₁ : (Z₁ × Z₂) × W → ℝ) (c ct : ℝ)
    (hanchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat
      (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (hratio : Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model α F₀ F₁)
    (hmarginal : IsProbabilityMeasure μW ∧ ∃ C : ℝ, ∀ᵐ z ∂(μ₁.prod μ₂), |marginalDensity μW (p Phat) z| ≤ C)
    (hnonaffine : Assumptions.InvariantNonAffineRatio μW F₀ F₁ c)
    (hinterior : Assumptions.InvariantInteriorNondegeneracy
      (μ₁.prod μ₂) μW model Phat (p Phat) ct)
    (hSupport : (μ₁.prod μ₂) ≪ (trainingMarginal Phat : Measure (Z₁ × Z₂))) :
    (∃ H₀ : SignedMeasure ((Z₁ × Z₂) × W), H₀ ≠ 0 ∧
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model
        Phat (trainingMarginal Phat) H₀ (H₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        α (signedPathLaw Phat H₀ t)
          (signedPathLaw (trainingMarginal Phat) (H₀.map Prod.fst) t) =ᵐ[μ₁.prod μ₂]
            α Phat (trainingMarginal Phat)) ∧
    (Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model γ F₀ F₁ →
      ∃ G₀ : SignedMeasure ((Z₁ × Z₂) × W), G₀ ≠ 0 ∧
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model
        Phat (trainingMarginal Phat) G₀ (G₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        γ (signedPathLaw Phat G₀ t)
          (signedPathLaw (trainingMarginal Phat) (G₀.map Prod.fst) t) =ᵐ[μ₁.prod μ₂]
            γ Phat (trainingMarginal Phat)) := by
  let : IsProbabilityMeasure μW := hmarginal.1
  obtain ⟨H,hNonzero,_hMap,hJoint,hInv⟩ := original_actual_marginal_invariant_direction μ₁ μ₂ μW M p q model Phat α F₀ F₁ ct hanchor hratio hmarginal hinterior
  refine ⟨⟨H,hNonzero,hJoint,min ct c,lt_min hinterior.2.1 hnonaffine.1,?_⟩,?_⟩
  · intro t ht
    exact hSupport.ae_le (hInv t (ht.trans (min_le_left ct c)))
  · intro hGamma
    obtain ⟨G,hGNonzero,_hGMap,hGJoint,hGInv⟩ := original_actual_marginal_invariant_direction μ₁ μ₂ μW M p q model Phat γ F₀ F₁ ct hanchor hGamma hmarginal hinterior
    refine ⟨G,hGNonzero,hGJoint,min ct c,lt_min hinterior.2.1 hnonaffine.1,?_⟩
    intro t ht
    exact hSupport.ae_le (hGInv t (ht.trans (min_le_left ct c)))

/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hanchor), and [existence of common positive ordered almost-everywhere bounds for both represented anchor densities (`Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hDensity), and [the no-shift feasible model and a common pair of bounded measurable square-integrable numerator and denominator functions representing the auxiliary, with a uniform nonzero conditional denominator and uniform auxiliary bound (`Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model α F₀ F₁`)](hyp:hratio), and [total measure equal to one (`IsProbabilityMeasure μW`)](hyp:hNormalized), and [a positive uniform lower bound on squared L2 approximation error of the numerator function by affine combinations of the denominator function (`Assumptions.InvariantNonAffineRatio μW F₀ F₁ c`)](hyp:hnonaffine), and [outcome nondegeneracy and a positive common radius realizing every measurable uniformly bounded conditionally centered perturbation at the fixed training marginal (`Assumptions.InvariantInteriorNondegeneracy (μ₁.prod μ₂) μW model Phat (p Phat) ct`)](hyp:hinterior). Then [There is a nonzero feasible training signed direction whose target companion is its marginal and along which the auxiliary stays invariant almost everywhere under the product reference on a positive closed interval; if the regression has the specified common ratio representation, there is another nonzero feasible direction with the same regression-invariance property](goal).

The approved standing density premise supplies the essential marginal bound and reference support needed for both original invariant-direction conclusions under outcome-reference normalization.

The conclusion in notation is `(∃ H₀, H₀ ≠ 0 ∧ Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat (trainingMarginal Phat) H₀ (VectorMeasure.map H₀ Prod.fst) ∧ ∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → α (signedPathLaw Phat H₀ t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map H₀ Prod.fst) t) =ᵐ[μ₁.prod μ₂] α Phat (trainingMarginal Phat)) ∧ (Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model γ F₀ F₁ → ∃ G₀, G₀ ≠ 0 ∧ Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat (trainingMarginal Phat) G₀ (VectorMeasure.map G₀ Prod.fst) ∧ ∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → γ (signedPathLaw Phat G₀ t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map G₀ Prod.fst) t) =ᵐ[μ₁.prod μ₂] γ Phat (trainingMarginal Phat))`. -/
lemma MainAsmpSuffCond_of_bounded_density {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (α γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (F₀ F₁ : (Z₁ × Z₂) × W → ℝ) (c ct : ℝ)
    (hanchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat
      (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (hDensity : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (hratio : Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model α F₀ F₁)
    (hNormalized : IsProbabilityMeasure μW)
    (hnonaffine : Assumptions.InvariantNonAffineRatio μW F₀ F₁ c)
    (hinterior : Assumptions.InvariantInteriorNondegeneracy
      (μ₁.prod μ₂) μW model Phat (p Phat) ct) :
    (∃ H₀ : SignedMeasure ((Z₁ × Z₂) × W), H₀ ≠ 0 ∧
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model
        Phat (trainingMarginal Phat) H₀ (H₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        α (signedPathLaw Phat H₀ t)
          (signedPathLaw (trainingMarginal Phat) (H₀.map Prod.fst) t) =ᵐ[μ₁.prod μ₂]
            α Phat (trainingMarginal Phat)) ∧
    (Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model γ F₀ F₁ →
      ∃ G₀ : SignedMeasure ((Z₁ × Z₂) × W), G₀ ≠ 0 ∧
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model
        Phat (trainingMarginal Phat) G₀ (G₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        γ (signedPathLaw Phat G₀ t)
          (signedPathLaw (trainingMarginal Phat) (G₀.map Prod.fst) t) =ᵐ[μ₁.prod μ₂]
            γ Phat (trainingMarginal Phat))  := by
  let : IsProbabilityMeasure μW := hNormalized
  obtain ⟨b0,b1,hP,hQ,hb0,_hb01,_hBP,hBQ⟩ := hDensity
  have hMarginalAE : IsProbabilityMeasure μW ∧ ∃ C : ℝ, ∀ᵐ z ∂(μ₁.prod μ₂), |marginalDensity μW (p Phat) z| ≤ C := by
    refine ⟨hNormalized,b1,?_⟩
    apply raw_marginal_essential_bound_of_selected (μ₁.prod μ₂) μW Phat (p Phat) (q (trainingMarginal Phat)) hP hQ b1
    filter_upwards [hBQ] with z hz
    rw [abs_of_nonneg (hb0.le.trans hz.1)]
    exact hz.2
  have hSupport : (μ₁.prod μ₂) ≪ (trainingMarginal Phat : Measure (Z₁ × Z₂)) := by
    rw [← hQ.2.2]
    apply withDensity_absolutelyContinuous' hQ.1.ennreal_ofReal.aemeasurable
    filter_upwards [hBQ] with z hz
    exact (ENNReal.ofReal_pos.mpr (hb0.trans_le hz.1)).ne'
  exact MainAsmpSuffCond_of_reference_absolute_continuity μ₁ μ₂ μW M p q model Phat α γ F₀ F₁ c ct
    hanchor hratio hMarginalAE hnonaffine hinterior hSupport

/-- Assume [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hanchor); [existence of valid anchor density representations with a common positive lower bound and finite upper bound almost everywhere (`Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:h_density); [a fixed bounded measurable numerator and denominator moment pair representing the auxiliary on the exact feasible no-shift model, with a common denominator margin and auxiliary bound (`Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model α F₀ F₁`)](hyp:hratio); [normalization of the indicated measure to a probability measure (`IsProbabilityMeasure μW`)](hyp:hNormalized); [the nonaffine ratio condition for the invariant auxiliary (`Assumptions.InvariantNonAffineRatio μW F₀ F₁ c`)](hyp:hnonaffine); [the interior nondegeneracy of the invariant auxiliary ratio (`Assumptions.InvariantInteriorNondegeneracy (μ₁.prod μ₂) μW model Phat (p Phat) ct`)](hyp:hinterior). Then [The complete original T5 conclusion needs only outcome-reference normalization in place of the separate pointwise marginal-bound premise; the standing density and all other assumptions remain unchanged](goal).

In notation: `(∃ H₀, H₀ ≠ 0 ∧ Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat (trainingMarginal Phat) H₀ (VectorMeasure.map H₀ Prod.fst) ∧ ∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → α (signedPathLaw Phat H₀ t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map H₀ Prod.fst) t) =ᵐ[μ₁.prod μ₂] α Phat (trainingMarginal Phat)) ∧ (Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model γ F₀ F₁ → ∃ G₀, G₀ ≠ 0 ∧ Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat (trainingMarginal Phat) G₀ (VectorMeasure.map G₀ Prod.fst) ∧ ∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → γ (signedPathLaw Phat G₀ t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map G₀ Prod.fst) t) =ᵐ[μ₁.prod μ₂] γ Phat (trainingMarginal Phat))`. -/
theorem main_asmp_suff_cond_of_normalized_reference {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (α γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (F₀ F₁ : (Z₁ × Z₂) × W → ℝ) (c ct : ℝ)
    (hanchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat
      (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (hratio : Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model α F₀ F₁)
    (hNormalized : IsProbabilityMeasure μW)
    (hnonaffine : Assumptions.InvariantNonAffineRatio μW F₀ F₁ c)
    (hinterior : Assumptions.InvariantInteriorNondegeneracy
      (μ₁.prod μ₂) μW model Phat (p Phat) ct) :
    (∃ H₀ : SignedMeasure ((Z₁ × Z₂) × W), H₀ ≠ 0 ∧
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model
        Phat (trainingMarginal Phat) H₀ (H₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        α (signedPathLaw Phat H₀ t)
          (signedPathLaw (trainingMarginal Phat) (H₀.map Prod.fst) t) =ᵐ[μ₁.prod μ₂]
            α Phat (trainingMarginal Phat)) ∧
    (Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model γ F₀ F₁ →
      ∃ G₀ : SignedMeasure ((Z₁ × Z₂) × W), G₀ ≠ 0 ∧
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model
        Phat (trainingMarginal Phat) G₀ (G₀.map Prod.fst) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
        γ (signedPathLaw Phat G₀ t)
          (signedPathLaw (trainingMarginal Phat) (G₀.map Prod.fst) t) =ᵐ[μ₁.prod μ₂]
            γ Phat (trainingMarginal Phat)) := by
  exact MainAsmpSuffCond_of_bounded_density
    μ₁ μ₂ μW M p q model Phat α γ F₀ F₁ c ct
    hanchor h_density hratio hNormalized hnonaffine hinterior

end Papers.GeneralFunctional.InvariantEssentialMarginalComponents
