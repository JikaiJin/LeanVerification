module
public import Papers.GeneralFunctional.Helpers.NoShiftCoupling
public import Papers.GeneralFunctional.AteTargetHessianComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteRawDirectionComponents

/-- For [the binary joint density `p`](hyp:p), define [the raw propensity direction whose target component is the treatment sign times the covariate mass and whose joint component multiplies that value by the corresponding Bernoulli outcome probability from the raw arm mean](goal). -/
noncomputable def binaryPropensityDirection {X : Type*} (p : (X × Bool) × Bool → ℝ) : RawDirection (X × Bool) Bool :=
  (fun o => (if o.1.2 then (1 : ℝ) else -1)*binaryCovariateMass p o.1.1*
    (if o.2 then binaryArmMean p o.1.2 o.1.1 else 1-binaryArmMean p o.1.2 o.1.1),
   fun z => (if z.2 then (1 : ℝ) else -1)*binaryCovariateMass p z.1)

/-- For [the function `p` with type `(X × Bool) × Bool → ℝ`](hyp:p), [Define the treated-arm mean direction to have training density zero in the control arm and, in the treated arm, the outcome sign times the treated treatment-cell mass; its target density direction is zero](goal).

Defines the raw treated-arm mean density pair, with zero target direction and zero outcome sum in each arm. -/
noncomputable def binaryTreatedMeanDirection {X : Type*} (p : (X × Bool) × Bool → ℝ) : RawDirection (X × Bool) Bool :=
  (fun o => if o.1.2 then (if o.2 then (1 : ℝ) else -1)*binaryTreatmentMass p o.1.1 true else 0,
   fun _ => 0)

/-- [Proves the finite outcome projection and target-coordinate centering identities of both raw direction pairs](goal). -/
lemma binary_direction_projection_and_centering {X : Type*} (p : (X × Bool) × Bool → ℝ) :
    (∀ x d, (binaryPropensityDirection p).1 ((x,d),false)+(binaryPropensityDirection p).1 ((x,d),true)=
      (binaryPropensityDirection p).2 (x,d)) ∧
    (∀ x d, (binaryTreatedMeanDirection p).1 ((x,d),false)+(binaryTreatedMeanDirection p).1 ((x,d),true)=
      (binaryTreatedMeanDirection p).2 (x,d)) ∧
    (∀ x, (binaryPropensityDirection p).2 (x,false)+(binaryPropensityDirection p).2 (x,true)=0) ∧
    (∀ x, (binaryTreatedMeanDirection p).2 (x,false)+(binaryTreatedMeanDirection p).2 (x,true)=0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x d
    cases d <;> simp [binaryPropensityDirection] <;> ring
  · intro x d
    cases d <;> simp [binaryTreatedMeanDirection]
  · intro x
    simp [binaryPropensityDirection]
  · intro x
    simp [binaryTreatedMeanDirection]

/-- Assume [`p` is measurable](hyp:hp). Then [Both coordinates of both raw direction pairs are measurable whenever the supplied anchor density is measurable](goal). -/
lemma binary_directions_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (hp : Measurable p) :
    Measurable (binaryPropensityDirection p).1 ∧ Measurable (binaryPropensityDirection p).2 ∧
      Measurable (binaryTreatedMeanDirection p).1 ∧ Measurable (binaryTreatedMeanDirection p).2 := by
  have hM (d : Bool) : Measurable (fun x : X => binaryTreatmentMass p x d) :=
    (hp.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)).add
      (hp.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))
  have hX : Measurable (binaryCovariateMass p) := (hM false).add (hM true)
  have hG : Measurable (fun z : X × Bool => binaryArmMean p z.2 z.1) :=
    (AteOwnerSliceComponents.binary_nuisance_measurable p (0 : X × Bool → ℝ) hp).1
  have hGo : Measurable (fun o : (X × Bool) × Bool => binaryArmMean p o.1.2 o.1.1) := hG.comp measurable_fst
  have hSD : Measurable (fun z : X × Bool => if z.2 then (1 : ℝ) else -1) :=
    (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else -1)).comp measurable_snd
  have hSY : Measurable (fun o : (X × Bool) × Bool => if o.2 then (1 : ℝ) else -1) :=
    (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else -1)).comp measurable_snd
  have hSetY : MeasurableSet {o : (X × Bool) × Bool | o.2=true} := measurableSet_eq_fun measurable_snd measurable_const
  have hSetD : MeasurableSet {o : (X × Bool) × Bool | o.1.2=true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const
  refine ⟨?_,?_,?_,measurable_const⟩
  · exact (((hSD.comp measurable_fst).mul (hX.comp (measurable_fst.comp measurable_fst))).mul
      (Measurable.ite hSetY hGo (measurable_const.sub hGo)))
  · exact hSD.mul (hX.comp measurable_fst)
  · exact Measurable.ite hSetD (hSY.mul ((hM true).comp (measurable_fst.comp measurable_fst))) measurable_const

/-- Assume [the positive ATE overlap constant below one half (`Assumptions.AteConstant c`)](hyp:hc); [overlap bounds for the anchor propensity and both outcome regressions (`Assumptions.AteAnchorOverlap (binaryPropensity p) (binaryArmMean p) c`)](hyp:hOverlap); [the positive lower and finite upper anchor covariate-density bounds (`Assumptions.AteAnchorMarginalBounds (binaryCovariateMass p) l u`)](hyp:hMarginal). Then [Original pointwise anchor overlap and marginal bounds give a uniform bound for both coordinates of both raw pairs](goal).

In notation: `(∀ (o : (X × Bool) × Bool), |(AteRawDirectionComponents.binaryPropensityDirection p).1 o| ≤ u) ∧ (∀ (z : X × Bool), |(AteRawDirectionComponents.binaryPropensityDirection p).2 z| ≤ u) ∧ (∀ (o : (X × Bool) × Bool), |(AteRawDirectionComponents.binaryTreatedMeanDirection p).1 o| ≤ u) ∧ ∀ (z : X × Bool), |(AteRawDirectionComponents.binaryTreatedMeanDirection p).2 z| ≤ u`. -/
lemma binary_directions_bounded {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (c l u : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity p) (binaryArmMean p) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass p) l u) :
    (∀ o, |(binaryPropensityDirection p).1 o| ≤ u) ∧
    (∀ z, |(binaryPropensityDirection p).2 z| ≤ u) ∧
    (∀ o, |(binaryTreatedMeanDirection p).1 o| ≤ u) ∧
    (∀ z, |(binaryTreatedMeanDirection p).2 z| ≤ u) := by
  have hX (x : X) : 0 ≤ binaryCovariateMass p x ∧ binaryCovariateMass p x ≤ u :=
    ⟨(lt_of_lt_of_le hMarginal.1 (hMarginal.2.2 x).1).le,(hMarginal.2.2 x).2⟩
  have hSign (d : Bool) : |if d then (1 : ℝ) else -1|=1 := by cases d <;> norm_num
  have hBern (x : X) (d y : Bool) : |if y then binaryArmMean p d x else 1-binaryArmMean p d x| ≤ 1 := by
    have h := hOverlap.2 d x
    have hG0 : 0 ≤ binaryArmMean p d x := hc.1.le.trans h.1
    have hG1 : binaryArmMean p d x ≤ 1 := by linarith [hc.1]
    cases y
    · rw [if_neg (by decide),abs_of_nonneg (by linarith : 0 ≤ 1-binaryArmMean p d x)]
      linarith
    · rw [if_pos rfl,abs_of_nonneg hG0]
      exact hG1
  refine ⟨?_,?_,?_,?_⟩
  · intro o
    change |(if o.1.2 then (1 : ℝ) else -1)*binaryCovariateMass p o.1.1*
      (if o.2 then binaryArmMean p o.1.2 o.1.1 else 1-binaryArmMean p o.1.2 o.1.1)| ≤ u
    rw [abs_mul,abs_mul,hSign,one_mul,abs_of_nonneg (hX o.1.1).1]
    exact (mul_le_mul (hX o.1.1).2 (hBern o.1.1 o.1.2 o.2) (abs_nonneg _) hMarginal.2.1.le).trans_eq (mul_one u)
  · intro z
    change |(if z.2 then (1 : ℝ) else -1)*binaryCovariateMass p z.1| ≤ u
    rw [abs_mul,hSign,one_mul,abs_of_nonneg (hX z.1).1]
    exact (hX z.1).2
  · intro o
    have hMass := AteApplicationComponents.binary_arm_mass_bounds p c l u hc.1 hOverlap hMarginal o.1.1 true
    by_cases hD : o.1.2=true
    · change |if o.1.2 then (if o.2 then (1 : ℝ) else -1)*binaryTreatmentMass p o.1.1 true else 0| ≤ u
      rw [if_pos hD,abs_mul,hSign,one_mul,abs_of_pos hMass.2.2]
      exact hMass.2.1.trans (hX o.1.1).2
    · change |if o.1.2 then (if o.2 then (1 : ℝ) else -1)*binaryTreatmentMass p o.1.1 true else 0| ≤ u
      rw [if_neg hD,abs_zero]
      exact hMarginal.2.1.le
  · intro z
    change |(0 : ℝ)| ≤ u
    simpa only [abs_zero] using hMarginal.2.1.le

/-- With [measurability of `d.1`](hyp:hG); [measurability of `d.2`](hyp:hK); [for almost every `o` under `μ`, the bound `|d.1 o| ≤ C`](hyp:hGB); [for almost every `z` under `ν`, the bound `|d.2 z| ≤ C`](hyp:hKB), [Measurable bounded densities define an actual finite direction under the explicit reference density gauges](goal). -/
lemma bounded_direction_finite_gauge {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) [IsFiniteMeasure μ] (ν : Measure Z) [IsFiniteMeasure ν]
    (d : RawDirection Z W) (hG : Measurable d.1) (hK : Measurable d.2)
    (C : ℝ) (hGB : ∀ᵐ o ∂μ, |d.1 o| ≤ C) (hKB : ∀ᵐ z ∂ν, |d.2 z| ≤ C) :
    FiniteRawDirection μ ν (ReferenceDirectionNormComponents.referenceDensityGauge μ)
      (ReferenceDirectionNormComponents.referenceDensityGauge ν) d := by
  have hGi : Integrable d.1 μ := (integrable_const C).mono' hG.aestronglyMeasurable
    (hGB.mono fun o ho => by simpa only [Real.norm_eq_abs] using ho)
  have hKi : Integrable d.2 ν := (integrable_const C).mono' hK.aestronglyMeasurable
    (hKB.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
  have hGF := ReferenceDirectionNormComponents.gauge_finite_of_density_bound μ d.1 hGi C hGB
  have hKF := ReferenceDirectionNormComponents.gauge_finite_of_density_bound ν d.2 hKi C hKB
  exact ⟨hG,hGi,hK,hKi,ENNReal.add_lt_top.mpr ⟨hGF,hKF⟩⟩

/-- With [measurability of `p`](hyp:hp); [the overlap constant lying strictly between zero and one half for `c`](hyp:hc); [pointwise bounds between c and 1-c for the propensity and both arm regressions for `(binaryPropensity p) (binaryArmMean p) c`](hyp:hOverlap); [positive lower and upper constants bounding the covariate density at every point for `(binaryCovariateMass p) l u`](hyp:hMarginal), [Both binary raw pairs have finite actual reference gauge norms under the original anchor bounds](goal). -/
lemma binary_directions_finite_gauge {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (p : (X × Bool) × Bool → ℝ) (hp : Measurable p) (c l u : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity p) (binaryArmMean p) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass p) l u) :
    let μ := (μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)
    let ν := μX.prod (Measure.count : Measure Bool)
    FiniteRawDirection μ ν (ReferenceDirectionNormComponents.referenceDensityGauge μ)
      (ReferenceDirectionNormComponents.referenceDensityGauge ν) (binaryPropensityDirection p) ∧
    FiniteRawDirection μ ν (ReferenceDirectionNormComponents.referenceDensityGauge μ)
      (ReferenceDirectionNormComponents.referenceDensityGauge ν) (binaryTreatedMeanDirection p) := by
  have hm := binary_directions_measurable p hp
  have hb := binary_directions_bounded p c l u hc hOverlap hMarginal
  exact ⟨bounded_direction_finite_gauge _ _ _ hm.1 hm.2.1 u (ae_of_all _ hb.1) (ae_of_all _ hb.2.1),
    bounded_direction_finite_gauge _ _ _ hm.2.2.1 hm.2.2.2 u (ae_of_all _ hb.2.2.1) (ae_of_all _ hb.2.2.2)⟩


/-- With [absolute integrability of `d.1` under `((μX.prod Measure.count).prod Measure.count)`](hyp:hGi); [absolute integrability of `d.2` under `(μX.prod Measure.count)`](hyp:hKi); [for every `(x : X) (b : Bool)`, the equality `d.1 ((x, b), false) + d.1 ((x, b), true) = d.2 (x, b)`](hyp:hProj); [for every `(x : X)`, the equality `d.2 (x, false) + d.2 (x, true) = 0`](hyp:hSum), [Finite outcome projection and target fiber centering imply zero total mass for both actual signed density measures](goal). -/
lemma binary_centered_of_fiber_sums {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (d : RawDirection (X × Bool) Bool)
    (hGi : Integrable d.1 ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)))
    (hKi : Integrable d.2 (μX.prod (Measure.count : Measure Bool)))
    (hProj : ∀ x b, d.1 ((x,b),false)+d.1 ((x,b),true)=d.2 (x,b))
    (hSum : ∀ x, d.2 (x,false)+d.2 (x,true)=0) :
    RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) d := by
  have hCount (f : Bool → ℝ) : (∫ b, f b ∂(Measure.count : Measure Bool))=f false+f true := by
    norm_num [integral_count,Fintype.univ_bool]
    ring
  have hK0 : (∫ z, d.2 z ∂μX.prod (Measure.count : Measure Bool))=0 := by
    rw [integral_prod _ hKi]
    calc
      _ = ∫ x, (0 : ℝ) ∂μX := integral_congr_ae (ae_of_all _ fun x => (hCount _).trans (hSum x))
      _ = 0 := by simp
  have hG0 : (∫ o, d.1 o ∂(μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))=0 := by
    rw [integral_prod _ hGi]
    calc
      _ = ∫ z, d.2 z ∂μX.prod (Measure.count : Measure Bool) :=
        integral_congr_ae (ae_of_all _ fun z => (hCount _).trans (hProj z.1 z.2))
      _ = 0 := hK0
  constructor
  · rw [withDensityᵥ_apply hGi MeasurableSet.univ,Measure.restrict_univ]
    exact hG0
  · rw [withDensityᵥ_apply hKi MeasurableSet.univ,Measure.restrict_univ]
    exact hK0

/-- Assume [absolute integrability (`Integrable d.1 ((μX.prod Measure.count).prod Measure.count)`)](hyp:hGi); [the pointwise identities or nonvanishing requirements `∀ (x : X) (b : Bool), d.1 ((x, b), false) + d.1 ((x, b), true) = d.2 (x, b)`](hyp:hProj). Then [Finite outcome projection identifies the actual signed training marginal with the supplied signed target density](goal).

In notation: `(((μX.prod Measure.count).prod Measure.count).withDensityᵥ d.1).map Prod.fst = (μX.prod Measure.count).withDensityᵥ d.2`. -/
lemma binary_marginal_of_fiber_sums {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (d : RawDirection (X × Bool) Bool)
    (hGi : Integrable d.1 ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)))
    (hProj : ∀ x b, d.1 ((x,b),false)+d.1 ((x,b),true)=d.2 (x,b)) :
    (((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)).withDensityᵥ d.1).map Prod.fst=
      (μX.prod (Measure.count : Measure Bool)).withDensityᵥ d.2 := by
  have hCount (f : Bool → ℝ) : (∫ b, f b ∂(Measure.count : Measure Bool))=f false+f true := by
    norm_num [integral_count,Fintype.univ_bool]
    ring
  rw [signed_density_marginal μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) d.1 hGi]
  congr 1
  funext z
  exact (hCount _).trans (hProj z.1 z.2)

/-- Assume [`d` has measurable integrable component densities and finite total signed-direction size for `μ ν (ReferenceDirectionNormComponents.referenceDensityGauge μ) (ReferenceDirectionNormComponents.referenceDensityGauge ν)`](hyp:hd); [`(μ.withDensityᵥ d.1) Set.univ` equals `0`](hyp:hG0); [`(ν.withDensityᵥ d.2) Set.univ` equals `0`](hyp:hK0). Then [A centered finite gauge direction supplies the original zero-mass and bounded-density part of a joint perturbation](goal). -/
lemma finite_gauge_direction_mass_density {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) [IsFiniteMeasure μ] (ν : Measure Z) [IsFiniteMeasure ν]
    (d : RawDirection Z W)
    (hd : FiniteRawDirection μ ν (ReferenceDirectionNormComponents.referenceDensityGauge μ)
      (ReferenceDirectionNormComponents.referenceDensityGauge ν) d)
    (hG0 : (μ.withDensityᵥ d.1) Set.univ=0) (hK0 : (ν.withDensityᵥ d.2) Set.univ=0) :
    Assumptions.JointDirectionMassAndDensity μ ν (μ.withDensityᵥ d.1) (ν.withDensityᵥ d.2) := by
  have hGF := (ENNReal.add_lt_top.mp hd.2.2.2.2).1
  have hKF := (ENNReal.add_lt_top.mp hd.2.2.2.2).2
  rw [ReferenceDirectionNormComponents.gauge_of_density μ d.1 hd.2.1] at hGF
  rw [ReferenceDirectionNormComponents.gauge_of_density ν d.2 hd.2.2.2.1] at hKF
  exact ⟨hG0,hK0,⟨d.1,hd.1,hd.2.1,rfl,hGF⟩,⟨d.2,hd.2.2.1,hd.2.2.2.1,rfl,hKF⟩⟩

/-- Assume [measurability of `p`](hyp:hp), and [the overlap constant strictly between zero and one half (`Assumptions.AteConstant c`)](hyp:hc), and [the anchor propensity and both outcome-arm means bounded between the overlap constant and its complement at every covariate (`Assumptions.AteAnchorOverlap (binaryPropensity p) (binaryArmMean p) c`)](hyp:hOverlap), and [positive pointwise lower and upper bounds for the anchor covariate density (`Assumptions.AteAnchorMarginalBounds (binaryCovariateMass p) l u`)](hyp:hMarginal). Then [Both proposed pairs are centered, have compatible signed marginals, and satisfy the original joint direction mass and density predicate](goal).

The conclusion in notation is `have μ := (μX.prod Measure.count).prod Measure.count; have ν := μX.prod Measure.count; have d := AteRawDirectionComponents.binaryPropensityDirection p; have e := AteRawDirectionComponents.binaryTreatedMeanDirection p; (RawCentered μX Measure.count Measure.count d ∧ (μ.withDensityᵥ d.1).map Prod.fst = ν.withDensityᵥ d.2 ∧ Assumptions.JointDirectionMassAndDensity μ ν (μ.withDensityᵥ d.1) (ν.withDensityᵥ d.2)) ∧ RawCentered μX Measure.count Measure.count e ∧ (μ.withDensityᵥ e.1).map Prod.fst = ν.withDensityᵥ e.2 ∧ Assumptions.JointDirectionMassAndDensity μ ν (μ.withDensityᵥ e.1) (ν.withDensityᵥ e.2)`. -/
lemma binary_directions_centered_and_coupled {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (p : (X × Bool) × Bool → ℝ) (hp : Measurable p) (c l u : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity p) (binaryArmMean p) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass p) l u) :
    let μ := (μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)
    let ν := μX.prod (Measure.count : Measure Bool)
    let d := binaryPropensityDirection p
    let e := binaryTreatedMeanDirection p
    (RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) d ∧
      (μ.withDensityᵥ d.1).map Prod.fst=ν.withDensityᵥ d.2 ∧
      Assumptions.JointDirectionMassAndDensity μ ν (μ.withDensityᵥ d.1) (ν.withDensityᵥ d.2)) ∧
    (RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) e ∧
      (μ.withDensityᵥ e.1).map Prod.fst=ν.withDensityᵥ e.2 ∧
      Assumptions.JointDirectionMassAndDensity μ ν (μ.withDensityᵥ e.1) (ν.withDensityᵥ e.2)) := by
  have hF := binary_directions_finite_gauge μX p hp c l u hc hOverlap hMarginal
  obtain ⟨hDp,hEp,hD0,hE0⟩ := binary_direction_projection_and_centering p
  have hDC := binary_centered_of_fiber_sums μX _ hF.1.2.1 hF.1.2.2.2.1 hDp hD0
  have hEC := binary_centered_of_fiber_sums μX _ hF.2.2.1 hF.2.2.2.2.1 hEp hE0
  exact ⟨⟨hDC,binary_marginal_of_fiber_sums μX _ hF.1.2.1 hDp,
    finite_gauge_direction_mass_density _ _ _ hF.1 hDC.1 hDC.2⟩,
    ⟨hEC,binary_marginal_of_fiber_sums μX _ hF.2.2.1 hEp,
    finite_gauge_direction_mass_density _ _ _ hF.2 hEC.1 hEC.2⟩⟩


/-- Assume [integrability expressed by `Integrable d.1 ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hGi), and [integrability expressed by `Integrable d.2 (μX.prod (Measure.count : Measure Bool))`](hyp:hKi), and [the quantified identities and implications `∀ x b, d.1 ((x,b),false)+d.1 ((x,b),true)=d.2 (x,b)`](hyp:hProj), and [the quantified identities and implications `∀ x, d.2 (x,false)+d.2 (x,true)=0`](hyp:hSum), and [measurability of `ψ`](hyp:hψ), and [the quantified bounds and implications `∀ x, |ψ x| ≤ 1`](hyp:hBound). Then [Every bounded measurable covariate modulation preserves centering when the raw fiber identities hold](goal).

The conclusion in notation is `RawCentered μX Measure.count Measure.count (modulateRaw ψ d)`. -/
lemma binary_modulated_centered_of_fiber_sums {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (d : RawDirection (X × Bool) Bool)
    (hGi : Integrable d.1 ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)))
    (hKi : Integrable d.2 (μX.prod (Measure.count : Measure Bool)))
    (hProj : ∀ x b, d.1 ((x,b),false)+d.1 ((x,b),true)=d.2 (x,b))
    (hSum : ∀ x, d.2 (x,false)+d.2 (x,true)=0)
    (ψ : X → ℝ) (hψ : Measurable ψ) (hBound : ∀ x, |ψ x| ≤ 1) :
    RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (modulateRaw ψ d) := by
  have hInt := modulated_no_shift_integrable μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
    d.1 d.2 hGi hKi ψ hψ 1 hBound
  apply binary_centered_of_fiber_sums μX (modulateRaw ψ d) hInt.1 hInt.2
  · intro x b
    change ψ x*d.1 ((x,b),false)+ψ x*d.1 ((x,b),true)=ψ x*d.2 (x,b)
    rw [← mul_add,hProj]
  · intro x
    change ψ x*d.2 (x,false)+ψ x*d.2 (x,true)=0
    rw [← mul_add,hSum,mul_zero]

/-- Assume [the pointwise identities or nonvanishing requirements `∀ (x : X) (d : Bool), binaryTreatmentMass p x d ≠ 0`](hyp:hM); [the pointwise identities or nonvanishing requirements `∀ (x : X) (d : Bool), binaryTreatmentMass (Definitions.affineDensity p (AteRawDirectionComponents.binaryPropensityDirection p).1 t) x d ≠ 0`](hyp:hMt). Then [The literal regression remains unchanged along the propensity pair whenever baseline and perturbed arm masses are nonzero](goal).

In notation: `rawGamma binaryGammaSlice (Definitions.affineDensity p (AteRawDirectionComponents.binaryPropensityDirection p).1 t) (Definitions.affineDensity q (AteRawDirectionComponents.binaryPropensityDirection p).2 t) = rawGamma binaryGammaSlice p q`. -/
lemma propensity_gamma_invariance {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (t : ℝ)
    (hM : ∀ x d, binaryTreatmentMass p x d ≠ 0)
    (hMt : ∀ x d, binaryTreatmentMass (Definitions.affineDensity p (binaryPropensityDirection p).1 t) x d ≠ 0) :
    rawGamma binaryGammaSlice (Definitions.affineDensity p (binaryPropensityDirection p).1 t)
      (Definitions.affineDensity q (binaryPropensityDirection p).2 t)=rawGamma binaryGammaSlice p q := by
  rw [AteApplicationComponents.binary_rawGamma_curve]
  funext z
  let n := p (z,true)
  let m := binaryTreatmentMass p z.1 z.2
  let b := (binaryPropensityDirection p).2 z
  have hP := (binary_direction_projection_and_centering p).1 z.1 z.2
  have hEq : binaryTreatmentMass (Definitions.affineDensity p (binaryPropensityDirection p).1 t) z.1 z.2=m+t*b := by
    calc
      _ = m+t*((binaryPropensityDirection p).1 (z,false)+(binaryPropensityDirection p).1 (z,true)) := by
        dsimp only [binaryTreatmentMass,Definitions.affineDensity,m]
        ring
      _ = m+t*b := by rw [hP]
  have hm : m ≠ 0 := hM z.1 z.2
  have hmt : m+t*b ≠ 0 := by simpa only [hEq] using hMt z.1 z.2
  rw [hP]
  change (n+t*(b*(n/m)))/(m+t*b)=n/m
  field_simp [hm,hmt]

/-- Assume [the pointwise nonvanishing `∀ x d, binaryTreatmentMass p x d ≠ 0`](hyp:hM). Then [The literal treated-arm regression shifts linearly along the mean pair while the control regression stays fixed](goal).

The conclusion in notation is `rawGamma binaryGammaSlice (Definitions.affineDensity p (AteRawDirectionComponents.binaryTreatedMeanDirection p).1 t) (Definitions.affineDensity q (AteRawDirectionComponents.binaryTreatedMeanDirection p).2 t) = fun z => rawGamma binaryGammaSlice p q z + t * if z.2 = true then 1 else 0`. -/
lemma treated_mean_gamma_curve {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (t : ℝ)
    (hM : ∀ x d, binaryTreatmentMass p x d ≠ 0) :
    rawGamma binaryGammaSlice (Definitions.affineDensity p (binaryTreatedMeanDirection p).1 t)
      (Definitions.affineDensity q (binaryTreatedMeanDirection p).2 t)=
      (fun z => rawGamma binaryGammaSlice p q z+t*(if z.2 then (1 : ℝ) else 0)) := by
  rw [AteApplicationComponents.binary_rawGamma_curve]
  funext z
  have hP : (binaryTreatedMeanDirection p).1 (z,false)+(binaryTreatedMeanDirection p).1 (z,true)=0 :=
    (binary_direction_projection_and_centering p).2.1 z.1 z.2
  rw [hP,mul_zero,add_zero]
  rcases z with ⟨x,d⟩
  cases d
  · change (p ((x,false),true)+t*0)/(binaryTreatmentMass p x false)=
      p ((x,false),true)/(binaryTreatmentMass p x false)+t*0
    simp
  · change (p ((x,true),true)+t*(1*binaryTreatmentMass p x true))/(binaryTreatmentMass p x true)=
      p ((x,true),true)/(binaryTreatmentMass p x true)+t*1
    simp only [one_mul,mul_one]
    field_simp [hM x true]

/-- [The original q-ignored auxiliary map is exactly invariant along the treated-mean raw direction for every real time](goal). -/
lemma treated_mean_alpha_invariance {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (t : ℝ) :
    rawAlpha binaryAlphaSlice (Definitions.affineDensity p (binaryTreatedMeanDirection p).1 t)
      (Definitions.affineDensity q (binaryTreatedMeanDirection p).2 t)=rawAlpha binaryAlphaSlice p q := by
  have hMass (x : X) (d : Bool) :
      (binaryTreatedMeanDirection p).1 ((x,d),false)+(binaryTreatedMeanDirection p).1 ((x,d),true)=0 :=
    (binary_direction_projection_and_centering p).2.1 x d
  rw [AteApplicationComponents.binary_rawAlpha_affine_curve]
  funext z
  simp only [hMass,mul_zero,add_zero,zero_add,rawAlpha,Definitions.selectedAlpha,binaryAlphaSlice]

/-- Assume [`binaryTreatmentMass p x true` differs from `0`](hyp:hM). Then [Computes the explicit mixed integrand of the proposed pair at a nonzero treated-arm mass without asserting statistical feasibility](goal). -/
lemma binary_direction_mixed_integrand_value {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (x : X)
    (hM : binaryTreatmentMass p x true ≠ 0) :
    AteTargetHessianComponents.binaryTargetMixedIntegrand p q (binaryPropensityDirection p) (binaryTreatedMeanDirection p) x=
      -(q (x,false)+q (x,true))*binaryCovariateMass p x/binaryTreatmentMass p x true := by
  have hm : p ((x,true),false)+p ((x,true),true) ≠ 0 := hM
  simp [AteTargetHessianComponents.binaryTargetMixedIntegrand,binaryPropensityDirection,binaryTreatedMeanDirection,binaryTreatmentMass]
  try field_simp [hm]
  ring

/-- With [for every `(x : X) (d : Bool)`, nonvanishing of `binaryTreatmentMass p x d`](hyp:hM), [Computes the literal slice first derivative along the treated-mean pair as the supplied target covariate mass](goal). -/
lemma treated_mean_slice_first_value {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (x : X)
    (hM : ∀ x d, binaryTreatmentMass p x d ≠ 0) :
    sliceTargetFirst AteTargetSliceComponents.binaryTargetSlice p q (binaryTreatedMeanDirection p) x=q (x,false)+q (x,true) := by
  have hCurve (t : ℝ) : AteTargetSliceComponents.binaryTargetSlice x
      (Definitions.ConditionalDensitySlices (Definitions.affineDensity p (binaryTreatedMeanDirection p).1 t)
        (Definitions.affineDensity q (binaryTreatedMeanDirection p).2 t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.affineDensity p (binaryTreatedMeanDirection p).1 t)
        (Definitions.affineDensity q (binaryTreatedMeanDirection p).2 t) x).2 =
      AteTargetSliceComponents.binaryTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
        (Definitions.ConditionalDensitySlices p q x).2+t*(q (x,false)+q (x,true)) := by
    change ((Definitions.affineDensity q (binaryTreatedMeanDirection p).2 t) (x,false)+
        (Definitions.affineDensity q (binaryTreatedMeanDirection p).2 t) (x,true))*
      (rawGamma binaryGammaSlice (Definitions.affineDensity p (binaryTreatedMeanDirection p).1 t)
          (Definitions.affineDensity q (binaryTreatedMeanDirection p).2 t) (x,true)-
        rawGamma binaryGammaSlice (Definitions.affineDensity p (binaryTreatedMeanDirection p).1 t)
          (Definitions.affineDensity q (binaryTreatedMeanDirection p).2 t) (x,false)) =
      (q (x,false)+q (x,true))*(rawGamma binaryGammaSlice p q (x,true)-rawGamma binaryGammaSlice p q (x,false))+
        t*(q (x,false)+q (x,true))
    rw [treated_mean_gamma_curve p q t hM]
    simp [Definitions.affineDensity,binaryTreatedMeanDirection]
    ring
  unfold sliceTargetFirst
  simp_rw [hCurve]
  exact ((hasDerivAt_mul_const (q (x,false)+q (x,true))).const_add
    (AteTargetSliceComponents.binaryTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
      (Definitions.ConditionalDensitySlices p q x).2)).deriv



/-- [The explicit binary mixed integrand is symmetric in its two raw directions, including at zero denominator values](goal). -/
lemma binary_target_mixed_integrand_symmetry {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d e : RawDirection (X × Bool) Bool) :
    AteTargetHessianComponents.binaryTargetMixedIntegrand p q d e=
      AteTargetHessianComponents.binaryTargetMixedIntegrand p q e d := by
  funext x
  dsimp only [AteTargetHessianComponents.binaryTargetMixedIntegrand]
  ring

end Papers.GeneralFunctional.AteRawDirectionComponents
