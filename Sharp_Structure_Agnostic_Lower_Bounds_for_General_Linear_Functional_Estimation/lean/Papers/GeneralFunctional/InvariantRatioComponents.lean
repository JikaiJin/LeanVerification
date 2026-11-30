module
public import Papers.GeneralFunctional.Helpers.InvariantModel
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
public import Papers.GeneralFunctional.EqdFeasibilityComponents
public import Papers.GeneralFunctional.Case1FeasibilityComponents
public section

section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.InvariantMomentDirectionDraft
open InvariantSelectionComponents

/-- Assume [measurability of `p`](hyp:hp), and [measurability of `F`](hyp:hF). Then [Every raw conditional moment is globally measurable from the supplied measurable density and moment function, including the original zero-denominator default](goal).

The conclusion in notation is `Measurable (conditionalRawMoment μW p F)`. -/
lemma conditional_raw_moment_measurable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μW : Measure W) [SFinite μW] (p F : Z × W → ℝ) (hp : Measurable p) (hF : Measurable F) :
    Measurable (conditionalRawMoment μW p F) := by
  have hN : Measurable (fun z => ∫ w,F (z,w)*p (z,w) ∂μW) :=
    (hF.mul hp).stronglyMeasurable.integral_prod_right'.measurable
  have hD : Measurable (marginalDensity μW p) := hp.stronglyMeasurable.integral_prod_right'.measurable
  exact hN.div hD

/-- Assume [measurability (`Measurable p`)](hyp:hp); [measurability (`Measurable F0`)](hyp:hF0); [measurability (`Measurable F1`)](hyp:hF1). Then [The canonical ratio from the same anchor density is globally measurable without assuming global measurability of the original law-level nuisance](goal).

In notation: `Measurable fun z => conditionalRawMoment μW p F0 z / conditionalRawMoment μW p F1 z`. -/
lemma canonical_ratio_measurable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μW : Measure W) [SFinite μW] (p F0 F1 : Z × W → ℝ)
    (hp : Measurable p) (hF0 : Measurable F0) (hF1 : Measurable F1) :
    Measurable (fun z => conditionalRawMoment μW p F0 z/conditionalRawMoment μW p F1 z) :=
  (conditional_raw_moment_measurable μW p F0 hp hF0).div
    (conditional_raw_moment_measurable μW p F1 hp hF1)

/-- Assume [`F0` is measurable](hyp:hF0); [`F1` is measurable](hyp:hF1); [for every `o`, `|F0 o|` is at most `C` and `|F1 o|` is at most `C`](hyp:hFBound); [`β` is measurable](hyp:hβ); [`(Definitions.Nondegenerate μW 3)` is nonempty](hyp:hND). Then [The original nondegenerate outcome family gives one normalized measurable direction with zero mass and ratio moment and a null zero set on every outcome row](goal). -/
lemma exists_normalized_ratio_moment_direction {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μW : Measure W) [IsProbabilityMeasure μW]
    (F0 F1 : Z × W → ℝ) (hF0 : Measurable F0) (hF1 : Measurable F1)
    (C : ℝ) (hFBound : ∀ o,|F0 o| ≤ C ∧ |F1 o| ≤ C)
    (β : Z → ℝ) (hβ : Measurable β) (hND : Nonempty (Definitions.Nondegenerate μW 3)) :
    ∃ h : Z × W → ℝ,Measurable h ∧ (∀ o,|h o| ≤ 1) ∧
      (∀ z,(∫ w,h (z,w) ∂μW)=0) ∧
      (∀ z,(∫ w,(F0 (z,w)-β z*F1 (z,w))*h (z,w) ∂μW)=0) ∧
      ∀ z,μW {w | h (z,w)=0}=0 := by
  classical
  obtain ⟨hND⟩ := hND
  obtain ⟨φ,hφ,hZero⟩ := hND.family
  let F : Z → W → ℝ := fun z w => F0 (z,w)-β z*F1 (z,w)
  have hFM : Measurable (Function.uncurry F) := hF0.sub ((hβ.comp measurable_fst).mul hF1)
  have hφInt (i : Fin 3) : Integrable (φ i) μW := by
    obtain ⟨B,hB⟩ := (hφ i).2
    apply Integrable.of_bound (hφ i).1.aestronglyMeasurable B
    exact ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using hB w
  have hFInt (z : Z) (i : Fin 3) : Integrable (fun w => F z w*φ i w) μW := by
    obtain ⟨B,hB⟩ := (hφ i).2
    have hMeas : Measurable (fun w => F z w*φ i w) :=
      (hFM.comp (measurable_const.prodMk measurable_id)).mul (hφ i).1
    apply Integrable.of_bound hMeas.aestronglyMeasurable ((|C|+|β z| *|C|)*|B|)
    apply ae_of_all
    intro w
    have h0 : |F0 (z,w)| ≤ |C| := (hFBound (z,w)).1.trans (le_abs_self C)
    have h1 : |F1 (z,w)| ≤ |C| := (hFBound (z,w)).2.trans (le_abs_self C)
    have hF : |F z w| ≤ |C|+|β z| *|C| := by
      have hAbs : |F0 (z,w)-β z*F1 (z,w)| ≤ |F0 (z,w)|+|β z*F1 (z,w)| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (F0 (z,w)) (β z*F1 (z,w))
      apply hAbs.trans
      exact add_le_add h0 (by rw [abs_mul];exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hF ((hB w).trans (le_abs_self B)) (abs_nonneg _) (by positivity)
  let u : Z → Vec3 := fun _ i => ∫ w,φ i w ∂μW
  let v : Z → Vec3 := fun z i => ∫ w,F z w*φ i w ∂μW
  have hu : Measurable u := measurable_pi_lambda _ fun _ => measurable_const
  have hv : Measurable v := measurable_pi_lambda _ fun i =>
    (hFM.mul ((hφ i).1.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨g,hg,D,hD,hGBound,hMass,hMoment,hGZero⟩ :=
    InvariantMomentComponents.exists_bounded_moment_annihilator μW φ F u v hu hv
      (fun i => (hφ i).1) hφInt (fun i => (hφ i).2) hFInt (fun _ _ => rfl) (fun _ _ => rfl) hZero
  let h : Z × W → ℝ := fun o => g o/D
  refine ⟨h,hg.div_const D,?_,?_,?_,?_⟩
  · intro o
    change |g o/D| ≤ 1
    rw [abs_div,abs_of_pos hD]
    exact (div_le_one hD).mpr (hGBound o)
  · intro z
    change (∫ w,g (z,w)/D ∂μW)=0
    rw [integral_div,hMass z,zero_div]
  · intro z
    have hEq : (fun w => (F0 (z,w)-β z*F1 (z,w))*h (z,w))=(fun w => (F z w*g (z,w))/D) := by
      funext w
      exact (mul_div_assoc (F z w) (g (z,w)) D).symm
    rw [hEq,integral_div,hMoment z,zero_div]
  · intro z
    have hSet : {w | h (z,w)=0}={w | g (z,w)=0} := by
      ext w
      simp only [mem_ofPred_eq,h,div_eq_zero_iff,hD.ne',or_false]
    rw [hSet]
    exact hGZero z

end Papers.GeneralFunctional.InvariantMomentDirectionDraft
namespace Papers.GeneralFunctional.InvariantMomentDirectionDraft

/-- With [measurability of `p`](hyp:hp); [measurability of `F0`](hyp:hF0); [measurability of `F1`](hyp:hF1); [for every `(o : Z × W)`, the bound `|F0 o| ≤ C` and the bound `|F1 o| ≤ C`](hyp:hFBound); [existence of an element of `(Definitions.Nondegenerate μW 3)`](hyp:hND), [The same anchor density and original bounded moment functions supply a canonical-ratio direction, retaining actual raw defaults and all outcome rows](goal). -/
lemma exists_canonical_ratio_moment_direction {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μW : Measure W) [IsProbabilityMeasure μW] (p F0 F1 : Z × W → ℝ)
    (hp : Measurable p) (hF0 : Measurable F0) (hF1 : Measurable F1)
    (C : ℝ) (hFBound : ∀ o,|F0 o| ≤ C ∧ |F1 o| ≤ C)
    (hND : Nonempty (Definitions.Nondegenerate μW 3)) :
    let β := fun z => conditionalRawMoment μW p F0 z/conditionalRawMoment μW p F1 z
    ∃ h : Z × W → ℝ,Measurable h ∧ (∀ o,|h o| ≤ 1) ∧
      (∀ z,(∫ w,h (z,w) ∂μW)=0) ∧
      (∀ z,(∫ w,(F0 (z,w)-β z*F1 (z,w))*h (z,w) ∂μW)=0) ∧
      ∀ z,μW {w | h (z,w)=0}=0 := by
  dsimp only
  exact exists_normalized_ratio_moment_direction μW F0 F1 hF0 hF1 C hFBound _
    (canonical_ratio_measurable μW p F0 F1 hp hF0 hF1) hND

/-- Assume [a fixed bounded measurable numerator and denominator moment pair representing the auxiliary on the exact feasible no-shift model, with a common denominator margin and auxiliary bound (`Assumptions.InvariantRatioRepresentation μ1 μ2 μW M p q model α F0 F1`)](hyp:hRatio); [membership `(P, Q) ∈ model`](hyp:hPQ); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μ1.prod μ2).prod μW) P (p P)`)](hyp:hp). Then [The canonical ratio of conditional raw moments equals the actual law-level nuisance almost everywhere under the candidate training marginal.](goal).

In notation: `(fun z => conditionalRawMoment μW (p P) F0 z / conditionalRawMoment μW (p P) F1 z) =ᵐ[↑(trainingMarginal P)] α P Q`. -/
lemma original_ratio_anchor_version_ae {Z1 Z2 W : Type*}
    [MeasurableSpace Z1] [MeasurableSpace Z2] [MeasurableSpace W]
    (μ1 : Measure Z1) (μ2 : Measure Z2) (μW : Measure W)
    (M : Set (Z2 × W → ℝ))
    (p : ProbabilityMeasure ((Z1 × Z2) × W) → (Z1 × Z2) × W → ℝ)
    (q : ProbabilityMeasure (Z1 × Z2) → Z1 × Z2 → ℝ)
    (model : Set (ProbabilityMeasure ((Z1 × Z2) × W) × ProbabilityMeasure (Z1 × Z2)))
    (α : ProbabilityMeasure ((Z1 × Z2) × W) → ProbabilityMeasure (Z1 × Z2) → Z1 × Z2 → ℝ)
    (F0 F1 : (Z1 × Z2) × W → ℝ)
    (hRatio : Assumptions.InvariantRatioRepresentation μ1 μ2 μW M p q model α F0 F1)
    (P : ProbabilityMeasure ((Z1 × Z2) × W)) (Q : ProbabilityMeasure (Z1 × Z2))
    (hPQ : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ1.prod μ2).prod μW) P (p P)) :
    (fun z => conditionalRawMoment μW (p P) F0 z/conditionalRawMoment μW (p P) F1 z)=ᵐ[(trainingMarginal P : Measure (Z1 × Z2))]
      α P Q := by
  obtain ⟨_hModel,_hF0M,_hF1M,_hF0L,_hF1L,_hBound,_A,_δ,_hδ,hAll⟩ := hRatio
  filter_upwards [hAll (P,Q) hPQ (p P) hp] with z hz
  exact hz.2.2.symm

/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ1 μ2 μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hAnchor), and [the no-shift feasible model and a common pair of bounded measurable square-integrable numerator and denominator functions representing the auxiliary, with a uniform nonzero conditional denominator and uniform auxiliary bound (`Assumptions.InvariantRatioRepresentation μ1 μ2 μW M p q model α F0 F1`)](hyp:hRatio), and [outcome nondegeneracy and a positive common radius realizing every measurable uniformly bounded conditionally centered perturbation at the fixed training marginal (`Assumptions.InvariantInteriorNondegeneracy (μ1.prod μ2) μW model Phat (p Phat) ct`)](hyp:hInterior). Then [There is one globally measurable conditional direction bounded by one, with zero outcome integral on every covariate-dose fibre and a null zero set on every such fibre, whose pairing with numerator minus anchor auxiliary times denominator is zero on almost every fibre under the actual anchor marginal](goal).

Original ratio and interior inputs construct a normalized globally measurable conditional direction whose mass vanishes on every row and whose original nuisance moment vanishes actual-marginal almost everywhere.

The conclusion in notation is `∃ h, Measurable h ∧ (∀ (o : (Z1 × Z2) × W), |h o| ≤ 1) ∧ (∀ (z : Z1 × Z2), ∫ (w : W), h (z, w) ∂μW = 0) ∧ (∀ (z : Z1 × Z2), μW {w | h (z, w) = 0} = 0) ∧ ∀ᵐ (z : Z1 × Z2) ∂↑(trainingMarginal Phat), ∫ (w : W), (F0 (z, w) - α Phat (trainingMarginal Phat) z * F1 (z, w)) * h (z, w) ∂μW = 0`. -/
lemma original_anchor_conditional_moment_direction {Z1 Z2 W : Type*}
    [MeasurableSpace Z1] [MeasurableSpace Z2] [MeasurableSpace W]
    (μ1 : Measure Z1) (μ2 : Measure Z2) (μW : Measure W) [IsProbabilityMeasure μW]
    (M : Set (Z2 × W → ℝ))
    (p : ProbabilityMeasure ((Z1 × Z2) × W) → (Z1 × Z2) × W → ℝ)
    (q : ProbabilityMeasure (Z1 × Z2) → Z1 × Z2 → ℝ)
    (model : Set (ProbabilityMeasure ((Z1 × Z2) × W) × ProbabilityMeasure (Z1 × Z2)))
    (Phat : ProbabilityMeasure ((Z1 × Z2) × W))
    (α : ProbabilityMeasure ((Z1 × Z2) × W) → ProbabilityMeasure (Z1 × Z2) → Z1 × Z2 → ℝ)
    (F0 F1 : (Z1 × Z2) × W → ℝ) (ct : ℝ)
    (hAnchor : Assumptions.AdmissiblePresentation μ1 μ2 μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (hRatio : Assumptions.InvariantRatioRepresentation μ1 μ2 μW M p q model α F0 F1)
    (hInterior : Assumptions.InvariantInteriorNondegeneracy (μ1.prod μ2) μW model Phat (p Phat) ct) :
    ∃ h : (Z1 × Z2) × W → ℝ,Measurable h ∧ (∀ o,|h o| ≤ 1) ∧
      (∀ z,(∫ w,h (z,w) ∂μW)=0) ∧ (∀ z,μW {w | h (z,w)=0}=0) ∧
      ∀ᵐ z ∂(trainingMarginal Phat : Measure (Z1 × Z2)),
        (∫ w,(F0 (z,w)-α Phat (trainingMarginal Phat) z*F1 (z,w))*h (z,w) ∂μW)=0 := by
  have hRatioCopy := hRatio
  obtain ⟨_hModel,hF0M,hF1M,_hF0L,_hF1L,⟨C,hBound⟩,_A,_δ,_hδ,_hAll⟩ := hRatioCopy
  obtain ⟨h,hh,hB,hMass,hMoment,hZeros⟩ := exists_canonical_ratio_moment_direction μW (p Phat) F0 F1
    hAnchor.2.1.1 hF0M hF1M C hBound hInterior.1
  have hBeta := original_ratio_anchor_version_ae μ1 μ2 μW M p q model α F0 F1 hRatio Phat (trainingMarginal Phat) hAnchor.1 hAnchor.2.1
  refine ⟨h,hh,hB,hMass,hZeros,?_⟩
  filter_upwards [hBeta] with z hz
  rw [← hz]
  exact hMoment z

end Papers.GeneralFunctional.InvariantMomentDirectionDraft
namespace Papers.GeneralFunctional.InvariantMomentDirectionDraft

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μZ.prod μW) P p`)](hyp:hp); [measurability (`Measurable h`)](hyp:hh); [the quantified bounds `∀ (o : Z × W), |h o| ≤ 1`](hyp:hBound); [the pointwise identities or nonvanishing requirements `∀ (z : Z), ∫ (w : W), h (z, w) ∂μW = 0`](hyp:hMass); [the pointwise identities or nonvanishing requirements `∀ (z : Z), μW {w | h (z, w) = 0} = 0`](hyp:hZeroSet); [the quantified bounds `∀ (z : Z), |marginalDensity μW p z| ≤ C`](hyp:hMarginalBound). Then [Weighting the normalized conditional direction by the actual anchor marginal gives a nonzero integrable finite-density signed training direction with exactly zero signed target marginal](goal).

In notation: `have g := fun o => marginalDensity μW p o.1 * h o; Measurable g ∧ Integrable g (μZ.prod μW) ∧ ∫ (o : Z × W), g o ∂μZ.prod μW = 0 ∧ eLpNorm g ⊤ (μZ.prod μW) < ⊤ ∧ ((μZ.prod μW).withDensityᵥ g).map Prod.fst = 0 ∧ (μZ.prod μW).withDensityᵥ g ≠ 0`. -/
lemma marginal_weighted_joint_direction_data {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [IsProbabilityMeasure μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p)
    (h : Z × W → ℝ) (hh : Measurable h) (hBound : ∀ o,|h o| ≤ 1)
    (hMass : ∀ z,(∫ w,h (z,w) ∂μW)=0) (hZeroSet : ∀ z,μW {w | h (z,w)=0}=0)
    (C : ℝ) (hMarginalBound : ∀ z,|marginalDensity μW p z| ≤ C) :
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
    apply ae_of_all
    intro o
    change |m o.1*h o| ≤ C
    calc
      |m o.1*h o| = |m o.1| *|h o| := abs_mul _ _
      _ ≤ |m o.1| *1 := mul_le_mul_of_nonneg_left (hBound o) (abs_nonneg _)
      _ ≤ C := by simpa only [mul_one] using hMarginalBound o.1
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

end Papers.GeneralFunctional.InvariantMomentDirectionDraft
namespace Papers.GeneralFunctional.InvariantMomentDirectionDraft

/-- Assume [`pR` represents the density of `R` relative to `ν`](hyp:hSelected); [`(fun o => p0 o+t*g o)` represents the density of `R` relative to `ν`](hyp:hRaw); [for every `o`, `|g o|` is at most `C`](hyp:hBound). Then [An actual affine density endpoint has finite selected-density distance whenever its direction is bounded; no global bound on the anchor density is required](goal). -/
lemma selected_affine_density_distance_finite {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SigmaFinite ν] (R : ProbabilityMeasure Ω)
    (p0 pR g : Ω → ℝ) (t C : ℝ)
    (hSelected : RepresentsDensity ν R pR)
    (hRaw : RepresentsDensity ν R (fun o => p0 o+t*g o)) (hBound : ∀ o,|g o| ≤ C) :
    densityDistance ν pR p0 < ⊤ := by
  have hAE : pR=ᵐ[ν] (fun o => p0 o+t*g o) :=
    (ApplicationDensityComponents.density_rn_toReal_ae ν R pR hSelected).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae ν R _ hRaw)
  apply lt_of_le_of_lt (b := ENNReal.ofReal (|t| *C)) ?_ ENNReal.ofReal_lt_top
  change eLpNorm (fun o => pR o-p0 o) ⊤ ν ≤ _
  apply EqdFeasibilityComponents.infty_bound_of_ae_abs
  filter_upwards [hAE] with o ho
  rw [ho]
  have hEq : p0 o+t*g o-p0 o=t*g o := by ring
  rw [hEq,abs_mul]
  exact mul_le_mul_of_nonneg_left (hBound o) (abs_nonneg t)

/-- With [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μ1 μ2 μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hAnchor); [the model being exactly the feasible no-shift model, fixed measurable L2 numerator and denominator integrands with a common finite pointwise bound, and a ratio identity holding almost everywhere at every certified model density with a common positive denominator margin and auxiliary bound](hyp:hRatio); [the outcome reference being a probability measure and the raw anchor marginal-density expression having one finite absolute bound at every covariate](hyp:hMarginal); [an order-three outcome nondegeneracy object and positive ct, with every measurable zero-outcome-integral conditional direction bounded by one yielding represented model laws throughout the full closed time interval and preserving the anchor covariate marginal](hyp:hInterior), [A measurable conditional function h exists with absolute value at most one, zero outcome integral and null zero set on every covariate fibre. Multiplying h by the actual anchor marginal density gives a nonzero jointly feasible signed training direction H with zero target marginal, and its nuisance residual moment vanishes almost everywhere under the actual anchor marginal](goal).

Original anchor, ratio, marginal, and interior inputs give an actual nonzero jointly feasible signed direction with zero target marginal and the original nuisance moment under the actual marginal. -/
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
    (hMarginal : Assumptions.InvariantAnchorMarginal μW (p Phat))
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
  have hGBound (o : (Z1 × Z2) × W) : |g o| ≤ C := by
    change |marginalDensity μW (p Phat) o.1*h o| ≤ C
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_left (hBound o) (abs_nonneg _)).trans (by simpa only [mul_one] using hMBound o.1))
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

end Papers.GeneralFunctional.InvariantMomentDirectionDraft

end

section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.InvariantMomentDirectionDraft

/-- Assume [`f` is integrable under `μ`](hyp:hf); [`h` is integrable under `μ`](hyp:hh); [`(fun w => F w*f w)` is integrable under `μ`](hyp:hFf); [`(fun w => F w*h w)` is integrable under `μ`](hyp:hFh); [`(∫ w,h w ∂μ)` equals `0`](hyp:hMass); [`(∫ w,f w ∂μ)` differs from `0`](hyp:hm). Then [Centered conditional perturbations change each normalized moment affinely, with its original marginal denominator preserved exactly](goal). -/
lemma affine_normalized_row_moment {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (f h F : W → ℝ) (t : ℝ)
    (hf : Integrable f μ) (hh : Integrable h μ)
    (hFf : Integrable (fun w => F w*f w) μ) (hFh : Integrable (fun w => F w*h w) μ)
    (hMass : (∫ w,h w ∂μ)=0) (hm : (∫ w,f w ∂μ) ≠ 0) :
    (∫ w,F w*(f w+t*(∫ u,f u ∂μ)*h w) ∂μ)/(∫ w,f w+t*(∫ u,f u ∂μ)*h w ∂μ)=
      (∫ w,F w*f w ∂μ)/(∫ w,f w ∂μ)+t*(∫ w,F w*h w ∂μ) := by
  let m := ∫ w,f w ∂μ
  have hDen : (∫ w,f w+t*m*h w ∂μ)=m := by
    rw [integral_add hf (hh.const_mul (t*m)),integral_const_mul,hMass,mul_zero,add_zero]
  have hNum : (∫ w,F w*(f w+t*m*h w) ∂μ)=(∫ w,F w*f w ∂μ)+(t*m)*(∫ w,F w*h w ∂μ) := by
    have hFun : (fun w => F w*(f w+t*m*h w))=(fun w => F w*f w+(t*m)*(F w*h w)) := by
      funext w
      ring
    rw [hFun,integral_add hFf (hFh.const_mul (t*m)),integral_const_mul]
  change (∫ w,F w*(f w+t*m*h w) ∂μ)/(∫ w,f w+t*m*h w ∂μ)=_
  rw [hDen,hNum]
  change ((∫ w,F w*f w ∂μ)+(t*m)*(∫ w,F w*h w ∂μ))/m=(∫ w,F w*f w ∂μ)/m+t*(∫ w,F w*h w ∂μ)
  have hTerm (B : ℝ) : (t*m*B)/m=t*B := by
    calc
      (t*m*B)/m=(t*B*m)/m := by congr 1;ring
      _=t*B := mul_div_cancel_right₀ _ (show m ≠ 0 from hm)
  rw [add_div,hTerm]

/-- Assume [integrability expressed by `Integrable (fun w => F0 w*h w) μ`](hyp:h0), and [integrability expressed by `Integrable (fun w => F1 w*h w) μ`](hyp:h1), and [the identity `(∫ w,(F0 w-a*F1 w)*h w ∂μ)=0`](hyp:hMoment). Then [The original annihilated ratio moment gives the exact linear relation between its two moment-direction coefficients](goal).

The conclusion in notation is `∫ (w : W), F0 w * h w ∂μ = a * ∫ (w : W), F1 w * h w ∂μ`. -/
lemma ratio_direction_moment_eq {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (F0 F1 h : W → ℝ) (a : ℝ)
    (h0 : Integrable (fun w => F0 w*h w) μ) (h1 : Integrable (fun w => F1 w*h w) μ)
    (hMoment : (∫ w,(F0 w-a*F1 w)*h w ∂μ)=0) :
    (∫ w,F0 w*h w ∂μ)=a*(∫ w,F1 w*h w ∂μ) := by
  have hFun : (fun w => (F0 w-a*F1 w)*h w)=(fun w => F0 w*h w-a*(F1 w*h w)) := by
    funext w
    ring
  rw [hFun,integral_sub h0 (h1.const_mul a),integral_const_mul] at hMoment
  exact sub_eq_zero.mp hMoment

/-- With [`p` representing the density of `P` relative to `(μZ.prod μW)`](hyp:hp), [The actual anchor marginal sees only integrable outcome rows of every represented joint density; no every-row integrability premise is introduced](goal). -/
lemma represented_rows_integrable_actual_marginal {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z),Integrable (fun w => p (z,w)) μW := by
  have hPI := DensityPresentationComponents.represented_density_integrable (μZ.prod μW) P p hp
  have hMarg := GeneralUpperBiasComponents.marginal_represents μZ μW P p hp
  have hAC : (trainingMarginal P : Measure Z) ≪ μZ := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact hAC.ae_le hPI.prod_right_ae

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ν P p`)](hyp:hp); [absolute integrability (`Integrable g ν`)](hyp:hg); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ν R fun o => p o + t * g o`)](hyp:hR). Then [The original totalized signed-path law equals any actual probability endpoint represented by the same integrable affine density](goal).

In notation: `signedPathLaw P (ν.withDensityᵥ g) t = R`. -/
lemma signed_path_law_eq_of_affine_representation {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (P R : ProbabilityMeasure Ω) (p g : Ω → ℝ) (t : ℝ)
    (hp : RepresentsDensity ν P p) (hg : Integrable g ν)
    (hR : RepresentsDensity ν R (fun o => p o+t*g o)) :
    signedPathLaw P (ν.withDensityᵥ g) t=R := by
  have hPI := DensityPresentationComponents.represented_density_integrable ν P p hp
  have hSigned : (R : Measure Ω).toSignedMeasure=(P : Measure Ω).toSignedMeasure+t • ν.withDensityᵥ g := by
    rw [← DensityPresentationComponents.represented_density_signed ν R _ hR]
    change ν.withDensityᵥ (p+t • g)=(P : Measure Ω).toSignedMeasure+t • ν.withDensityᵥ g
    rw [withDensityᵥ_add hPI (hg.smul t),withDensityᵥ_smul,DensityPresentationComponents.represented_density_signed ν P p hp]
  apply Case1FeasibilityComponents.probability_eq_of_signed
  exact (signedPathLaw_realizes P (ν.withDensityᵥ g) t ⟨R,hSigned⟩).trans hSigned.symm

end Papers.GeneralFunctional.InvariantMomentDirectionDraft
namespace Papers.GeneralFunctional.InvariantMomentDirectionDraft

/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ1 μ2 μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hAnchor), and [the no-shift feasible model and a common pair of bounded measurable square-integrable numerator and denominator functions representing the auxiliary, with a uniform nonzero conditional denominator and uniform auxiliary bound (`Assumptions.InvariantRatioRepresentation μ1 μ2 μW M p q model α F0 F1`)](hyp:hRatio), and [measurability of `h`](hyp:hh), and [the quantified bounds and implications `∀ o,|h o| ≤ 1`](hyp:hBound), and [the quantified identities and implications `∀ z,(∫ w,h (z,w) ∂μW)=0`](hyp:hMass), and [the almost-everywhere identities `∀ᵐ z ∂(trainingMarginal Phat : Measure (Z1 × Z2)), (∫ w,(F0 (z,w)-α Phat (trainingMarginal Phat) z*F1 (z,w))*h (z,w) ∂μW)=0`](hyp:hMoment), and [membership or inclusion `(R,trainingMarginal Phat) ∈ model`](hyp:hModelR), and [the identity `trainingMarginal R=trainingMarginal Phat`](hyp:hMarg), and [the density representation `RepresentsDensity ((μ1.prod μ2).prod μW) R (fun o => p Phat o+t*marginalDensity μW (p Phat) o.1*h o)`](hyp:hRaw). Then [The actual auxiliary at the endpoint law and fixed anchor marginal equals the anchor auxiliary almost everywhere under that same actual marginal](goal).

Every actual endpoint of the constructed centered conditional path has the same original ratio nuisance under the preserved actual anchor marginal.

The conclusion in notation is `α R (trainingMarginal Phat) =ᵐ[↑(trainingMarginal Phat)] α Phat (trainingMarginal Phat)`. -/
lemma actual_endpoint_ratio_invariant {Z1 Z2 W : Type*}
    [MeasurableSpace Z1] [MeasurableSpace Z2] [MeasurableSpace W]
    (μ1 : Measure Z1) (μ2 : Measure Z2) (μW : Measure W) [SigmaFinite μ1] [SigmaFinite μ2] [IsProbabilityMeasure μW]
    (M : Set (Z2 × W → ℝ))
    (p : ProbabilityMeasure ((Z1 × Z2) × W) → (Z1 × Z2) × W → ℝ)
    (q : ProbabilityMeasure (Z1 × Z2) → Z1 × Z2 → ℝ)
    (model : Set (ProbabilityMeasure ((Z1 × Z2) × W) × ProbabilityMeasure (Z1 × Z2)))
    (Phat : ProbabilityMeasure ((Z1 × Z2) × W))
    (α : ProbabilityMeasure ((Z1 × Z2) × W) → ProbabilityMeasure (Z1 × Z2) → Z1 × Z2 → ℝ)
    (F0 F1 : (Z1 × Z2) × W → ℝ)
    (hAnchor : Assumptions.AdmissiblePresentation μ1 μ2 μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat)))
    (hRatio : Assumptions.InvariantRatioRepresentation μ1 μ2 μW M p q model α F0 F1)
    (h : (Z1 × Z2) × W → ℝ) (hh : Measurable h) (hBound : ∀ o,|h o| ≤ 1)
    (hMass : ∀ z,(∫ w,h (z,w) ∂μW)=0)
    (hMoment : ∀ᵐ z ∂(trainingMarginal Phat : Measure (Z1 × Z2)),
      (∫ w,(F0 (z,w)-α Phat (trainingMarginal Phat) z*F1 (z,w))*h (z,w) ∂μW)=0)
    (t : ℝ) (R : ProbabilityMeasure ((Z1 × Z2) × W))
    (hModelR : (R,trainingMarginal Phat) ∈ model) (hMarg : trainingMarginal R=trainingMarginal Phat)
    (hRaw : RepresentsDensity ((μ1.prod μ2).prod μW) R
      (fun o => p Phat o+t*marginalDensity μW (p Phat) o.1*h o)) :
    α R (trainingMarginal Phat)=ᵐ[(trainingMarginal Phat : Measure (Z1 × Z2))]
      α Phat (trainingMarginal Phat) := by
  obtain ⟨_hModel,hF0M,hF1M,_hF0L,_hF1L,⟨C,hFBound⟩,_A,δ,hδ,hAll⟩ := hRatio
  have hBase := hAll (Phat,trainingMarginal Phat) hAnchor.1 (p Phat) hAnchor.2.1
  have hNew := hAll (R,trainingMarginal Phat) hModelR _ hRaw
  rw [hMarg] at hNew
  have hRows := represented_rows_integrable_actual_marginal (μ1.prod μ2) μW Phat (p Phat) hAnchor.2.1
  filter_upwards [hBase,hNew,hRows,hMoment] with z hBaseZ hNewZ hpRow hMom
  have hF0Row : Measurable (fun w => F0 (z,w)) := hF0M.comp (measurable_const.prodMk measurable_id)
  have hF1Row : Measurable (fun w => F1 (z,w)) := hF1M.comp (measurable_const.prodMk measurable_id)
  have hF0Bound : ∀ᵐ w ∂μW,‖F0 (z,w)‖ ≤ C := ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using (hFBound (z,w)).1
  have hF1Bound : ∀ᵐ w ∂μW,‖F1 (z,w)‖ ≤ C := ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using (hFBound (z,w)).2
  have hHRow : Integrable (fun w => h (z,w)) μW := by
    apply Integrable.of_bound (hh.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    exact ae_of_all _ fun w => by
      change ‖h (z,w)‖ ≤ 1
      simpa only [Real.norm_eq_abs] using hBound (z,w)
  have h0p := hpRow.bdd_mul hF0Row.aestronglyMeasurable hF0Bound
  have h1p := hpRow.bdd_mul hF1Row.aestronglyMeasurable hF1Bound
  have h0h := hHRow.bdd_mul hF0Row.aestronglyMeasurable hF0Bound
  have h1h := hHRow.bdd_mul hF1Row.aestronglyMeasurable hF1Bound
  have hb : conditionalRawMoment μW (p Phat) F1 z ≠ 0 := by
    intro hZero
    have hLower := hBaseZ.1
    rw [hZero,abs_zero] at hLower
    linarith
  have hm : marginalDensity μW (p Phat) z ≠ 0 := by
    intro hZero
    apply hb
    unfold conditionalRawMoment
    rw [hZero,div_zero]
  have hC0 : conditionalRawMoment μW (fun o => p Phat o+t*marginalDensity μW (p Phat) o.1*h o) F0 z=
      conditionalRawMoment μW (p Phat) F0 z+t*(∫ w,F0 (z,w)*h (z,w) ∂μW) := by
    exact affine_normalized_row_moment μW _ _ _ t hpRow hHRow h0p h0h (hMass z) hm
  have hC1 : conditionalRawMoment μW (fun o => p Phat o+t*marginalDensity μW (p Phat) o.1*h o) F1 z=
      conditionalRawMoment μW (p Phat) F1 z+t*(∫ w,F1 (z,w)*h (z,w) ∂μW) := by
    exact affine_normalized_row_moment μW _ _ _ t hpRow hHRow h1p h1h (hMass z) hm
  have hBaseEq : conditionalRawMoment μW (p Phat) F0 z=
      α Phat (trainingMarginal Phat) z*conditionalRawMoment μW (p Phat) F1 z :=
    (div_eq_iff hb).mp hBaseZ.2.2.symm
  have hDirEq := ratio_direction_moment_eq μW (fun w => F0 (z,w)) (fun w => F1 (z,w)) (fun w => h (z,w))
    (α Phat (trainingMarginal Phat) z) h0h h1h hMom
  have hNewDen : conditionalRawMoment μW (fun o => p Phat o+t*marginalDensity μW (p Phat) o.1*h o) F1 z ≠ 0 := by
    intro hZero
    have hLower := hNewZ.1
    rw [hZero,abs_zero] at hLower
    linarith
  rw [hC1] at hNewDen
  rw [hNewZ.2.2,hC0,hC1]
  exact InvariantMomentComponents.affine_ratio_eq _ _ _ _ _ _ hBaseEq hDirEq hNewDen

end Papers.GeneralFunctional.InvariantMomentDirectionDraft
namespace Papers.GeneralFunctional.InvariantMomentDirectionDraft

/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ1 μ2 μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hAnchor), and [the no-shift feasible model and a common pair of bounded measurable square-integrable numerator and denominator functions representing the auxiliary, with a uniform nonzero conditional denominator and uniform auxiliary bound (`Assumptions.InvariantRatioRepresentation μ1 μ2 μW M p q model α F0 F1`)](hyp:hRatio), and [a probability outcome reference and a uniformly bounded anchor marginal density (`Assumptions.InvariantAnchorMarginal μW (p Phat)`)](hyp:hMarginal), and [outcome nondegeneracy and a positive common radius realizing every measurable uniformly bounded conditionally centered perturbation at the fixed training marginal (`Assumptions.InvariantInteriorNondegeneracy (μ1.prod μ2) μW model Phat (p Phat) ct`)](hyp:hInterior). Then [There is a nonzero jointly feasible signed training direction with zero marginal and one positive two-sided time cap such that, at every allowed time, the original nuisance equals its anchor value almost everywhere under the actual anchor training marginal.](goal).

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
    (hMarginal : Assumptions.InvariantAnchorMarginal μW (p Phat))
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

end Papers.GeneralFunctional.InvariantMomentDirectionDraft
namespace Papers.GeneralFunctional.InvariantMomentDirectionDraft

/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hanchor), and [the no-shift feasible model and a common pair of bounded measurable square-integrable numerator and denominator functions representing the auxiliary, with a uniform nonzero conditional denominator and uniform auxiliary bound (`Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model α F₀ F₁`)](hyp:hratio), and [a probability outcome reference and a uniformly bounded anchor marginal density (`Assumptions.InvariantAnchorMarginal μW (p Phat)`)](hyp:hmarginal), and [a positive uniform lower bound on squared L2 approximation error of the numerator function by affine combinations of the denominator function (`Assumptions.InvariantNonAffineRatio μW F₀ F₁ c`)](hyp:hnonaffine), and [outcome nondegeneracy and a positive common radius realizing every measurable uniformly bounded conditionally centered perturbation at the fixed training marginal (`Assumptions.InvariantInteriorNondegeneracy (μ₁.prod μ₂) μW model Phat (p Phat) ct`)](hyp:hinterior), and [absolute continuity `(μ₁.prod μ₂) ≪ (trainingMarginal Phat : Measure (Z₁ × Z₂))`](hyp:hSupport). Then [The exact original ratio-proposition output follows with the missing reference absolute continuity stated explicitly; its reference-support premise is explicit](goal).

The conclusion in notation is `(∃ H₀, H₀ ≠ 0 ∧ Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat (trainingMarginal Phat) H₀ (VectorMeasure.map H₀ Prod.fst) ∧ ∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → α (signedPathLaw Phat H₀ t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map H₀ Prod.fst) t) =ᵐ[μ₁.prod μ₂] α Phat (trainingMarginal Phat)) ∧ (Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model γ F₀ F₁ → ∃ G₀, G₀ ≠ 0 ∧ Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat (trainingMarginal Phat) G₀ (VectorMeasure.map G₀ Prod.fst) ∧ ∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → γ (signedPathLaw Phat G₀ t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map G₀ Prod.fst) t) =ᵐ[μ₁.prod μ₂] γ Phat (trainingMarginal Phat))`. -/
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
    (hmarginal : Assumptions.InvariantAnchorMarginal μW (p Phat))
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

end Papers.GeneralFunctional.InvariantMomentDirectionDraft

end

namespace Papers.GeneralFunctional.InvariantMomentDirectionDraft
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Assume [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hanchor); [existence of valid anchor density representations with a common positive lower bound and finite upper bound almost everywhere (`Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat (trainingMarginal Phat) (p Phat) (q (trainingMarginal Phat))`)](hyp:hDensity); [a fixed bounded measurable numerator and denominator moment pair representing the auxiliary on the exact feasible no-shift model, with a common denominator margin and auxiliary bound (`Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model α F₀ F₁`)](hyp:hratio); [normalization of the outcome reference and a global finite bound for the raw anchor marginal (`Assumptions.InvariantAnchorMarginal μW (p Phat)`)](hyp:hmarginal); [the nonaffine ratio condition for the invariant auxiliary (`Assumptions.InvariantNonAffineRatio μW F₀ F₁ c`)](hyp:hnonaffine); [the interior nondegeneracy of the invariant auxiliary ratio (`Assumptions.InvariantInteriorNondegeneracy (μ₁.prod μ₂) μW model Phat (p Phat) ct`)](hyp:hinterior). Then [The standing bounded-density assumption supplies the missing reference support and the entire original ratio-invariance conclusion](goal).

In notation: `(∃ H₀, H₀ ≠ 0 ∧ Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat (trainingMarginal Phat) H₀ (VectorMeasure.map H₀ Prod.fst) ∧ ∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → α (signedPathLaw Phat H₀ t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map H₀ Prod.fst) t) =ᵐ[μ₁.prod μ₂] α Phat (trainingMarginal Phat)) ∧ (Assumptions.InvariantRatioRepresentation μ₁ μ₂ μW M p q model γ F₀ F₁ → ∃ G₀, G₀ ≠ 0 ∧ Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat (trainingMarginal Phat) G₀ (VectorMeasure.map G₀ Prod.fst) ∧ ∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → γ (signedPathLaw Phat G₀ t) (signedPathLaw (trainingMarginal Phat) (VectorMeasure.map G₀ Prod.fst) t) =ᵐ[μ₁.prod μ₂] γ Phat (trainingMarginal Phat))`. -/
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
    (hmarginal : Assumptions.InvariantAnchorMarginal μW (p Phat))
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
  obtain ⟨b0,_b1,_hP,hQ,hb0,_hb01,_hBP,hBQ⟩ := hDensity
  have hSupport : (μ₁.prod μ₂) ≪ (trainingMarginal Phat : Measure (Z₁ × Z₂)) := by
    rw [← hQ.2.2]
    apply withDensity_absolutelyContinuous' hQ.1.ennreal_ofReal.aemeasurable
    filter_upwards [hBQ] with z hz
    exact (ENNReal.ofReal_pos.mpr (hb0.trans_le hz.1)).ne'
  exact MainAsmpSuffCond_of_reference_absolute_continuity μ₁ μ₂ μW M p q model Phat α γ F₀ F₁ c ct
    hanchor hratio hmarginal hnonaffine hinterior hSupport
end Papers.GeneralFunctional.InvariantMomentDirectionDraft
