module
public import Papers.GeneralFunctional.Helpers.ExampleTargets
public import Papers.GeneralFunctional.Helpers.EQDModel
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.ApplicationDensityComponents
/-- With [`p` representing the density of `P` relative to `μ`](hyp:hp), [Every actual represented density agrees almost everywhere with the real Radon-Nikodym density](goal). -/
lemma density_rn_toReal_ae {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (P : ProbabilityMeasure E) (p : E → ℝ)
    (hp : RepresentsDensity μ P p) :
    (fun x => ((P : Measure E).rnDeriv μ x).toReal) =ᵐ[μ] p := by
  have hr : (P : Measure E).rnDeriv μ =ᵐ[μ] fun x => ENNReal.ofReal (p x) := by
    rw [← hp.2.2]
    exact Measure.rnDeriv_withDensity μ hp.1.ennreal_ofReal
  filter_upwards [hr, hp.2.1] with x hx hn
  rw [hx, ENNReal.toReal_ofReal hn]

/-- With [`p` representing the density of `P` relative to `μ`](hyp:hp), [The actual density selector agrees with any represented density in both its regular-choice and RN fallback branches](goal). -/
lemma application_density_ae {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (regular : (E → ℝ) → Prop)
    (P : ProbabilityMeasure E) (p : E → ℝ) (hp : RepresentsDensity μ P p) :
    applicationDensity μ regular P =ᵐ[μ] p := by
  classical
  by_cases hex : ∃ q : E → ℝ, RepresentsDensity μ P q ∧ regular q
  · rw [applicationDensity, dif_pos hex]
    exact (density_rn_toReal_ae μ P _ (Classical.choose_spec hex).1).symm.trans
      (density_rn_toReal_ae μ P p hp)
  · rw [applicationDensity, dif_neg hex]
    exact density_rn_toReal_ae μ P p hp

/-- [The actual chosen or fallback density is measurable for every regularity predicate](goal). -/
lemma application_density_measurable {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (regular : (E → ℝ) → Prop) (P : ProbabilityMeasure E) :
    Measurable (applicationDensity μ regular P) := by
  classical
  by_cases hex : ∃ q : E → ℝ, RepresentsDensity μ P q ∧ regular q
  · rw [applicationDensity, dif_pos hex]
    exact (Classical.choose_spec hex).1.1
  · rw [applicationDensity, dif_neg hex]
    exact (Measure.measurable_rnDeriv _ _).ennreal_toReal
/-- Assume [almost-everywhere equality `p =ᵐ[(μX.prod ν).prod Measure.count] q`](hyp:hpq). Then [Product density equality gives interval-AE regression equality on almost every parameter slice, including both Boolean responses](goal).

In notation: `∀ᵐ (x : X) ∂μX, continuousRegression p x =ᵐ[ν] continuousRegression q x`. -/
lemma continuous_regression_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (ν : Measure ℝ) [SFinite ν]
    (p q : (X × ℝ) × Bool → ℝ)
    (hpq : p =ᵐ[(μX.prod ν).prod (Measure.count : Measure Bool)] q) :
    ∀ᵐ x ∂μX, continuousRegression p x =ᵐ[ν] continuousRegression q x := by
  have hs : ∀ᵐ z ∂μX.prod ν, ∀ y : Bool, p (z, y) = q (z, y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hpq] with z hz
    exact Measure.ae_count_iff.mp hz
  have hr : (fun z : X × ℝ => continuousRegression p z.1 z.2) =ᵐ[μX.prod ν]
      (fun z => continuousRegression q z.1 z.2) := by
    filter_upwards [hs] with z hz
    unfold continuousRegression
    rw [hz true, hz false]
  exact Measure.ae_ae_of_ae_prod hr

/-- Assume [almost-everywhere equality `f =ᵐ[intervalReference] g`](hyp:h), and [membership or inclusion `y ∈ Set.Icc (0 : ℝ) 1`](hyp:hy). Then [Interval-almost-everywhere equality preserves the integral from zero to the specified endpoint](goal).

The conclusion in notation is `∫ (t : ℝ) in 0..y, f t = ∫ (t : ℝ) in 0..y, g t`. -/
lemma interval_integral_eq_of_interval_ae {f g : ℝ → ℝ} (h : f =ᵐ[intervalReference] g)
    (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..y, f t) = ∫ t in (0 : ℝ)..y, g t := by
  have hh : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 → f t = g t :=
    (ae_restrict_iff' measurableSet_Icc).mp h
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hh] with t ht
  intro htin
  have hm : t ∈ Set.Ioc (0 : ℝ) y := by simpa only [Set.uIoc_of_le hy.1] using htin
  exact ht ⟨hm.1.le, hm.2.trans hy.2⟩

/-- With [almost-everywhere equality of `(fun y => p (z, y))` and `fun y => p' (z, y)` under `intervalReference`](hyp:h), [The exact identity `eqdQuantileRaw p q z = eqdQuantileRaw p' q z` holds](goal). -/
lemma eqd_quantile_eq_of_section_ae {X : Type*} [MeasurableSpace X]
    (p p' : (X × ℝ) × ℝ → ℝ) (z : X × ℝ) (q : ℝ)
    (h : (fun y => p (z, y)) =ᵐ[intervalReference] (fun y => p' (z, y))) :
    eqdQuantileRaw p q z = eqdQuantileRaw p' q z := by
  have hm : eqdMarginal p z = eqdMarginal p' z :=
    interval_integral_eq_of_interval_ae h 1 (by constructor <;> norm_num)
  have heq : (fun y => if y < 0 then (0 : ℝ) else if 1 < y then 1 else
      (∫ v in (0 : ℝ)..y, p (z, v)) / eqdMarginal p z) =
      (fun y => if y < 0 then (0 : ℝ) else if 1 < y then 1 else
      (∫ v in (0 : ℝ)..y, p' (z, v)) / eqdMarginal p' z) := by
    funext y
    by_cases hy0 : y < 0
    · simp only [hy0, ↓reduceIte]
    · by_cases hy1 : 1 < y
      · simp only [hy1, ↓reduceIte]
      · simp only [hy0, hy1, ↓reduceIte, hm,
          interval_integral_eq_of_interval_ae h y ⟨le_of_not_gt hy0, le_of_not_gt hy1⟩]
  exact congrArg (fun F : ℝ → ℝ => StatLean.HypothesisTesting.quantile F q) heq

/-- Assume [the numerical bounds `0 < q ∧ q < 1`](hyp:hq). Then [The quantile of the capped cumulative function lies in the closed unit interval](goal).

In notation: `StatLean.HypothesisTesting.quantile (fun y => if y < 0 then 0 else if 1 < y then 1 else F y) q ∈ Set.Icc 0 1`. -/
lemma extended_quantile_mem (F : ℝ → ℝ) (q : ℝ) (hq : 0 < q ∧ q < 1) :
    StatLean.HypothesisTesting.quantile (fun y => if y < 0 then 0 else if 1 < y then 1 else F y) q ∈ Set.Icc (0 : ℝ) 1 := by
  let S : Set ℝ := {y | q ≤ if y < 0 then 0 else if 1 < y then 1 else F y}
  have h2 : (2 : ℝ) ∈ S := by
    change q ≤ if (2 : ℝ) < 0 then 0 else if 1 < (2 : ℝ) then 1 else F 2
    norm_num
    exact hq.2.le
  have hnonempty : S.Nonempty := ⟨2, h2⟩
  have hlow (y : ℝ) (hy : y ∈ S) : 0 ≤ y := by
    by_contra hn
    have hy0 : y < 0 := lt_of_not_ge hn
    change q ≤ if y < 0 then 0 else if 1 < y then 1 else F y at hy
    simp only [hy0, ↓reduceIte] at hy
    linarith [hq.1]
  have hbdd : BddBelow S := ⟨0, hlow⟩
  change sInf S ∈ Set.Icc (0 : ℝ) 1
  refine ⟨le_csInf hnonempty hlow, ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  apply csInf_le hbdd
  change q ≤ if 1 + ε < (0 : ℝ) then 0 else if 1 < (1 + ε : ℝ) then 1 else F (1 + ε)
  rw [if_neg (by linarith), if_pos (by linarith)]
  exact hq.2.le

/-- Assume [`q` is positive and `q` is strictly less than `1`](hyp:hq). Then [The raw conditional quantile lies in the closed unit interval](goal). -/
lemma eqd_quantile_mem {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × ℝ → ℝ) (z : X × ℝ) (q : ℝ) (hq : 0 < q ∧ q < 1) :
    eqdQuantileRaw p q z ∈ Set.Icc (0 : ℝ) 1 :=
  extended_quantile_mem _ q hq
/-- Assume [almost-everywhere equality `p =ᵐ[(μX.prod intervalReference).prod intervalReference] p'`](hyp:heq). Then [Almost-everywhere equality of the joint densities implies almost-everywhere equality of their outcome-integrated marginals](goal).

In notation: `eqdMarginal p =ᵐ[μX.prod intervalReference] eqdMarginal p'`. -/
lemma eqd_marginal_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p p' : (X × ℝ) × ℝ → ℝ)
    (heq : p =ᵐ[(μX.prod intervalReference).prod intervalReference] p') :
    eqdMarginal p =ᵐ[μX.prod intervalReference] eqdMarginal p' := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  filter_upwards [Measure.ae_ae_of_ae_prod heq] with z hz
  exact interval_integral_eq_of_interval_ae hz 1 (by constructor <;> norm_num)

/-- Assume [almost-everywhere equality `p =ᵐ[(μX.prod intervalReference).prod intervalReference] p'`](hyp:heq). Then [Almost-everywhere equal joint density presentations have almost-everywhere equal raw conditional quantiles](goal).

The conclusion in notation is `eqdQuantileRaw p q =ᵐ[μX.prod intervalReference] eqdQuantileRaw p' q`. -/
lemma eqd_quantile_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p p' : (X × ℝ) × ℝ → ℝ) (q : ℝ)
    (heq : p =ᵐ[(μX.prod intervalReference).prod intervalReference] p') :
    eqdQuantileRaw p q =ᵐ[μX.prod intervalReference] eqdQuantileRaw p' q := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  filter_upwards [Measure.ae_ae_of_ae_prod heq] with z hz
  exact eqd_quantile_eq_of_section_ae p p' z q hz

/-- Assume [continuity of every outcome section on the closed unit interval (`EqdContinuousSections p`)](hyp:hc), and [continuity of every outcome section on the closed unit interval (`EqdContinuousSections p'`)](hyp:hc'), and [almost-everywhere equality `p =ᵐ[(μX.prod intervalReference).prod intervalReference] p'`](hyp:heq). Then [Continuous outcome sections of almost-everywhere equal densities agree at every outcome in the closed unit interval on almost every covariate-dose section](goal).

The conclusion in notation is `∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, ∀ y ∈ Set.Icc 0 1, p (z, y) = p' (z, y)`. -/
lemma continuous_sections_ae_pointwise {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p p' : (X × ℝ) × ℝ → ℝ)
    (hc : EqdContinuousSections p) (hc' : EqdContinuousSections p')
    (heq : p =ᵐ[(μX.prod intervalReference).prod intervalReference] p') :
    ∀ᵐ z ∂μX.prod intervalReference, ∀ y ∈ Set.Icc (0 : ℝ) 1, p (z, y) = p' (z, y) := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  filter_upwards [Measure.ae_ae_of_ae_prod heq] with z hz
  exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hz (hc z) (hc' z)

/-- Assume [`q` is positive and `q` is strictly less than `1`](hyp:hq); [every outcome section of `p` is continuous on the closed unit interval](hyp:hc); [every outcome section of `p'` is continuous on the closed unit interval](hyp:hc'); [`p` equals `p'` almost everywhere under `(μX.prod intervalReference).prod intervalReference`](hyp:heq). Then [The two raw densities evaluated at their respective conditional quantiles agree almost everywhere under the covariate-dose reference](goal). -/
lemma eqd_denominator_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p p' : (X × ℝ) × ℝ → ℝ) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hc : EqdContinuousSections p) (hc' : EqdContinuousSections p')
    (heq : p =ᵐ[(μX.prod intervalReference).prod intervalReference] p') :
    (fun z => p (z, eqdQuantileRaw p q z)) =ᵐ[μX.prod intervalReference]
      (fun z => p' (z, eqdQuantileRaw p' q z)) := by
  filter_upwards [eqd_quantile_ae μX p p' q heq, continuous_sections_ae_pointwise μX p p' hc hc' heq] with z hγ hp
  rw [hγ]
  exact hp _ (eqd_quantile_mem p' z q hq)

/-- Assume [`p` represents the density of `P` relative to `μ`](hyp:hp). Then [Both selected and fallback densities represent the same law as every supplied represented density](goal). -/
lemma application_density_represents {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (regular : (E → ℝ) → Prop)
    (P : ProbabilityMeasure E) (p : E → ℝ) (hp : RepresentsDensity μ P p) :
    RepresentsDensity μ P (applicationDensity μ regular P) := by
  have heq := application_density_ae μ regular P p hp
  refine ⟨application_density_measurable μ regular P, ?_, ?_⟩
  · filter_upwards [heq,hp.2.1] with o ho hn
    rw [ho]
    exact hn
  · exact (withDensity_congr_ae (heq.mono fun _ h => congrArg ENNReal.ofReal h)).trans hp.2.2
end Papers.GeneralFunctional.ApplicationDensityComponents
