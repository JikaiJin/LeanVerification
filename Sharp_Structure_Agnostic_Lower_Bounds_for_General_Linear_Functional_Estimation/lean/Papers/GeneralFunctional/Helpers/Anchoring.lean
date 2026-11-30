module

public import Papers.GeneralFunctional.Helpers.MeasureModel
public import Papers.GeneralFunctional.Helpers.Risk
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Transport from an anchor neighborhood to fitted nuisances

The density ratio and both accuracy bounds refer to the actual training
marginals. Both minimax risks use the same measurable estimators and the
same independent product experiment. Source: lemma anchoring.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.GeneralFunctional

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

namespace Assumptions

-- @node: ass:anchoring-density-ratio
/-- For a [full model](hyp:model), a [candidate subclass](hyp:subclass), an [anchor training law](hyp:Phat), and a [ratio bound](hyp:B), [the anchor density-ratio premise](goal) requires subclass inclusion, B at least one, and absolute continuity of each candidate covariate marginal with respect to the anchor marginal. Its Radon–Nikodym density must be at most ENNReal.ofReal B almost everywhere under that same anchor marginal. -/
-- @realizes \gP_1(specified subclass of the full feasible law model)
-- @realizes B(fixed uniform marginal density-ratio bound)
def AnchoringDensityRatio
    (model subclass : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (Phat : ProbabilityMeasure (Z × W)) (B : ℝ) : Prop :=
  subclass ⊆ model ∧ 1 ≤ B ∧ ∀ PQ ∈ subclass,
    (trainingMarginal PQ.1 : Measure Z) ≪ (trainingMarginal Phat : Measure Z) ∧
    ∀ᵐ z ∂(trainingMarginal Phat : Measure Z),
      (trainingMarginal PQ.1 : Measure Z).rnDeriv (trainingMarginal Phat : Measure Z) z ≤
        ENNReal.ofReal B

/-- For a [law-pair model](hyp:model), [regression](hyp:γ) and [auxiliary](hyp:α) nuisance maps, and an [anchor training](hyp:Phat) and [target](hyp:Qhat) law, fix [regression](hyp:γhat) and [auxiliary](hyp:αhat) fits. Given [regression](hyp:εγ) and [auxiliary](hyp:εα) nonnegative radii and a [ratio parameter](hyp:B), [anchor accuracy](goal) requires the anchor pair to lie in the model and each fitted error to be at most its radius divided by 2 sqrt(B). Both errors use the anchor training marginal. The premise B at least one belongs to the separate density-ratio condition. -/
def AnchoringAccuracy
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (Phat : ProbabilityMeasure (Z × W)) (Qhat : ProbabilityMeasure Z)
    (γhat αhat : Z → ℝ) (εγ εα : ℝ≥0) (B : ℝ) : Prop :=
  (Phat, Qhat) ∈ model ∧
    l2Error (trainingMarginal Phat : Measure Z) γhat (γ Phat) ≤
      ENNReal.ofReal ((εγ : ℝ) / (2 * Real.sqrt B)) ∧
    l2Error (trainingMarginal Phat : Measure Z) αhat (α Phat Qhat) ≤
      ENNReal.ofReal ((εα : ℝ) / (2 * Real.sqrt B))

end Assumptions

namespace AnchoringComponents

/-- For two finite [candidate](hyp:μ) and [reference](hyp:ν) measures and a [real bound](hyp:B), suppose [μ is absolutely continuous with respect to ν](hyp:hAC) and [its Radon–Nikodym density is at most ENNReal.ofReal B almost everywhere under ν](hyp:hB). [The candidate measure is at most ENNReal.ofReal B times the reference measure](goal). The measure inequality holds on every measurable set. -/
lemma rn_bound_measure {Z : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B : ℝ) (hAC : μ ≪ ν) (hB : ∀ᵐ z ∂ν, μ.rnDeriv ν z ≤ ENNReal.ofReal B) :
    μ ≤ ENNReal.ofReal B • ν := by
  rw [← Measure.withDensity_rnDeriv_eq μ ν hAC,← withDensity_const]
  exact withDensity_mono hB
/-- For [candidate](hyp:μ) and [reference](hyp:ν) measures, let a [ratio parameter](hyp:B) satisfy [B at least one](hyp:hB) and [measure domination by ENNReal.ofReal B times ν](hyp:hμ). For a [function](hyp:f) and a [nonnegative radius](hyp:ε), [an L2 seminorm under ν at most ε / (2 sqrt(B))](hyp:h) implies [an L2 seminorm under μ at most ε / 2](goal). The statement is an extended-seminorm inequality and needs no separately asserted function measurability. -/
lemma transport_half {Z : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) (B : ℝ) (hB : 1 ≤ B) (hμ : μ ≤ ENNReal.ofReal B • ν)
    (f : Z → ℝ) (ε : ℝ≥0)
    (h : eLpNorm f 2 ν ≤ ENNReal.ofReal ((ε : ℝ)/(2*Real.sqrt B))) :
    eLpNorm f 2 μ ≤ (ε : ℝ≥0∞)/2 := by
  have hs : 0 < Real.sqrt B := Real.sqrt_pos.2 (by linarith)
  have hnorm := eLpNorm_le_of_measure_le_smul (f := f) (p := 2) hμ
  have hc : (ENNReal.ofReal B)^((1/(2 : ℝ≥0∞)).toReal) = ENNReal.ofReal (Real.sqrt B) := by
    norm_num only [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by positivity),← Real.sqrt_eq_rpow]
  change eLpNorm f 2 μ ≤ ENNReal.ofReal B ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 ν at hnorm
  apply hnorm.trans
  rw [hc]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt B)*ENNReal.ofReal ((ε : ℝ)/(2*Real.sqrt B)) := by gcongr
    _ = ENNReal.ofReal ((ε : ℝ)/2) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      field_simp
    _ = (ε : ℝ≥0∞)/2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
/-- For a [measure](hyp:μ) and [fit](hyp:f), [anchor](hyp:a), and [candidate](hyp:g) functions with respective [fit](hyp:hf), [anchor](hyp:ha), and [candidate](hyp:hg) measurability, fix a [nonnegative radius](hyp:ε). Assume [the L2 error between the fit and the anchor is at most half that radius](hyp:hfa) and [the error between the anchor and the candidate is at most half that radius](hyp:hag). Then [the error between the fit and the candidate is at most the full radius](goal). All three errors use the same measure. -/
lemma triangle_half {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (f a g : Z → ℝ) (hf : Measurable f) (ha : Measurable a) (hg : Measurable g)
    (ε : ℝ≥0) (hfa : eLpNorm (fun z => f z-a z) 2 μ ≤ (ε : ℝ≥0∞)/2)
    (hag : eLpNorm (fun z => a z-g z) 2 μ ≤ (ε : ℝ≥0∞)/2) :
    eLpNorm (fun z => f z-g z) 2 μ ≤ (ε : ℝ≥0∞) := by
  have hsum : (fun z => f z-g z) = (fun z => f z-a z)+(fun z => a z-g z) := by funext z; simp only [Pi.add_apply]; ring
  rw [hsum]
  apply (eLpNorm_add_le (hf.sub ha).aestronglyMeasurable (ha.sub hg).aestronglyMeasurable (by norm_num)).trans
  calc
    _ ≤ (ε : ℝ≥0∞)/2+(ε : ℝ≥0∞)/2 := add_le_add hfa hag
    _ = (ε : ℝ≥0∞) := ENNReal.add_halves _
/-- For a [two-law target](hyp:χ), a [sample count](hyp:N) with [positive count](hyp:hN), a [quantile level](hyp:ξ) with [level strictly between zero and one](hyp:hξ), and [smaller](hyp:C) and [larger](hyp:D) candidate classes with [inclusion of C in D](hyp:hCD), [the minimax risk on C is at most the risk on D](goal). The estimator domain, target and independent joint sample experiment are the same for both risks. -/
lemma risk_mono {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (C D : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) (hCD : C ⊆ D) :
    Definitions.CsMinimaxRisk χ N hN ξ hξ C ≤ Definitions.CsMinimaxRisk χ N hN ξ hξ D := by
  unfold Definitions.CsMinimaxRisk Causalean.Stat.minimaxValueENNRealOfReal
    Causalean.Stat.minimaxValueENNReal Causalean.Stat.worstCaseRiskENNReal
  apply iInf_mono
  intro f
  apply iSup_le
  intro PQ
  exact le_iSup_of_le (⟨PQ.val,hCD PQ.property⟩ : D) le_rfl

end AnchoringComponents

/-- Fix a [full model](hyp:model), a [subclass](hyp:subclass), [regression](hyp:γ) and [auxiliary](hyp:α) maps, a [moment map](hyp:m₁), and an [anchor training](hyp:Phat) and [target](hyp:Qhat) law. Let the [regression fit](hyp:γhat) and [auxiliary fit](hyp:αhat) have [regression](hyp:hγhat) and [auxiliary](hyp:hαhat) measurability. Given [regression](hyp:εγ) and [auxiliary](hyp:εα) nonnegative radii and a [ratio bound](hyp:B), assume [the uniform anchor density-ratio condition](hyp:h_ratio) and [the corresponding anchor accuracy condition](hyp:h_accuracy). For a [sample count](hyp:N) with [positive count](hyp:hN) and a [quantile level](hyp:ξ) with [level strictly between zero and one](hyp:hξ), [the fitted-neighborhood minimax risk on the subclass is at least the anchor-neighborhood risk at both half radii](goal). Both risks use the same target functional and independent two-sample law. Measure domination transports the fitted errors, and the triangle inequality supplies the inclusion of the half-radius class. -/
lemma Anchoring
    (model subclass : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ)
    (Phat : ProbabilityMeasure (Z × W)) (Qhat : ProbabilityMeasure Z)
    (γhat αhat : Z → ℝ) (hγhat : Measurable γhat) (hαhat : Measurable αhat)
    (εγ εα : ℝ≥0) (B : ℝ)
    (h_ratio : Assumptions.AnchoringDensityRatio model subclass Phat B)
    (h_accuracy : Assumptions.AnchoringAccuracy model γ α Phat Qhat γhat αhat εγ εα B)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) :
    Definitions.CsMinimaxRisk (Definitions.CsTargetFunctional m₁ γ) N hN ξ hξ
      (subclass ∩ fittedUncertaintyClass model γ α γhat αhat εγ εα) ≥
    Definitions.CsMinimaxRisk (Definitions.CsTargetFunctional m₁ γ) N hN ξ hξ
      (subclass ∩ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat)
        (εγ / 2) (εα / 2)) := by
  apply AnchoringComponents.risk_mono
  intro PQ hPQ
  rcases hPQ.2 with ⟨hmodel,hγa,hαa,hγc,hαc,heγ,heα⟩
  obtain ⟨hAC,hRN⟩ := h_ratio.2.2 PQ hPQ.1
  have hμ := AnchoringComponents.rn_bound_measure (trainingMarginal PQ.1 : Measure Z)
    (trainingMarginal Phat : Measure Z) B hAC hRN
  have hγtrans := AnchoringComponents.transport_half (trainingMarginal PQ.1 : Measure Z)
    (trainingMarginal Phat : Measure Z) B h_ratio.2.1 hμ
    (fun z => γhat z-γ Phat z) εγ h_accuracy.2.1
  have hαtrans := AnchoringComponents.transport_half (trainingMarginal PQ.1 : Measure Z)
    (trainingMarginal Phat : Measure Z) B h_ratio.2.1 hμ
    (fun z => αhat z-α Phat Qhat z) εα h_accuracy.2.2
  have hγhalf : eLpNorm (fun z => γ Phat z-γ PQ.1 z) 2 (trainingMarginal PQ.1 : Measure Z) ≤ (εγ : ℝ≥0∞)/2 := by
    simpa [l2Error] using heγ
  have hαhalf : eLpNorm (fun z => α Phat Qhat z-α PQ.1 PQ.2 z) 2 (trainingMarginal PQ.1 : Measure Z) ≤ (εα : ℝ≥0∞)/2 := by
    simpa [l2Error] using heα
  refine ⟨hPQ.1,hmodel,hγhat,hαhat,hγc,hαc,?_,?_⟩
  · exact AnchoringComponents.triangle_half (trainingMarginal PQ.1 : Measure Z) γhat (γ Phat) (γ PQ.1)
      hγhat hγa hγc εγ hγtrans hγhalf
  · exact AnchoringComponents.triangle_half (trainingMarginal PQ.1 : Measure Z) αhat (α Phat Qhat) (α PQ.1 PQ.2)
      hαhat hαa hαc εα hαtrans hαhalf

end Papers.GeneralFunctional
