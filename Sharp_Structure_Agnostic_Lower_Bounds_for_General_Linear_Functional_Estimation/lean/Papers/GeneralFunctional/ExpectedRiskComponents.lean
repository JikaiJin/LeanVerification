module
public import Papers.GeneralFunctional.Helpers.Risk
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.ExpectedRiskComponents

/-- Assume [measurability of `L`](hyp:hL), and [the quantified bounds and implications `∀ x,0 ≤ L x`](hyp:hNonneg), and [integrability expressed by `Integrable L (R : Measure Ω)`](hyp:hInt). Then [Markov inequality bounds the lower three-quarter quantile of any integrable nonnegative measurable loss by four times its expectation, without a distributional continuity assumption](goal).

The conclusion in notation is `StatLean.HypothesisTesting.quantile (fun t => (↑R).real {x | L x ≤ t}) (3 / 4) ≤ 4 * ∫ (x : Ω), L x ∂↑R`. -/
lemma quantile_le_four_integral {Ω : Type*} [MeasurableSpace Ω]
    (R : ProbabilityMeasure Ω) (L : Ω → ℝ) (hL : Measurable L) (hNonneg : ∀ x,0 ≤ L x)
    (hInt : Integrable L (R : Measure Ω)) :
    StatLean.HypothesisTesting.quantile (fun t => (R : Measure Ω).real {x | L x ≤ t}) (3/4) ≤
      4*(∫ x,L x ∂(R : Measure Ω)) := by
  have hE : 0 ≤ ∫ x,L x ∂(R : Measure Ω) := integral_nonneg hNonneg
  by_contra hn
  let q := StatLean.HypothesisTesting.quantile (fun t => (R : Measure Ω).real {x | L x ≤ t}) (3/4)
  let s := (q+4*(∫ x,L x ∂(R : Measure Ω)))/2
  have hq : 4*(∫ x,L x ∂(R : Measure Ω)) < q := lt_of_not_ge hn
  have hs : 0 < s := by dsimp only [s];linarith
  have hsq : s < q := by dsimp only [s];linarith
  have hEs : 4*(∫ x,L x ∂(R : Measure Ω)) < s := by dsimp only [s];linarith
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := (R : Measure Ω)) (ae_of_all _ hNonneg) hInt s
  have hTail : (R : Measure Ω).real {x | s ≤ L x} ≤ 1/4 := by
    by_contra ht
    have hgt : (1 : ℝ)/4 < (R : Measure Ω).real {x | s ≤ L x} := lt_of_not_ge ht
    have hMul := mul_pos hs (sub_pos.mpr hgt)
    nlinarith
  have hSub : {x | s < L x} ⊆ {x | s ≤ L x} := by
    intro x hx
    change s < L x at hx
    change s ≤ L x
    exact hx.le
  have hStrict : (R : Measure Ω).real {x | s < L x} ≤ 1/4 := (measureReal_mono hSub).trans hTail
  have hMeas : MeasurableSet {x | s < L x} := measurableSet_lt measurable_const hL
  have hCompl : {x | L x ≤ s}={x | s < L x}ᶜ := by ext x;simp
  have hCDF : (3 : ℝ)/4 ≤ (R : Measure Ω).real {x | L x ≤ s} := by
    rw [hCompl,probReal_compl_eq_one_sub hMeas]
    linarith
  have hLe := UpperQuantileComponents.quantile_le_of_cdf_ge (R : Measure Ω) L hNonneg (3/4) s (by norm_num) hCDF
  exact (not_le_of_gt hsq) hLe

/-- With [measurability of `L`](hyp:hL); [for every `(x : Ω)`, nonnegativity of `L x`](hyp:hNonneg), [One quarter of the lower three-quarter quantile is bounded by extended expected loss, including zero or infinite expectation](goal). -/
lemma quarter_quantile_le_expected_loss {Ω : Type*} [MeasurableSpace Ω]
    (R : ProbabilityMeasure Ω) (L : Ω → ℝ) (hL : Measurable L) (hNonneg : ∀ x,0 ≤ L x) :
    ENNReal.ofReal (StatLean.HypothesisTesting.quantile (fun t => (R : Measure Ω).real {x | L x ≤ t}) (3/4)/4) ≤
      ∫⁻ x,ENNReal.ofReal (L x) ∂(R : Measure Ω) := by
  by_cases hTop : (∫⁻ x,ENNReal.ofReal (L x) ∂(R : Measure Ω))=⊤
  · rw [hTop]
    exact le_top
  have hInt : Integrable L (R : Measure Ω) :=
    (lintegral_ofReal_ne_top_iff_integrable hL.aestronglyMeasurable (ae_of_all _ hNonneg)).mp hTop
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hNonneg)]
  apply ENNReal.ofReal_le_ofReal
  have hQ := quantile_le_four_integral R L hL hNonneg hInt
  linarith


/-- Assume [`n` is positive](hyp:hn). Then [The independent two-sample minimax quantile is bounded after scaling by the full single-sample minimax expected loss because every single-sample estimator may ignore the extra sample](goal). -/
lemma cs_quantile_le_single_expected {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (n : ℕ) (hn : 0 < n)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) :
    ENNReal.ofReal (1/4 : ℝ)*Definitions.CsMinimaxRisk χ n hn (3/4) (by norm_num) classOfLaws ≤
      ⨅ f : {f : (Fin n → Z × W) → ℝ // Measurable f},
        ⨆ PQ : classOfLaws,
          ∫⁻ sample,ENNReal.ofReal |f.val sample-χ PQ.val.1 PQ.val.2|
            ∂Measure.pi (fun _ : Fin n => (PQ.val.1 : Measure (Z × W))) := by
  apply le_iInf
  intro f
  let g : {g : JointSample Z W n → ℝ // Measurable g} := ⟨fun s => f.val s.1,f.property.comp measurable_fst⟩
  have hRisk : Definitions.CsMinimaxRisk χ n hn (3/4) (by norm_num) classOfLaws ≤
      ⨆ PQ : classOfLaws,ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.val.1 PQ.val.2 n) g.val (χ PQ.val.1 PQ.val.2) (3/4)) :=
    iInf_le _ g
  calc
    _ ≤ ENNReal.ofReal (1/4 : ℝ)*(⨆ PQ : classOfLaws,ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.val.1 PQ.val.2 n) g.val (χ PQ.val.1 PQ.val.2) (3/4))) :=
      mul_le_mul_right hRisk _
    _ ≤ _ := by
      rw [ENNReal.mul_iSup]
      apply iSup_le
      intro PQ
      let R : ProbabilityMeasure (JointSample Z W n) := ⟨jointSampleLaw PQ.val.1 PQ.val.2 n,by dsimp [jointSampleLaw];infer_instance⟩
      have hQE := quarter_quantile_le_expected_loss R (fun s => |g.val s-χ PQ.val.1 PQ.val.2|)
        (continuous_abs.measurable.comp (g.property.sub measurable_const)) (fun s => abs_nonneg _)
      have hFactor : ENNReal.ofReal (1/4 : ℝ)*ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.val.1 PQ.val.2 n) g.val (χ PQ.val.1 PQ.val.2) (3/4))=
          ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.val.1 PQ.val.2 n) g.val (χ PQ.val.1 PQ.val.2) (3/4)/4) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/4)]
        congr 1
        ring
      rw [hFactor]
      have hPres := measurePreserving_fst (μ := Measure.pi (fun _ : Fin n => (PQ.val.1 : Measure (Z × W))))
        (ν := Measure.pi (fun _ : Fin n => (PQ.val.2 : Measure Z)))
      have hIeq := hPres.lintegral_comp
        (show Measurable (fun sample : Fin n → Z × W => ENNReal.ofReal |f.val sample-χ PQ.val.1 PQ.val.2|) from
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (f.property.sub measurable_const)))
      have hPair := hQE.trans_eq (by simpa only [R,g,jointSampleLaw,ProbabilityMeasure.coe_mk] using hIeq)
      exact hPair.trans (le_iSup (fun RS : classOfLaws => ∫⁻ sample,ENNReal.ofReal |f.val sample-χ RS.val.1 RS.val.2|
        ∂Measure.pi (fun _ : Fin n => (RS.val.1 : Measure (Z × W)))) PQ)


/-- Assume [positivity of `n`](hyp:hn); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ classOfLaws, PQ.2 = targetLaw PQ.1`](hyp:hGraph); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ classOfLaws, χ PQ.1 PQ.2 = T PQ.1`](hyp:hTarget). Then [On any coupled graph with target agreement, the risk comparison preserves the exact original candidate-law class and all measurable single-sample estimators](goal).

In notation: `ENNReal.ofReal (1 / 4) * Definitions.CsMinimaxRisk χ n hn (3 / 4) ExpectedRiskComponents.cs_quantile_le_single_expected._proof_1 classOfLaws ≤ ⨅ f, ⨆ P, ∫⁻ (sample : Fin n → Z × W), ENNReal.ofReal |↑f sample - T ↑P| ∂Measure.pi fun x => ↑↑P`. -/
lemma cs_quantile_le_single_expected_on_graph {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (T : ProbabilityMeasure (Z × W) → ℝ)
    (targetLaw : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z)
    (n : ℕ) (hn : 0 < n)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (hGraph : ∀ PQ ∈ classOfLaws,PQ.2=targetLaw PQ.1)
    (hTarget : ∀ PQ ∈ classOfLaws,χ PQ.1 PQ.2=T PQ.1) :
    ENNReal.ofReal (1/4 : ℝ)*Definitions.CsMinimaxRisk χ n hn (3/4) (by norm_num) classOfLaws ≤
      ⨅ f : {f : (Fin n → Z × W) → ℝ // Measurable f},
        ⨆ P : {P : ProbabilityMeasure (Z × W) | (P,targetLaw P) ∈ classOfLaws},
          ∫⁻ sample,ENNReal.ofReal |f.val sample-T P.val|
            ∂Measure.pi (fun _ : Fin n => (P.val : Measure (Z × W))) := by
  apply (cs_quantile_le_single_expected χ n hn classOfLaws).trans
  apply iInf_mono
  intro f
  apply iSup_le
  intro PQ
  have hQ := hGraph PQ.val PQ.property
  let P : {P : ProbabilityMeasure (Z × W) | (P,targetLaw P) ∈ classOfLaws} :=
    ⟨PQ.val.1,by
      change (PQ.val.1,targetLaw PQ.val.1) ∈ classOfLaws
      rw [← hQ]
      exact PQ.property⟩
  rw [hTarget PQ.val PQ.property]
  exact le_iSup (fun R : {P : ProbabilityMeasure (Z × W) | (P,targetLaw P) ∈ classOfLaws} =>
    ∫⁻ sample,ENNReal.ofReal |f.val sample-T R.val| ∂Measure.pi (fun _ : Fin n => (R.val : Measure (Z × W)))) P

end Papers.GeneralFunctional.ExpectedRiskComponents
