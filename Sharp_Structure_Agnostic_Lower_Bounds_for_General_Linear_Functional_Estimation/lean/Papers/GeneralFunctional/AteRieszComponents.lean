module
public import Papers.GeneralFunctional.ReferenceDirectionNormComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteRieszComponents

/-- For [the reference measure `μ`](hyp:μ), [Define the reference test functions to be exactly the measurable square-integrable real functions](goal). -/
def referenceFunctionDomain {X : Type*} [MeasurableSpace X] (μ : Measure X) : Set (X → ℝ) :=
  {f | Measurable f ∧ MemLp f 2 μ}

/-- Assume [`p` represents the density of `P` relative to `μ`](hyp:hp); [`l` is positive](hyp:hl); [for almost every `x ∂μ`, `l` is at most `p x`](hyp:hLower). Then [The reference measure is dominated by a finite extended-nonnegative multiple of the represented probability law](goal). -/
lemma reference_domination_of_density_lower {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ProbabilityMeasure X) (p : X → ℝ) (hp : RepresentsDensity μ P p)
    (l : ℝ) (hl : 0 < l) (hLower : ∀ᵐ x ∂μ, l ≤ p x) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ μ ≤ C • (P : Measure X) := by
  have hPositive : ENNReal.ofReal l ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hl)
  have hForward : ENNReal.ofReal l • μ ≤ (P : Measure X) := by
    calc
      _ = μ.withDensity (fun _ => ENNReal.ofReal l) := (withDensity_const _).symm
      _ ≤ μ.withDensity (fun x => ENNReal.ofReal (p x)) :=
        withDensity_mono (hLower.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
      _ = _ := hp.2.2
  refine ⟨(ENNReal.ofReal l)⁻¹,ENNReal.inv_ne_top.mpr hPositive,?_⟩
  have h := smul_le_smul_left (ENNReal.ofReal l)⁻¹ hForward
  simpa only [smul_smul,ENNReal.inv_mul_cancel hPositive ENNReal.ofReal_ne_top,one_smul] using h

/-- Assume [the scalar inputs `C, D`](hyp:C,D), and [nonvanishing or inequality `C ≠ ⊤`](hyp:hC), and [nonvanishing or inequality `D ≠ ⊤`](hyp:hD), and [the quantitative bound `(trainingMarginal P : Measure Z) ≤ C • μ`](hyp:hUpper), and [the quantitative bound `μ ≤ D • (trainingMarginal P : Measure Z)`](hyp:hLower). Then [The measurable reference-square-integrable function domain is a real linear domain of measurable candidate-marginal-square-integrable functions with dense L2 classes under the candidate training marginal](goal).

The conclusion in notation is `Assumptions.IsDenseFunctionDomain P (AteRieszComponents.referenceFunctionDomain μ)`. -/
lemma reference_domain_dense {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (C D : ℝ≥0∞) (hC : C ≠ ⊤) (hD : D ≠ ⊤)
    (hUpper : (trainingMarginal P : Measure Z) ≤ C • μ)
    (hLower : μ ≤ D • (trainingMarginal P : Measure Z)) :
    Assumptions.IsDenseFunctionDomain P (referenceFunctionDomain μ) := by
  refine ⟨⟨measurable_zero,MemLp.zero⟩,?_,?_,?_,?_⟩
  · intro f hf g hg
    exact ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  · intro a f hf
    exact ⟨hf.1.const_smul a,hf.2.const_smul a⟩
  · intro f hf
    exact ⟨hf.1,hf.2.of_measure_le_smul hC hUpper⟩
  · have hAll : {v : PopulationL2 P | ∃ f ∈ referenceFunctionDomain μ,
        ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z), hf.toLp f=v}=univ := by
      ext v
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      have hv := Lp.memLp v
      refine ⟨(v : Z → ℝ),⟨(Lp.stronglyMeasurable v).measurable,hv.of_measure_le_smul hD hLower⟩,hv,?_⟩
      exact Lp.toLp_coeFn v hv
    rw [hAll]
    exact dense_univ

/-- Assume [`v` belongs to L`2` under `(trainingMarginal P : Measure Z)`](hyp:hv). Then [The L2 pairing with `v` is represented by a continuous real linear functional on the population L2 space](goal). -/
lemma population_pairing_dual {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (v : Z → ℝ) (hv : MemLp v 2 (trainingMarginal P : Measure Z)) :
    ∃ L : StrongDual ℝ (PopulationL2 P), ∀ h : PopulationL2 P,
      L h=∫ z, (h : Z → ℝ) z*v z ∂(trainingMarginal P : Measure Z) := by
  let L : StrongDual ℝ (PopulationL2 P) := InnerProductSpace.toDual ℝ (PopulationL2 P) (hv.toLp v)
  refine ⟨L,?_⟩
  intro h
  change inner ℝ (hv.toLp v) h= _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with z hz
  change (h : Z → ℝ) z*(hv.toLp v : Z → ℝ) z=(h : Z → ℝ) z*v z
  rw [hz]

/-- [The arm-contrast map is linear on the specified domain](goal). -/
lemma arm_contrast_linear_on {X : Type*} (H : Set (X × Bool → ℝ)) (z : X × Bool) :
    LinearOnDomain H (armContrastMap z) := by
  constructor
  · intro f _hf g _hg _hfg
    change (f+g) (z.1,true)-(f+g) (z.1,false)=
      (f (z.1,true)-f (z.1,false))+(g (z.1,true)-g (z.1,false))
    simp only [Pi.add_apply]
    ring
  · intro a f _hf _haf
    change (a • f) (z.1,true)-(a • f) (z.1,false)=a*(f (z.1,true)-f (z.1,false))
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
end Papers.GeneralFunctional.AteRieszComponents

namespace Papers.GeneralFunctional.AteRieszComponents
open AteApplicationComponents
/-- Assume [positivity `0 < l`](hyp:_hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd). Then [The candidate binary marginal density lies between l and 4|u| almost everywhere under the binary reference](goal).

The conclusion in notation is `∀ᵐ (z : X × Bool) ∂μX.prod Measure.count, l ≤ marginalDensity Measure.count p z ∧ marginalDensity Measure.count p z ≤ 4 * |u|`. -/
lemma binary_candidate_marginal_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (_hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) :
    ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      l ≤ marginalDensity (Measure.count : Measure Bool) p z ∧
      marginalDensity (Measure.count : Measure Bool) p z ≤ 4*|u| := by
  have hSlices := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hAd.2.2.2
  rw [binary_marginal_density]
  filter_upwards [hSlices] with z hz
  have hf := hz.1 (z.2,false)
  have ht := hz.1 (z.2,true)
  change l/2 ≤ p (z,false) ∧ p (z,false) ≤ 2*u at hf
  change l/2 ≤ p (z,true) ∧ p (z,true) ≤ 2*u at ht
  change l ≤ p (z,false)+p (z,true) ∧ p (z,false)+p (z,true) ≤ 4*|u|
  constructor <;> linarith [hf.1,hf.2,ht.1,ht.2,le_abs_self u]

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd). Then [The fixed reference function domain is dense under the candidate population L2 norm and contains the selected binary regression](goal). -/
lemma binary_candidate_domain {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) :
    Assumptions.IsDenseFunctionDomain P (referenceFunctionDomain (μX.prod (Measure.count : Measure Bool))) ∧
      Definitions.selectedGamma binaryGammaSlice p ∈ referenceFunctionDomain (μX.prod (Measure.count : Measure Bool)) := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p hAd.2.1
  have hBounds := binary_candidate_marginal_bounds μX l u hl model P Q p q hAd
  have hUpper := TargetDifferentialComponents.measure_domination_of_density_upper
    (μX.prod (Measure.count : Measure Bool)) (trainingMarginal P) _ hMarg (4*|u|) (hBounds.mono fun _ hx => hx.2)
  obtain ⟨D,hD,hLower⟩ := reference_domination_of_density_lower (μX.prod (Measure.count : Measure Bool))
    (trainingMarginal P) _ hMarg l hl (hBounds.mono fun _ hx => hx.1)
  constructor
  · exact reference_domain_dense (μX.prod (Measure.count : Measure Bool)) P _ D ENNReal.ofReal_ne_top hD hUpper hLower
  · have hp : Measurable p := hAd.2.1.1
    refine ⟨?_,AteGammaRegularityComponents.binary_rawGamma_base_memLp μX l u hl model P Q p q hAd⟩
    change Measurable (fun z : X × Bool => p (z,true)/(p (z,false)+p (z,true)))
    exact (hp.comp (measurable_id.prodMk measurable_const)).div
      ((hp.comp (measurable_id.prodMk measurable_const)).add (hp.comp (measurable_id.prodMk measurable_const)))
end Papers.GeneralFunctional.AteRieszComponents

namespace Papers.GeneralFunctional.AteRieszComponents
open AteApplicationComponents
/-- [The conditional binary score derivative is zero at a zero arm mass and minus one otherwise](goal).

In notation: `conditionalScoreDerivative Measure.count p binaryMeanScore γ z = if binaryTreatmentMass p z.1 z.2 = 0 then 0 else -1`. -/
lemma binary_score_derivative_cases {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (γ : X × Bool → ℝ) (z : X × Bool) :
    conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ z=
      if binaryTreatmentMass p z.1 z.2=0 then 0 else -1 := by
  by_cases hMass : binaryTreatmentMass p z.1 z.2=0
  · rw [if_pos hMass]
    have hm : marginalDensity (Measure.count : Measure Bool) p z=0 := by
      rw [binary_marginal_density]
      exact hMass
    have hCurve : (fun a : ℝ => conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z (γ z+a))=
        (fun _ : ℝ => (0 : ℝ)) := by
      funext a
      unfold conditionalScoreMean
      rw [hm,div_zero]
    unfold conditionalScoreDerivative
    rw [hCurve]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv
  · rw [if_neg hMass]
    exact binary_score_derivative p γ z hMass

/-- Assume [measurability of `p`](hyp:hp). Then [The actual derivative of the binary conditional mean score is measurable](goal).

The conclusion in notation is `Measurable (conditionalScoreDerivative Measure.count p binaryMeanScore γ)`. -/
lemma binary_score_derivative_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (hp : Measurable p) (γ : X × Bool → ℝ) :
    Measurable (conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ) := by
  have hm : Measurable (fun z : X × Bool => binaryTreatmentMass p z.1 z.2) :=
    (hp.comp (measurable_id.prodMk measurable_const)).add (hp.comp (measurable_id.prodMk measurable_const))
  have hSet : MeasurableSet {z : X × Bool | binaryTreatmentMass p z.1 z.2=0} := measurableSet_eq_fun hm measurable_const
  have hFormula : conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ=
      (fun z => if binaryTreatmentMass p z.1 z.2=0 then (0 : ℝ) else -1) := by
    funext z
    exact binary_score_derivative_cases p γ z
  rw [hFormula]
  exact measurable_const.piecewise hSet measurable_const

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd). Then [The conditional derivative of the binary mean score is minus one almost everywhere under the candidate training marginal](goal). -/
lemma binary_candidate_score_derivative {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) (γ : X × Bool → ℝ) :
    conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ =ᵐ[(trainingMarginal P : Measure (X × Bool))]
      (fun _ => (-1 : ℝ)) := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p hAd.2.1
  have hAC : (trainingMarginal P : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hBounds := binary_candidate_marginal_bounds μX l u hl model P Q p q hAd
  have hRef : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ z=(-1 : ℝ) := by
    filter_upwards [hBounds] with z hz
    have hm : 0 < binaryTreatmentMass p z.1 z.2 := by
      have h := hl.trans_le hz.1
      rw [binary_marginal_density] at h
      exact h
    exact binary_score_derivative p γ z hm.ne'
  exact hRef.filter_mono hAC.ae_le
end Papers.GeneralFunctional.AteRieszComponents

namespace Papers.GeneralFunctional.AteRieszComponents
open AteApplicationComponents

/-- For [the function `m` with type `X × Bool → ℝ`](hyp:m), and [the object of type `X × Bool` `z`](hyp:z), [Define the signed binary marginal ratio as the arm sign times total marginal mass divided by the current cell marginal mass](goal). -/
noncomputable def binaryMarginalWeight {X : Type*} (m : X × Bool → ℝ) (z : X × Bool) : ℝ :=
  (if z.2 then (1 : ℝ) else -1)*(m (z.1,false)+m (z.1,true))/m z

/-- Assume [`m` represents the density of `ν` relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hRep); [`l` is positive](hyp:hl); [`B` is nonnegative](hyp:hB); [for almost every `z ∂μX.prod (Measure.count : Measure Bool)`, `l` is at most `m z` and `m z` is at most `B`](hyp:hBounds). Then [The signed reciprocal binary marginal weight is measurable, belongs to L2 under both the reference and `ν`, and is bounded in absolute value by `2 * B / l` reference-almost everywhere](goal). -/
lemma binary_marginal_weight_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (ν : ProbabilityMeasure (X × Bool))
    (m : X × Bool → ℝ) (hRep : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) ν m)
    (l B : ℝ) (hl : 0 < l) (hB : 0 ≤ B)
    (hBounds : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), l ≤ m z ∧ m z ≤ B) :
    Measurable (binaryMarginalWeight m) ∧ MemLp (binaryMarginalWeight m) 2 (μX.prod (Measure.count : Measure Bool)) ∧
      MemLp (binaryMarginalWeight m) 2 (ν : Measure (X × Bool)) ∧
      (∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |binaryMarginalWeight m z| ≤ 2*B/l) := by
  have hm : Measurable m := hRep.1
  have hSignBool : Measurable (fun b : Bool => if b then (1 : ℝ) else -1) := measurable_of_countable _
  have hSign := hSignBool.comp (measurable_snd : Measurable (Prod.snd : X × Bool → Bool))
  let n := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(m (z.1,false)+m (z.1,true))
  have hn : Measurable n := hSign.mul ((hm.comp (measurable_fst.prodMk measurable_const)).add
    (hm.comp (measurable_fst.prodMk measurable_const)))
  have hAll := (Measure.ae_ae_of_ae_prod hBounds).mono fun _ hx => Measure.ae_count_iff.mp hx
  have hPull := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hAll
  have hNum : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |n z| ≤ 2*B := by
    filter_upwards [hPull] with z hz
    have hTotal : 0 ≤ m (z.1,false)+m (z.1,true) := by linarith [(hz false).1,(hz true).1]
    have hS : |(if z.2 then (1 : ℝ) else -1)|=1 := by cases z.2 <;> norm_num
    change |(if z.2 then (1 : ℝ) else -1)*(m (z.1,false)+m (z.1,true))| ≤ 2*B
    rw [abs_mul,hS,one_mul,abs_of_nonneg hTotal]
    linarith [(hz false).2,(hz true).2]
  have hMem := ratio_memLp (μX.prod (Measure.count : Measure Bool)) n m hn hm l (2*B) hl
    (hBounds.mono fun _ hx => hx.1) hNum
  have hUpper := TargetDifferentialComponents.measure_domination_of_density_upper
    (μX.prod (Measure.count : Measure Bool)) ν m hRep B (hBounds.mono fun _ hx => hx.2)
  refine ⟨hn.div hm,hMem,hMem.of_measure_le_smul ENNReal.ofReal_ne_top hUpper,?_⟩
  filter_upwards [hBounds,hNum] with z hz hnz
  have hmPos : 0 < m z := hl.trans_le hz.1
  change |n z/m z| ≤ 2*B/l
  rw [abs_div,abs_of_pos hmPos]
  exact (div_le_div_of_nonneg_right hnz hmPos.le).trans
    (div_le_div_of_nonneg_left (by positivity) hl hz.1)

/-- Assume [finite Lp membership (`MemLp f 2 (μX.prod Measure.count)`)](hyp:hf). Then [The arm-contrast linear map is integrable under the binary product reference](goal).

In notation: `Integrable (fun z => armContrastMap z f) (μX.prod Measure.count)`. -/
lemma arm_contrast_reference_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (f : X × Bool → ℝ)
    (hf : MemLp f 2 (μX.prod (Measure.count : Measure Bool))) :
    Integrable (fun z => armContrastMap z f) (μX.prod (Measure.count : Measure Bool)) := by
  have hInt := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hArms := Measure.ae_count_iff.mp hInt.prod_left_ae
  exact ((hArms true).sub (hArms false)).comp_fst (Measure.count : Measure Bool)

/-- With [`m` representing the density of `ν` relative to `(μX.prod Measure.count)`](hyp:hRep); [strict positivity of `l`](hyp:hl); [nonnegativity of `B`](hyp:hB); [for almost every `z` under `μX.prod Measure.count`, the bound `l ≤ m z` and the bound `m z ≤ B`](hyp:hBounds); [square integrability of `f` under `(μX.prod Measure.count)`](hyp:hf), [The conclusion gives absolute integrability of `(fun z => armContrastMap z f)` under `↑ν` and absolute integrability of `(fun z => f z * AteRieszComponents.binaryMarginalWeight m z)` under `↑ν` and the equality `∫ (z : X × Bool), armContrastMap z f ∂↑ν = ∫ (z : X × Bool), f z * AteRieszComponents.binaryMarginalWeight m z ∂↑ν`](goal). -/
lemma binary_arm_contrast_riesz_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (ν : ProbabilityMeasure (X × Bool))
    (m : X × Bool → ℝ) (hRep : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) ν m)
    (l B : ℝ) (hl : 0 < l) (hB : 0 ≤ B)
    (hBounds : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), l ≤ m z ∧ m z ≤ B)
    (f : X × Bool → ℝ) (hf : MemLp f 2 (μX.prod (Measure.count : Measure Bool))) :
    Integrable (fun z => armContrastMap z f) (ν : Measure (X × Bool)) ∧
      Integrable (fun z => f z*binaryMarginalWeight m z) (ν : Measure (X × Bool)) ∧
      (∫ z, armContrastMap z f ∂(ν : Measure (X × Bool)))=
        ∫ z, f z*binaryMarginalWeight m z ∂(ν : Measure (X × Bool)) := by
  obtain ⟨_hMeas,hARef,hA,_hBound⟩ := binary_marginal_weight_data μX ν m hRep l B hl hB hBounds
  have hUpper := TargetDifferentialComponents.measure_domination_of_density_upper
    (μX.prod (Measure.count : Measure Bool)) ν m hRep B (hBounds.mono fun _ hx => hx.2)
  have hF := hf.of_measure_le_smul ENNReal.ofReal_ne_top hUpper
  have hPair : Integrable (fun z => f z*binaryMarginalWeight m z) (ν : Measure (X × Bool)) := hF.integrable_mul hA
  have hArmRef := arm_contrast_reference_integrable μX f hf
  have hArm : Integrable (fun z => armContrastMap z f) (ν : Measure (X × Bool)) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hArmRef).of_measure_le_smul ENNReal.ofReal_ne_top hUpper)
  refine ⟨hArm,hPair,?_⟩
  have hWArm := (GeneralUpperBiasComponents.represented_integrable_iff _ ν m _ hRep).mp hArm
  have hWPair := (GeneralUpperBiasComponents.represented_integrable_iff _ ν m _ hRep).mp hPair
  rw [GeneralUpperBiasComponents.represented_integral _ ν m _ hRep,
    GeneralUpperBiasComponents.represented_integral _ ν m _ hRep,integral_prod _ hWArm,integral_prod _ hWPair]
  apply integral_congr_ae
  have hAll := (Measure.ae_ae_of_ae_prod hBounds).mono fun _ hx => Measure.ae_count_iff.mp hx
  filter_upwards [hAll] with x hx
  have hmf : m (x,false) ≠ 0 := (hl.trans_le (hx false).1).ne'
  have hmt : m (x,true) ≠ 0 := (hl.trans_le (hx true).1).ne'
  simp only [integral_count]
  norm_num [Fintype.univ_bool,armContrastMap,binaryMarginalWeight]
  field_simp [hmf,hmt]
  ring
end Papers.GeneralFunctional.AteRieszComponents

namespace Papers.GeneralFunctional.AteRieszComponents
open AteApplicationComponents
/-- [The binary raw auxiliary equals the marginal-density weight](goal).

In notation: `rawAlpha binaryAlphaSlice p q = AteRieszComponents.binaryMarginalWeight (marginalDensity Measure.count p)`. -/
lemma raw_alpha_eq_marginal_weight {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) :
    rawAlpha binaryAlphaSlice p q=binaryMarginalWeight (marginalDensity (Measure.count : Measure Bool) p) := by
  funext z
  change (if z.2 then (1 : ℝ) else -1)*
    (p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true))/
      (p (z,false)+p (z,true))=
    (if z.2 then (1 : ℝ) else -1)*
      (marginalDensity (Measure.count : Measure Bool) p (z.1,false)+marginalDensity (Measure.count : Measure Bool) p (z.1,true))/
        marginalDensity (Measure.count : Measure Bool) p z
  rw [binary_marginal_density]
  dsimp only [binaryTreatmentMass]
  congr 1
  ring

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hNoShift), [The raw binary auxiliary is measurable, belongs to L2 under both the reference and the actual training marginal, and has reference-almost-everywhere absolute bound `8 * |u| / l`. Every function in the fixed reference domain has integrable target arm contrast and integrable training-marginal product with that auxiliary, and the two integrals are equal.](goal). -/
lemma binary_candidate_riesz_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) (hNoShift : Q=trainingMarginal P) :
    Measurable (rawAlpha binaryAlphaSlice p q) ∧
    MemLp (rawAlpha binaryAlphaSlice p q) 2 (μX.prod (Measure.count : Measure Bool)) ∧
    MemLp (rawAlpha binaryAlphaSlice p q) 2 (trainingMarginal P : Measure (X × Bool)) ∧
    (∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |rawAlpha binaryAlphaSlice p q z| ≤ 2*(4*|u|)/l) ∧
    ∀ f ∈ referenceFunctionDomain (μX.prod (Measure.count : Measure Bool)),
      Integrable (fun z => armContrastMap z f) (Q : Measure (X × Bool)) ∧
      Integrable (fun z => f z*rawAlpha binaryAlphaSlice p q z) (trainingMarginal P : Measure (X × Bool)) ∧
      (∫ z, armContrastMap z f ∂(Q : Measure (X × Bool)))=
        ∫ z, f z*rawAlpha binaryAlphaSlice p q z ∂(trainingMarginal P : Measure (X × Bool)) := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p hAd.2.1
  have hBounds := binary_candidate_marginal_bounds μX l u hl model P Q p q hAd
  obtain ⟨hAMeas,hARef,hAPop,hABound⟩ := binary_marginal_weight_data μX (trainingMarginal P) _ hMarg l (4*|u|)
    hl (by positivity) hBounds
  have hEq := raw_alpha_eq_marginal_weight p q
  refine ⟨?_,?_,?_,?_,?_⟩
  · rwa [← hEq] at hAMeas
  · rwa [← hEq] at hARef
  · rwa [← hEq] at hAPop
  · rwa [← hEq] at hABound
  · intro f hf
    rw [hNoShift]
    have h := binary_arm_contrast_riesz_integral μX (trainingMarginal P) _ hMarg l (4*|u|) hl (by positivity) hBounds f hf.2
    simpa only [hEq] using h

set_option maxHeartbeats 12000000 in
/-- Assume [positivity `0 < l`](hyp:hl), and [the quantified membership and closure requirements `∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll), and [the quantified identities and implications `∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1`](hyp:hNoShift). Then [The selected binary regression and auxiliary, actual score derivative and induced Riesz coefficient satisfy the dense-domain linear Riesz representation: the regression is in the common domain, the score derivative is measurable and nonzero almost everywhere, the auxiliary is its negative Riesz ratio, and target moment pairings have the specified continuous L2 extension](goal).

The conclusion in notation is `have γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q); have νρ := fun P => conditionalScoreDerivative Measure.count (p P) binaryMeanScore (γ P); have νm := fun P Q z => -α P Q z * νρ P z; Assumptions.LinearRieszObjects Measure.count model p γ α νm νρ armContrastMap binaryMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count))`. -/
lemma binary_linear_riesz_objects {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (p : ProbabilityMeasure ((X × Bool) × Bool) → (X × Bool) × Bool → ℝ)
    (q : ProbabilityMeasure (X × Bool) → X × Bool → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2))
    (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1) :
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.LinearRieszObjects (Measure.count : Measure Bool) model p γ α νm νρ armContrastMap binaryMeanScore
      (referenceFunctionDomain (μX.prod (Measure.count : Measure Bool))) := by
  dsimp only
  let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
  let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
  let νm := fun P Q z => -α P Q z*νρ P z
  intro PQ hPQ
  have hAd := hAdAll PQ hPQ
  obtain ⟨hDense,hGamma⟩ := binary_candidate_domain μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd
  obtain ⟨_hAlphaMeas,_hAlphaRef,hAlpha,_hAlphaBound,hI⟩ :=
    binary_candidate_riesz_data μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd (hNoShift PQ hPQ)
  have hρMeas := binary_score_derivative_measurable (p PQ.1) hAd.2.1.1 (γ PQ.1)
  have hρAE := binary_candidate_score_derivative μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd (γ PQ.1)
  have hWAE : νm PQ.1 PQ.2 =ᵐ[(trainingMarginal PQ.1 : Measure (X × Bool))] α PQ.1 PQ.2 := by
    filter_upwards [hρAE] with z hz
    change -α PQ.1 PQ.2 z*conditionalScoreDerivative (Measure.count : Measure Bool) (p PQ.1) binaryMeanScore (γ PQ.1) z=α PQ.1 PQ.2 z
    rw [hz]
    ring
  have hWMem : MemLp (νm PQ.1 PQ.2) 2 (trainingMarginal PQ.1 : Measure (X × Bool)) := hAlpha.ae_eq hWAE.symm
  obtain ⟨L,hPair⟩ := population_pairing_dual PQ.1 (νm PQ.1 PQ.2) hWMem
  refine ⟨hDense,hGamma,fun z => arm_contrast_linear_on _ z,hρMeas,?_,Filter.EventuallyEq.rfl,?_,hWMem,L,hPair,?_⟩
  · filter_upwards [hρAE] with z hz
    change conditionalScoreDerivative (Measure.count : Measure Bool) (p PQ.1) binaryMeanScore (γ PQ.1) z ≠ 0
    rw [hz]
    norm_num
  · filter_upwards [hρAE] with z hz
    change α PQ.1 PQ.2 z= -(-α PQ.1 PQ.2 z*conditionalScoreDerivative (Measure.count : Measure Bool) (p PQ.1) binaryMeanScore (γ PQ.1) z)/
      conditionalScoreDerivative (Measure.count : Measure Bool) (p PQ.1) binaryMeanScore (γ PQ.1) z
    rw [hz]
    ring
  · intro f hf
    have hF := (hDense.2.2.2.1 f hf).2
    refine ⟨hF,?_⟩
    rw [hPair]
    calc
      (∫ z, (hF.toLp f : X × Bool → ℝ) z*νm PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × Bool)))=
          ∫ z, f z*νm PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × Bool)) := by
        apply integral_congr_ae
        filter_upwards [hF.coeFn_toLp] with z hz
        rw [hz]
      _ = ∫ z, f z*α PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × Bool)) := by
        apply integral_congr_ae
        filter_upwards [hWAE] with z hz
        rw [hz]
      _ = ∫ z, armContrastMap z f ∂(PQ.2 : Measure (X × Bool)) := (hI f hf).2.2.symm
end Papers.GeneralFunctional.AteRieszComponents

namespace Papers.GeneralFunctional.AteRieszComponents
open AteApplicationComponents
/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd). Then [The raw binary regression is measurable and takes values in the unit interval almost everywhere under the reference](goal).

In notation: `Measurable (rawGamma binaryGammaSlice p q) ∧ ∀ᵐ (z : X × Bool) ∂μX.prod Measure.count, 0 ≤ rawGamma binaryGammaSlice p q z ∧ rawGamma binaryGammaSlice p q z ≤ 1`. -/
lemma binary_candidate_gamma_range {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) :
    Measurable (rawGamma binaryGammaSlice p q) ∧
      (∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), 0 ≤ rawGamma binaryGammaSlice p q z ∧ rawGamma binaryGammaSlice p q z ≤ 1) := by
  have hDomain := (binary_candidate_domain μX l u hl model P Q p q hAd).2
  refine ⟨hDomain.1,?_⟩
  have hSlices := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hAd.2.2.2
  filter_upwards [hSlices] with z hz
  have hf := hz.1 (z.2,false)
  have ht := hz.1 (z.2,true)
  change l/2 ≤ p (z,false) ∧ p (z,false) ≤ 2*u at hf
  change l/2 ≤ p (z,true) ∧ p (z,true) ≤ 2*u at ht
  have hmPos : 0 < p (z,false)+p (z,true) := by linarith [hf.1,ht.1]
  change 0 ≤ p (z,true)/(p (z,false)+p (z,true)) ∧ p (z,true)/(p (z,false)+p (z,true)) ≤ 1
  exact ⟨div_nonneg (by linarith [ht.1]) hmPos.le,(div_le_iff₀ hmPos).mpr (by linarith [hf.1])⟩

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd). Then [The binary mean score at the raw selected regression is integrable under the candidate law](goal).

In notation: `Integrable (fun o => binaryMeanScore o (rawGamma binaryGammaSlice p q o.1)) ↑P`. -/
lemma binary_candidate_score_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) :
    Integrable (fun o => binaryMeanScore o (rawGamma binaryGammaSlice p q o.1)) (P : Measure ((X × Bool) × Bool)) := by
  obtain ⟨hg,hRange⟩ := binary_candidate_gamma_range μX l u hl model P Q p q hAd
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p hAd.2.1
  have hAC : (trainingMarginal P : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hPull := ae_of_ae_map measurable_fst.aemeasurable (hRange.filter_mono hAC.ae_le)
  have hY : Measurable (fun b : Bool => if b then (1 : ℝ) else 0) := measurable_of_countable _
  have hMeas : Measurable (fun o : (X × Bool) × Bool => binaryMeanScore o (rawGamma binaryGammaSlice p q o.1)) :=
    (hY.comp measurable_snd).sub (hg.comp measurable_fst)
  apply Integrable.of_bound hMeas.aestronglyMeasurable 1
  filter_upwards [hPull] with o ho
  have hy : 0 ≤ (if o.2 then (1 : ℝ) else 0) ∧ (if o.2 then (1 : ℝ) else 0) ≤ 1 := by cases o.2 <;> norm_num
  change |(if o.2 then (1 : ℝ) else 0)-rawGamma binaryGammaSlice p q o.1| ≤ 1
  exact abs_le.mpr ⟨by linarith [hy.1,hy.2,ho.1,ho.2],by linarith [hy.1,hy.2,ho.1,ho.2]⟩

set_option maxHeartbeats 16000000 in
/-- Assume [positivity `0 < l`](hyp:hl), and [the quantified membership and closure requirements `∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll), and [the quantified identities and implications `∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1`](hyp:hNoShift). Then [The selected binary regression and auxiliary, actual score derivative, induced Riesz coefficient, arm-contrast moment map, and common measurable reference-L2 test domain satisfy all domain-pairing, score, and cross-model score-difference integrability requirements](goal).

The conclusion in notation is `have γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q); have νρ := fun P => conditionalScoreDerivative Measure.count (p P) binaryMeanScore (γ P); have νm := fun P Q z => -α P Q z * νρ P z; Assumptions.ExpectationsIntegrable model γ α νm armContrastMap binaryMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count))`. -/
lemma binary_expectations_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (p : ProbabilityMeasure ((X × Bool) × Bool) → (X × Bool) × Bool → ℝ)
    (q : ProbabilityMeasure (X × Bool) → X × Bool → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2))
    (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1) :
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.ExpectationsIntegrable model γ α νm armContrastMap binaryMeanScore
      (referenceFunctionDomain (μX.prod (Measure.count : Measure Bool))) := by
  dsimp only
  let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
  let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
  let νm := fun P Q z => -α P Q z*νρ P z
  have hRiesz := binary_linear_riesz_objects μX l u hl model p q hAdAll hNoShift
  intro PQ hPQ
  have hAd := hAdAll PQ hPQ
  obtain ⟨hDense,_hGamma,_hLin,_hνMeas,_hNZ,_hνEq,_hAeq,hWMem,_L,_hPair,_hExt⟩ := hRiesz PQ hPQ
  obtain ⟨_hAlphaMeas,_hAlphaRef,_hAlphaPop,_hAlphaBound,hI⟩ :=
    binary_candidate_riesz_data μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd (hNoShift PQ hPQ)
  refine ⟨?_,binary_candidate_score_integrable μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd,?_⟩
  · intro f hf
    exact ⟨(hI f hf).1,((hDense.2.2.2.1 f hf).2).integrable_mul hWMem⟩
  · intro RS hRS
    have hAdRS := hAdAll RS hRS
    obtain ⟨hgPQ,hgPQRange⟩ := binary_candidate_gamma_range μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd
    obtain ⟨hgRS,hgRSRange⟩ := binary_candidate_gamma_range μX l u hl model RS.1 RS.2 (p RS.1) (q RS.2) hAdRS
    obtain ⟨haRS,_haRef,_haPop,haRange,_hRieszRS⟩ :=
      binary_candidate_riesz_data μX l u hl model RS.1 RS.2 (p RS.1) (q RS.2) hAdRS (hNoShift RS hRS)
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
      (Measure.count : Measure Bool) PQ.1 (p PQ.1) hAd.2.1
    have hAC : (trainingMarginal PQ.1 : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hRef := hgPQRange.and (hgRSRange.and haRange)
    have hPull := ae_of_ae_map measurable_fst.aemeasurable (hRef.filter_mono hAC.ae_le)
    have hY : Measurable (fun b : Bool => if b then (1 : ℝ) else 0) := measurable_of_countable _
    have hMeas : Measurable (fun o : (X × Bool) × Bool => α RS.1 RS.2 o.1*
        (binaryMeanScore o (γ RS.1 o.1)-binaryMeanScore o (γ PQ.1 o.1))) :=
      (haRS.comp measurable_fst).mul (((hY.comp measurable_snd).sub (hgRS.comp measurable_fst)).sub
        ((hY.comp measurable_snd).sub (hgPQ.comp measurable_fst)))
    apply Integrable.of_bound hMeas.aestronglyMeasurable (2*(4*|u|)/l)
    filter_upwards [hPull] with o ho
    obtain ⟨hPQrange,hRSrange,hArange⟩ := ho
    change 0 ≤ γ PQ.1 o.1 ∧ γ PQ.1 o.1 ≤ 1 at hPQrange
    change 0 ≤ γ RS.1 o.1 ∧ γ RS.1 o.1 ≤ 1 at hRSrange
    change |α RS.1 RS.2 o.1| ≤ 2*(4*|u|)/l at hArange
    have hDiff : |γ PQ.1 o.1-γ RS.1 o.1| ≤ 1 := abs_le.mpr
      ⟨by linarith [hPQrange.1,hPQrange.2,hRSrange.1,hRSrange.2],by linarith [hPQrange.1,hPQrange.2,hRSrange.1,hRSrange.2]⟩
    have hScore : binaryMeanScore o (γ RS.1 o.1)-binaryMeanScore o (γ PQ.1 o.1)=γ PQ.1 o.1-γ RS.1 o.1 := by
      unfold binaryMeanScore
      ring
    change |α RS.1 RS.2 o.1*(binaryMeanScore o (γ RS.1 o.1)-binaryMeanScore o (γ PQ.1 o.1))| ≤ _
    rw [hScore,abs_mul]
    exact (mul_le_mul hArange hDiff (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
end Papers.GeneralFunctional.AteRieszComponents

namespace Papers.GeneralFunctional.AteRieszComponents
open AteApplicationComponents
/-- Assume [the density representation `RepresentsDensity (binaryReference μX) Phat phat`](hyp:hp), and [positivity `0 < l`](hyp:hl). Then [On the binary local no-shift model, the selected regression and auxiliary satisfy the dense-domain linear Riesz representation and all domain moment, Riesz, score and cross-model score-difference integrability requirements](goal).

The conclusion in notation is `have p := binaryPresentation μX Phat phat; have q := applicationDensity (μX.prod Measure.count) fun x => True; have model := noShiftLocalModel (binaryLocalLaws μX phat r l u); have γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q); have νρ := fun P => conditionalScoreDerivative Measure.count (p P) binaryMeanScore (γ P); have νm := fun P Q z => -α P Q z * νρ P z; Assumptions.LinearRieszObjects Measure.count model p γ α νm νρ armContrastMap binaryMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count)) ∧ Assumptions.ExpectationsIntegrable model γ α νm armContrastMap binaryMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count))`. -/
lemma concrete_binary_riesz_and_expectations {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat) (l u r : ℝ) (hl : 0 < l) :
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure Bool) (p P) binaryMeanScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.LinearRieszObjects (Measure.count : Measure Bool) model p γ α νm νρ armContrastMap binaryMeanScore
      (referenceFunctionDomain (μX.prod (Measure.count : Measure Bool))) ∧
    Assumptions.ExpectationsIntegrable model γ α νm armContrastMap binaryMeanScore
      (referenceFunctionDomain (μX.prod (Measure.count : Measure Bool))) := by
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  have hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact binary_candidate_admissible μX Phat phat hp r l u PQ.1 PQ.2 hPQ
  have hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1 := by
    intro PQ hPQ
    exact hPQ.2
  exact ⟨binary_linear_riesz_objects μX l u hl model p q hAdAll hNoShift,
    binary_expectations_integrable μX l u hl model p q hAdAll hNoShift⟩
end Papers.GeneralFunctional.AteRieszComponents
