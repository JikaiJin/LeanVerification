module

public import Papers.GeneralFunctional.AttScoreComponents
import all Papers.GeneralFunctional.AttScoreComponents

public section
open MeasureTheory
namespace Papers.GeneralFunctional.AttRieszComponents

/-- Assume [`p` represents the density of `P` relative to `μ`](hyp:hp); [`q` represents the density of `Q` relative to `μ`](hyp:hq); [`l` is positive](hyp:hl); [for almost every `z ∂μ`, `l` is at most `p z` and `p z` is at most `u`](hyp:hb); [for almost every `z ∂μ`, `|q z|` is at most `B`](hyp:hqB). Then [Actual represented training and target density bounds give population L2 membership and exact integrable target-to-training density-ratio pairing for every reference L2 function](goal). -/
lemma density_riesz_pairing {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ]
    (P Q : ProbabilityMeasure Z) (p q : Z → ℝ)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity μ Q q)
    (l u B : ℝ) (hl : 0 < l)
    (hb : ∀ᵐ z ∂μ,l ≤ p z ∧ p z ≤ u) (hqB : ∀ᵐ z ∂μ, |q z| ≤ B) :
    MemLp (fun z => q z/p z) 2 (P : Measure Z) ∧
    ∀ f : Z → ℝ, MemLp f 2 μ →
      Integrable f (Q : Measure Z) ∧
      Integrable (fun z => f z*(q z/p z)) (P : Measure Z) ∧
      (∫ z, f z ∂(Q : Measure Z)) = ∫ z, f z*(q z/p z) ∂(P : Measure Z) := by
  have hPUpper := TargetDifferentialComponents.measure_domination_of_density_upper μ P p hp u
    (hb.mono fun _ h => h.2)
  have hQUpper := TargetDifferentialComponents.measure_domination_of_density_upper μ Q q hq B
    (hqB.mono fun z h => (le_abs_self (q z)).trans h)
  have hWeightRef := AteApplicationComponents.ratio_memLp μ q p hq.1 hp.1 l B hl
    (hb.mono fun _ h => h.1) hqB
  have hWeight := hWeightRef.of_measure_le_smul ENNReal.ofReal_ne_top hPUpper
  refine ⟨hWeight,?_⟩
  intro f hf
  have hfP := hf.of_measure_le_smul ENNReal.ofReal_ne_top hPUpper
  have hfI := hf.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hfQ : Integrable f (Q : Measure Z) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hfI).of_measure_le_smul ENNReal.ofReal_ne_top hQUpper)
  refine ⟨hfQ,hfP.integrable_mul hWeight,?_⟩
  rw [GeneralUpperBiasComponents.represented_integral μ Q q f hq,
    GeneralUpperBiasComponents.represented_integral μ P p (fun z => f z*(q z/p z)) hp]
  apply integral_congr_ae
  filter_upwards [hb] with z hz
  have hpz : p z ≠ 0 := (hl.trans_le hz.1).ne'
  field_simp [hpz]


/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd), and [the almost-everywhere bounds `∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ B`](hyp:hqB). Then [The original fixed negative auxiliary-times-averaged-score derivative has population L2 membership and exact target integral agreement on every common raw-domain function](goal).

The conclusion in notation is `have w := fun z => -Definitions.selectedAlpha attAlphaSlice p q z * conditionalScoreDerivative Measure.count p AttScoreComponents.attMeanScore γ z; Measurable (Definitions.selectedAlpha attAlphaSlice p q) ∧ MemLp w 2 ↑(trainingMarginal P) ∧ ∀ f ∈ AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count), Integrable f ↑Q ∧ Integrable (fun z => f z * w z) ↑(trainingMarginal P) ∧ ∫ (z : X × PUnit.{u_2 + 1}), f z ∂↑Q = ∫ (z : X × PUnit.{u_2 + 1}), f z * w z ∂↑(trainingMarginal P)`. -/
lemma candidate_riesz_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u B : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q γ : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ B) :
    let w := fun z => -Definitions.selectedAlpha attAlphaSlice p q z *
      conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) p AttScoreComponents.attMeanScore γ z
    Measurable (Definitions.selectedAlpha attAlphaSlice p q) ∧
    MemLp w 2 (trainingMarginal P : Measure (X × PUnit)) ∧
    ∀ f ∈ AteRieszComponents.referenceFunctionDomain (μX.prod (Measure.count : Measure PUnit)),
      Integrable f (Q : Measure (X × PUnit)) ∧
      Integrable (fun z => f z*w z) (trainingMarginal P : Measure (X × PUnit)) ∧
      (∫ z, f z ∂(Q : Measure (X × PUnit))) = ∫ z, f z*w z ∂(trainingMarginal P : Measure (X × PUnit)) := by
  dsimp only
  let w := fun z => -Definitions.selectedAlpha attAlphaSlice p q z *
    conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) p AttScoreComponents.attMeanScore γ z
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure PUnit))
    (Measure.count : Measure (Bool × Bool)) P p hAd.2.1
  have hb := AttScoreComponents.candidate_control_marginal_bounds μX l u model P Q p q hAd
  obtain ⟨hW,hI⟩ := density_riesz_pairing (μX.prod (Measure.count : Measure PUnit))
    (trainingMarginal P) Q _ q hMarg hAd.2.2.1 (4*l) (4*u) B (by positivity)
      (hb.mono fun _ h => h.2) hqB
  have hAC : (trainingMarginal P : Measure (X × PUnit)) ≪ μX.prod (Measure.count : Measure PUnit) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hWRef : w =ᵐ[μX.prod (Measure.count : Measure PUnit)]
      (fun z => q z/marginalDensity (Measure.count : Measure (Bool × Bool)) p z) := by
    filter_upwards [hb] with z hz
    have hc : p (z,(false,false))+p (z,(false,true)) ≠ 0 := by
      have hh : 0 < p (z,(false,false))+p (z,(false,true)) := by linarith [hz.1.1]
      exact hh.ne'
    have hm : marginalDensity (Measure.count : Measure (Bool × Bool)) p z ≠ 0 := by
      have hh : 0 < marginalDensity (Measure.count : Measure (Bool × Bool)) p z := by linarith [hz.2.1]
      exact hh.ne'
    exact AttScoreComponents.fixed_weight_formula p q γ z hc hm
  have hWPop := hWRef.filter_mono hAC.ae_le
  have hAlpha : Definitions.selectedAlpha attAlphaSlice p q =
      (fun z => q z/(p (z,(false,false))+p (z,(false,true)))) := funext (AttScoreComponents.selected_alpha_formula p q)
  have hAM : Measurable (Definitions.selectedAlpha attAlphaSlice p q) := by
    rw [hAlpha]
    exact hAd.2.2.1.1.div ((hAd.2.1.1.comp (measurable_id.prodMk measurable_const)).add
      (hAd.2.1.1.comp (measurable_id.prodMk measurable_const)))
  refine ⟨hAM,hW.ae_eq hWPop.symm,?_⟩
  intro f hf
  obtain ⟨hFQ,hPair,hEq⟩ := hI f hf.2
  have hPairEq : (fun z => f z*(q z/marginalDensity (Measure.count : Measure (Bool × Bool)) p z)) =ᵐ[
      (trainingMarginal P : Measure (X × PUnit))] (fun z => f z*w z) := by
    filter_upwards [hWPop] with z hz
    rw [hz]
  exact ⟨hFQ,hPair.congr hPairEq,hEq.trans (integral_congr_ae hPairEq)⟩

/-- [Evaluation is linear on the original whole-function domain](goal) without asserting continuity of point evaluation on L2 classes. -/
lemma evaluation_linear_on {Z : Type*} (domain : Set (Z → ℝ)) (z : Z) :
    LinearOnDomain domain (fun h => h z) := by
  constructor
  · intro f _hf g _hg _hfg
    rfl
  · intro a f _hf _haf
    rfl

/-- Assume [positivity `0 < l`](hyp:hl), and [every pair in the model has its supplied selected training and target densities representing the two laws and has admitted integrable raw sections almost everywhere](hyp:hAdAll), and [the quantified bounds and implications `∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q PQ.2 z| ≤ B`](hyp:hqB). Then [Constructs the complete original ATT Riesz predicate using one dual on all actual population L2 classes and the unchanged fixed statistical weight](goal).

The conclusion in notation is `have γ := fun P => Definitions.selectedGamma attGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha attAlphaSlice (p P) (q Q); have νρ := fun P => conditionalScoreDerivative Measure.count (p P) AttScoreComponents.attMeanScore (γ P); have νm := fun P Q z => -α P Q z * νρ P z; Assumptions.LinearRieszObjects Measure.count model p γ α νm νρ (fun z h => h z) AttScoreComponents.attMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count))`. -/
lemma linear_riesz_objects {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u B : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (p : ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) → (X × PUnit) × (Bool × Bool) → ℝ)
    (q : ProbabilityMeasure (X × PUnit) → X × PUnit → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2))
    (hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q PQ.2 z| ≤ B) :
    let γ := fun P => Definitions.selectedGamma attGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha attAlphaSlice (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) (p P) AttScoreComponents.attMeanScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.LinearRieszObjects (Measure.count : Measure (Bool × Bool)) model p γ α νm νρ
      (fun z h => h z) AttScoreComponents.attMeanScore
      (AteRieszComponents.referenceFunctionDomain (μX.prod (Measure.count : Measure PUnit))) := by
  dsimp only
  let γ := fun P => Definitions.selectedGamma attGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha attAlphaSlice (p P) (q Q)
  let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) (p P) AttScoreComponents.attMeanScore (γ P)
  let νm := fun P Q z => -α P Q z*νρ P z
  intro PQ hPQ
  have hAd := hAdAll PQ hPQ
  obtain ⟨hDense,hGamma⟩ := AttScoreComponents.candidate_dense_domain μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd
  obtain ⟨_hAM,hW,hI⟩ := candidate_riesz_data μX l u B hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) (γ PQ.1) hAd (hqB PQ hPQ)
  have hρMeas := AttScoreComponents.score_derivative_measurable (p PQ.1) hAd.2.1.1 (γ PQ.1)
  have hρNZ := AttScoreComponents.candidate_score_derivative_nonzero μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd (γ PQ.1)
  obtain ⟨L,hPair⟩ := AteRieszComponents.population_pairing_dual PQ.1 (νm PQ.1 PQ.2) hW
  refine ⟨hDense,hGamma,fun z => evaluation_linear_on _ z,hρMeas,hρNZ,Filter.EventuallyEq.rfl,?_,hW,L,hPair,?_⟩
  · filter_upwards [hρNZ] with z hz
    change α PQ.1 PQ.2 z = -(-α PQ.1 PQ.2 z*νρ PQ.1 z)/νρ PQ.1 z
    change νρ PQ.1 z ≠ 0 at hz
    field_simp [hz]
  · intro f hf
    have hF := (hDense.2.2.2.1 f hf).2
    refine ⟨hF,?_⟩
    rw [hPair]
    calc
      (∫ z, (hF.toLp f : X × PUnit → ℝ) z*νm PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × PUnit))) =
          ∫ z, f z*νm PQ.1 PQ.2 z ∂(trainingMarginal PQ.1 : Measure (X × PUnit)) := by
        apply integral_congr_ae
        filter_upwards [hF.coeFn_toLp] with z hz
        rw [hz]
      _ = ∫ z, f z ∂(PQ.2 : Measure (X × PUnit)) := (hI f hf).2.2.symm

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [the almost-everywhere bounds `∀ᵐ (z : X × PUnit.{u_2 + 1}) ∂μX.prod Measure.count, |q z| ≤ B`](hyp:hqB). Then [Original candidate cell lower bounds and target-density bounds uniformly bound the original target-dependent auxiliary under the common reference](goal).

In notation: `∀ᵐ (z : X × PUnit.{u_2 + 1}) ∂μX.prod Measure.count, |Definitions.selectedAlpha attAlphaSlice p q z| ≤ B / (2 * l)`. -/
lemma candidate_alpha_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u B : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ B) :
    ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit),
      |Definitions.selectedAlpha attAlphaSlice p q z| ≤ B/(2*l) := by
  have hb := AttScoreComponents.candidate_control_marginal_bounds μX l u model P Q p q hAd
  filter_upwards [hb,hqB] with z hz hqz
  have hc : 0 < p (z,(false,false))+p (z,(false,true)) := by linarith [hz.1.1]
  rw [AttScoreComponents.selected_alpha_formula,abs_div,abs_of_pos hc]
  exact (div_le_div_of_nonneg_right hqz hc.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg (q z)).trans hqz) (by positivity) hz.1.1)

/-- Assume [positivity of `l`](hyp:hl); [the quantified bounds `∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll); [the quantified bounds `∀ PQ ∈ model, ∀ᵐ (z : X × PUnit.{u_2 + 1}) ∂μX.prod Measure.count, |q PQ.2 z| ≤ B`](hyp:hqB). Then [Proves all original ATT expectations clauses including every common-domain function and every pair of candidate laws in the mixed-bias integrand](goal).

In notation: `have γ := fun P => Definitions.selectedGamma attGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha attAlphaSlice (p P) (q Q); have νρ := fun P => conditionalScoreDerivative Measure.count (p P) AttScoreComponents.attMeanScore (γ P); have νm := fun P Q z => -α P Q z * νρ P z; Assumptions.ExpectationsIntegrable model γ α νm (fun z h => h z) AttScoreComponents.attMeanScore (AteRieszComponents.referenceFunctionDomain (μX.prod Measure.count))`. -/
lemma expectations_integrable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u B : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (p : ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) → (X × PUnit) × (Bool × Bool) → ℝ)
    (q : ProbabilityMeasure (X × PUnit) → X × PUnit → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2))
    (hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q PQ.2 z| ≤ B) :
    let γ := fun P => Definitions.selectedGamma attGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha attAlphaSlice (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) (p P) AttScoreComponents.attMeanScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    Assumptions.ExpectationsIntegrable model γ α νm (fun z h => h z) AttScoreComponents.attMeanScore
      (AteRieszComponents.referenceFunctionDomain (μX.prod (Measure.count : Measure PUnit))) := by
  dsimp only
  let γ := fun P => Definitions.selectedGamma attGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha attAlphaSlice (p P) (q Q)
  let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) (p P) AttScoreComponents.attMeanScore (γ P)
  let νm := fun P Q z => -α P Q z*νρ P z
  intro PQ hPQ
  have hAd := hAdAll PQ hPQ
  obtain ⟨_hAM,_hW,hI⟩ := candidate_riesz_data μX l u B hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) (γ PQ.1) hAd (hqB PQ hPQ)
  refine ⟨?_,AttScoreComponents.candidate_score_integrable μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd,?_⟩
  · intro f hf
    exact ⟨(hI f hf).1,(hI f hf).2.1⟩
  · intro RS hRS
    have hAdRS := hAdAll RS hRS
    obtain ⟨hAM,_hWR,_hIR⟩ := candidate_riesz_data μX l u B hl model RS.1 RS.2 (p RS.1) (q RS.2) (γ RS.1) hAdRS (hqB RS hRS)
    have hAlpha := candidate_alpha_bound μX l u B hl model RS.1 RS.2 (p RS.1) (q RS.2) hAdRS (hqB RS hRS)
    have hGP := AttScoreComponents.candidate_gamma_range μX l u hl model PQ.1 PQ.2 (p PQ.1) (q PQ.2) hAd
    have hGR := AttScoreComponents.candidate_gamma_range μX l u hl model RS.1 RS.2 (p RS.1) (q RS.2) hAdRS
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure PUnit))
      (Measure.count : Measure (Bool × Bool)) PQ.1 (p PQ.1) hAd.2.1
    have hAC : (trainingMarginal PQ.1 : Measure (X × PUnit)) ≪ μX.prod (Measure.count : Measure PUnit) := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hPullA := ae_of_ae_map measurable_fst.aemeasurable (hAlpha.filter_mono hAC.ae_le)
    have hPullP := ae_of_ae_map measurable_fst.aemeasurable (hGP.filter_mono hAC.ae_le)
    have hPullR := ae_of_ae_map measurable_fst.aemeasurable (hGR.filter_mono hAC.ae_le)
    have hScoreMeas (g : X × PUnit → ℝ) (hg : Measurable g) :
        Measurable (fun o : (X × PUnit) × (Bool × Bool) => AttScoreComponents.attMeanScore o (g o.1)) := by
      simp only [AttScoreComponents.attMeanScore.eq_def]
      have hMask : Measurable (fun b : Bool => if b then (0 : ℝ) else 1) := measurable_of_countable _
      have hY : Measurable (fun b : Bool => if b then (1 : ℝ) else 0) := measurable_of_countable _
      exact (hMask.comp (measurable_fst.comp measurable_snd)).mul
        ((hY.comp (measurable_snd.comp measurable_snd)).sub (hg.comp measurable_fst))
    have hMeas : Measurable (fun o : (X × PUnit) × (Bool × Bool) =>
        α RS.1 RS.2 o.1*(AttScoreComponents.attMeanScore o (γ RS.1 o.1)-AttScoreComponents.attMeanScore o (γ PQ.1 o.1))) :=
      (hAM.comp measurable_fst).mul ((hScoreMeas (γ RS.1) (AttScoreComponents.selected_gamma_measurable _ hAdRS.2.1.1)).sub
        (hScoreMeas (γ PQ.1) (AttScoreComponents.selected_gamma_measurable _ hAd.2.1.1)))
    apply Integrable.of_bound hMeas.aestronglyMeasurable (B/(2*l))
    filter_upwards [hPullA,hPullP,hPullR] with o ha hp hr
    change |α RS.1 RS.2 o.1*(AttScoreComponents.attMeanScore o (γ RS.1 o.1)-
      AttScoreComponents.attMeanScore o (γ PQ.1 o.1))| ≤ B/(2*l)
    have hDiffEq : AttScoreComponents.attMeanScore o (γ RS.1 o.1)-AttScoreComponents.attMeanScore o (γ PQ.1 o.1) =
        (if o.2.1 then (0 : ℝ) else 1)*(γ PQ.1 o.1-γ RS.1 o.1) := by
      simp only [AttScoreComponents.attMeanScore.eq_def]
      ring
    have hDiff : |AttScoreComponents.attMeanScore o (γ RS.1 o.1)-AttScoreComponents.attMeanScore o (γ PQ.1 o.1)| ≤ 1 := by
      rw [hDiffEq]
      cases o.2.1 <;> simp only [Bool.false_eq_true,↓reduceIte,one_mul,zero_mul,abs_zero]
      · exact abs_le.mpr ⟨by linarith [hp.1,hp.2,hr.1,hr.2],by linarith [hp.1,hp.2,hr.1,hr.2]⟩
      · norm_num
    rw [abs_mul]
    calc
      _ ≤ (B/(2*l))*1 := mul_le_mul ha hDiff (abs_nonneg _) ((abs_nonneg _).trans ha)
      _ = B/(2*l) := mul_one _

/-- With [`phat` representing the density of `Phat` relative to `(μX.prod Measure.count)`](hyp:hAnchor); [strict positivity of `l`](hyp:hl), [On the full lifted ATT model, the domain is dense in the actual training L2 space, contains the true regression and supports moment linearity; the score derivative is measurable and nonzero almost everywhere and agrees almost everywhere with the density-defined derivative; the auxiliary is its negative Riesz quotient almost everywhere, with an L2 representer of one continuous extension of every domain moment; domain moments, Riesz products, true scores and all ordered cross-law auxiliary-score differences are absolutely integrable](goal).

Derives both complete original Riesz and expectations predicates for the full original lifted ATT model with its original anchored and target density selectors. -/
lemma concrete_att_riesz_and_expectations {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (r l u : ℝ) (hl : 0 < l) :
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r l u) attTargetLaw
    let p := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod absentReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma attGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha attAlphaSlice (p P) (q Q)
    let νρ := fun P => conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) (p P) AttScoreComponents.attMeanScore (γ P)
    let νm := fun P Q z => -α P Q z*νρ P z
    let domain := AteRieszComponents.referenceFunctionDomain (μX.prod absentReference)
    Assumptions.LinearRieszObjects (Measure.count : Measure (Bool × Bool)) model p γ α νm νρ
      (fun z h => h z) AttScoreComponents.attMeanScore domain ∧
    Assumptions.ExpectationsIntegrable model γ α νm (fun z h => h z) AttScoreComponents.attMeanScore domain := by
  dsimp only
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r l u) attTargetLaw
  let p := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat
  let q := applicationDensity (μX.prod absentReference) (fun _ => True)
  have hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AttPresentationComponents.att_lifted_candidate_admissible μX Phat phat hAnchor r l u hl PQ.1 PQ.2 hPQ
  have hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q PQ.2 z| ≤ u/l := by
    intro PQ hPQ
    filter_upwards [AttScoreComponents.full_model_target_bounds μX phat r l u hl PQ.1 PQ.2 hPQ] with z hz
    change |applicationDensity (μX.prod absentReference) (fun _ => True) PQ.2 z| ≤ u/l
    rw [abs_of_nonneg (by linarith [hz.1])]
    exact hz.2
  exact ⟨linear_riesz_objects μX l u (u/l) hl model p q hAdAll hqB,
    expectations_integrable μX l u (u/l) hl model p q hAdAll hqB⟩

end Papers.GeneralFunctional.AttRieszComponents
