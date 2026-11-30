module
public import Papers.GeneralFunctional.PlmLawComponents
public import Papers.GeneralFunctional.T12
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PlmConditionalCovarianceComponents

/-- For [a measurable covariate space](hyp:X), [reference and observation probability laws](hyp:PX,P), [a represented density](hyp:p,hp), and [an integrable observation function](hyp:F,hF), [integration over a measurable covariate event](hyp:s,hs) equals [the covariate integral of its four weighted cell values](goal). -/
lemma covariate_set_integral {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool))
    (p F : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) P p)
    (hF : Integrable F (P : Measure ((X × Bool) × Bool)))
    (s : Set X) (hs : MeasurableSet s) :
    (∫ o in (fun o : (X × Bool) × Bool => o.1.1) ⁻¹' s, F o ∂(P : Measure _)) =
      ∫ x in s, ∑ d : Bool, ∑ y : Bool, F ((x,d),y)*p ((x,d),y) ∂(PX : Measure X) := by
  have hFi := (GeneralUpperBiasComponents.represented_integrable_iff
    (binaryReference (PX : Measure X)) P p F hp).mp hF
  have hCovMeas : Measurable (fun o : (X × Bool) × Bool => o.1.1) :=
    measurable_fst.comp measurable_fst
  rw [GeneralUpperBiasComponents.represented_set_integral
    (binaryReference (PX : Measure X)) P p F hp _
    (hCovMeas hs)]
  have hSet : (fun o : (X × Bool) × Bool => o.1.1) ⁻¹' s =
      (s ×ˢ (Set.univ : Set Bool)) ×ˢ (Set.univ : Set Bool) := by ext o; simp
  rw [hSet]
  dsimp only [binaryReference] at hFi ⊢
  rw [setIntegral_prod _ (s := s ×ˢ (Set.univ : Set Bool))
    (t := Set.univ) hFi.integrableOn]
  simp only [Measure.restrict_univ]
  rw [setIntegral_prod _ (s := s) (t := Set.univ) hFi.integral_prod_left.integrableOn]
  simp only [Measure.restrict_univ,integral_count]

/-- For [a measurable covariate space](hyp:X), [probability laws](hyp:PX,P), [a represented density](hyp:p,hp), [the fixed marginal identity](hyp:hX), and [an integrable observation function](hyp:F,hF), [the actual conditional expectation has a measurable integrable covariate factor equal almost everywhere to the weighted four-cell sum](goal). -/
lemma conditional_factor_cell_sum {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool))
    (p F : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) P p)
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable = PX)
    (hF : Integrable F (P : Measure ((X × Bool) × Bool))) :
    ∃ g : X → ℝ, Measurable g ∧ Integrable g (PX : Measure X) ∧
      ((P : Measure ((X × Bool) × Bool))[F |
        MeasurableSpace.comap (fun o => o.1.1) (inferInstance : MeasurableSpace X)]) =
        (fun o => g o.1.1) ∧
      ∀ᵐ x ∂(PX : Measure X), g x = ∑ d : Bool, ∑ y : Bool, F ((x,d),y)*p ((x,d),y) := by
  have hCovMeas : Measurable (fun o : (X × Bool) × Bool => o.1.1) :=
    measurable_fst.comp measurable_fst
  have hMap : (P : Measure ((X × Bool) × Bool)).map (fun o => o.1.1) = (PX : Measure X) := by
    change (P.map (measurable_fst.comp measurable_fst).aemeasurable : Measure X) = (PX : Measure X)
    rw [hX]
  have hσ := hCovMeas.comap_le
  obtain ⟨g,hg,hFactor⟩ :=
    (stronglyMeasurable_condExp (μ := (P : Measure ((X × Bool) × Bool)))
      (m := MeasurableSpace.comap (fun o => o.1.1) (inferInstance : MeasurableSpace X))
      (f := F)).exists_eq_measurable_comp (f := fun o : (X × Bool) × Bool => o.1.1)
  have hCInt : Integrable (fun o => g o.1.1) (P : Measure ((X × Bool) × Bool)) := by
    change Integrable (g ∘ (fun o : (X × Bool) × Bool => o.1.1)) (P : Measure ((X × Bool) × Bool))
    rw [← hFactor]
    exact integrable_condExp
  have hgInt : Integrable g (PX : Measure X) := by
    rw [← hMap]
    exact (integrable_map_measure hg.aestronglyMeasurable hCovMeas.aemeasurable).mpr hCInt
  have hFi := (GeneralUpperBiasComponents.represented_integrable_iff
    (binaryReference (PX : Measure X)) P p F hp).mp hF
  have hSumInt : Integrable (fun x => ∑ d : Bool, ∑ y : Bool, F ((x,d),y)*p ((x,d),y))
      (PX : Measure X) := by
    simpa only [integral_count] using hFi.integral_prod_left.integral_prod_left
  refine ⟨g,hg.measurable,hgInt,hFactor,?_⟩
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hgInt hSumInt
  intro s hs _hfinite
  have hsσ : MeasurableSet[MeasurableSpace.comap (fun o : (X × Bool) × Bool => o.1.1)
      (inferInstance : MeasurableSpace X)] ((fun o => o.1.1) ⁻¹' s) := ⟨s,hs,rfl⟩
  have hCE := setIntegral_condExp hσ hF hsσ
  rw [hFactor] at hCE
  have hMapInt := setIntegral_map (μ := (P : Measure ((X × Bool) × Bool)))
    (g := fun o => o.1.1) (f := g) hs hg.aestronglyMeasurable hCovMeas.aemeasurable
  rw [hMap] at hMapInt
  exact hMapInt.trans (hCE.trans (covariate_set_integral PX P p F hp hF s hs))

/-- For [a measurable covariate space](hyp:X) and [a binary-outcome probability law](hyp:P), [the joint law is dominated by its actual covariate marginal times Boolean counting measure](goal). -/
lemma joint_ac_marginal_count {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × Bool)) :
    (P : Measure (X × Bool)) ≪ (trainingMarginal P : Measure X).prod (Measure.count : Measure Bool) := by
  intro s hs
  have hOuter : ∀ᵐ x ∂(trainingMarginal P : Measure X), ∀ d : Bool, (x,d) ∉ s := by
    filter_upwards [Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp hs)] with x hx
    exact Measure.ae_count_iff.mp hx
  have hPull : ∀ᵐ o ∂(P : Measure (X × Bool)), ∀ d : Bool, (o.1,d) ∉ s :=
    ae_of_ae_map measurable_fst.aemeasurable hOuter
  exact measure_eq_zero_iff_ae_notMem.mpr (hPull.mono fun o ho => ho o.2)

/-- For [a measurable covariate space](hyp:X), [covariate and joint probability laws](hyp:PX,P), and [their fixed marginal identity](hyp:hX), [the joint law is dominated by PX times both Boolean counting measures](goal). -/
lemma fixed_marginal_binary_ac {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool))
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable = PX) :
    (P : Measure ((X × Bool) × Bool)) ≪ binaryReference (PX : Measure X) := by
  have hCov : trainingMarginal (trainingMarginal P) = PX :=
    (PlmLawComponents.double_marginal P).trans hX
  have hMarg := joint_ac_marginal_count (trainingMarginal P)
  rw [hCov] at hMarg
  exact (joint_ac_marginal_count P).trans (hMarg.prod Measure.AbsolutelyContinuous.rfl)

/-- For [a covariate dimension](hyp:K), [covariate and binary joint laws](hyp:PX,P), and [the fixed marginal identity](hyp:hX), [the existing selected PLM density represents the actual joint law](goal); no separate domination or supplied-density premise is needed. -/
lemma selected_plm_density_represents {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable = PX) :
    RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P (plmDensity PX P) := by
  let μ := binaryReference (PX : Measure (AteCube K))
  let : SigmaFinite μ := by dsimp only [μ,binaryReference]; infer_instance
  let p := fun o => ((P : Measure ((AteCube K × Bool) × Bool)).rnDeriv μ o).toReal
  have hAC := fixed_marginal_binary_ac PX P hX
  have hRN : (fun o => ENNReal.ofReal (p o)) =ᵐ[μ]
      (P : Measure ((AteCube K × Bool) × Bool)).rnDeriv μ := by
    filter_upwards [Measure.rnDeriv_ne_top (P : Measure ((AteCube K × Bool) × Bool)) μ] with o ho
    exact ENNReal.ofReal_toReal ho
  have hp : RepresentsDensity μ P p := by
    refine ⟨(Measure.measurable_rnDeriv _ _).ennreal_toReal,
      ae_of_all _ (fun _ => ENNReal.toReal_nonneg),?_⟩
    exact (withDensity_congr_ae hRN).trans (Measure.withDensity_rnDeriv_eq _ _ hAC)
  exact ApplicationDensityComponents.application_density_represents μ (fun _ => True) P p hp

/-- For [a covariate dimension](hyp:K), [covariate and binary joint laws](hyp:PX,P), and [the fixed marginal identity](hyp:hX), [both existing PLM selectors equal the actual treatment and outcome conditional expectations given X almost everywhere](goal). -/
lemma selected_plm_means_condExp {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable = PX) :
    ((P : Measure ((AteCube K × Bool) × Bool))[fun o => if o.1.2 then (1 : ℝ) else 0 |
      MeasurableSpace.comap (fun o => o.1.1) (inferInstance : MeasurableSpace (AteCube K))])
        =ᵐ[(P : Measure ((AteCube K × Bool) × Bool))] (fun o => plmG PX P o.1.1) ∧
    ((P : Measure ((AteCube K × Bool) × Bool))[fun o => if o.2 then (1 : ℝ) else 0 |
      MeasurableSpace.comap (fun o => o.1.1) (inferInstance : MeasurableSpace (AteCube K))])
        =ᵐ[(P : Measure ((AteCube K × Bool) × Bool))] (fun o => plmQ PX P o.1.1) := by
  let p := plmDensity PX P
  have hp := selected_plm_density_represents PX P hX
  let FT : (AteCube K × Bool) × Bool → ℝ := fun o => if o.1.2 then 1 else 0
  let FY : (AteCube K × Bool) × Bool → ℝ := fun o => if o.2 then 1 else 0
  have hBool : Measurable (fun d : Bool => if d then (1 : ℝ) else 0) := measurable_of_countable _
  have hTI : Integrable FT (P : Measure ((AteCube K × Bool) × Bool)) := by
    apply Integrable.of_bound (hBool.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable 1
    exact ae_of_all _ (fun o => by cases h : o.1.2 <;> simp [h])
  have hYI : Integrable FY (P : Measure ((AteCube K × Bool) × Bool)) := by
    apply Integrable.of_bound (hBool.comp measurable_snd).aestronglyMeasurable 1
    exact ae_of_all _ (fun o => by cases h : o.2 <;> simp [h])
  obtain ⟨g,_hgm,_hgi,hTFactor,hTSum⟩ := conditional_factor_cell_sum PX P p FT hp hX hTI
  obtain ⟨q,_hqm,_hqi,hYFactor,hYSum⟩ := conditional_factor_cell_sum PX P p FY hp hX hYI
  have hMeans : ∀ᵐ x ∂(PX : Measure (AteCube K)), g x = plmG PX P x ∧ q x = plmQ PX P x := by
    filter_upwards [hTSum,hYSum,PlmLawComponents.covariate_mass_one PX P p hp hX] with x ht hy hm
    constructor
    · change g x = binaryPropensity p x
      simpa [FT,Fintype.sum_bool,binaryPropensity,binaryTreatmentMass,hm,add_comm] using ht
    · change q x = PlmLawComponents.rawOutcomeMean p x
      simpa [FY,Fintype.sum_bool,PlmLawComponents.rawOutcomeMean,hm,add_comm] using hy
  have hCovMeas : Measurable (fun o : (AteCube K × Bool) × Bool => o.1.1) :=
    measurable_fst.comp measurable_fst
  have hMap : (P : Measure ((AteCube K × Bool) × Bool)).map (fun o => o.1.1) =
      (PX : Measure (AteCube K)) := by
    change (P.map (measurable_fst.comp measurable_fst).aemeasurable : Measure (AteCube K)) = _
    rw [hX]
  have hPull : ∀ᵐ o ∂(P : Measure ((AteCube K × Bool) × Bool)),
      g o.1.1 = plmG PX P o.1.1 ∧ q o.1.1 = plmQ PX P o.1.1 := by
    apply ae_of_ae_map (μ := (P : Measure ((AteCube K × Bool) × Bool)))
      (f := fun o => o.1.1) (p := fun x => g x = plmG PX P x ∧ q x = plmQ PX P x)
      hCovMeas.aemeasurable
    rw [hMap]
    exact hMeans
  constructor
  · change (P : Measure ((AteCube K × Bool) × Bool))[FT | _] =ᵐ[_] _
    rw [hTFactor]
    exact hPull.mono fun _ ho => ho.1
  · change (P : Measure ((AteCube K × Bool) × Bool))[FY | _] =ᵐ[_] _
    rw [hYFactor]
    exact hPull.mono fun _ ho => ho.2

/-- For [a dimension](hyp:K), [covariate and observation probability laws](hyp:PX,P), and [the original PLM law condition](hyp:hPLM), [the current ECC target is the integrable actual conditional-mean residual product and its integrated conditional covariance](goal), on the entire original PLM domain. -/
lemma plm_ecc_target_conditional_covariance {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (hPLM : PlmLawCondition PX P) :
    let R := fun o : (AteCube K × Bool) × Bool =>
      ((if o.1.2 then (1 : ℝ) else 0) -
        ((P : Measure ((AteCube K × Bool) × Bool))[fun v => if v.1.2 then (1 : ℝ) else 0 | (MeasurableSpace.comap (fun o : (AteCube K × Bool) × Bool => o.1.1) (inferInstance : MeasurableSpace (AteCube K)))]) o) *
      ((if o.2 then (1 : ℝ) else 0) -
        ((P : Measure ((AteCube K × Bool) × Bool))[fun v => if v.2 then (1 : ℝ) else 0 | (MeasurableSpace.comap (fun o : (AteCube K × Bool) × Bool => o.1.1) (inferInstance : MeasurableSpace (AteCube K)))]) o)
    Integrable R (P : Measure ((AteCube K × Bool) × Bool)) ∧
      Definitions.PlmEccTarget PX P = ∫ o, R o ∂(P : Measure ((AteCube K × Bool) × Bool)) ∧
      Definitions.PlmEccTarget PX P = ∫ o,
        ((P : Measure ((AteCube K × Bool) × Bool))[R | (MeasurableSpace.comap (fun o : (AteCube K × Bool) × Bool => o.1.1) (inferInstance : MeasurableSpace (AteCube K)))]) o
          ∂(P : Measure ((AteCube K × Bool) × Bool)) := by
  let R := fun o : (AteCube K × Bool) × Bool =>
    ((if o.1.2 then (1 : ℝ) else 0) -
      ((P : Measure ((AteCube K × Bool) × Bool))[fun v => if v.1.2 then (1 : ℝ) else 0 | (MeasurableSpace.comap (fun o : (AteCube K × Bool) × Bool => o.1.1) (inferInstance : MeasurableSpace (AteCube K)))]) o) *
    ((if o.2 then (1 : ℝ) else 0) -
      ((P : Measure ((AteCube K × Bool) × Bool))[fun v => if v.2 then (1 : ℝ) else 0 | (MeasurableSpace.comap (fun o : (AteCube K × Bool) × Bool => o.1.1) (inferInstance : MeasurableSpace (AteCube K)))]) o)
  let F := fun o : (AteCube K × Bool) × Bool =>
    ((if o.1.2 then (1 : ℝ) else 0)-plmG PX P o.1.1)*
    ((if o.2 then (1 : ℝ) else 0)-plmQ PX P o.1.1)
  have hMeans := selected_plm_means_condExp PX P hPLM.1
  have hEq : R =ᵐ[(P : Measure ((AteCube K × Bool) × Bool))] F := by
    filter_upwards [hMeans.1,hMeans.2] with o ht hy
    dsimp only [R,F]
    rw [ht,hy]
  have hFI := (PlmLawComponents.actual_target_raw_integral PX P (plmDensity PX P)
    (selected_plm_density_represents PX P hPLM.1) hPLM.1).1
  have hRI : Integrable R (P : Measure ((AteCube K × Bool) × Bool)) := hFI.congr hEq.symm
  have hTarget : Definitions.PlmEccTarget PX P = ∫ o, R o ∂(P : Measure ((AteCube K × Bool) × Bool)) :=
    integral_congr_ae hEq.symm
  have hσ : (MeasurableSpace.comap (fun o : (AteCube K × Bool) × Bool => o.1.1) (inferInstance : MeasurableSpace (AteCube K))) ≤ (inferInstance : MeasurableSpace ((AteCube K × Bool) × Bool)) :=
    (measurable_fst.comp measurable_fst).comap_le
  exact ⟨hRI,hTarget,hTarget.trans (integral_condExp hσ).symm⟩

/-- For [a measurable observation space](hyp:E), [a target](hyp:target), [sample count and quantile level](hyp:n,ξ), and [nested candidate classes](hyp:small,large,hsub), [the actual measurable-estimator single-sample quantile risk is monotone under class inclusion](goal). -/
lemma single_sample_risk_mono {E : Type*} [MeasurableSpace E]
    (target : ProbabilityMeasure E → ℝ) (n : ℕ) (ξ : ℝ)
    (small large : Set (ProbabilityMeasure E)) (hsub : small ⊆ large) :
    singleSampleQuantileRisk target n ξ small ≤ singleSampleQuantileRisk target n ξ large := by
  unfold singleSampleQuantileRisk
  refine iInf_mono fun f => ?_
  refine iSup_le fun P => ?_
  exact le_iSup_of_le ⟨P.val,hsub P.property⟩ le_rfl

/-- For [positive-dimensional uniform cube covariates](hyp:K,PX,hU,hpar), [a represented PLM anchor](hyp:Phat,phat,hp,hplm), [density and overlap constants and a quantile level](hyp:c,l,u,ξ), [chosen bounded mean versions](hyp:g,q,hg,hq,hoverlap), and [the anchor density bounds](hyp:hb), [the complete original PLM lower rate holds on the full anchored PLM neighborhood](goal). The existing statistical target, candidate-law norms, all sufficiently large sample sizes and arbitrarily small positive nuisance radii remain unchanged; no parametric floor is imposed. -/
theorem PlmNumeratorFullNeighborhood (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure _) = ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure _)) Phat phat)
    (hplm : PlmLawCondition PX Phat)
    (c l u ξ : ℝ) (hpar : Assumptions.PlmDimensionQuantile K ξ)
    (g q : AteCube K → ℝ)
    (hg : g =ᵐ[(PX : Measure (AteCube K))] plmG PX Phat)
    (hq : q =ᵐ[(PX : Measure (AteCube K))] plmQ PX Phat)
    (hoverlap : 0 < c ∧ c < 1/2 ∧ ∀ x,
      c ≤ g x ∧ g x ≤ 1-c ∧ c ≤ q x ∧ q x ≤ 1-c)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂binaryReference (PX : Measure _), l ≤ phat o ∧ phat o ≤ u) :
    -- @realizes \eps_0(fixed positive radius ceiling before sample size and radii)
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∃ n₀ : ℕ,
    -- @realizes \eps_{n,q}(positive outcome-mean radius with no lower floor)
    ∀ n ≥ n₀, 0 < n → ∀ εg εq : ℝ≥0,
      0 < εg → 0 < εq → (εg : ℝ) ≤ ε₀ → (εq : ℝ) ≤ ε₀ →
      ENNReal.ofReal (C * ((εg : ℝ) * (εq : ℝ) + (Real.sqrt n)⁻¹)) ≤
        singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ
          (plmNeighborhoodClass PX Phat εg εq)    := by
  obtain ⟨r,ε₀,C,_hr,hε₀,hC,n₀,hRate⟩ := Papers.GeneralFunctional.PlmNumerator
    K PX hU Phat phat hp hplm c l u ξ hpar g q hg hq hoverlap hb
  refine ⟨ε₀,C,hε₀,hC,n₀,?_⟩
  intro n hnn hn εg εq hεg hεq hgb hqb
  exact (hRate n hnn hn εg εq hεg hεq hgb hqb).trans
    (single_sample_risk_mono (Definitions.PlmEccTarget PX) n ξ _ _ Set.inter_subset_left)

end Papers.GeneralFunctional.PlmConditionalCovarianceComponents
#print axioms Papers.GeneralFunctional.PlmConditionalCovarianceComponents.covariate_set_integral

#print axioms Papers.GeneralFunctional.PlmConditionalCovarianceComponents.conditional_factor_cell_sum

#print axioms Papers.GeneralFunctional.PlmConditionalCovarianceComponents.joint_ac_marginal_count
#print axioms Papers.GeneralFunctional.PlmConditionalCovarianceComponents.fixed_marginal_binary_ac

#print axioms Papers.GeneralFunctional.PlmConditionalCovarianceComponents.selected_plm_density_represents
#print axioms Papers.GeneralFunctional.PlmConditionalCovarianceComponents.selected_plm_means_condExp

#print axioms Papers.GeneralFunctional.PlmConditionalCovarianceComponents.plm_ecc_target_conditional_covariance
#print axioms Papers.GeneralFunctional.PlmConditionalCovarianceComponents.single_sample_risk_mono
#print axioms Papers.GeneralFunctional.PlmConditionalCovarianceComponents.PlmNumeratorFullNeighborhood
