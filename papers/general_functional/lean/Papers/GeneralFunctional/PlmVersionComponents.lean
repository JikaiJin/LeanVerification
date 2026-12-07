module
public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Papers.GeneralFunctional.PlmParametricComponents
public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PlmVersionComponents
open PlmLawComponents PlmNonlinearComponents PlmProductComponents PlmParametricComponents

/-- [The density p represents the binary observation law](hyp:hp), which has [the partial linear form with covariate marginal PX](hyp:hPLM). Take [a positive margin c](hyp:hc) with [c less than one half](hyp:hhalf), and assume [the selected treatment mean lies between c and one minus c almost everywhere under PX](hyp:hOverlap). Then [the average raw treatment variance is at least c times one minus c and is strictly positive](goal). No selected values on null covariate fibres are constrained. -/
lemma anchor_variance_positive_of_ae_overlap {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P p)
    (hPLM : PlmLawCondition PX P) (c : ℝ) (hc : 0 < c) (hhalf : c < 1/2)
    (hOverlap : ∀ᵐ x ∂(PX : Measure (AteCube K)), c ≤ plmG PX P x ∧ plmG PX P x ≤ 1-c) :
    c*(1-c) ≤ (∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) ∧
    0 < (∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) := by
  have hI := PlmLawComponents.variance_integrable PX P p hp hPLM.1
  have hG := (PlmLawComponents.actual_plm_means PX P p hp).1
  have hLower : ∀ᵐ x ∂(PX : Measure (AteCube K)), c*(1-c) ≤ binaryPropensity p x*(1-binaryPropensity p x) := by
    filter_upwards [hG,hOverlap] with x hx hB
    rw [hx] at hB
    nlinarith [mul_nonneg (sub_nonneg.mpr hB.1) (sub_nonneg.mpr hB.2)]
  have hIntegral := integral_mono_ae (integrable_const (c*(1-c))) hI hLower
  have hBound : c*(1-c) ≤ (∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) := by
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using hIntegral
  exact ⟨hBound,(mul_pos hc (by linarith)).trans_le hBound⟩

/-- Consider [uniform covariates on the unit cube](hyp:hU) and [a density representing the anchor Phat](hyp:hp) with [the partial linear law condition](hyp:hPLM). Assume [positive dimension and a quantile strictly between one half and one](hyp:hpar), [positive average raw treatment variance](hyp:hVariance), [positive bounded anchor density](hyp:hBox), and [a positive local density radius](hyp:hr). Then [one positive constant and radius ceiling give the product lower bound](goal). They are fixed before every positive sample count and both nuisance radii below the ceiling. The target, candidate-law error norms and local law class are unchanged. -/
lemma product_rate_of_positive_variance (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K))=ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)) (p : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p) (hPLM : PlmLawCondition PX Phat)
    (l U r ξ : ℝ) (hpar : Assumptions.PlmDimensionQuantile K ξ)
    (hVariance : 0 < (∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))))
    (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U) (hr : 0 < r) :
    ∃ ε₀ C : ℝ,0 < ε₀ ∧ 0 < C ∧ ∀ n : ℕ,0 < n → ∀ εg εq : ℝ≥0,
      (εg : ℝ) ≤ ε₀ → (εq : ℝ) ≤ ε₀ →
      ENNReal.ofReal (C*((εg : ℝ)*(εq : ℝ))) ≤
        singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ
          (plmNeighborhoodClass PX Phat εg εq ∩
            applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U)) := by
  let S := ∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))
  have hS : 0 < S := hVariance
  refine ⟨parameterCap l r,S/2,parameter_cap_positive l r hBox.1 hr,half_pos hS,?_⟩
  intro n hn εg εq hεg hεq
  exact product_lower_bound K hpar.1 PX hU Phat p hp hPLM l U r ξ hBox hr hpar.2 n hn εg εq hεg hεq

/-- For [an anchor density representing Phat](hyp:hp) under [the partial linear law condition](hyp:hPLM), assume [positive bounded anchor density](hyp:hBox), [a positive local density radius](hyp:hr), [positive average raw treatment variance](hyp:hVariance), and [a quantile level strictly between one half and one](hyp:hξ). Then [one positive constant gives the root-n quantile lower rate for every positive sample count and every pair of nuisance radii](goal), including zero radii, on the original local candidate-law class. -/
lemma root_rate_of_positive_variance {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (hPLM : PlmLawCondition PX Phat) (l U r ξ : ℝ)
    (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U)
    (hr : 0 < r) (hVariance : 0 < (∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K)))) (hξ : 1/2 < ξ ∧ ξ < 1) :
    ∃ C : ℝ,0 < C ∧ ∀ n : ℕ,0 < n → ∀ εg εq : ℝ≥0,
      ENNReal.ofReal (C*(Real.sqrt n)⁻¹) ≤ singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ
        (plmNeighborhoodClass PX Phat εg εq ∩
          applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U)) := by
  classical
  let μ := binaryReference (PX : Measure (AteCube K))
  let h := interactionProfile p
  let S := ∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))
  have hS : 0 < S := hVariance
  have hPos : ∀ᵐ o ∂μ,0 < p o := hBox.2.2.mono fun o ho => hBox.1.trans_le ho.1
  obtain ⟨θ,f,_hf,_hReg,hFacts,_hAnchorTarget⟩ := original_plm_factorization_and_target PX Phat p hp hPos hPLM
  have hFactor := hFacts.mono fun x hx => hx.2
  let C_H := (4/l)*(∫ o,(h o)^2 ∂μ)
  have hC_H : 0 ≤ C_H := mul_nonneg (div_nonneg (by norm_num) hBox.1.le) (integral_nonneg fun _ => sq_nonneg _)
  let δ := (2*ξ-1)^2/4
  have hδ := RateArithmeticComponents.testing_budget_range ξ hξ
  have hδ0 : 0 < δ := hδ.1
  obtain ⟨a,ha,haCap,_ha1,haBudget⟩ := ParametricPathComponents.positive_confidence_amplitude C_H δ (parameterCap l r)
    hC_H hδ0 (parameter_cap_positive l r hBox.1 hr)
  refine ⟨a*S,mul_pos ha hS,?_⟩
  intro n hn εg εq
  let t := a/Real.sqrt (n : ℝ)
  have hAmp := ParametricPathComponents.rootn_confidence_budget n hn C_H a δ (parameterCap l r) ha haCap haBudget
  have ht : 0 < t := hAmp.1
  have htCap : |t| ≤ parameterCap l r := by simpa only [abs_of_pos ht] using hAmp.2.1
  have hmCap : |(-t)| ≤ parameterCap l r := by simpa only [abs_neg] using htCap
  obtain ⟨Pplus,hRepP,hXP,hLocalP,hFitsP,hTP⟩ := interaction_candidate PX Phat p hp hPLM.1 θ hFactor l U r hBox t htCap
  obtain ⟨Pminus,hRepM,hXM,hLocalM,hFitsM,hTM⟩ := interaction_candidate PX Phat p hp hPLM.1 θ hFactor l U r hBox (-t) hmCap
  have hPosM : ∀ᵐ o ∂μ,0 < interactionDensity p (-t) o :=
    (density_bounds PX Phat p hp hPLM.1 l U r hBox (-t) hmCap).mono fun o ho => (half_pos hBox.1).trans_le ho.1
  have hDouble : RepresentsDensity μ Pplus (interactionDensity p (-(-t))) := by simpa only [neg_neg] using hRepP
  have hHell := iid_hellinger_bound PX Phat Pminus Pplus p hp hPLM.1 (-t) l hBox.1 (hBox.2.2.mono fun o ho => ho.1)
    hRepM hDouble hPosM n
  have hBudget : Causalean.Stat.Minimax.hellingerSqMeasure
      (Measure.pi (fun _ : Fin n => (Pminus : Measure ((AteCube K × Bool) × Bool))))
      (Measure.pi (fun _ : Fin n => (Pplus : Measure ((AteCube K × Bool) × Bool)))) ≤ δ := by
    have hB : C_H*(n : ℝ)*t^2 ≤ δ := hAmp.2.2
    have hSame : Causalean.Stat.Minimax.hellingerSqMeasure
        (Measure.pi (fun _ : Fin n => (Pminus : Measure ((AteCube K × Bool) × Bool))))
        (Measure.pi (fun _ : Fin n => (Pplus : Measure ((AteCube K × Bool) × Bool)))) ≤ C_H*(n : ℝ)*t^2 := by
      simpa only [neg_sq] using hHell
    exact hSame.trans hB
  let Q : PUnit.{1} → ProbabilityMeasure ((AteCube K × Bool) × Bool) := fun _ => Pplus
  have hTP' : Definitions.PlmEccTarget PX Pplus=(θ+t)*S := hTP
  have hTM' : Definitions.PlmEccTarget PX Pminus=(θ-t)*S := by
    change Definitions.PlmEccTarget PX Pminus=(θ+ -t)*S at hTM
    exact hTM.trans (by ring)
  have hSep : ∀ a : PUnit.{1},Definitions.PlmEccTarget PX Pminus+2*(t*S) ≤ Definitions.PlmEccTarget PX (Q a) := by
    intro a
    change Definitions.PlmEccTarget PX Pminus+2*(t*S) ≤ Definitions.PlmEccTarget PX Pplus
    rw [hTM',hTP']
    nlinarith
  let PnPlus : Measure (Fin n → ((AteCube K × Bool) × Bool)) := Measure.pi (fun _ : Fin n => (Pplus : Measure ((AteCube K × Bool) × Bool)))
  let PnMinus : Measure (Fin n → ((AteCube K × Bool) × Bool)) := Measure.pi (fun _ : Fin n => (Pminus : Measure ((AteCube K × Bool) × Bool)))
  have hMix : (PMF.uniformOfFintype PUnit.{1}).toMeasure.bind (fun _ : PUnit.{1} => PnPlus)=PnPlus := by
    simp [Measure.bind_const]
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure PnMinus
      ((PMF.uniformOfFintype PUnit.{1}).toMeasure.bind (fun _ : PUnit.{1} => PnPlus)) ≤ δ := by
    rw [hMix]
    exact hBudget
  have hSlack : 1-ξ < (1-Real.sqrt (δ*(1-δ/4)))/2 := by
    simpa only [Definitions.TestingQuantileSlack,δ] using testing_quantile_slack_strict ξ hξ
  have hRate := PlmProductComponents.finite_mixture_quantile_bound (Definitions.PlmEccTarget PX) n ξ (t*S) δ hξ.2
    (plmNeighborhoodClass PX Phat εg εq ∩ applicationLawClass μ (fun _ => True) p r (l/2) (2*U))
    Pminus ⟨hFitsM εg εq,hLocalM⟩ Q (fun _ => ⟨hFitsP εg εq,hLocalP⟩) hSep hH
    (by change (2*ξ-1)^2/4 < 2;linarith [hδ.2]) hSlack
  have hScale : t*S=(a*S)*(Real.sqrt n)⁻¹ := by dsimp only [t];ring
  simpa only [hScale] using hRate

/-- Consider [uniform covariates on the unit cube](hyp:hU) and [a density representing the anchor Phat](hyp:hp) with [the partial linear law condition](hyp:hPLM). Assume [positive dimension and an interior quantile level](hyp:hpar), [almost-everywhere overlap of both selected means with a positive margin below one half](hyp:hOverlap), [positive bounded anchor density](hyp:hBox), and [a positive local density radius](hyp:hr). Then [one positive constant and radius ceiling give the full lower bound](goal), uniformly before every positive sample count and both radii below the ceiling. The bound is proportional to the product of the nuisance radii plus the inverse square root of sample size. -/
lemma full_rate_of_ae_overlap (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K))=ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)) (p : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p) (hPLM : PlmLawCondition PX Phat)
    (c l U r ξ : ℝ) (hpar : Assumptions.PlmDimensionQuantile K ξ)
    (hOverlap : 0 < c ∧ c < 1/2 ∧ ∀ᵐ x ∂(PX : Measure (AteCube K)),
      c ≤ plmG PX Phat x ∧ plmG PX Phat x ≤ 1-c ∧
      c ≤ plmQ PX Phat x ∧ plmQ PX Phat x ≤ 1-c)
    (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U) (hr : 0 < r) :
    ∃ ε₀ C : ℝ,0 < ε₀ ∧ 0 < C ∧ ∀ n : ℕ,0 < n → ∀ εg εq : ℝ≥0,
      (εg : ℝ) ≤ ε₀ → (εq : ℝ) ≤ ε₀ →
      ENNReal.ofReal (C*((εg : ℝ)*(εq : ℝ)+(Real.sqrt n)⁻¹)) ≤
        singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ
          (plmNeighborhoodClass PX Phat εg εq ∩
            applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U))  := by
  have hVariance := (anchor_variance_positive_of_ae_overlap PX Phat p hp hPLM c hOverlap.1 hOverlap.2.1
    (hOverlap.2.2.mono fun _ hx => ⟨hx.1,hx.2.1⟩)).2
  obtain ⟨ε₀,Cp,hε₀,hCp,hProduct⟩ := product_rate_of_positive_variance K PX hU Phat p hp hPLM l U r ξ hpar hVariance hBox hr
  obtain ⟨Cr,hCr,hRoot⟩ := root_rate_of_positive_variance PX Phat p hp hPLM l U r ξ hBox hr hVariance hpar.2
  refine ⟨ε₀,min Cp Cr/2,hε₀,half_pos (lt_min hCp hCr),?_⟩
  intro n hn εg εq hεg hεq
  exact PlmParametricComponents.combine_positive_rates Cp Cr _ _ (by positivity) (by positivity) _
    (hProduct n hn εg εq hεg hεq) (hRoot n hn εg εq)

/-- Consider [uniform covariates on the unit cube](hyp:hU) and [a density representing the anchor Phat](hyp:hp) with [the partial linear law condition](hyp:hplm). Assume [positive dimension and a quantile strictly between one half and one](hyp:hpar), [almost-everywhere overlap of both selected means with a positive margin below one half](hyp:hoverlap), and [positive bounded anchor density](hyp:hb). Then [the PLM quantile lower bound holds](goal). A positive local radius, radius ceiling, constant and sample threshold precede both arbitrarily small positive nuisance radii. The bound uses their product plus the inverse square root of sample size, with the expected conditional covariance target and candidate-law error norms. -/
theorem plm_numerator_of_ae_overlap (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure _) = ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure _)) Phat phat)
    (hplm : PlmLawCondition PX Phat)
    (c l u ξ : ℝ) (hpar : Assumptions.PlmDimensionQuantile K ξ)
    (hoverlap : 0 < c ∧ c < 1/2 ∧ ∀ᵐ x ∂(PX : Measure (AteCube K)),
      c ≤ plmG PX Phat x ∧ plmG PX Phat x ≤ 1-c ∧
      c ≤ plmQ PX Phat x ∧ plmQ PX Phat x ≤ 1-c)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂binaryReference (PX : Measure _), l ≤ phat o ∧ phat o ≤ u) :
    -- @realizes \eps_0(fixed positive radius ceiling before sample size and radii)
    ∃ r ε₀ C : ℝ, 0 < r ∧ 0 < ε₀ ∧ 0 < C ∧ ∃ n₀ : ℕ,
    -- @realizes \eps_{n,q}(positive outcome-mean radius with no lower floor)
    ∀ n ≥ n₀, 0 < n → ∀ εg εq : ℝ≥0,
      0 < εg → 0 < εq → (εg : ℝ) ≤ ε₀ → (εq : ℝ) ≤ ε₀ →
      ENNReal.ofReal (C * ((εg : ℝ) * (εq : ℝ) + (Real.sqrt n)⁻¹)) ≤
        singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ
          (plmNeighborhoodClass PX Phat εg εq ∩
            applicationLawClass (binaryReference (PX : Measure _)) (fun _ => True)
              phat r (l / 2) (2 * u))  := by
  have h_law_reading : Assumptions.NewPin68 PX {P | PlmLawCondition PX P} :=
    fun _ hP => hP
  let r := min 1 (l/2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos hb.1)
  obtain ⟨ε₀,C,hε₀,hC,hRate⟩ := full_rate_of_ae_overlap K PX hU Phat phat hp hplm
    c l u r ξ hpar hoverlap hb hr
  refine ⟨r,ε₀,C,hr,hε₀,hC,1,?_⟩
  intro n _hn hnPos εg εq _hεgPos _hεqPos hεg hεq
  exact hRate n hnPos εg εq hεg hεq

/-- Consider [uniform covariates on the unit cube](hyp:hU) and [a density representing the anchor Phat](hyp:hp) with [the partial linear law condition](hyp:hplm). Assume [positive dimension and an interior quantile level](hyp:hpar). The [chosen treatment mean](hyp:g) has [almost-everywhere identity with the selected treatment mean under PX](hyp:hg). The [chosen outcome mean](hyp:q) has [the corresponding identity for the outcome mean](hyp:hq). Assume [pointwise overlap with a positive margin below one half](hyp:hoverlap) and [positive bounded anchor density](hyp:hb). Then [the complete PLM lower bound holds](goal). A positive local radius, radius ceiling and constant precede sample size and both arbitrarily small positive nuisance radii. The bound uses their product plus the inverse square root of sample size, with the expected conditional covariance target and candidate-law error norms. -/
theorem plm_numerator_of_bounded_versions (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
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
    ∃ r ε₀ C : ℝ, 0 < r ∧ 0 < ε₀ ∧ 0 < C ∧ ∃ n₀ : ℕ,
    -- @realizes \eps_{n,q}(positive outcome-mean radius with no lower floor)
    ∀ n ≥ n₀, 0 < n → ∀ εg εq : ℝ≥0,
      0 < εg → 0 < εq → (εg : ℝ) ≤ ε₀ → (εq : ℝ) ≤ ε₀ →
      ENNReal.ofReal (C * ((εg : ℝ) * (εq : ℝ) + (Real.sqrt n)⁻¹)) ≤
        singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ
          (plmNeighborhoodClass PX Phat εg εq ∩
            applicationLawClass (binaryReference (PX : Measure _)) (fun _ => True)
              phat r (l / 2) (2 * u))   := by
  apply plm_numerator_of_ae_overlap K PX hU Phat phat hp hplm c l u ξ hpar
  · refine ⟨hoverlap.1,hoverlap.2.1,?_⟩
    filter_upwards [hg,hq] with x hx hy
    simpa only [hx,hy] using hoverlap.2.2 x
  · exact hb

/-- For [a candidate law with covariate marginal PX](hyp:hX) and [two anchor mean versions equal almost everywhere under PX](hyp:hg), [the candidate-law L2 error against any fixed mean function is identical for the two anchor versions](goal). This preserves the actual joint-law norm, including infinite values, without requiring pointwise equality of the versions. -/
lemma anchor_l2_error_congr {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable = PX)
    (a g g' : AteCube K → ℝ) (hg : g =ᵐ[(PX : Measure (AteCube K))] g') :
    l2Error (P : Measure ((AteCube K × Bool) × Bool)) (fun o => a o.1.1) (fun o => g o.1.1) =
      l2Error (P : Measure ((AteCube K × Bool) × Bool)) (fun o => a o.1.1) (fun o => g' o.1.1) := by
  unfold l2Error
  apply eLpNorm_congr_ae
  filter_upwards [fixed_covariate_pullback PX P hX _ hg] with o ho
  rw [ho]

/-- For [the covariate law](hyp:PX), [anchor treatment and outcome mean functions](hyp:g,q), and [their nonnegative error radii](hyp:εg,εq), [the versioned neighborhood](goal) consists of partial linear laws with that covariate marginal whose treatment and outcome mean errors obey the respective radii in the candidate joint-law L2 norms. The definition includes zero radii. -/
def versionedNeighborhoodClass {K : ℕ} (PX : ProbabilityMeasure (AteCube K))
    (g q : AteCube K → ℝ) (εg εq : ℝ≥0) :
    Set (ProbabilityMeasure ((AteCube K × Bool) × Bool)) :=
  {P | PlmLawCondition PX P ∧
    l2Error (P : Measure ((AteCube K × Bool) × Bool)) (fun o => plmG PX P o.1.1)
      (fun o => g o.1.1) ≤ εg ∧
    l2Error (P : Measure ((AteCube K × Bool) × Bool)) (fun o => plmQ PX P o.1.1)
      (fun o => q o.1.1) ≤ εq}

/-- If [the anchor treatment version equals the selected treatment mean almost everywhere under PX](hyp:hg) and [the anchor outcome version has the corresponding equality](hyp:hq), then [the versioned and original PLM neighborhoods are exactly equal as sets of candidate laws](goal) for [every pair of nonnegative radii](hyp:εg,εq). Each member has covariate marginal PX, so both version replacements preserve the candidate-law L2 errors, including at zero radii. -/
lemma versioned_neighborhood_eq {K : ℕ} (PX : ProbabilityMeasure (AteCube K))
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)) (g q : AteCube K → ℝ)
    (hg : g =ᵐ[(PX : Measure (AteCube K))] plmG PX Phat)
    (hq : q =ᵐ[(PX : Measure (AteCube K))] plmQ PX Phat) (εg εq : ℝ≥0) :
    versionedNeighborhoodClass PX g q εg εq = plmNeighborhoodClass PX Phat εg εq := by
  ext P
  change (PlmLawCondition PX P ∧ _ ∧ _) ↔ (PlmLawCondition PX P ∧ _ ∧ _)
  constructor
  · rintro ⟨hP,hgB,hqB⟩
    rw [anchor_l2_error_congr PX P hP.1 (plmG PX P) g _ hg] at hgB
    rw [anchor_l2_error_congr PX P hP.1 (plmQ PX P) q _ hq] at hqB
    exact ⟨hP,hgB,hqB⟩
  · rintro ⟨hP,hgB,hqB⟩
    refine ⟨hP,?_,?_⟩
    · rw [anchor_l2_error_congr PX P hP.1 (plmG PX P) g _ hg]
      exact hgB
    · rw [anchor_l2_error_congr PX P hP.1 (plmQ PX P) q _ hq]
      exact hqB

/-- Consider [uniform covariates on the unit cube](hyp:hU) and [a density representing the anchor Phat](hyp:hp) with [the partial linear law condition](hyp:hplm). Assume [positive dimension and an interior quantile level](hyp:hpar). The [chosen treatment mean](hyp:g) has [almost-everywhere identity with the selected treatment mean under PX](hyp:hg). The [chosen outcome mean](hyp:q) has [the corresponding identity for the outcome mean](hyp:hq). Assume [pointwise overlap with a positive margin below one half](hyp:hoverlap) and [positive bounded anchor density](hyp:hb). Then [the complete PLM lower bound holds](goal). A positive local radius, radius ceiling and constant precede sample size and both arbitrarily small positive nuisance radii. The bound uses their product plus the inverse square root of sample size, with the expected conditional covariance target and the chosen anchor versions inside the candidate-law error norms. The resulting neighborhood equals the original neighborhood exactly. -/
theorem plm_numerator_on_versioned_neighborhood (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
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
    ∃ r ε₀ C : ℝ, 0 < r ∧ 0 < ε₀ ∧ 0 < C ∧ ∃ n₀ : ℕ,
    -- @realizes \eps_{n,q}(positive outcome-mean radius with no lower floor)
    ∀ n ≥ n₀, 0 < n → ∀ εg εq : ℝ≥0,
      0 < εg → 0 < εq → (εg : ℝ) ≤ ε₀ → (εq : ℝ) ≤ ε₀ →
      ENNReal.ofReal (C * ((εg : ℝ) * (εq : ℝ) + (Real.sqrt n)⁻¹)) ≤
        singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ
          (versionedNeighborhoodClass PX g q εg εq ∩
            applicationLawClass (binaryReference (PX : Measure _)) (fun _ => True)
              phat r (l / 2) (2 * u))    := by
  simpa only [versioned_neighborhood_eq PX Phat g q hg hq] using
    plm_numerator_of_bounded_versions K PX hU Phat phat hp hplm c l u ξ hpar g q hg hq hoverlap hb

end Papers.GeneralFunctional.PlmVersionComponents
