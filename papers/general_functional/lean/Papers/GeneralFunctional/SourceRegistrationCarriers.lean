import Papers.GeneralFunctional.Helpers.RadiusOrderReadings
import Papers.GeneralFunctional.SourceReadingComponents
import Papers.GeneralFunctional.AteUpperSupportComponents
import Papers.GeneralFunctional.PlmConditionalCovarianceComponents

set_option autoImplicit false
open MeasureTheory
open scoped NNReal

namespace Papers.GeneralFunctional.SourceLawReadings

/-- For [regression and auxiliary radius sequences](hyp:εγ,εα) and [the current sample index](hyp:N), [the auxiliary radius is strictly smaller than the regression radius at this index](goal). -/
-- @node: ass:case2-radius-order
def Case2RadiusOrderAtIndex (εγ εα : ℕ → ℝ≥0) (N : ℕ) : Prop :=
  εα N < εγ N

end Papers.GeneralFunctional.SourceLawReadings

namespace Papers.GeneralFunctional.SourceAssumptionReadings

/-- For [an observation system](hyp:system), [covariate dimension](hyp:K), [observed covariates](hyp:Xobs), [fitted arm means](hyp:ghat), and [the response bound](hyp:G), [both fitted arm means obey that bound on the support of the actual covariate law](goal). No clipping preimage is prescribed. -/
-- @node: ass:ate-upper-clipped-regression
def AteRegressionRangeOnSupport (system : Causalean.PO.POSystem) {K : ℕ}
    (Xobs : system.Ω → Fin K → ℝ) (ghat : Bool → (Fin K → ℝ) → ℝ)
    (G : ℝ) : Prop :=
  ∀ d, ∀ x ∈ ((system.μ).map Xobs).support, |ghat d x| ≤ G

/-- For [an observation system](hyp:system), [covariate dimension](hyp:K), [observed covariates](hyp:Xobs), and [a fitted propensity](hyp:mhat), [one positive margin below one half bounds the fitted propensity on the support of the actual covariate law](goal). -/
-- @node: ass:ate-upper-fitted-overlap
def AteFittedOverlapOnSupport (system : Causalean.PO.POSystem) {K : ℕ}
    (Xobs : system.Ω → Fin K → ℝ) (mhat : (Fin K → ℝ) → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧
    ∀ x ∈ ((system.μ).map Xobs).support, c ≤ mhat x ∧ mhat x ≤ 1 - c

/-- For [a covariate dimension](hyp:K), [a covariate law](hyp:PX), [its prescribed uniform reference identity](hyp:_hUniform), and [an anchor in the entire original PLM domain](hyp:Phat), [both actual conditional means admit versions bounded between one common positive margin and one minus that margin](goal). The chosen versions need agree with the selected means only almost everywhere. -/
-- @node: ass:plm-anchor-overlap
def PlmBoundedMeanVersions {K : ℕ} (PX : ProbabilityMeasure (AteCube K))
    (_hUniform : (PX : Measure _) = ateCubeReference K)
    (Phat : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) // PlmLawCondition PX P}) : Prop :=
  ∃ c : ℝ, ∃ g q : AteCube K → ℝ,
    g =ᵐ[(PX : Measure (AteCube K))] plmG PX Phat.val ∧
    q =ᵐ[(PX : Measure (AteCube K))] plmQ PX Phat.val ∧
    (0 < c ∧ c < 1 / 2 ∧ ∀ x,
      c ≤ g x ∧ g x ≤ 1 - c ∧ c ≤ q x ∧ q x ≤ 1 - c)

/-- For [an observation system](hyp:system), [covariate dimension and sample sizes](hyp:K,m,n), [observed covariates, treatment and response](hyp:Xobs,D,Y), [the joint training and evaluation law](hyp:law), and [random fitted arm means and propensity](hyp:ghat,mhat), [the observations are measurable, the two finite IID samples have their product law, and the fits arise from jointly measurable learners using only observed training triples](goal). Range, overlap and error bounds remain separate conditions. -/
def AteIndependentObservedTraining (system : Causalean.PO.POSystem) {K m n : ℕ}
    (Xobs : system.Ω → Fin K → ℝ) (D : system.Ω → Bool) (Y : system.Ω → ℝ)
    (law : Measure ((Fin m → system.Ω) × (Fin n → system.Ω)))
    (ghat : Bool → (Fin m → system.Ω) → (Fin K → ℝ) → ℝ)
    (mhat : (Fin m → system.Ω) → (Fin K → ℝ) → ℝ) : Prop :=
  Measurable Xobs ∧ Measurable D ∧ Measurable Y ∧
  law = (Measure.pi (fun _ : Fin m => system.μ)).prod
    (Measure.pi (fun _ : Fin n => system.μ)) ∧
  ∃ g : Bool → ((Fin m → (((Fin K → ℝ) × Bool) × ℝ)) × (Fin K → ℝ)) → ℝ,
  ∃ f : ((Fin m → (((Fin K → ℝ) × Bool) × ℝ)) × (Fin K → ℝ)) → ℝ,
    (∀ d, Measurable (g d)) ∧ Measurable f ∧
    (∀ d tr x, ghat d tr x =
      g d ((fun j : Fin m => ((Xobs (tr j), D (tr j)), Y (tr j))), x)) ∧
    (∀ tr x, mhat tr x =
      f ((fun j : Fin m => ((Xobs (tr j), D (tr j)), Y (tr j))), x))

/-- For [an observation system](hyp:system), [dimension and sample sizes](hyp:K,m,n), [observed variables](hyp:Xobs,D,Y), [their measurability](hyp:hX,hD,hY), [learners of observed training arrays and covariates](hyp:g,f), and [their joint measurability](hyp:hg,hf), [the exact product experiment and composed fits satisfy the source independent-training predicate](goal). No accuracy, overlap or range premise is used. -/
lemma ateIndependentObservedTraining_of_learners
    (system : Causalean.PO.POSystem) {K m n : ℕ}
    (Xobs : system.Ω → Fin K → ℝ) (D : system.Ω → Bool) (Y : system.Ω → ℝ)
    (hX : Measurable Xobs) (hD : Measurable D) (hY : Measurable Y)
    (g : Bool → ((Fin m → (((Fin K → ℝ) × Bool) × ℝ)) × (Fin K → ℝ)) → ℝ)
    (f : ((Fin m → (((Fin K → ℝ) × Bool) × ℝ)) × (Fin K → ℝ)) → ℝ)
    (hg : ∀ d, Measurable (g d)) (hf : Measurable f) :
    AteIndependentObservedTraining system Xobs D Y
      ((Measure.pi (fun _ : Fin m => system.μ)).prod
        (Measure.pi (fun _ : Fin n => system.μ)))
      (fun d tr x => g d ((fun j : Fin m => ((Xobs (tr j), D (tr j)), Y (tr j))), x))
      (fun tr x => f ((fun j : Fin m => ((Xobs (tr j), D (tr j)), Y (tr j))), x)) := by
  exact ⟨hX, hD, hY, rfl, g, f, hg, hf, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- For [a covariate dimension](hyp:K), [the covariate probability law](hyp:PX), [its prescribed uniform reference identity](hyp:_hUniform), and [a law in the entire original PLM domain](hyp:P), [the source target is the existing conditional covariance numerator at that same law](goal). The numerical target and original domain are unchanged. -/
-- @node: def:plm-ecc-target
-- @realizes \chi_{\ecc}(the unchanged conditional covariance numerator on the original uniform-covariate PLM law domain)
noncomputable def PlmEccTargetOnSourceDomain {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K))
    (_hUniform : (PX : Measure _) = ateCubeReference K)
    (P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) // PlmLawCondition PX P}) : ℝ :=
  Definitions.PlmEccTarget PX P.val

-- keep: Currently unused saved-checkpoint/API compatibility endpoint plmEccTargetOnSourceDomain_eq in SourceRegistrationCarriers; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a dimension](hyp:K), [the covariate law](hyp:PX), [its uniform-reference identity](hyp:hUniform), and [a law in the full original PLM domain](hyp:P), [the source-facing target equals the original target at exactly the same law](goal), by definition. -/
lemma plmEccTargetOnSourceDomain_eq {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K))
    (hUniform : (PX : Measure _) = ateCubeReference K)
    (P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) // PlmLawCondition PX P}) :
    PlmEccTargetOnSourceDomain PX hUniform P = Definitions.PlmEccTarget PX P.val := rfl

end Papers.GeneralFunctional.SourceAssumptionReadings


namespace Papers.GeneralFunctional.SourceAssumptionReadings

open scoped ENNReal
universe uPin82 vPin82

/-- For [a covariate reference](hyp:μZ), [a training law](hyp:P), and [a whole-function loss](hyp:loss) with [measurable candidate losses](hyp:_hMeasurable) that [are nonnegative almost everywhere](hyp:_hNonnegative), [the specified L2 nuisance](hyp:γ) has [finite extended risk no greater than any competing L2 risk](goal). Competing risks may be infinite. -/
def GeneralizedRegressionPin82
    {Z : Type uPin82} {W : Type vPin82}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (_hMeasurable : ∀ h : Lp ℝ 2 μZ,
      AEStronglyMeasurable (fun o => loss o h) (P : Measure (Z × W)))
    (_hNonnegative : ∀ h : Lp ℝ 2 μZ,
      ∀ᵐ o ∂(P : Measure (Z × W)), 0 ≤ loss o h)
    (γ : Lp ℝ 2 μZ) : Prop :=
  (∫⁻ o, ENNReal.ofReal (loss o γ) ∂(P : Measure (Z × W))) ≠ ⊤ ∧
    ∀ h : Lp ℝ 2 μZ,
      (∫⁻ o, ENNReal.ofReal (loss o γ) ∂(P : Measure (Z × W))) ≤
        ∫⁻ o, ENNReal.ofReal (loss o h) ∂(P : Measure (Z × W))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint generalizedRegression_pin82 in SourceRegistrationCarriers; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the reference](hyp:μZ), [training law](hyp:P), [loss](hyp:loss), [measurable losses](hyp:_hMeasurable), [nonnegative losses](hyp:_hNonnegative), and [the certified selected minimizer](hyp:selected), [the approved generalized-regression selector satisfies the same finite extended-risk minimization reading](goal). -/
lemma generalizedRegression_pin82
    {Z : Type uPin82} {W : Type vPin82}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ)
    (_hMeasurable : ∀ h : Lp ℝ 2 μZ,
      AEStronglyMeasurable (fun o => loss o h) (P : Measure (Z × W)))
    (_hNonnegative : ∀ h : Lp ℝ 2 μZ,
      ∀ᵐ o ∂(P : Measure (Z × W)), 0 ≤ loss o h)
    (selected : {h : Lp ℝ 2 μZ //
      (∫⁻ o, ENNReal.ofReal (loss o h) ∂(P : Measure (Z × W))) ≠ ⊤ ∧
      ∀ h' : Lp ℝ 2 μZ,
        (∫⁻ o, ENNReal.ofReal (loss o h) ∂(P : Measure (Z × W))) ≤
          ∫⁻ o, ENNReal.ofReal (loss o h') ∂(P : Measure (Z × W))}) :
    GeneralizedRegressionPin82 μZ P loss _hMeasurable _hNonnegative
      (Definitions.GeneralizedRegression μZ P loss _hMeasurable _hNonnegative selected) := by
  exact selected.property

/-- For [a probability law](hyp:R), [a real random variable](hyp:U) with [measurability](hyp:_hU), and [a level](hyp:ξ) [strictly between zero and one](hyp:_hξ), [the lower quantile of U is the infimum of thresholds whose weak CDF reaches that level](goal). U may take negative values. -/
-- @node: ass:pin-105
def RealQuantilePin83 {Ω : Type uPin82} [MeasurableSpace Ω]
    (R : ProbabilityMeasure Ω) (U : Ω → ℝ) (_hU : Measurable U)
    (ξ : ℝ) (_hξ : 0 < ξ ∧ ξ < 1) : Prop :=
  StatLean.HypothesisTesting.quantile
    (fun t => (R : Measure Ω).real {o | U o ≤ t}) ξ =
      sInf {t : ℝ | ξ ≤ (R : Measure Ω).real {o | U o ≤ t}}

-- keep: Currently unused saved-checkpoint/API compatibility endpoint realQuantile_pin83 in SourceRegistrationCarriers; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a probability law](hyp:R), [a real random variable](hyp:U) with [measurability](hyp:_hU), and [a level](hyp:ξ) [strictly between zero and one](hyp:_hξ), [the existing generalized-inverse definition satisfies the full signed-real-variable quantile reading](goal). -/
lemma realQuantile_pin83 {Ω : Type uPin82} [MeasurableSpace Ω]
    (R : ProbabilityMeasure Ω) (U : Ω → ℝ) (_hU : Measurable U)
    (ξ : ℝ) (_hξ : 0 < ξ ∧ ξ < 1) :
    RealQuantilePin83 R U _hU ξ _hξ := by
  rfl

/-- For [dimension and sample count](hyp:K,n), [positive sample count](hyp:_hn), [the covariate law](hyp:PX) [equal to its uniform cube reference](hyp:_hUniform), [the quantile level](hyp:ξ) [strictly between zero and one](hyp:_hξ), and [the full candidate nuisance-pair class](hyp:classOfPairs), [the ATE minimax quantile risk is the infimum over every measurable full-sample estimator of its worst candidate absolute-error quantile under that candidate's entire IID sample law and its own ATE target](goal). -/
def AteMinimaxRiskPin85 (K n : ℕ) (_hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K))
    (_hUniform : (PX : Measure (AteCube K)) = ateCubeReference K)
    (ξ : ℝ) (_hξ : 0 < ξ ∧ ξ < 1)
    (classOfPairs : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) //
      IsAteNuisancePair mg.1 mg.2}) : Prop :=
  Definitions.AteMinimaxRisk K n _hn PX _hUniform ξ _hξ classOfPairs =
  ⨅ estimator : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
    ⨆ mg : classOfPairs, ENNReal.ofReal (absoluteErrorQuantile
      (Measure.pi (fun _ : Fin n =>
        (ateBinaryLaw PX mg.val.val.1 mg.val.val.2 mg.val.property :
          Measure ((AteCube K × Bool) × Bool))))
      estimator.val (Definitions.AteAlternativeTarget PX mg.val.val.2) ξ)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint ateMinimaxRisk_pin85 in SourceRegistrationCarriers; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [dimension and sample count](hyp:K,n), [positive sample count](hyp:_hn), [the covariate law](hyp:PX) [equal to the uniform reference](hyp:_hUniform), [the level](hyp:ξ) [strictly between zero and one](hyp:_hξ), and [the full candidate nuisance class](hyp:classOfPairs), [the existing ATE risk definition satisfies the full measurable-estimator, candidate-supremum and IID-law reading](goal). -/
lemma ateMinimaxRisk_pin85 (K n : ℕ) (_hn : 0 < n)
    (PX : ProbabilityMeasure (AteCube K))
    (_hUniform : (PX : Measure (AteCube K)) = ateCubeReference K)
    (ξ : ℝ) (_hξ : 0 < ξ ∧ ξ < 1)
    (classOfPairs : Set {mg : (AteCube K → ℝ) × (Bool → AteCube K → ℝ) //
      IsAteNuisancePair mg.1 mg.2}) :
  AteMinimaxRiskPin85 K n _hn PX _hUniform ξ _hξ classOfPairs := by
  rfl

end Papers.GeneralFunctional.SourceAssumptionReadings


section LateF4ObservedTraining

set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.LateF4CausalRepair

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X]

/-- [The conditional treatment probability given the covariates factors through a measurable real function of those covariates](goal), with exact equality on the original population space. -/
lemma sourcePropensity_factor_exists (μ : Measure Ω) (Xobs : Ω → X) (D : Ω → Bool) :
    ∃ g : X → ℝ, Measurable g ∧ sourcePropensity μ Xobs D = fun o => g (Xobs o) := by
  have hSM := stronglyMeasurable_condExp (μ := μ)
    (m := MeasurableSpace.comap Xobs (inferInstance : MeasurableSpace X))
    (f := fun o => if D o then (1:ℝ) else 0)
  obtain ⟨g,hg,hfactor⟩ := hSM.exists_eq_measurable_comp (f := Xobs)
  exact ⟨g,hg.measurable,hfactor⟩

/-- For [measurable covariates](hyp:hX) and [measurable binary treatment](hyp:hD) under a probability law, [the actual conditional treatment probability lies between zero and one almost everywhere](goal). -/
lemma sourcePropensity_range (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xobs : Ω → X) (D : Ω → Bool) (hX : Measurable Xobs) (hD : Measurable D) :
    ∀ᵐ o ∂μ, 0 ≤ sourcePropensity μ Xobs D o ∧ sourcePropensity μ Xobs D o ≤ 1 := by
  let σ := MeasurableSpace.comap Xobs (inferInstance : MeasurableSpace X)
  let I : Ω → ℝ := fun o => if D o then 1 else 0
  have hI : @Measurable Ω ℝ mΩ _ I := Measurable.ite
    (measurableSet_eq_fun hD (measurable_const (a := true))) measurable_const measurable_const
  have hRange (o : Ω) : 0 ≤ I o ∧ I o ≤ 1 := by cases h : D o <;> simp [I,h]
  have hInt : Integrable I μ := Integrable.of_bound hI.aestronglyMeasurable 1
    (ae_of_all _ fun o => by rw [Real.norm_eq_abs,abs_of_nonneg (hRange o).1]; exact (hRange o).2)
  have hlo := condExp_nonneg (μ := μ) (m := σ)
    (ae_of_all _ fun o => (hRange o).1)
  have hhi := condExp_mono (m := σ) hInt (integrable_const (1:ℝ))
    (ae_of_all _ fun o => (hRange o).2)
  filter_upwards [hlo,hhi] with o lo hi
  exact ⟨lo,by simpa only [σ,I,sourcePropensity,condExp_const hX.comap_le] using hi⟩

-- @realizes m_0(measurable covariate-space propensity version)
/-- For [a population measure](hyp:μ) on [the original space](hyp:Ω), [covariates taking values in X](hyp:X,Xobs), and [binary treatment](hyp:D), [the covariate propensity version](goal) at [x](hyp:x) clips a measurable factor of the actual conditional treatment probability into the unit interval. -/
noncomputable def sourcePropensityX (μ : Measure Ω) (Xobs : Ω → X) (D : Ω → Bool)
    (x : X) : ℝ := max 0 (min 1 ((Classical.choose (sourcePropensity_factor_exists μ Xobs D)) x))

-- @realizes m_0(measurability of the covariate propensity)
/-- [The clipped covariate-space propensity version is measurable](goal). -/
lemma sourcePropensityX_measurable (μ : Measure Ω) (Xobs : Ω → X) (D : Ω → Bool) :
    Measurable (sourcePropensityX μ Xobs D) := by
  exact measurable_const.max (measurable_const.min
    (Classical.choose_spec (sourcePropensity_factor_exists μ Xobs D)).1)

-- @realizes m_0(covariate propensity values in zero-one)
/-- [The covariate-space propensity version lies between zero and one at every covariate](goal). -/
lemma sourcePropensityX_range (μ : Measure Ω) (Xobs : Ω → X) (D : Ω → Bool) (x : X) :
    0 ≤ sourcePropensityX μ Xobs D x ∧ sourcePropensityX μ Xobs D x ≤ 1 := by
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

-- keep: Currently unused compatibility/support certificate. Retain the exported m0 covariate-version pullback certificate: its covariate-propensity symbol annotation records a symbol-review product, which need not have a textual proof caller.
-- @realizes m_0(AE pullback identity with conditional propensity)
/-- For [measurable covariates](hyp:hX) and [measurable treatment](hyp:hD) under a probability law, [pulling the bounded covariate propensity version back to the original space recovers the actual conditional treatment probability almost everywhere](goal). -/
lemma sourcePropensityX_pullback (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xobs : Ω → X) (D : Ω → Bool) (hX : Measurable Xobs) (hD : Measurable D) :
    sourcePropensity μ Xobs D =ᵐ[μ] fun o => sourcePropensityX μ Xobs D (Xobs o) := by
  have hfactor := (Classical.choose_spec (sourcePropensity_factor_exists μ Xobs D)).2
  filter_upwards [sourcePropensity_range μ Xobs D hX hD] with o ho
  have heq := congrFun hfactor o
  rw [heq] at ho
  change sourcePropensity μ Xobs D o = max 0 (min 1 ((Classical.choose
    (sourcePropensity_factor_exists μ Xobs D)) (Xobs o)))
  rw [heq,min_eq_right ho.2,max_eq_right ho.1]

/-- With [K real covariates](hyp:K), [one observed data point](goal) consists of the covariate vector, a binary treatment and a real response. -/
abbrev Observed (K : ℕ) := ((Fin K → ℝ) × Bool) × ℝ

/-- From [a population point](hyp:o) in [the original space](hyp:Ω), [the observation map](goal) records [the covariate vector](hyp:Xobs), [treatment](hyp:D), and [response](hyp:Y). -/
def observation {K : ℕ} (Xobs : Ω → Fin K → ℝ) (D : Ω → Bool) (Y : Ω → ℝ)
    (o : Ω) : Observed K := ((Xobs o,D o),Y o)

/-- For [covariates](hyp:Xobs), [treatment](hyp:D) and [response](hyp:Y) on [the population space](hyp:Ω), [the split observation map](goal) converts [the training and evaluation arrays](hyp:v) into their corresponding arrays of observed triples. -/
def splitObservation {K m n : ℕ} (Xobs : Ω → Fin K → ℝ) (D : Ω → Bool) (Y : Ω → ℝ)
    (v : (Fin m → Ω) × (Fin n → Ω)) : (Fin m → Observed K) × (Fin n → Observed K) :=
  (fun j => observation Xobs D Y (v.1 j),fun i => observation Xobs D Y (v.2 i))

/-- If [covariates](hyp:hX), [treatment](hyp:hD) and [response](hyp:hY) are measurable, [mapping both finite samples to observed triples is measurable](goal). -/
lemma splitObservation_measurable {K m n : ℕ}
    (Xobs : Ω → Fin K → ℝ) (D : Ω → Bool) (Y : Ω → ℝ)
    (hX : Measurable Xobs) (hD : Measurable D) (hY : Measurable Y) :
    Measurable (splitObservation (m := m) (n := n) Xobs D Y) := by
  have ho : Measurable (observation Xobs D Y) := (hX.prodMk hD).prodMk hY
  exact (measurable_pi_lambda _ fun j => ho.comp (measurable_pi_apply j)).prodMap
    (measurable_pi_lambda _ fun i => ho.comp (measurable_pi_apply i))

/-- For [measurable covariates](hyp:hX), [treatment](hyp:hD) and [response](hyp:hY), [the product law of independent latent training and evaluation arrays maps exactly to the product law of independent observed arrays](goal), including zero-length arrays. -/
lemma observed_split_map_product (μ : Measure Ω) [IsProbabilityMeasure μ] {K m n : ℕ}
    (Xobs : Ω → Fin K → ℝ) (D : Ω → Bool) (Y : Ω → ℝ)
    (hX : Measurable Xobs) (hD : Measurable D) (hY : Measurable Y) :
    Measure.map (splitObservation Xobs D Y)
      ((Measure.pi (fun _ : Fin m => μ)).prod (Measure.pi (fun _ : Fin n => μ))) =
      (Measure.pi (fun _ : Fin m => Measure.map (observation Xobs D Y) μ)).prod
      (Measure.pi (fun _ : Fin n => Measure.map (observation Xobs D Y) μ)) := by
  have ho : Measurable (observation Xobs D Y) := (hX.prodMk hD).prodMk hY
  have hm : Measurable (fun tr : Fin m → Ω => fun j => observation Xobs D Y (tr j)) :=
    measurable_pi_lambda _ fun j => ho.comp (measurable_pi_apply j)
  have hn : Measurable (fun ev : Fin n → Ω => fun i => observation Xobs D Y (ev i)) :=
    measurable_pi_lambda _ fun i => ho.comp (measurable_pi_apply i)
  change Measure.map (Prod.map (fun tr : Fin m → Ω => fun j => observation Xobs D Y (tr j))
    (fun ev : Fin n → Ω => fun i => observation Xobs D Y (ev i))) _ = _
  rw [←Measure.map_prod_map _ _ hm hn]
  rw [Measure.pi_map_pi (fun _ => ho.aemeasurable),Measure.pi_map_pi (fun _ => ho.aemeasurable)]

-- @node: ass:ate-upper-independent-training
/-- [Independent observed training](goal) for [the split law](hyp:law) in [the population system](hyp:system) concerns [covariates](hyp:Xobs), [binary treatment](hyp:D), [response](hyp:Y), [fitted arm means](hyp:ghat), and [fitted propensity](hyp:mhat). It requires [measurable covariates](step:1), [measurable treatment](step:2), [measurable response](step:3), [the independent IID product law for the two observed arrays](step:4), and [jointly measurable learners using only the observed training triples](step:5). -/
def AteIndependentObservedTrainingLaw (system : Causalean.PO.POSystem) {K m n : ℕ}
    (Xobs : system.Ω → Fin K → ℝ) (D : system.Ω → Bool) (Y : system.Ω → ℝ)
    (law : Measure ((Fin m → system.Ω) × (Fin n → system.Ω)))
    (ghat : Bool → (Fin m → system.Ω) → (Fin K → ℝ) → ℝ)
    (mhat : (Fin m → system.Ω) → (Fin K → ℝ) → ℝ) : Prop :=
  Measurable Xobs ∧ Measurable D ∧ Measurable Y ∧
  Measure.map (splitObservation Xobs D Y) law =
    (Measure.pi (fun _ : Fin m => Measure.map (observation Xobs D Y) system.μ)).prod
    (Measure.pi (fun _ : Fin n => Measure.map (observation Xobs D Y) system.μ)) ∧
  ∃ g : Bool → ((Fin m → Observed K) × (Fin K → ℝ)) → ℝ,
  ∃ f : ((Fin m → Observed K) × (Fin K → ℝ)) → ℝ,
    (∀ d, Measurable (g d)) ∧ Measurable f ∧
    (∀ d tr x, ghat d tr x=g d ((fun j => observation Xobs D Y (tr j)),x)) ∧
    (∀ tr x, mhat tr x=f ((fun j => observation Xobs D Y (tr j)),x))

-- keep: Currently unused compatibility/support certificate. Retain the backward-compatibility implication from the old full-latent product predicate to the weaker observed-product predicate, preserving the old API while documenting its exact relation to the source reading.
/-- If [the full latent split law is the independent product and the fits factor through measurable observed-data learners](hyp:h), [the weaker condition on the observed split law and the same learner factorization holds](goal). -/
lemma observed_training_of_old (system : Causalean.PO.POSystem) {K m n : ℕ}
    (Xobs : system.Ω → Fin K → ℝ) (D : system.Ω → Bool) (Y : system.Ω → ℝ)
    (law : Measure ((Fin m → system.Ω) × (Fin n → system.Ω)))
    (ghat : Bool → (Fin m → system.Ω) → (Fin K → ℝ) → ℝ)
    (mhat : (Fin m → system.Ω) → (Fin K → ℝ) → ℝ)
    (h : SourceAssumptionReadings.AteIndependentObservedTraining system Xobs D Y law ghat mhat) :
    AteIndependentObservedTrainingLaw system Xobs D Y law ghat mhat := by
  obtain ⟨hX,hD,hY,hLaw,hLearners⟩ := h
  refine ⟨hX,hD,hY,?_,hLearners⟩
  rw [hLaw]
  exact observed_split_map_product system.μ Xobs D Y hX hD hY

/-- If [an observation map is measurable](hyp:hF), [two experiment measures have the same observed pushforward](hyp:hpush), and [an observed event is measurable](hyp:hA), [their real-valued measures of its pullback are equal](goal). In particular, two probability experiments assign the same probability to that observed event. -/
lemma observed_event_probability_eq {E O : Type*} [MeasurableSpace E] [MeasurableSpace O]
    (law canonical : Measure E) (F : E → O) (hF : Measurable F)
    (hpush : Measure.map F law=Measure.map F canonical)
    (A : Set O) (hA : MeasurableSet A) :
    law.real (F ⁻¹' A)=canonical.real (F ⁻¹' A) := by
  change (law (F ⁻¹' A)).toReal=(canonical (F ⁻¹' A)).toReal
  rw [←Measure.map_apply hF hA,hpush,Measure.map_apply hF hA]

-- @node: thm:ate-upper-bound
/-- Under [measurable covariates](hyp:hX), [treatment](hyp:hD), [observed response](hyp:hY), [both potential outcomes](hyp:h₁,h₀), [positive tail tolerance](hyp:hδ), [the standing causal identification conditions](hyp:hc), and [the response bound](hyp:hb), [one positive constant gives the ATE upper probability bound uniformly over positive evaluation sample sizes, measurable observed-data learners and both error radii whenever the observed split law is the independent product and the fitted range, overlap and L2 bounds hold](goal). The rate is the product of nuisance errors plus the inverse square root of evaluation sample size, with the original causal mean-difference target. -/
theorem AteUpperBoundObservedIndependentTraining (system : Causalean.PO.POSystem) {K : ℕ}
    (Xobs : system.Ω → Fin K → ℝ) (D : system.Ω → Bool)
    (Y Y₁ Y₀ : system.Ω → ℝ)
    (hX : Measurable Xobs) (hD : Measurable D)
    (hY : Measurable Y) (h₁ : Measurable Y₁) (h₀ : Measurable Y₀)
    (G c δ : ℝ) (hδ : 0 < δ)
    (hc : Assumptions.AteStandingCausalIdentification system.μ Xobs D Y Y₁ Y₀)
    (hb : Assumptions.AteUpperResponseBounded system.μ Y G) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, ∀ hn : 0 < n,
      ∀ law : Measure ((Fin m → system.Ω) × (Fin n → system.Ω)),
      Measure.map (splitObservation Xobs D Y) law =
        (Measure.pi (fun _ : Fin m => Measure.map (observation Xobs D Y) system.μ)).prod
        (Measure.pi (fun _ : Fin n => Measure.map (observation Xobs D Y) system.μ)) →
      let observed : (Fin m → system.Ω) → (Fin m → (((Fin K → ℝ) × Bool) × ℝ)) :=
        fun tr j => ((Xobs (tr j),D (tr j)),Y (tr j))
      ∀ g : Bool → ((Fin m → (((Fin K → ℝ) × Bool) × ℝ)) × (Fin K → ℝ)) → ℝ,
      ∀ f : ((Fin m → (((Fin K → ℝ) × Bool) × ℝ)) × (Fin K → ℝ)) → ℝ,
      (∀ d, Measurable (g d)) → Measurable f → ∀ εm εg : ℝ≥0,
      (∀ᵐ tr ∂Measure.pi (fun _ : Fin m => system.μ),
        (∀ d, ∀ x ∈ ((system.μ).map Xobs).support, |g d (observed tr,x)| ≤ G) ∧
        (0 < c ∧ c < 1/2 ∧ ∀ x ∈ ((system.μ).map Xobs).support,
          c ≤ f (observed tr,x) ∧ f (observed tr,x) ≤ 1-c) ∧
        (∀ d, l2Error system.μ (fun o => g d (observed tr,Xobs o))
          (sourceArmMean system.μ Xobs D Y d) ≤ εg) ∧
        l2Error system.μ (fun o => f (observed tr,Xobs o))
          (sourcePropensity system.μ Xobs D) ≤ εm) →
      law.real
        {v | |Definitions.AteDebiasEstimator n hn
          (fun d x => g d (observed v.1,x)) (fun x => f (observed v.1,x))
          (fun i => ((Xobs (v.2 i),D (v.2 i)),Y (v.2 i))) -
          (∫ o, Y₁ o-Y₀ o ∂system.μ)| ≤
            C * ((εm : ℝ)*(εg : ℝ)+(Real.sqrt n)⁻¹)} ≥ 1-δ := by
  obtain ⟨C,hC,hRate⟩ := AteUpperSupportComponents.AteUpperBoundIndependentTraining
    system Xobs D Y Y₁ Y₀ hX hD hY h₁ h₀ G c δ hδ hc hb
  refine ⟨C,hC,?_⟩
  intro m n hn law hLaw
  dsimp only
  intro g f hg hf εm εg hFits
  have hCanonical := hRate m n hn g f hg hf εm εg hFits
  let A : Set ((Fin m → Observed K) × (Fin n → Observed K)) :=
    {v | |Definitions.AteDebiasEstimator n hn
      (fun d x => g d (v.1,x)) (fun x => f (v.1,x)) (fun i => v.2 i) -
      (∫ o, Y₁ o-Y₀ o ∂system.μ)| ≤
        C*((εm:ℝ)*(εg:ℝ)+(Real.sqrt n)⁻¹)}
  have hEst := AteUpperSupportComponents.learned_estimator_measurable hn
    (fun o : Observed K => o.1.1) (fun o : Observed K => o.1.2)
    (fun o : Observed K => o.2) (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) measurable_snd g f hg hf
  have hA : MeasurableSet A := by
    simpa only [A,Prod.eta] using
      measurableSet_le ((hEst.sub_const (∫ o, Y₁ o-Y₀ o ∂system.μ)).abs) measurable_const
  have hPush : Measure.map (splitObservation Xobs D Y) law =
      Measure.map (splitObservation Xobs D Y)
        ((Measure.pi (fun _ : Fin m => system.μ)).prod
          (Measure.pi (fun _ : Fin n => system.μ))) :=
    hLaw.trans (observed_split_map_product system.μ Xobs D Y hX hD hY).symm
  have hEq := observed_event_probability_eq law
    ((Measure.pi (fun _ : Fin m => system.μ)).prod (Measure.pi (fun _ : Fin n => system.μ)))
    (splitObservation Xobs D Y) (splitObservation_measurable Xobs D Y hX hD hY) hPush A hA
  change law.real (splitObservation Xobs D Y ⁻¹' A) ≥ 1-δ
  rw [hEq]
  exact hCanonical

end Papers.GeneralFunctional.LateF4CausalRepair


end LateF4ObservedTraining
