module

public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Papers.GeneralFunctional.PlmParametricComponents
public import Papers.GeneralFunctional.PlmVersionComponents

/-!
# The PLM numerator at arbitrarily small positive nuisance radii
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


/-- Consider [uniform covariates on the unit cube](hyp:hU) and [a density representing the anchor Phat](hyp:hp) with [the partial linear law condition](hyp:hplm). Assume [positive dimension and an interior quantile level](hyp:hpar), [pointwise overlap of both selected anchor means with a positive margin below one half](hyp:hoverlap), and [positive bounded anchor density](hyp:hb). Then [the PLM quantile lower bound holds](goal). One positive local radius, radius ceiling and constant precede the sample threshold and both arbitrarily small positive nuisance radii. Its rate is the product of the radii plus the inverse square root of sample size. This theorem bounds the selected mean versions themselves. -/
theorem PlmNumeratorSelectedOverlap (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure _) = ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure _)) Phat phat)
    (hplm : PlmLawCondition PX Phat)
    (c l u ξ : ℝ) (hpar : Assumptions.PlmDimensionQuantile K ξ)
    (hoverlap : Assumptions.PlmAnchorOverlap PX Phat c)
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
  obtain ⟨ε₀,C,hε₀,hC,hRate⟩ := PlmParametricComponents.original_full_rate K PX hU Phat phat hp hplm
    c l u r ξ hpar hoverlap hb hr
  refine ⟨r,ε₀,C,hr,hε₀,hC,1,?_⟩
  intro n _hn hnPos εg εq _hεgPos _hεqPos hεg hεq
  exact hRate n hnPos εg εq hεg hεq

/-- Consider [uniform covariates on the unit cube](hyp:hU) and [a density representing the anchor Phat](hyp:hp) with [the partial linear law condition](hyp:hplm). Assume [positive dimension and an interior quantile level](hyp:hpar). The [chosen treatment mean](hyp:g) has [almost-everywhere identity with the selected treatment mean under PX](hyp:hg). The [chosen outcome mean](hyp:q) has [the corresponding identity for the outcome mean](hyp:hq). Assume [pointwise overlap with a positive margin below one half](hyp:hoverlap) and [positive bounded anchor density](hyp:hb). Then [the complete PLM lower bound holds](goal). A positive local radius, radius ceiling and constant precede sample size and both arbitrarily small positive nuisance radii. The bound uses their product plus the inverse square root of sample size, with the expected conditional covariance target and candidate-law error norms. -/
-- @node: thm:plm-numerator
theorem PlmNumerator (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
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
              phat r (l / 2) (2 * u))    := by
  exact PlmVersionComponents.plm_numerator_of_bounded_versions
    K PX hU Phat phat hp hplm c l u ξ hpar g q hg hq hoverlap hb

/-- Consider [uniform covariates on the unit cube](hyp:hU) and [a density representing the anchor Phat](hyp:hp) with [the partial linear law condition](hyp:hplm). Assume [positive dimension and an interior quantile level](hyp:hpar). The [chosen treatment mean](hyp:g) has [almost-everywhere identity with the selected treatment mean under PX](hyp:hg). The [chosen outcome mean](hyp:q) has [the corresponding identity for the outcome mean](hyp:hq). Assume [pointwise overlap with a positive margin below one half](hyp:hoverlap) and [positive bounded anchor density](hyp:hb). Then [the complete PLM lower bound holds](goal). A positive local radius, radius ceiling and constant precede sample size and both arbitrarily small positive nuisance radii. The bound uses their product plus the inverse square root of sample size, with the expected conditional covariance target and the chosen anchor versions inside the candidate-law error norms. The resulting neighborhood equals the original neighborhood exactly. -/
theorem PlmNumeratorVersionedNeighborhood (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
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
          (PlmVersionComponents.versionedNeighborhoodClass PX g q εg εq ∩
            applicationLawClass (binaryReference (PX : Measure _)) (fun _ => True)
              phat r (l / 2) (2 * u))     := by
  exact PlmVersionComponents.plm_numerator_on_versioned_neighborhood
    K PX hU Phat phat hp hplm c l u ξ hpar g q hg hq hoverlap hb

end Papers.GeneralFunctional
