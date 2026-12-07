module

public import Papers.GeneralFunctional.Helpers.ExampleTargets

/-!
# The binary partial linear class and its numerator
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


-- @env: S11
variable {K : ℕ}

/-- For [the probability law `PX`](hyp:PX), and [the probability law `P`](hyp:P), [Require the covariate marginal to equal PX and require one real slope and one measurable covariate function for which the binary-outcome residual is integrable and has conditional mean zero given covariates and treatment](goal).

The scalar slope is constant in X. Binary coordinates and uniform X are
part of the law index; the residual equation uses the actual conditional mean. -/
def PlmLawCondition (PX : ProbabilityMeasure (AteCube K))
    (P : ProbabilityMeasure ((AteCube K × Bool) × Bool)) : Prop :=
  (P.map (measurable_fst.comp measurable_fst).aemeasurable) = PX ∧
  ∃ θ₀ : ℝ, -- @realizes \theta_0(law-specific scalar constant in X)
  ∃ f₀ : AteCube K → ℝ, Measurable f₀ ∧ -- @realizes f_0(law-specific measurable baseline)
    -- @realizes \varepsilon(actual Y minus scalar slope T minus baseline residual)
    Integrable (fun o => (if o.2 then (1 : ℝ) else 0) -
      θ₀ * (if o.1.2 then 1 else 0) - f₀ o.1.1) (P : Measure ((AteCube K × Bool) × Bool)) ∧
    (P : Measure ((AteCube K × Bool) × Bool))[fun o => (if o.2 then (1 : ℝ) else 0) -
      θ₀ * (if o.1.2 then 1 else 0) - f₀ o.1.1 |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (AteCube K × Bool))]
          =ᵐ[(P : Measure ((AteCube K × Bool) × Bool))] 0

/-- Assume [the probability law `PX`](hyp:PX); [the probability law `P`](hyp:P). Then [The PLM density is the selected candidate density relative to the fixed covariate law times the two binary counting references](goal). -/
noncomputable def plmDensity (PX : ProbabilityMeasure (AteCube K))
    (P : ProbabilityMeasure ((AteCube K × Bool) × Bool)) :=
  applicationDensity (((PX : Measure _).prod (Measure.count : Measure Bool)).prod
    (Measure.count : Measure Bool)) (fun _ => True) P
/-- For [the fixed covariate probability law `PX`](hyp:PX), [the training law `P`](hyp:P), define [the binary propensity of the density selected for P relative to the specified cube covariate law](goal). -/
noncomputable def plmG (PX : ProbabilityMeasure (AteCube K))
    (P : ProbabilityMeasure ((AteCube K × Bool) × Bool)) : AteCube K → ℝ :=
  binaryPropensity (plmDensity PX P)
/-- For [the probability law `PX`](hyp:PX), and [the probability law `P`](hyp:P), and [the object of type `AteCube K` `x`](hyp:x), [Divide the sum of the two positive-outcome binary cell densities by the total binary covariate mass to obtain the PLM outcome regression at the covariate](goal). -/
noncomputable def plmQ (PX : ProbabilityMeasure (AteCube K))
    (P : ProbabilityMeasure ((AteCube K × Bool) × Bool)) (x : AteCube K) : ℝ :=
  ((plmDensity PX P) ((x, false), true) + (plmDensity PX P) ((x, true), true)) /
    binaryCovariateMass (plmDensity PX P) x

namespace Definitions
-- @node: def:plm-model
/-- For [the covariate law](hyp:PX) and [its equality to the uniform cube reference](hyp:_hUniform), [this model marker](goal) records [a binary-observation law satisfying the partially linear condition with one scalar slope](hyp:P).
@realizes \mathcal P_{\mathrm{PLM}}(uniform X, binary T,Y, and one scalar slope)
@realizes \theta_0(the constant scalar in PlmLawCondition)
@realizes f_0(the measurable baseline in PlmLawCondition) -/
structure PlmModel (PX : ProbabilityMeasure (AteCube K))
    (_hUniform : (PX : Measure _) = ateCubeReference K)
    (P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) // PlmLawCondition PX P}) : Prop where

/-- For [the probability law `PX` on `(AteCube K)`](hyp:PX); [the probability law `P` on `((AteCube K × Bool) × Bool)`](hyp:P), [The expected conditional covariance numerator, using the actual two means](goal). -/
noncomputable def PlmEccTarget (PX : ProbabilityMeasure (AteCube K))
    (P : ProbabilityMeasure ((AteCube K × Bool) × Bool)) : ℝ :=
  ∫ o, ((if o.1.2 then (1 : ℝ) else 0) - plmG PX P o.1.1) *
    ((if o.2 then (1 : ℝ) else 0) - plmQ PX P o.1.1) ∂(P : Measure ((AteCube K × Bool) × Bool))
end Definitions

/-- For [the probability law `PX`](hyp:PX), and [the probability law `Phat`](hyp:Phat), and [the scalar inputs `εg, εq`](hyp:εg,εq), [Define the PLM neighborhood by the PLM law condition and both candidate-law L2 distances of the actual nuisance functions from their anchor counterparts being at most εg and εq respectively](goal).

Both errors use the candidate law, and permit every positive radius. -/
def plmNeighborhoodClass (PX : ProbabilityMeasure (AteCube K))
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)) (εg εq : ℝ≥0) :
    Set (ProbabilityMeasure ((AteCube K × Bool) × Bool)) :=
  {P | PlmLawCondition PX P ∧
    l2Error (P : Measure ((AteCube K × Bool) × Bool)) (fun o => plmG PX P o.1.1)
      (fun o => plmG PX Phat o.1.1) ≤ εg ∧
    l2Error (P : Measure ((AteCube K × Bool) × Bool)) (fun o => plmQ PX P o.1.1)
      (fun o => plmQ PX Phat o.1.1) ≤ εq}

namespace Definitions
-- @node: def:plm-neighborhood
/-- For [the covariate law](hyp:PX), [its equality to the uniform cube reference](hyp:_hUniform), [an anchor law](hyp:Phat), [the two nuisance tolerances](hyp:εg,εq), and [their positivity](hyp:_hεg,_hεq), [this neighborhood marker](goal) records [a partially linear law satisfying both candidate-law norm bounds](hyp:P).
@realizes \gM_{\mathrm{PLM}}(the PLM laws obeying both candidate-law norm bounds) -/
structure PlmNeighborhood (PX : ProbabilityMeasure (AteCube K))
    (_hUniform : (PX : Measure _) = ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)) (εg εq : ℝ≥0)
    (_hεg : 0 < εg) (_hεq : 0 < εq)
    (P : plmNeighborhoodClass PX Phat εg εq) : Prop where
end Definitions

namespace Assumptions
-- @node: ass:pin-68
/-- For [the probability law `PX`](hyp:PX), and [the set `laws`](hyp:laws), [Require every law in the law class separately to have covariate marginal PX and a measurable partially linear baseline with one scalar slope and an integrable residual having conditional mean zero given covariates and treatment](goal).

Each law separately admits its own slope and baseline; this pins the
existing PLM membership condition without fixing witnesses across laws. -/
def NewPin68 (PX : ProbabilityMeasure (AteCube K))
    (laws : Set (ProbabilityMeasure ((AteCube K × Bool) × Bool))) : Prop :=
  ∀ P ∈ laws, PlmLawCondition PX P

-- @node: ass:plm-dimension-quantile
/-- For [the natural-number parameter `K`](hyp:K); [the real parameter `ξ`](hyp:ξ), [The dimension is at least one and the quantile level lies strictly between one half and one](goal). -/
def PlmDimensionQuantile (K : ℕ) (ξ : ℝ) : Prop := 1 ≤ K ∧ 1 / 2 < ξ ∧ ξ < 1
/-- For [the probability law `PX`](hyp:PX), and [the probability law `Phat`](hyp:Phat), and [the scalar `c`](hyp:c), [Require c strictly between zero and one half and require both PLM nuisance probabilities to lie between c and 1−c everywhere](goal). -/
def PlmAnchorOverlap (PX : ProbabilityMeasure (AteCube K))
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)) (c : ℝ) : Prop :=
  0 < c ∧ c < 1 / 2 ∧ ∀ x, c ≤ plmG PX Phat x ∧ plmG PX Phat x ≤ 1 - c ∧
    c ≤ plmQ PX Phat x ∧ plmQ PX Phat x ≤ 1 - c
end Assumptions

/-- For [the function `target` with input and output type `ProbabilityMeasure E → ℝ`](hyp:target); [the natural-number parameter `n`](hyp:n); [the real parameter `ξ`](hyp:ξ); [the parameter `classOfLaws` in `Set (ProbabilityMeasure E)`](hyp:classOfLaws), [The single-sample minimax quantile risk is the infimum over measurable estimators of the supremum over candidate laws of the absolute-error lower quantile at level `ξ` under `n` IID observations, embedded in the extended nonnegative reals.](goal). -/
noncomputable def singleSampleQuantileRisk {E : Type*} [MeasurableSpace E]
    (target : ProbabilityMeasure E → ℝ) (n : ℕ) (ξ : ℝ)
    (classOfLaws : Set (ProbabilityMeasure E)) : ℝ≥0∞ :=
  ⨅ f : {f : (Fin n → E) → ℝ // Measurable f},
    ⨆ P : classOfLaws, ENNReal.ofReal (absoluteErrorQuantile
      (Measure.pi (fun _ : Fin n => (P.val : Measure E))) f.val (target P.val) ξ)

end Papers.GeneralFunctional
