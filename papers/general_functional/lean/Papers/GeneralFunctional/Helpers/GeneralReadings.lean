module

public import Papers.GeneralFunctional.Helpers.Representation
public import Papers.GeneralFunctional.Helpers.Risk
public import Papers.GeneralFunctional.Helpers.UpperModel

/-!
# General pinned conventions and output quantifiers

Rate readings are conclusion predicates only. Their constants precede the
radius sequences, and they contain no assumed lower bound in a model field.
Other readings expose the existing population objects and scalar path notation.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.Assumptions

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin9 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the sample-size-indexed risk function `risk`](hyp:risk), define [existence of a positive constant and a sample-size threshold such that every larger positive sample size has risk at least that constant divided by its square root](goal).

The eventual root-N conclusion; never a lower-bound premise. -/
def Pin9 (risk : ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N →
    ENNReal.ofReal (C / Real.sqrt N) ≤ risk N

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin11 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the training law `P`](hyp:P), [the outcome reference measure `μW`](hyp:μW), [the raw training density `p`](hyp:p), [the score function `ρ`](hyp:ρ), [the true regression function `γ` and the fitted regression function `γhat`](hyp:γ,γhat), [the score Lipschitz constant `Cρ₁`](hyp:Cρ₁), define [one common training-marginal full-measure set on which the conditional score mean is Cρ₁-Lipschitz between every two arguments in the closed interval joining the true and fitted regression values](goal).

The same single marginal-a.e. set for all arguments in the closed interval. -/
def Pin11 (P : ProbabilityMeasure (Z × W)) (μW : Measure W)
    (p : Z × W → ℝ) (ρ : Z × W → ℝ → ℝ) (γ γhat : Z → ℝ) (Cρ₁ : ℝ) : Prop :=
  ∀ᵐ z ∂(trainingMarginal P : Measure Z),
    ∀ a ∈ Set.uIcc (γ z) (γhat z), ∀ b ∈ Set.uIcc (γ z) (γhat z),
      |conditionalScoreMean μW p ρ z a - conditionalScoreMean μW p ρ z b| ≤
        Cρ₁ * |a - b|

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin13 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the probability law `P`](hyp:P), and [the reference measure `μW`](hyp:μW), and [the function `p` with type `Z × W → ℝ`](hyp:p), and [the function `ρ` with type `Z × W → ℝ → ℝ`](hyp:ρ), and [the function `γ` with type `Z → ℝ`](hyp:γ), [Require the conditional score mean to have the actual conditional-score derivative at zero and that derivative to be nonzero, almost everywhere under the training marginal](goal).

Existence and nonvanishing of the actual conditional score derivative. -/
def Pin13 (P : ProbabilityMeasure (Z × W)) (μW : Measure W)
    (p : Z × W → ℝ) (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ) : Prop :=
  ∀ᵐ z ∂(trainingMarginal P : Measure Z),
    HasDerivAt (fun a => conditionalScoreMean μW p ρ z (γ z + a))
      (conditionalScoreDerivative μW p ρ γ z) 0 ∧
    conditionalScoreDerivative μW p ρ γ z ≠ 0

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin16 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the training law `P`](hyp:P), [the continuous linear population-L2 functional `extension`](hyp:extension), [the population L2 representer `νm`](hyp:νm), define [the identity expressing the continuous linear extension at every population L2 function as its training-marginal integral against the same Riesz representer](goal).

One fixed representer works for every element of the full L2 domain. -/
def Pin16 (P : ProbabilityMeasure (Z × W))
    (extension : StrongDual ℝ (PopulationL2 P)) (νm : PopulationL2 P) : Prop :=
  ∀ h : PopulationL2 P, extension h =
    ∫ z, (h : Z → ℝ) z * (νm : Z → ℝ) z ∂(trainingMarginal P : Measure Z)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin17 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the probability law `P`](hyp:P), and [the function `γ` with type `ProbabilityMeasure (Z × W) → Z → ℝ`](hyp:γ), and [the function `ρ` with type `Z × W → ℝ → ℝ`](hyp:ρ), [Require the actual conditional score-moment equation](goal).

The score equation is an a.s. conditional-expectation equation. -/
def Pin17 (P : ProbabilityMeasure (Z × W))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ) (ρ : Z × W → ℝ → ℝ) : Prop :=
  Definitions.ScoreMoment P γ ρ

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin18 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [For every sample count, law pair, measurable estimator, target value and quantile level, the absolute-error lower quantile is the infimum of thresholds whose error CDF is at least that level](goal). -/
def Pin18 : Prop :=
  ∀ (N : ℕ) (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (f : JointSample Z W N → ℝ), Measurable f → ∀ target ξ : ℝ,
    absoluteErrorQuantile (jointSampleLaw P Q N) f target ξ =
      sInf {t : ℝ | ξ ≤ (jointSampleLaw P Q N).real {x | |f x - target| ≤ t}}

-- @node: ass:pin-22
/-- Assume [the real parameters `ξ δξ`](hyp:ξ,δξ). Then [The testing-level condition requires `1/2 < ξ < 1` and `δξ = (2 * ξ - 1) ^ 2 / 4`](goal). -/
def Pin22 (ξ δξ : ℝ) : Prop := 1 / 2 < ξ ∧ ξ < 1 ∧ δξ = (2 * ξ - 1) ^ 2 / 4

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin45 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the reference measure `μZ`](hyp:μZ); [the probability law `P`](hyp:P); [the function `loss` of type `(Z × W) → Lp ℝ 2 μZ → ℝ`](hyp:loss); [the fixed L2 class `γ` under `μZ`](hyp:γ). Then [The actual fixed L2 nuisance minimizes the expected whole-function loss](goal). -/
def Pin45 (μZ : Measure Z) (P : ProbabilityMeasure (Z × W))
    (loss : (Z × W) → Lp ℝ 2 μZ → ℝ) (γ : Lp ℝ 2 μZ) : Prop :=
  ∀ h : Lp ℝ 2 μZ,
    (∫ o, loss o γ ∂(P : Measure (Z × W))) ≤ ∫ o, loss o h ∂(P : Measure (Z × W))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin58 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the reference measure `R`](hyp:R), and [the function `f` with type `Ω → ℝ`](hyp:f), and [the scalar inputs `target, ξ`](hyp:target,ξ), [Define the absolute-error quantile to equal the infimum of the real thresholds t for which the probability of absolute error at most t is at least ξ](goal).

The repeated lower generalized-inverse convention, including the weak
probability threshold at jumps and flat portions of the CDF. -/
def Pin58 {Ω : Type*} [MeasurableSpace Ω] (R : Measure Ω)
    (f : Ω → ℝ) (target ξ : ℝ) : Prop :=
  absoluteErrorQuantile R f target ξ =
    sInf {t : ℝ | ξ ≤ R.real {x | |f x - target| ≤ t}}

/-- For [the real parameter `cmin`](hyp:cmin); [the function `εγ, εα` with input and output type `ℕ → NNReal`](hyp:εγ,εα), [The floor constant is positive, both radius sequences converge to zero, and eventually each radius is at least cmin divided by the square root of the positive sample count](goal). -/
def ExampleRadiusRegime (cmin : ℝ) (εγ εα : ℕ → ℝ≥0) : Prop :=
  0 < cmin ∧ Tendsto (fun n => (εγ n : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun n => (εα n : ℝ)) atTop (nhds 0) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      cmin / Real.sqrt n ≤ (εγ n : ℝ) ∧ cmin / Real.sqrt n ≤ (εα n : ℝ)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin42 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the common asymptotic tolerance floor `cmin`](hyp:cmin), [the regression radius sequence `εγ` and the auxiliary radius sequence `εα`](hyp:εγ,εα), define [the example radius regime requiring the common eventual floor and vanishing of both nuisance-radius sequences](goal).

The common eventual floor and vanishing regime, exempting PLM. -/
def Pin42 (cmin : ℝ) (εγ εα : ℕ → ℝ≥0) : Prop := ExampleRadiusRegime cmin εγ εα

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin52 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the scalar `cmin`](hyp:cmin), and [the function `risk` with type `ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0∞`](hyp:risk), [Require one positive constant C before every error-radius sequence pair in the example regime, with a sequence-dependent eventual threshold after which risk is at least C times the product of the radii plus the reciprocal square root of sample size](goal).

The ATE conclusion has one positive constant before every allowed pair
of radius sequences; each sequence has its own eventual threshold. -/
def Pin52 (cmin : ℝ) (risk : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0, ExampleRadiusRegime cmin εγ εα →
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      ENNReal.ofReal (C * ((εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
        risk n (εγ n) (εα n)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin53 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the real parameter `cmin`](hyp:cmin); [the function `risk` with input and output type `ℕ → NNReal → NNReal → ENNReal`](hyp:risk), [One positive constant works for every pair of radii in the example regime: eventually at each positive sample count, risk is at least that constant times the product of the radii plus the inverse square root of the sample count](goal). -/
def Pin53 (cmin : ℝ) (risk : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0, ExampleRadiusRegime cmin εγ εα →
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      ENNReal.ofReal (C * ((εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
        risk n (εγ n) (εα n)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin59 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the real parameter `cmin`](hyp:cmin); [the function `risk` with input and output type `ℕ → NNReal → NNReal → ENNReal`](hyp:risk), [One positive constant works for every pair of radii in the example regime with εα strictly smaller than εγ at every index: eventually risk is at least that constant times εγ squared plus the inverse square root of the positive sample count](goal). -/
def Pin59 (cmin : ℝ) (risk : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0, ExampleRadiusRegime cmin εγ εα →
    (∀ n, εα n < εγ n) → ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (Real.sqrt n)⁻¹)) ≤ risk n (εγ n) (εα n)

variable {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]

/-- For [the raw slice nuisance map `Γη`](hyp:Γη), [the admissible raw-slice relation `admissible`](hyp:admissible), define [independence of the slice nuisance map from the target section whenever both target sections are admissible with the same covariate and training section](goal).

The ignored argument is the target section, on the same raw domain. -/
def Pin57
    (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (admissible : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Prop) : Prop :=
  ∀ z p q q', admissible z p q → admissible z p q' → Γη z p q = Γη z p q'

/-- For [the function `Γη` with type `Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`](hyp:Γη), and [the predicate `admissible` with type `Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Prop`](hyp:admissible), [Apply the Pin57 raw-slice representation property to the same slice map and admissibility predicate](goal).

For a P-only object the ignored argument is q; p is retained. -/
def NewPin67
    (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (admissible : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Prop) : Prop :=
  Pin57 Γη admissible

-- @node: ass:pin-40
/-- For [the function `ψ` with input and output type `Z₁ → ℝ`](hyp:ψ); [the real parameter `Cψ`](hyp:Cψ), [The function ψ is measurable and has a strictly positive pointwise absolute bound Cψ](goal). -/
def Pin40 (ψ : Z₁ → ℝ) (Cψ : ℝ) : Prop :=
  Measurable ψ ∧ 0 < Cψ ∧ ∀ z, |ψ z| ≤ Cψ

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin41 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the function `ψ` of type `Z₁ → ℝ`](hyp:ψ); [the real parameter `normψ`](hyp:normψ). Then [The pointwise supremum convention requires bounded absolute range and identifies `normψ` with its real supremum](goal).

The bound is a pointwise supremum, including null covariates. -/
def Pin41 (ψ : Z₁ → ℝ) (normψ : ℝ) : Prop :=
  BddAbove (Set.range (fun z => |ψ z|)) ∧ normψ = sSup (Set.range (fun z => |ψ z|))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin55 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the function `ψ` of type `Z₁ → ℝ`](hyp:ψ); [the real parameter `normψ`](hyp:normψ). Then [The pointwise supremum convention requires bounded absolute range and identifies `normψ` with its real supremum](goal).

The same pointwise supremum convention in the later pinned reading. -/
def Pin55 (ψ : Z₁ → ℝ) (normψ : ℝ) : Prop :=
  BddAbove (Set.range (fun z => |ψ z|)) ∧ normψ = sSup (Set.range (fun z => |ψ z|))

/-- Assume [the natural-number parameter `r`](hyp:r). Then [The partition exponent condition requires `r` positive](goal).

Positive natural exponent in the iterated partition construction. -/
def Pin50 (r : ℕ) : Prop := 0 < r

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Pin75 in GeneralReadings; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [a floor coefficient](hyp:cmin) and [a sample-and-two-radius indexed risk](hyp:risk), [there is one positive C such that every radius pair in the vanishing-radius and eventual common-floor regime has a threshold N₀≥1, after which each index satisfying εα(N)<εγ(N) has risk at least ofReal(C(εγ(N)²+1/√N))](goal). The radius comparison is tested at the current index; no ordering at every index is required. This is a conclusion reading, not a hypothesis used to prove its own rate. -/
def Pin75 (cmin : ℝ) (risk : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0, ExampleRadiusRegime cmin εγ εα →
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, εα N < εγ N →
      ENNReal.ofReal (C * ((εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
        risk N (εγ N) (εα N)

end Papers.GeneralFunctional.Assumptions
