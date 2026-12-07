module

public import Causalean.Stat.Minimax.HellingerAffinity
public import Causalean.Stat.Minimax.SharpHellinger
public import Causalean.Stat.Minimax.AbsoluteFuzzyTesting
public import Causalean.Stat.Minimax.Mixture
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Testing experiments and prior mixtures

Candidate distributions are the actual probability laws in a fixed family. The
target is a functional of the observation law, so repeated parametrizations of
one law have the same target. A mixture draws its parameter once for the whole
IID sample. The Hellinger discrepancy is unhalved.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.GeneralFunctional

namespace Definitions

-- @node: def:hellinger-distance
/-- For a [reference measure](hyp:μ) and [two real-valued density functions](hyp:p,q), [the unhalved squared Hellinger integral](goal) integrates the square of the difference of their pointwise square roots. The normalization agrees with the imported library definition.

@realizes H^2(the integral of the squared difference of density square roots) -/
noncomputable def HellingerDistance {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p q : X → ℝ) : ℝ :=
  Causalean.Stat.hellingerSqDensity μ p q

/-- For [two probability laws](hyp:P,Q), [the Hellinger distance](goal) is the
square root of the unhalved squared Hellinger integral, using Radon–Nikodym
densities against the common dominating measure `P + Q`. Its interval-valued
type records nonnegativity and the upper bound `Real.sqrt 2`.

@realizes H(Hellinger distance between probability laws, in [0, sqrt 2]) -/
noncomputable def ProbabilityHellingerDistance {X : Type*} [MeasurableSpace X]
    (P Q : ProbabilityMeasure X) : Set.Icc (0 : ℝ) (Real.sqrt 2) :=
  ⟨Real.sqrt (Causalean.Stat.Minimax.hellingerSqMeasure (P : Measure X) (Q : Measure X)),
    Real.sqrt_nonneg _,
    Real.sqrt_le_sqrt
      (Causalean.Stat.Minimax.hellingerSqMeasure_bounds (P : Measure X) (Q : Measure X)).2⟩

-- @node: def:hellinger-affinity
/-- For a [reference measure](hyp:μ) and [two real-valued density functions](hyp:p,q), [Hellinger affinity](goal) is the integral of the square root of their pointwise product.

@realizes \rho(the Hellinger affinity when its arguments are densities) -/
noncomputable def HellingerAffinity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p q : X → ℝ) : ℝ :=
  Causalean.Stat.densityAffinity μ p q

-- @node: def:fuzzy-mixture
/-- The [prior measure](hyp:π), [candidate probability laws](hyp:P), [sample size](hyp:n), and [measurable full-sample law map](hyp:h) define [the prior predictive measure of the entire independent sample](goal). One parameter is drawn for the whole sample before the candidate product measure is averaged, including when the sample size is zero.

@realizes Q_1(the mixture of the full n-fold observation laws) -/
noncomputable def FuzzyMixture {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (π : Measure Θ) (P : Θ → ProbabilityMeasure X) (n : ℕ)
    (h : Measurable (fun θ => Measure.pi (fun _ : Fin n => (P θ : Measure X)))) :
    Measure (Fin n → X) :=
  Causalean.Stat.Minimax.MomentMatchedMixture.priorPredictive π
    ⟨fun θ => Measure.pi (fun _ : Fin n => (P θ : Measure X)), h⟩

end Definitions

-- @env: S6
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

namespace Assumptions

-- @node: ass:fuzzy-separation
/-- [Fuzzy target separation](goal) is a condition on [candidate laws](hyp:P), a [prior](hyp:π), a [law-indexed target](hyp:T), a [baseline index](hyp:θ₀), a [threshold](hyp:c), and a [half-gap](hyp:s). The half-gap is positive and the baseline target is at most the threshold. A measurable set of alternatives with prior mass one has targets at least the threshold plus twice the half-gap.

@realizes T(the real functional of the candidate observation law)
@realizes s(the positive half-gap)
@realizes c(the real separation threshold) -/
def FuzzySeparation (P : Θ → ProbabilityMeasure X) (π : ProbabilityMeasure Θ)
    (T : Measure X → ℝ) (θ₀ : Θ) (c s : ℝ) : Prop :=
  0 < s ∧ T (P θ₀) ≤ c ∧
    MeasurableSet {θ | c + 2 * s ≤ T (P θ)} ∧
    (π : Measure Θ) {θ | c + 2 * s ≤ T (P θ)} = 1

-- @node: ass:fuzzy-hellinger
/-- [The fuzzy Hellinger condition](goal) concerns [candidate laws](hyp:P), a [prior](hyp:π), a [baseline index](hyp:θ₀), a [sample size](hyp:n), and a [distance budget](hyp:δ). The unhalved squared Hellinger discrepancy between the baseline product law and the prior mixture of full product laws is at most that budget, which must be strictly below two. -/
def FuzzyHellinger (P : Θ → ProbabilityMeasure X) (π : ProbabilityMeasure Θ)
    (θ₀ : Θ) (n : ℕ) (δ : ℝ) : Prop :=
  Causalean.Stat.Minimax.hellingerSqMeasure
    (Measure.pi (fun _ : Fin n => (P θ₀ : Measure X)))
    ((π : Measure Θ).bind (fun θ => Measure.pi (fun _ : Fin n => (P θ : Measure X)))) ≤ δ ∧
    δ < 2

end Assumptions

/-- The [population sample sizes](hyp:n) and [population measures](hyp:P) define [the product measure of the full independent experiment](goal). Each population contributes its own finite sample, with the same measure used for every observation in that population; zero sample sizes are allowed. -/
noncomputable def independentSamples {S : ℕ} {Ω : Fin S → Type*}
    [∀ s, MeasurableSpace (Ω s)] (n : Fin S → ℕ)
    (P : ∀ s, Measure (Ω s)) : Measure (∀ s, Fin (n s) → Ω s) :=
  Measure.pi (fun s => Measure.pi (fun _ : Fin (n s) => P s))

/-- For a [reference measure](hyp:μ), a [probability law](hyp:P), and a [real density version](hyp:p), [being a density representative](goal) requires measurability, nonnegativity at every point, and equality between the law and the reference measure weighted by that density. -/
def DensityRepresentative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ProbabilityMeasure Ω) (p : Ω → ℝ) : Prop :=
  Measurable p ∧ (∀ x, 0 ≤ p x) ∧ μ.withDensity (fun x => ENNReal.ofReal (p x)) = P

/-- The [baseline and alternative real density values](hyp:p,q) determine [the extended chi-square integrand](goal). At zero baseline density it is zero when both values are zero and infinity otherwise; at a nonzero baseline it takes the nonnegative extended-real value of the squared difference divided by the baseline. -/
noncomputable def extendedChiSquareIntegrand (p q : ℝ) : ℝ≥0∞ :=
  if p = 0 then if q = 0 then 0 else ⊤ else ENNReal.ofReal ((q - p) ^ 2 / p)

namespace Definitions

/-- The [sample sizes](hyp:n), [sigma-finite reference measures](hyp:μ), [baseline laws](hyp:P), [coordinate-indexed alternative laws](hyp:Q), [baseline and alternative density families](hyp:p,q), and [coordinate priors](hyp:π) form [the hypercube experiment data and product prior](goal). The construction assumes a [positive population count](hyp:_hS) and valid [baseline density representations](hyp:_hP) and [alternative density representations](hyp:_hQ).

@realizes \Lambda(the dependent finite product of coordinate parameter spaces)
@realizes \pi(the product of the given coordinate probability laws) -/
noncomputable def HypercubeExperiment {S m : ℕ} {Ω : Fin S → Type*}
    {Λ : Fin m → Type*} [∀ s, MeasurableSpace (Ω s)]
    [∀ j, MeasurableSpace (Λ j)]
    (n : Fin S → ℕ) -- @realizes n_s(the fixed nonnegative sample sizes)
    (μ : ∀ s, Measure (Ω s)) [∀ s, SigmaFinite (μ s)] -- @realizes \mu_s(reference measures)
    (P : ∀ s, ProbabilityMeasure (Ω s)) -- @realizes P^{(s)}(baseline laws)
    (Q : (∀ j, Λ j) → ∀ s,
      ProbabilityMeasure (Ω s)) -- @realizes Q^{(s)}_\lambda(alternative laws)
    (p : ∀ s, Ω s → ℝ) -- @realizes p^{(s)}(baseline densities)
    (q : (∀ j, Λ j) → ∀ s,
      Ω s → ℝ) -- @realizes q^{(s)}_\lambda(alternative densities)
    (π : ∀ j, ProbabilityMeasure (Λ j)) -- @realizes \pi_j(coordinate priors)
    (_hS : 0 < S) -- @realizes S(the positive finite number of populations)
    (_hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (_hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s)) :=
  (n, μ, P, Q, p, q, π, Measure.pi (fun j => (π j : Measure (Λ j))))

-- @node: def:hypercube-size-parameters
/-- For [reference measures](hyp:μ), [baseline laws](hyp:P), [alternative laws](hyp:_Q), [baseline and alternative density families](hyp:p,q), [cell families](hyp:B), and [sample sizes](hyp:n), [the hypercube size parameters](goal) are the largest normalized within-cell extended chi-square integral, the largest baseline cell probability, and the total sample count. The population and cell counts are [positive](hyp:_hS,_hm); the divergence component may be infinite.

@realizes b(the supremum of the extended within-cell chi-square integrals)
@realizes p_{\max}(the finite maximum of the actual baseline cell probabilities)
@realizes n_{\mathrm{tot}}(the sum of all population sample sizes) -/
noncomputable def HypercubeSizeParameters {S m : ℕ} {Ω : Fin S → Type*}
    {Λ : Fin m → Type*} [∀ s, MeasurableSpace (Ω s)]
    [∀ j, MeasurableSpace (Λ j)]
    (μ : ∀ s, Measure (Ω s)) (P : ∀ s, ProbabilityMeasure (Ω s))
    (_Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s))
    (p : ∀ s, Ω s → ℝ) (q : (∀ j, Λ j) → ∀ s, Ω s → ℝ)
    (B : ∀ s, Fin m → Set (Ω s)) (n : Fin S → ℕ)
    (_hS : 0 < S) (_hm : 0 < m) : ℝ≥0∞ × ℝ × ℕ :=
  (⨆ s, ⨆ j, ⨆ a : ∀ j, Λ j,
      ENNReal.ofReal ((P s : Measure (Ω s)).real (B s j))⁻¹ *
        ∫⁻ x in B s j, extendedChiSquareIntegrand
          (p s x) (q a s x) ∂μ s,
    (⨆ s, ⨆ j, (P s : Measure (Ω s)).real (B s j)), ∑ s, n s)

-- @node: def:hypercube-joint-laws
/-- The [baseline laws](hyp:P), [coordinate-indexed alternative laws](hyp:Q), [coordinate priors](hyp:π), and [population sample sizes](hyp:n) determine [the baseline product measure, alternative product-measure family, and its prior mixture](goal). A single common parameter vector is shared by every alternative observation before averaging under the product prior.

@realizes \mathbb P(the full independent baseline experiment)
@realizes \mathbb Q_\lambda(the full alternative experiment at a single parameter)
@realizes \overline{\mathbb Q}(the prior mixture of the entire joint experiment) -/
noncomputable def HypercubeJointLaws {S m : ℕ} {Ω : Fin S → Type*}
    {Λ : Fin m → Type*} [∀ s, MeasurableSpace (Ω s)]
    [∀ j, MeasurableSpace (Λ j)]
    (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s))
    (π : ∀ j, ProbabilityMeasure (Λ j)) (n : Fin S → ℕ) :=
  let baseline := independentSamples n (fun s => (P s : Measure (Ω s)))
  let alternative := fun a => independentSamples n (fun s => (Q a s : Measure (Ω s)))
  let prior := Measure.pi (fun j => (π j : Measure (Λ j)))
  (baseline, alternative, prior.bind alternative)

end Definitions

namespace Assumptions

-- @node: ass:hypercube-partition
/-- The [population cell families](hyp:B) satisfy [the hypercube partition condition](goal) when, in every population, the cells are measurable, pairwise disjoint, and together cover the whole observation space. -/
def HypercubePartition {S m : ℕ} {Ω : Fin S → Type*}
    [∀ s, MeasurableSpace (Ω s)] (B : ∀ s, Fin m → Set (Ω s)) : Prop :=
  ∀ s, (∀ j, MeasurableSet (B s j)) ∧
    (∀ i j, i ≠ j → Disjoint (B s i) (B s j)) ∧ (⋃ j, B s j) = Set.univ

-- @node: ass:hypercube-cell-probabilities
/-- For [baseline laws](hyp:P), [alternative laws](hyp:Q), and [cell families](hyp:B), [the cell-probability condition](goal) requires every baseline cell probability to lie strictly between zero and one and every alternative law to give that cell the same mass as the baseline.

@realizes p_{s,j}(the baseline and alternative mass of each given cell) -/
def HypercubeCellProbabilities {S m : ℕ} {Ω : Fin S → Type*}
    {Λ : Fin m → Type*} [∀ s, MeasurableSpace (Ω s)]
    (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s))
    (B : ∀ s, Fin m → Set (Ω s)) : Prop :=
  ∀ s j, 0 < (P s : Measure (Ω s)).real (B s j) ∧ (P s : Measure (Ω s)).real (B s j) < 1 ∧
    ∀ a, (Q a s : Measure (Ω s)) (B s j) = (P s : Measure (Ω s)) (B s j)

-- @node: ass:hypercube-coordinate-locality
/-- For [alternative density families](hyp:q) and [cell families](hyp:B), [coordinate locality](goal) means that two parameter vectors agreeing in a cell's coordinate give the same density at every point of that cell, regardless of their other coordinates. -/
def HypercubeCoordinateLocality {S m : ℕ} {Ω : Fin S → Type*}
    {Λ : Fin m → Type*} (q : (∀ j, Λ j) → ∀ s, Ω s → ℝ)
    (B : ∀ s, Fin m → Set (Ω s)) : Prop :=
  ∀ s j a a', a j = a' j → ∀ x ∈ B s j, q a s x = q a' s x

-- @node: ass:hypercube-centering
/-- The [baseline density families](hyp:p) equal the [alternative density families](hyp:q) averaged under the product of the [coordinate priors](hyp:π), almost everywhere under each [population reference measure](hyp:μ). This equality is [the hypercube centering condition](goal). -/
def HypercubeCentering {S m : ℕ} {Ω : Fin S → Type*}
    {Λ : Fin m → Type*} [∀ s, MeasurableSpace (Ω s)]
    [∀ j, MeasurableSpace (Λ j)]
    (μ : ∀ s, Measure (Ω s)) (p : ∀ s, Ω s → ℝ)
    (q : (∀ j, Λ j) → ∀ s, Ω s → ℝ)
    (π : ∀ j, ProbabilityMeasure (Λ j)) : Prop :=
  ∀ s, ∀ᵐ x ∂μ s, p s x =
    ∫ a, q a s x ∂Measure.pi (fun j => (π j : Measure (Λ j)))

-- @node: ass:bk-6
/-- For the [alternative density family](hyp:q), [joint density measurability](goal) requires measurability in the complete parameter vector and one observation jointly, separately for each population. -/
def Bk6 {S m : ℕ} {Ω : Fin S → Type*} {Λ : Fin m → Type*}
    [∀ s, MeasurableSpace (Ω s)] [∀ j, MeasurableSpace (Λ j)]
    (q : (∀ j, Λ j) → ∀ s, Ω s → ℝ) : Prop :=
  ∀ s, Measurable (fun ax : (∀ j, Λ j) × Ω s => q ax.1 s ax.2)

-- @node: ass:hypercube-occupancy
/-- [The occupancy condition](goal) uses a [total sample count](hyp:ntot), a [maximal cell probability](hyp:pmax), an [extended divergence size](hyp:b), and an [occupancy budget](hyp:A). After converting the real cell probability and budget to the extended nonnegative reals, the sample count times the cell probability times the larger of one and the divergence size is at most the budget. The budget must be positive. -/
def HypercubeOccupancy (ntot : ℕ) (pmax : ℝ) (b : ℝ≥0∞) (A : ℝ) : Prop :=
  0 < A ∧ (ntot : ℝ≥0∞) * ENNReal.ofReal pmax * max 1 b ≤ ENNReal.ofReal A

end Assumptions

/-- For [candidate laws](hyp:P), a [law-indexed target](hyp:T), a [sample size](hyp:n), an [error threshold](hyp:s), an [estimator](hyp:estimator), and a [candidate index](hyp:θ), [the testing error criterion](goal) is the real mass of the event that the estimator's absolute error is at least the threshold under that candidate's full product measure. -/
noncomputable def testingErrorProbability (P : Θ → ProbabilityMeasure X)
    (T : Measure X → ℝ) (n : ℕ) (s : ℝ)
    (estimator : (Fin n → X) → ℝ) (θ : Θ) : ℝ :=
  (Measure.pi (fun _ : Fin n => (P θ : Measure X))).real
    {sample | s ≤ |estimator sample - T (P θ)|}

/-- For [candidate laws](hyp:P), a [law-indexed target](hyp:T), a [sample size](hyp:n), and an [error threshold](hyp:s), [the minimax error probability](goal) takes the worst candidate error mass and then the infimum over measurable estimators. The error event retains the non-strict threshold. -/
noncomputable def testingMinimaxErrorProbability (P : Θ → ProbabilityMeasure X)
    (T : Measure X → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ⨅ estimator : {f : (Fin n → X) → ℝ // Measurable f},
    ⨆ θ, testingErrorProbability P T n s estimator.val θ

end Papers.GeneralFunctional
