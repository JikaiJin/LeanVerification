module

public import Papers.GeneralFunctional.Helpers.TargetSlices
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Real.Sign

/-!
# Literal lower-bound alternatives and balanced partitions
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the real parameter `c`](hyp:c); [the pair of raw direction densities `d`](hyp:d), [Both raw direction densities are multiplied pointwise by the same real factor c](goal). -/
def scaleRaw (c : ℝ) (d : RawDirection (Z₁ × Z₂) W) : RawDirection (Z₁ × Z₂) W :=
  (fun o => c * d.1 o, fun z => c * d.2 z)


/-- For [the reference measure `μ₁`](hyp:μ₁), and [the reference measure `μ₂`](hyp:μ₂), and [the reference measure `μW`](hyp:μW), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [the pair of raw training and target direction densities `d`](hyp:d), [Scale the raw direction by the reciprocal of the maximum of one and its raw direction norm](goal).

Normalization uses a positive factor on the finite-norm domain. -/
noncomputable def normalizedRawDirection
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d : RawDirection (Z₁ × Z₂) W) :=
  scaleRaw (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d))⁻¹ d

/-- For [the measure `μ₁` on `Z₁`](hyp:μ₁); [the measure `μ₂` on `Z₂`](hyp:μ₂); [the measure `μW` on `W`](hyp:μW); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [the probability law `P` on `((Z₁ × Z₂) × W)`](hyp:P); [the probability law `Q` on `(Z₁ × Z₂)`](hyp:Q); [the function `χ` with input and output type `ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`](hyp:χ); [the pair of raw direction densities `d₀, d₁`](hyp:d₀,d₁), [Flipping the normalized companion orients the actual mixed derivative](goal). -/
noncomputable def orientedCase1Directions
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) :=
  let n₀ := normalizedRawDirection μ₁ μ₂ μW normG normK d₀
  let n₁ := normalizedRawDirection μ₁ μ₂ μW normG normK d₁
  (n₀, scaleRaw (Real.sign (targetSecondRaw μ₁ μ₂ μW P Q χ n₀ n₁)) n₁)

/-- For [the first-coordinate reference measure `μ₁`](hyp:μ₁), [the second-coordinate reference measure `μ₂`](hyp:μ₂), [the outcome reference measure `μW`](hyp:μW), [the training law `P`](hyp:P), [the target law `Q`](hyp:Q), [the first raw direction pair `d₀` and the second raw direction pair `d₁`](hyp:d₀,d₁), [the common covariate modulation `ψ`](hyp:ψ), [the first path time `a` and the second path time `b`](hyp:a,b), define [the pair of two-parameter signed-path laws obtained from P and Q with the same two modulated raw directions and the same two scalar times](goal).

Actual laws realizing a two-direction alternative on the feasible domain. -/
noncomputable def rawAlternativeLaws
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (a b : ℝ) :=
  (signedTwoParameterLaw P
    (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d₀).1)
    (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d₁).1) a b,
  signedTwoParameterLaw Q
    ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d₀).2)
    ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d₁).2) a b)

namespace Definitions
/-- For [the reference measure `μ₁`](hyp:μ₁), and [the reference measure `μ₂`](hyp:μ₂), and [the reference measure `μW`](hyp:μW), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [the pair of raw training and target direction densities `d`](hyp:d), and [measurability and integrability of both raw density components and finiteness of their summed signed-measure sizes](hyp:_hd), and [the scalar inputs `r, b₀, ct, rmod, rtwo, L₁, L₂`](hyp:r,b₀,ct,rmod,rtwo,L₁,L₂), [Return the raw direction scaled by 1/max(1,its raw norm), the cap min(1,r/4,b₀/4,ct/4,rmod,rtwo), and the coefficient 8(L₁+L₂+1)](goal).

Positive rescaling of finite directions; the same factor scales both laws.
The remaining components are the common cap and C_eta. -/
noncomputable def NormalizedDirectionsAndScales
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d : RawDirection (Z₁ × Z₂) W)
    (_hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (r b₀ ct rmod rtwo L₁ L₂ : ℝ) :=
  let c := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK d))⁻¹
  (scaleRaw c d, min 1 (min (r / 4) (min (b₀ / 4) (min (ct / 4) (min rmod rtwo)))),
    8 * (L₁ + L₂ + 1))

-- @node: def:case1-scales
/-- For [the nonnegative parameter `εγ, εα`](hyp:εγ,εα); [the real parameter `L₁, L₂, Lχ₂, I₁, a₀`](hyp:L₁,L₂,Lχ₂,I₁,a₀), [the capped scale pair (a,min(εγ/Cη,ηa)), where Cη=8(L₁+L₂+1), η=min(1,I₁/(8(Lχ₂+1))), and a=min(εα/Cη,a₀)](goal). -/
-- @realizes I_1(actual sign-normalized mixed curvature supplied to the capped scales)
noncomputable def Case1Scales (εγ εα : ℝ≥0) (L₁ L₂ Lχ₂ I₁ a₀ : ℝ) : ℝ × ℝ :=
  let Cη := 8 * (L₁ + L₂ + 1)
  let η := min 1 (I₁ / (8 * (Lχ₂ + 1)))
  let a := min ((εα : ℝ) / Cη) a₀
  (a, min ((εγ : ℝ) / Cη) (η * a))

-- @node: def:case1-alternatives
/-- For [the function `p` with type `(Z₁ × Z₂) × W → ℝ`](hyp:p), and [the function `q` with type `Z₁ × Z₂ → ℝ`](hyp:q), and [the pair of raw training and target direction densities `d₀, d₁`](hyp:d₀,d₁), and [the function `ψ` with type `Z₁ → ℝ`](hyp:ψ), and [the scalar inputs `a, b`](hyp:a,b), [Each raw alternative density is its corresponding base density plus `a` times the matching component of `modulateRaw ψ d₀` plus `b` times the matching component of `modulateRaw ψ d₁`.](goal).

Raw affine presentations; promotion to probability laws requires feasibility. -/
def Case1Alternatives (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (a b : ℝ) :=
  (Definitions.twoParameterDensity p (modulateRaw ψ d₀).1 (modulateRaw ψ d₁).1 a b,
    Definitions.twoParameterDensity q (modulateRaw ψ d₀).2 (modulateRaw ψ d₁).2 a b)

/-- Assume [the reference measure `μ₁`](hyp:μ₁); [the reference measure `μ₂`](hyp:μ₂); [the reference measure `μW`](hyp:μW); [the probability law `P`](hyp:P); [the probability law `Q`](hyp:Q); [the probability law `χ`](hyp:χ); [the function `p` of type `(Z₁ × Z₂) × W → ℝ`](hyp:p); [the function `q` of type `Z₁ × Z₂ → ℝ`](hyp:q); [the raw direction density pair `d`](hyp:d); [the function `ψ` of type `Z₁ → ℝ`](hyp:ψ); [the nonnegative radius `εγ`](hyp:εγ); [the real parameters `L₁ L₂ t₀`](hyp:L₁,L₂,t₀). Then [Return the actual diagonal target curvature in direction d, the amplitude t=min(εγ/(8(L₁+L₂+1)),t₀), and the training and target affine densities obtained by perturbing p and q at time t along the ψ-modulated direction d](goal). -/
noncomputable def Case2Alternatives
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    -- @realizes t_0(fixed sufficiently small positive cap)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (εγ : ℝ≥0) (L₁ L₂ t₀ : ℝ) :=
  let t := min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀
  -- @realizes I_3(actual diagonal target curvature)
  -- @realizes t_N(minimum of the regression-scaled radius and fixed cap)
  (targetSecondRaw μ₁ μ₂ μW P Q χ d d, t,
    Definitions.affineDensity p (modulateRaw ψ d).1 t,
    Definitions.affineDensity q (modulateRaw ψ d).2 t)
end Definitions

/-- For [the reference measure `μ`](hyp:μ), and [the indexed family of sets `B` with type `Fin m × Bool → Set E`](hyp:B), and [the set `weights`](hyp:weights), [Require a measurable paired partition and integrability of every weight, with each of its 2m cells carrying exactly 1/(2m) of every weight's total integral](goal).

Every cell balances every supplied function, with the full partition retained. -/
def BalancedCells {E : Type*} [MeasurableSpace E] (μ : Measure E) {m : ℕ}
    (B : Fin m × Bool → Set E) (weights : Set (E → ℝ)) : Prop :=
  Definitions.IsPairedPartition B ∧ ∀ f ∈ weights, Integrable f μ ∧
    ∀ j, (∫ x in B j, f x ∂μ) = ((2 * m : ℕ) : ℝ)⁻¹ * ∫ x, f x ∂μ

namespace Assumptions
/-- Assume [the functions `εγ εα` of type `ℕ → ℝ≥0`](hyp:εγ,εα). Then [The case-one radius order requires `εγ N ≤ εα N` for every sample index `N`](goal). -/
def Case1RadiusOrder (εγ εα : ℕ → ℝ≥0) : Prop := ∀ N, εγ N ≤ εα N
/-- For [the sample-size-indexed nonnegative nuisance-radius sequences `εγ, εα`](hyp:εγ,εα), [Require the auxiliary radius to be strictly smaller than the regression radius at every sample index](goal). -/
def Case2RadiusOrder (εγ εα : ℕ → ℝ≥0) : Prop := ∀ N, εα N < εγ N
-- @node: ass:case1-balancing-radius
/-- For [the real parameter `I₁, Lχ₂, Lχ₃, η, a₀`](hyp:I₁,Lχ₂,Lχ₃,η,a₀), [The curvature I₁ and cap a₀ are positive, η=min 1 (I₁/(8*(Lχ₂+1))), and a₀≤I₁/(16*(Lχ₃+1))](goal). -/
def Case1BalancingRadius (I₁ Lχ₂ Lχ₃ η a₀ : ℝ) : Prop :=
  0 < I₁ ∧ η = min 1 (I₁ / (8 * (Lχ₂ + 1))) ∧ 0 < a₀ ∧
    a₀ ≤ I₁ / (16 * (Lχ₃ + 1))
/-- For [the first-coordinate reference measure `μ₁`](hyp:μ₁), [the second-coordinate reference measure `μ₂`](hyp:μ₂), [the outcome reference measure `μW`](hyp:μW), [the raw training density `p`](hyp:p), [the raw target density `q`](hyp:q), [the target slice functional `Φ`](hyp:Φ), [the first raw direction pair `d₀` and the second raw direction pair `d₁`](hyp:d₀,d₁), [the paired partition cells `B`](hyp:B), define [a nonempty paired partition that gives equal cell integrals for the three training densities p, d₀.1, d₁.1, the three target densities q, d₀.2, d₁.2, and the two first target-slice derivatives, requiring integrability of all eight weights](goal).

Eight weights: three training, three target, and two slice derivatives. -/
def Case1SelectedPartition
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) {m : ℕ}
    (B : Fin m × Bool → Set Z₁) : Prop :=
  0 < m ∧ Definitions.IsPairedPartition B ∧
  (∀ f ∈ ({p, d₀.1, d₁.1} : Set (((Z₁ × Z₂) × W) → ℝ)),
    Integrable f ((μ₁.prod μ₂).prod μW) ∧ ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) ∧
  (∀ f ∈ ({q, d₀.2, d₁.2} : Set ((Z₁ × Z₂) → ℝ)),
    Integrable f (μ₁.prod μ₂) ∧ ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂) ∧
  ∀ d ∈ ({d₀, d₁} : Set (RawDirection (Z₁ × Z₂) W)),
    Integrable (sliceTargetFirst Φ p q d) μ₁ ∧ ∀ j,
      (∫ x in B j, sliceTargetFirst Φ p q d x ∂μ₁) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ x, sliceTargetFirst Φ p q d x ∂μ₁
end Assumptions

end Papers.GeneralFunctional
