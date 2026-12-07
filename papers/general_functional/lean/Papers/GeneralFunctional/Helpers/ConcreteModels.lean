module

public import Papers.GeneralFunctional.Helpers.ApplicationFramework
public import Papers.GeneralFunctional.Helpers.EQDQuantile

/-!
# Concrete laws, exact nuisances and full application uncertainty sets
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


variable {X : Type*} [MeasurableSpace X]

open Classical in
/-- Assume [the reference measure `μ`](hyp:μ); [the function `regular` of type `(E → ℝ) → Prop`](hyp:regular); [the probability law `Phat`](hyp:Phat); [the function `phat` of type `E → ℝ`](hyp:phat); [the probability law `P`](hyp:P). Then [Return the fixed anchor density phat when P=Phat, and otherwise return the application-density selection for P relative to μ and the regularity predicate](goal). -/
noncomputable def anchoredApplicationDensity {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (regular : (E → ℝ) → Prop)
    -- @realizes \hat P(fixed anchor law)
    -- @realizes \hat p(one fixed anchor density presentation)
    (Phat : ProbabilityMeasure E) (phat : E → ℝ) (P : ProbabilityMeasure E) :=
  if P = Phat then phat else applicationDensity μ regular P

/-- For [the scalar inputs `l, u`](hyp:l,u), [Binary local slice restrictions, with no prescribed candidate X marginal](goal). -/
def binarySliceClass (l u : ℝ) : Set (Bool × Bool → ℝ) :=
  {h | ∀ dy, l / 2 ≤ h dy ∧ h dy ≤ 2 * u}
-- @realizes \gD(binary treatment coordinate uses Bool)
-- @realizes \gY(binary response coordinate uses Bool)
/-- For [the covariate reference measure `μX`](hyp:μX), define [the product of μX with counting measure on the binary treatment and binary outcome coordinates](goal). -/
noncomputable def binaryReference (μX : Measure X) : Measure ((X × Bool) × Bool) :=
  (μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)
/-- Assume [the reference measure `μX`](hyp:μX); [the probability law `Phat`](hyp:Phat); [the function `phat` of type `(X × Bool) × Bool → ℝ`](hyp:phat). Then [The binary density presentation uses the anchored density selector under the binary reference, with no additional regularity predicate](goal). -/
noncomputable def binaryPresentation (μX : Measure X)
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ) :=
  anchoredApplicationDensity (binaryReference μX) (fun _ => True) Phat phat

/-- For [the ignored covariate argument `_x`](hyp:_x), [the raw binary treatment-and-outcome slice `h`](hyp:h), [the treatment evaluation argument `d`](hyp:d), define [the true-outcome binary cell divided by the sum of both outcome cells in the selected treatment arm, independent of the covariate argument](goal). -/
noncomputable def binaryGammaSlice (_x : X) (h : Bool × Bool → ℝ) (d : Bool) : ℝ :=
  h (d, true) / (h (d, false) + h (d, true))
/-- Assume [the evaluation point `_x`](hyp:_x); [the function `h` of type `Bool × Bool → ℝ`](hyp:h); [the function `_k` of type `Bool → ℝ`](hyp:_k); [the Boolean selector `d`](hyp:d). Then [The binary auxiliary is the signed total slice mass divided by the mass of arm `d`, with positive sign for true and negative sign for false](goal). -/
noncomputable def binaryAlphaSlice (_x : X) (h : Bool × Bool → ℝ) (_k : Bool → ℝ) (d : Bool) : ℝ :=
  (if d then (1 : ℝ) else -1)*
    (h (false, false) + h (false, true) + h (true, false) + h (true, true)) /
      (h (d, false) + h (d, true))
/-- For [the parameter `x` in `X`](hyp:x); [the function `h` with input and output type `Bool × Bool → ℝ`](hyp:h); [the Boolean parameter `d`](hyp:d), [The log-odds regression slice applies logOdds to the binary regression slice at the given arm](goal). -/
noncomputable def lodGammaSlice (x : X) (h : Bool × Bool → ℝ) (d : Bool) : ℝ :=
  logOdds (binaryGammaSlice x h d)
/-- Assume [the evaluation point `z`](hyp:z); [the function `h` of type `X × Bool → ℝ`](hyp:h). Then [The arm contrast is the value of `h` in arm true minus its value in arm false at the covariate of `z`](goal). -/
def armContrastMap (z : X × Bool) (h : X × Bool → ℝ) := h (z.1, true) - h (z.1, false)
/-- For [the parameter `o` in `Z × Bool`](hyp:o); [the real parameter `a`](hyp:a), [The binary residual score is the indicator of the Boolean outcome minus the scalar argument a](goal). -/
def binaryMeanScore {Z : Type*} (o : Z × Bool) (a : ℝ) := (if o.2 then 1 else 0) - a

/-- For [the reference measure `μX`](hyp:μX), and [the function `phat` with type `(X × Bool) × Bool → ℝ`](hyp:phat), and [the scalar inputs `r, l, u`](hyp:r,l,u), [Define the local binary law class by the binary reference, unrestricted raw-density predicate, anchor density, radius, and density bounds l/2 and 2u](goal). -/
noncomputable def binaryLocalLaws (μX : Measure X)
    (phat : (X × Bool) × Bool → ℝ) (r l u : ℝ) :=
  applicationLawClass (binaryReference μX) (fun _ => True) phat r (l / 2) (2 * u)
/-- Assume [the set `laws` in `(ProbabilityMeasure (Z × W))`](hyp:laws). Then [The no-shift local model couples each allowed training law to its own training marginal](goal). -/
noncomputable def noShiftLocalModel {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (laws : Set (ProbabilityMeasure (Z × W))) :=
  coupledApplicationClass laws trainingMarginal

/-- For [the function `χ` with input and output type `ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ`](hyp:χ); [the real parameter `ξ`](hyp:ξ); [strict positivity of `ξ` and the strict bound `ξ < 1`](hyp:hξ); [the natural-number parameter `n`](hyp:n); [the parameter `classOfPairs` in `Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)`](hyp:classOfPairs), [The exact positive-count minimax risk; zero is outside the rate domain](goal). -/
noncomputable def csRiskAt {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (n : ℕ)
    (classOfPairs : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) : ℝ≥0∞ :=
  if hn : 0 < n then Definitions.CsMinimaxRisk χ n hn ξ hξ classOfPairs else 0

/-- For [the target functional `χ`](hyp:χ), [the regression map `γ`](hyp:γ), [the auxiliary map `α`](hyp:α), [the set of training-and-target law pairs `model`](hyp:model), [the training law `P`](hyp:P), [the target law `Q`](hyp:Q), [the confidence level `ξ` and the common asymptotic tolerance floor `cmin`](hyp:ξ,cmin), [the confidence level lying strictly between zero and one `hξ`](hyp:hξ), [the flag adding the squared regression radius `quadratic`](hyp:quadratic), define [existence of one positive lower-rate constant before every pair of allowed nuisance-radius sequences, with an eventual minimax lower bound equal to that constant times their product plus the optional squared regression radius and the inverse square root of sample size, on the fitted class anchored at P and Q](goal).

Full source quantifiers on fixed-constant concrete candidate classes.
This is an output specification only. -/
def ConcreteLowerRate {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (ξ cmin : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (quadratic : Bool) : Prop :=
  -- @realizes \eps_{n,\gamma}(nonnegative candidate-marginal L2 regression radius)
  -- @realizes \eps_{n,\alpha}(nonnegative candidate-marginal auxiliary L2 radius)
  ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
    Assumptions.ExampleRadiusRegime cmin εγ εα → ∃ N₀ : ℕ,
    ∀ n ≥ N₀, 0 < n →
      ENNReal.ofReal (C * ((εγ n : ℝ) * (εα n : ℝ)+
        (if quadratic then (εγ n : ℝ) ^ 2 else 0) + (Real.sqrt n)⁻¹)) ≤
      csRiskAt χ ξ hξ n
        (fittedUncertaintyClass model γ α (γ P) (α P Q) (εγ n) (εα n))

/-- For [the measure `μX` on `X`](hyp:μX); [the real parameter `Cd`](hyp:Cd); [the function `p` with input and output type `(X × ℝ) × Bool → ℝ`](hyp:p), [A measurable derivative of the density exists, satisfies the genuine weak treatment derivative identity on almost every covariate fibre for both binary outcomes, and is bounded in absolute value by 2*Cd almost everywhere under the joint reference](goal). -/
def WadWeakDomain (μX : Measure X) (Cd : ℝ) (p : (X × ℝ) × Bool → ℝ) : Prop :=
  ∃ dp : (X × ℝ) × Bool → ℝ, Measurable dp ∧
    (∀ᵐ x ∂μX, ∀ y, HasWeakIntervalDerivative (fun d => p ((x, d), y))
      (fun d => dp ((x, d), y))) ∧
    ∀ᵐ o ∂(μX.prod intervalReference).prod (Measure.count : Measure Bool), |dp o| ≤ 2 * Cd

/-- For [the scalar inputs `l, u, Cd`](hyp:l,u,Cd), [Define the binary-outcome slices with C1 dose sections, density between l/2 and 2u, and absolute dose within-derivative bounded by 2Cd throughout the closed unit interval](goal). -/
def wadSliceClass (l u Cd : ℝ) : Set (ℝ × Bool → ℝ) :=
  {h | (∀ y, ContDiffOn ℝ 1 (fun d => h (d, y)) (Set.Icc 0 1)) ∧
    ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ y,
      l / 2 ≤ h (d, y) ∧ h (d, y) ≤ 2 * u ∧
      |derivWithin (fun v => h (v, y)) (Set.Icc 0 1) d| ≤ 2 * Cd}

/-- Assume [the evaluation point `_x`](hyp:_x); [the function `h` of type `ℝ × Bool → ℝ`](hyp:h); [the real parameter `d`](hyp:d). Then [The continuous regression slice is the true-outcome density divided by the sum of the false- and true-outcome densities at dose `d`](goal). -/
noncomputable def continuousGammaSlice (_x : X) (h : ℝ × Bool → ℝ) (d : ℝ) : ℝ :=
  h (d, true) / (h (d, false) + h (d, true))
/-- Assume [the function `ω` of type `ℝ → ℝ`](hyp:ω); [the evaluation point `_x`](hyp:_x); [the function `h` of type `ℝ × Bool → ℝ`](hyp:h); [the function `_k` of type `ℝ → ℝ`](hyp:_k); [the real parameter `d`](hyp:d). Then [The WAD auxiliary is minus the within-interval weight derivative times the integrated dose marginal, divided by the marginal at the current dose](goal). -/
noncomputable def wadAlphaSlice (ω : ℝ → ℝ) (_x : X)
    (h : ℝ × Bool → ℝ) (_k : ℝ → ℝ) (d : ℝ) : ℝ :=
  -derivWithin ω (Set.Icc 0 1) d * (∫ u in (0 : ℝ)..1, h (u, false) + h (u, true)) /
    (h (d, false) + h (d, true))
/-- For [the interval weight `ω`](hyp:ω), [the covariate-and-dose evaluation point `z`](hyp:z), [the raw function evaluated by the linear map `h`](hyp:h), define [the interval integral of minus the within-interval weight derivative times the covariate fibre of h; its value uses only the first coordinate of z](goal). -/
noncomputable def wadLinearMap (ω : ℝ → ℝ) (z : X × ℝ) (h : X × ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, -derivWithin ω (Set.Icc 0 1) u * h (z.1, u)

/-- For [the scalar inputs `l, u`](hyp:l,u), [Define the integrable continuous-dose binary-outcome slices whose density lies between l/2 and 2u at every physical dose and each outcome](goal). -/
def continuousSliceClass (l u : ℝ) : Set (ℝ × Bool → ℝ) :=
  {h | Integrable h (intervalReference.prod (Measure.count : Measure Bool)) ∧
    ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ y, l / 2 ≤ h (d, y) ∧ h (d, y) ≤ 2 * u}
/-- For [the dose policy `τ`](hyp:τ), [the ignored covariate argument `_x`](hyp:_x), [the raw dose-and-outcome training slice `h`](hyp:h), [the ignored raw target slice `_k`](hyp:_k), [the dose evaluation point `d`](hyp:d), define [the ratio of the inverse-policy marginal density to the absolute policy Jacobian times the original-dose marginal density, minus one, independent of the covariate and target-section arguments](goal). -/
noncomputable def apeAlphaSlice (τ : ℝ → ℝ) (_x : X)
    (h : ℝ × Bool → ℝ) (_k : ℝ → ℝ) (d : ℝ) : ℝ :=
  (h (policyInverse τ d, false) + h (policyInverse τ d, true)) /
    (|derivWithin τ (Set.Icc 0 1) (policyInverse τ d)| *(h (d, false) + h (d, true))) - 1
/-- For [the function `τ` with type `ℝ → ℝ`](hyp:τ), and [the object of type `X × ℝ` `z`](hyp:z), and [the function `h` with type `X × ℝ → ℝ`](hyp:h), [Evaluate the test function at the policy-transformed dose and subtract its value at the original dose](goal). -/
def apeLinearMap (τ : ℝ → ℝ) (z : X × ℝ) (h : X × ℝ → ℝ) :=
  h (z.1, τ z.2) - h z
/-- For [the covariate reference measure `μX`](hyp:μX), define [the product of μX, the dose interval reference, and counting measure on the binary outcome coordinate](goal). -/
noncomputable def continuousReference (μX : Measure X) : Measure ((X × ℝ) × Bool) :=
  (μX.prod intervalReference).prod (Measure.count : Measure Bool)

/-- For [the function `ω` with type `ℝ → ℝ`](hyp:ω), [Require the weight to be C1 on the closed unit interval, to be a unit-interval probability density, and to vanish at both endpoints](goal).

WAD weights include normalization, boundary values, and their genuine domain. -/
def WadWeight (ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ω (Set.Icc 0 1) ∧ unitIntervalDensity ω ∧ ω 0 = 0 ∧ ω 1 = 0

/-- For [the reference measure `μX`](hyp:μX), and [the reference measure `μW`](hyp:μW), and [the predicate `regular` with type `(X × W → ℝ) → Prop`](hyp:regular), and [the probability law `Phat`](hyp:Phat), and [the function `phat` with type `X × W → ℝ`](hyp:phat), and [the probability law `P`](hyp:P), and [the object of type `(X × PUnit) × W` `o`](hyp:o), [Drop the absent singleton dose from the law, apply the anchored density selector to that law with the specified regularity predicate, and evaluate at the covariate and outcome coordinates](goal). -/
noncomputable def absentPresentation {W : Type*} [MeasurableSpace W]
    (μX : Measure X) (μW : Measure W) (regular : (X × W → ℝ) → Prop)
    (Phat : ProbabilityMeasure (X × W)) (phat : X × W → ℝ)
    (P : ProbabilityMeasure ((X × PUnit) × W)) (o : (X × PUnit) × W) : ℝ :=
  anchoredApplicationDensity (μX.prod μW) regular Phat phat (dropAbsentLaw P) (o.1.1, o.2)

/-- For [the set `laws`](hyp:laws), and [the function `targetLaw` with type `ProbabilityMeasure (X × W) → ProbabilityMeasure X`](hyp:targetLaw), [Lift each law in the specified class to the absent-dose model and pair it with the corresponding lifted target law](goal). -/
noncomputable def absentModel {W : Type*} [MeasurableSpace W]
    (laws : Set (ProbabilityMeasure (X × W)))
    (targetLaw : ProbabilityMeasure (X × W) → ProbabilityMeasure X) :=
  {PQ : ProbabilityMeasure ((X × PUnit) × W) × ProbabilityMeasure (X × PUnit) |
    ∃ P ∈ laws, PQ.1 = liftAbsentLaw P ∧ PQ.2 = liftAbsentTarget (targetLaw P)}

/-- For [the parameter `_x` in `X`](hyp:_x); [the function `h` with input and output type `PUnit.{u_2 + 1} × Bool × Bool → ℝ`](hyp:h); [the parameter `_v` in `PUnit.{u_3}`](hyp:_v), [The control regression slice is the outcome-one control density divided by the sum of the two control outcome densities; unused singleton arguments are ignored and division is total](goal). -/
noncomputable def attGammaSlice (_x : X) (h : PUnit × (Bool × Bool) → ℝ) (_v : PUnit) : ℝ :=
  h (PUnit.unit, (false, true)) / (h (PUnit.unit, (false, false)) + h (PUnit.unit, (false, true)))
/-- For [the object of type `X` `_x`](hyp:_x), and [the function `h` with type `PUnit × (Bool × Bool) → ℝ`](hyp:h), and [the function `k` with type `PUnit → ℝ`](hyp:k), and [the object of type `PUnit` `_v`](hyp:_v), [Divide the singleton target-section mass by the sum of the two control outcome-cell densities](goal). -/
noncomputable def attAlphaSlice (_x : X) (h : PUnit × (Bool × Bool) → ℝ)
    (k : PUnit → ℝ) (_v : PUnit) : ℝ :=
  k PUnit.unit / (h (PUnit.unit, (false, false)) + h (PUnit.unit, (false, true)))

/-- For [the ignored covariate argument `_x`](hyp:_x), [the raw singleton-and-outcome slice `h`](hyp:h), [the ignored singleton evaluation point `_v`](hyp:_v), define [the true-outcome singleton-slice cell divided by the sum of its two binary outcome cells, independent of the covariate and singleton evaluation arguments](goal). -/
noncomputable def dsGammaSlice (_x : X) (h : PUnit × Bool → ℝ) (_v : PUnit) : ℝ :=
  h (PUnit.unit, true) / (h (PUnit.unit, false) + h (PUnit.unit, true))
/-- Assume [the functions `f₁ f₂` of type `X → ℝ`](hyp:f₁,f₂); [the evaluation point `x`](hyp:x); [the function `h` of type `PUnit × Bool → ℝ`](hyp:h); [the function `_k` of type `PUnit → ℝ`](hyp:_k); [the unused one-point coordinate `_v`](hyp:_v). Then [The density-shift auxiliary is `(f₂ x - f₁ x)` divided by the total binary outcome mass of the slice](goal). -/
noncomputable def dsAlphaSlice (f₁ f₂ : X → ℝ) (x : X) (h : PUnit × Bool → ℝ)
    (_k : PUnit → ℝ) (_v : PUnit) : ℝ :=
  (f₂ x - f₁ x) / (h (PUnit.unit, false) + h (PUnit.unit, true))

/-- For [the ignored covariate argument `_x`](hyp:_x), [the raw training slice `h`](hyp:h), [the conditional quantile level `q`](hyp:q), [the dose evaluation argument `t`](hyp:t), define [the level-q quantile of the cumulative outcome section at dose t, normalized by its full unit-interval integral and extended by zero below the interval and one above it](goal). -/
noncomputable def eqdGammaSlice (_x : X) (h : ℝ × ℝ → ℝ) (q : ℝ) (t : ℝ) : ℝ :=
  StatLean.HypothesisTesting.quantile
    (fun y => if y < 0 then 0 else if 1 < y then 1 else
      (∫ v in (0 : ℝ)..y, h (t, v)) / (∫ v in (0 : ℝ)..1, h (t, v))) q
/-- For [the quantile level `q`](hyp:q), and [the function `w` with type `X × ℝ → ℝ`](hyp:w), and [the object of type `X` `x`](hyp:x), and [the function `h` with type `ℝ × ℝ → ℝ`](hyp:h), and [the function `_k` with type `ℝ → ℝ`](hyp:_k), and [the scalar `t`](hyp:t), [Divide the treatment within-derivative of the weighted raw outcome marginal by the raw joint density at its selected conditional quantile](goal). -/
noncomputable def eqdAlphaSlice (q : ℝ) (w : X × ℝ → ℝ) (x : X)
    (h : ℝ × ℝ → ℝ) (_k : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin (fun s => w (x, s) * (∫ y in (0 : ℝ)..1, h (s, y))) (Set.Icc 0 1) t /
    h (t, eqdGammaSlice x h q t)
/-- Assume [the real parameters `l u CX CY₁ CY₂`](hyp:l,u,CX,CY₁,CY₂). Then [The EQD slice class consists of integrable real-square sections whose lifted density satisfies the specified smooth EQD domain](goal). -/
def eqdSliceClass (l u CX CY₁ CY₂ : ℝ) : Set (ℝ × ℝ → ℝ) :=
  {h | EqdSmoothDomain l u CX CY₁ CY₂ (fun o : (Unit × ℝ) × ℝ => h (o.1.2, o.2)) ∧
    Integrable h (intervalReference.prod intervalReference)}
/-- For [the function `w` with input and output type `X × ℝ → ℝ`](hyp:w); [the parameter `z` in `X × ℝ`](hyp:z); [the function `h` with input and output type `X × ℝ → ℝ`](hyp:h), [The moment map multiplies w z by the within-derivative of the treatment section of h at z.2 on the closed unit interval](goal). -/
noncomputable def eqdLinearMap (w : X × ℝ → ℝ) (z : X × ℝ) (h : X × ℝ → ℝ) :=
  w z * derivWithin (fun t => h (z.1, t)) (Set.Icc 0 1) z.2

end Papers.GeneralFunctional
