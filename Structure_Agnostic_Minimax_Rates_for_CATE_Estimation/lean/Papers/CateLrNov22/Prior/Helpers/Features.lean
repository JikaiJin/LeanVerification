module
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.Observation
public import StatLean.ConcentrationInequalities.Orlicz.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory StatLean.ConcentrationInequalities
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {X : Type*} [MeasurableSpace X] (PX : Measure X) {k : ℕ}
/-- For [a population measure](hyp:PX) and [a Euclidean feature map](hyp:eta), the
[feature second-moment matrix](goal) has each entry equal to the population integral
of the product of the corresponding two feature coordinates. -/
def featureCovariance (eta : X → Euclid k) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∫ x, eta x i * eta x j ∂PX
open scoped MatrixOrder in
/-- If [a real square matrix is positive definite](hyp:hS), then
[there exists a positive definite matrix whose multiplication on both sides of the
original matrix gives the identity](goal). -/
lemma inverseSqrt_exists (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosDef) :
    ∃ B : Matrix (Fin k) (Fin k) ℝ, B.PosDef ∧ B * S * B = 1 := by
  classical
  let B := CFC.sqrt S⁻¹
  have hB : B.PosDef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S⁻¹)).posDef_iff_isUnit.mpr
      ((CFC.isUnit_sqrt_iff S⁻¹ hS.inv.posSemidef.nonneg).mpr hS.inv.isUnit)
  refine ⟨B, hB, ?_⟩
  change CFC.sqrt S⁻¹ * S * CFC.sqrt S⁻¹ = 1
  let T := CFC.sqrt S
  have hUnit : IsUnit T :=
    (CFC.isUnit_sqrt_iff S hS.posSemidef.nonneg).mpr hS.isUnit
  let : Invertible T := hUnit.invertible
  have hSquare : T * T = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hInv : CFC.sqrt S⁻¹ = T⁻¹ := hS.posSemidef.inv_sqrt.symm
  rw [hInv]
  calc
    T⁻¹ * S * T⁻¹ = T⁻¹ * (T * T) * T⁻¹ :=
      congrArg (fun A => T⁻¹ * A * T⁻¹) hSquare.symm
    _ = (T⁻¹ * T) * (T * T⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul]
/-- For [a real square matrix](hyp:S), the [chosen inverse square root](goal) is
[a positive definite matrix that transforms it to the identity by multiplication on
both sides, when it is positive definite](step:1), and [the zero matrix otherwise](step:2). -/
def inverseSqrt (S : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  if h : S.PosDef then Classical.choose (inverseSqrt_exists S h) else 0
/-- For [a population measure](hyp:PX), [a Euclidean feature map](hyp:eta), and
[a covariate value](hyp:x), the [whitened feature vector](goal) is the feature vector
multiplied by the chosen inverse square root of its population second-moment matrix. -/
def whitenedFeature (eta : X → Euclid k) (x : X) : Euclid k :=
  WithLp.toLp 2 ((inverseSqrt (featureCovariance PX eta)).mulVec (fun j => eta x j))
/-- For [a population measure](hyp:PX), [a Euclidean feature map](hyp:eta), and
[a coordinate index](hyp:j), the [square-integrable coordinate representation](goal) is
[that coordinate viewed as an equivalence class when it is square-integrable](step:1),
and [the zero equivalence class otherwise](step:2). -/
def featureL2 (eta : X → Euclid k) (j : Fin k) : L2 PX :=
  if h : MemLp (fun x => eta x j) 2 PX then h.toLp _ else 0
/-- For [a population measure](hyp:PX) and [a Euclidean feature map](hyp:eta), the
[feature span](goal) is the real linear span of the square-integrable representations
of its coordinates, with any coordinate that is not square-integrable represented by zero. -/
def featureSpan (eta : X → Euclid k) : Submodule ℝ (L2 PX) :=
  Submodule.span ℝ (Set.range (featureL2 PX eta))
/-- For [a population measure](hyp:PX), [a Euclidean feature map](hyp:eta), and
[a coefficient vector](hyp:v), the [coefficient norm](goal) is the square root of
the quadratic form of that vector under the feature second-moment matrix. -/
def coefficientNorm (eta : X → Euclid k) (v : Euclid k) : ℝ :=
  Real.sqrt (∑ i, ∑ j, v i * featureCovariance PX eta i j * v j)
/-- For [a population measure](hyp:PX), [a Euclidean feature map](hyp:eta), and
[a square-integrable target](hyp:theta0), the [best linear predictor construction](goal)
first [forms coefficients by multiplying the inverse feature second-moment matrix by
the vector of feature-target population integrals](step:1), then [returns those
coefficients together with their pointwise inner-product predictor](step:2). -/
def blp (eta : X → Euclid k) (theta0 : L2 PX) : Euclid k × (X → ℝ) :=
  let v : Euclid k := WithLp.toLp 2 ((featureCovariance PX eta)⁻¹.mulVec
    (fun j => ∫ x, eta x j * theta0 x ∂PX))
  (v, fun x => inner ℝ v (eta x))
/-- For [a Euclidean feature map](hyp:eta), [outcomes that may depend on the whole
sample](hyp:outcomes), [a sample](hyp:s), and [a coefficient vector](hyp:v), the
[least-squares loss](goal) is the sum of squared differences between the outcomes
and the linear predictions at the sampled covariates. -/
def leastSquaresLoss {n : ℕ} (eta : X → Euclid k) (outcomes : Sample X n → Fin n → ℝ)
    (s : Sample X n) (v : Euclid k) : ℝ :=
  ∑ i, (outcomes s i - inner ℝ v (eta (s i).1))^2
/-- For [a Euclidean feature map](hyp:eta) and [sample-dependent outcomes](hyp:outcomes),
the [least-squares coefficient rule](goal) extracts the coefficient map from
[a measurable rule that minimizes the squared loss over every coefficient vector
for each sample](hyp:choice). -/
def leastSquaresChoice {n : ℕ} (eta : X → Euclid k) (outcomes : Sample X n → Fin n → ℝ)
    (choice : {v : Sample X n → Euclid k // Measurable v ∧
      ∀ s beta, leastSquaresLoss eta outcomes s (v s) ≤ leastSquaresLoss eta outcomes s beta}) := choice.1
/-- For [a population measure](hyp:PX) and [a Euclidean feature map](hyp:eta), the
[feature covariance assumption](goal) requires that the population second-moment
matrix of the features be positive definite. -/
def assumption_lr_blp_feature_covariance (eta : X → Euclid k) : Prop :=
  (featureCovariance PX eta).PosDef
/-- For [a population measure](hyp:PX) and [a Euclidean feature map](hyp:eta), the
[whitened-feature isotropy assumption](goal) requires each population cross moment
of the whitened coordinates to equal one for matching coordinates and zero otherwise. -/
def assumption_eta_tails_isotropy (eta : X → Euclid k) : Prop :=
  ∀ i j, (∫ x, whitenedFeature PX eta x i * whitenedFeature PX eta x j ∂PX) =
    if i = j then 1 else 0
/-- For [a population measure](hyp:PX), [a Euclidean feature map](hyp:eta), and
[a directional tail bound](hyp:K2), the [sub-Gaussian feature assumption](goal)
requires [the bound to be at least one](step:1) and [the uncentered sub-Gaussian norm
of every unit-direction projection of the whitened feature to be at most that bound](step:2). -/
def assumption_eta_tails_subgaussian (eta : X → Euclid k) (K2 : ℝ) : Prop :=
  1 ≤ K2 ∧ ∀ u : Euclid k, ‖u‖ = 1 →
    subGaussianNorm (fun x => inner ℝ u (whitenedFeature PX eta x)) PX ≤ ENNReal.ofReal K2
/-- For [a population measure](hyp:PX) and [a Euclidean feature map](hyp:eta), the
[directional Orlicz formula assumption](goal) requires the sub-Gaussian norm in every
unit direction to equal the infimum of positive scales for which the population
integral of the exponential of the squared projection divided by the squared scale
is at most two. -/
def assumption_pin_16 (eta : X → Euclid k) : Prop :=
  ∀ u : Euclid k, ‖u‖ = 1 → subGaussianNorm (fun x => inner ℝ u (whitenedFeature PX eta x)) PX =
    sInf {t : ℝ≥0∞ | ∃ a : ℝ, 0 < a ∧ t = ENNReal.ofReal a ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp ((inner ℝ u (whitenedFeature PX eta x))^2/a^2)) ∂PX) ≤ 2}
/-- For [a population measure](hyp:PX), [a Euclidean feature map](hyp:eta),
[a norm exponent](hyp:r), and [a sign-sum bound constant](hyp:Kbar), the
[conditional signed-feature bound](goal) requires, when the exponent is infinity,
every signed sum of whitened feature coordinates to have essential supremum norm
at most the constant times the square root of the feature dimension. -/
def conditionalSignedFeatureBound (eta : X → Euclid k) (r : ℝ≥0∞) (Kbar : ℝ) : Prop :=
  r = ⊤ → ∀ omega : Fin k → Bool,
    normBound PX ⊤ (fun x => ∑ j, sign (omega j)*whitenedFeature PX eta x j) (Kbar*Real.sqrt k)
/-- For [a population measure](hyp:PX), [a Euclidean feature map](hyp:eta),
[a norm exponent](hyp:r), and [a sign-sum bound constant](hyp:Kbar), the
[infinity-norm feature assumption](goal) requires [the constant to be positive](step:1)
and [at exponent infinity, every signed sum of whitened coordinates to have essential
supremum norm at most the constant times the square root of the feature dimension](step:2). -/
def assumption_lr_blp_minimax_infty (eta : X → Euclid k) (r : ℝ≥0∞) (Kbar : ℝ) : Prop :=
  0 < Kbar ∧ conditionalSignedFeatureBound PX eta r Kbar
/-- For [a measure on the covariate cube](hyp:PX) and [a Euclidean feature map](hyp:eta),
the [feature second-moment assumption](goal) requires [every feature coordinate to
be square-integrable under that measure](step:1) and [the measure to equal the
uniform cube measure](step:2). -/
def assumption_lr_blp_second_moments {d : ℕ} (PX : Measure (Cube d))
    (eta : Cube d → Euclid k) : Prop :=
  (∀ j, MemLp (fun x => eta x j) 2 PX) ∧ PX = cubeMeasure d
/-- For [a measure on the covariate cube](hyp:PX), [a Euclidean feature map](hyp:eta),
[a norm exponent](hyp:r), [a sub-Gaussian bound](hyp:K2), and [a sign-sum bound](hyp:Kbar),
the [combined feature-tail assumption](goal) requires [the uniform cube measure](step:1),
[identity second moments for the whitened features](step:2), [a sub-Gaussian bound
of at least one controlling every unit-direction projection](step:3), and
[at exponent infinity, the sign-sum essential supremum bound given by the sign-sum
constant times the square root of the feature dimension](step:4). -/
def assumption_pin_3 {d : ℕ} (PX : Measure (Cube d)) (eta : Cube d → Euclid k)
    (r : ℝ≥0∞) (K2 Kbar : ℝ) : Prop :=
  PX = cubeMeasure d ∧ assumption_eta_tails_isotropy PX eta ∧
  assumption_eta_tails_subgaussian PX eta K2 ∧ conditionalSignedFeatureBound PX eta r Kbar
/-- For [a Euclidean feature map on the covariate cube](hyp:eta), [a norm exponent](hyp:r),
[an overlap margin](hyp:c), [a tail probability](hyp:gamma), [a sub-Gaussian bound](hyp:K2),
and [a reference family containing the constant pair](hyp:C), the
[best linear predictor minimax assumption at exponent two](goal) requires
[exponent two](step:1), [positive covariate dimension](step:2), [a positive margin](step:3),
[a margin less than one quarter](step:4), [a positive tail probability](step:5),
[a tail probability less than one half](step:6), [measurable features](step:7),
[a positive definite population feature second-moment matrix](step:8),
[isotropic whitened features](step:9), [the directional sub-Gaussian bound with
constant at least one](step:10), [the exponential-integral formula for each
directional sub-Gaussian norm](step:11), [every reference propensity and both
reference outcome regressions to lie between twice the margin and one minus twice
the margin almost everywhere](step:12), and [measurability of every reference pair
in the family](step:13). -/
def assumption_pin_5 {d : ℕ} (eta : Cube d → Euclid k) (r : ℝ≥0∞) (c gamma K2 : ℝ)
    (C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C}) : Prop :=
  r = 2 ∧ 1 ≤ d ∧ 0 < c ∧ c < 1/4 ∧ 0 < gamma ∧ gamma < 1/2 ∧
  Measurable eta ∧ assumption_lr_blp_feature_covariance (cubeMeasure d) eta ∧
  assumption_eta_tails_isotropy (cubeMeasure d) eta ∧
  assumption_eta_tails_subgaussian (cubeMeasure d) eta K2 ∧
  assumption_pin_16 (cubeMeasure d) eta ∧ reference_family c C ∧
  ∀ ref ∈ C.1, measurablePair ref
/-- For [a population measure](hyp:PX), [a Euclidean feature map](hyp:eta),
[a norm exponent](hyp:r), [a first-factor norm radius](hyp:em),
[a second-factor norm radius](hyp:eg), [a first-factor essential supremum cap](hyp:Mm),
and [a second-factor essential supremum cap](hyp:Mg), the [feature product functional](goal)
is the extended nonnegative supremum of the norm of the population integral of
the whitened feature multiplied by two measurable scalar factors, each satisfying
its corresponding population norm radius and essential supremum cap. -/
def blp_product (eta : X → Euclid k) (r : ℝ≥0∞) (em eg Mm Mg : ℝ) : ℝ≥0∞ :=
  ⨆ u : X → ℝ, ⨆ (_ : Measurable u ∧ normBound PX r u em ∧ normBound PX ⊤ u Mm),
  ⨆ v : X → ℝ, ⨆ (_ : Measurable v ∧ normBound PX r v eg ∧ normBound PX ⊤ v Mg),
    ENNReal.ofReal ‖∫ x, (u x*v x) • whitenedFeature PX eta x ∂PX‖
/-- For [a population measure](hyp:PX), [a Euclidean feature map](hyp:eta), and
[a scalar function of the covariates](hyp:f), the [feature product norm](goal) is
the Euclidean norm of the population integral of the function times the whitened feature. -/
def featureProductNorm (eta : X → Euclid k) (f : X → ℝ) : ℝ :=
  ‖∫ x, f x • whitenedFeature PX eta x ∂PX‖
/-- [The linear span of the square-integrable feature coordinates is closed in
the population square-integrable function space](goal). -/
lemma featureSpan_closed (eta : X → Euclid k) : IsClosed ((featureSpan PX eta : Submodule ℝ (L2 PX)) : Set (L2 PX)) := by
  letI : FiniteDimensional ℝ (featureSpan PX eta) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range (featureL2 PX eta))
  exact (featureSpan PX eta).closed_of_finiteDimensional
/-- [The linear span of the square-integrable feature coordinates contains at
least one function](goal). -/
lemma featureSpan_nonempty (eta : X → Euclid k) :
    (((featureSpan PX eta : Submodule ℝ (L2 PX)) : Set (L2 PX))).Nonempty := by
  exact ⟨0, (featureSpan PX eta).zero_mem⟩
/-- [The linear span of the square-integrable feature coordinates is convex
over the real numbers](goal). -/
lemma featureSpan_convex (eta : X → Euclid k) :
    Convex ℝ ((featureSpan PX eta : Submodule ℝ (L2 PX)) : Set (L2 PX)) := by
  exact (featureSpan PX eta).convex
/-- For [a population measure](hyp:PX) and [a Euclidean feature map](hyp:eta), the
[feature-span metric projection](goal) projects square-integrable functions onto
the nonempty, closed, convex linear span of the feature coordinate representations. -/
def featureProjection (eta : X → Euclid k) : MetricProjection PX :=
  ⟨((featureSpan PX eta : Submodule ℝ (L2 PX)) : Set (L2 PX)),
    featureSpan_nonempty PX eta, featureSpan_closed PX eta, featureSpan_convex PX eta⟩
/-- For [a Euclidean feature map on the covariate cube](hyp:eta),
[a reference family](hyp:C), [a sample size](hyp:n), [a tail probability](hyp:gamma),
[a norm exponent](hyp:r), [an overlap margin](hyp:c), [an outcome regression radius](hyp:eg),
and [a propensity radius](hyp:em), the [global best linear predictor minimax risk](goal)
is the infimum over reference-aware procedures of their worst-case quantile risk
after projection onto the feature span under the uniform cube measure. -/
def blp_global_risk {d : ℕ} (eta : Cube d → Euclid k)
    (C : Set (Candidate (Cube d))) (n : ℕ) (gamma : ℝ) (r : ℝ≥0∞) (c eg em : ℝ) : ℝ≥0∞ :=
  sa_global_risk n gamma r c eg em C (featureProjection (cubeMeasure d) eta)
/-- For [a measure on the underlying sample space](hyp:mu), [a finite family of
Euclidean random vectors](hyp:W), and [a directional tail bound](hyp:A), the
[vector Bernstein assumption](goal) requires [at least one vector](step:1),
[a nonnegative bound](step:2), [each vector to be measurable and integrable with
zero mean](step:3), [mutual independence of the vectors](step:4), and
[the sub-exponential norm of every unit-direction projection of every vector
to be at most the bound](step:5). -/
def assumption_vector_bernstein_iid {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) {N k : ℕ} (W : Fin N → Omega → Euclid k) (A : ℝ) : Prop :=
  1 ≤ N ∧ 0 ≤ A ∧ (∀ i, Measurable (W i) ∧ Integrable (W i) mu ∧ (∫ w, W i w ∂mu) = 0) ∧
  iIndepFun W mu ∧ ∀ i (u : Euclid k), ‖u‖ = 1 →
    subExponentialNorm (fun w => inner ℝ u (W i w)) mu ≤ ENNReal.ofReal A

/-- Under a probability measure, if [the feature map is measurable](hyp:heta) and
[each feature coordinate is square-integrable](hyp:hmom), then [the feature product
functional is finite](goal) for [every norm exponent](hyp:r), both real norm radii, and both real
essential supremum caps. -/
lemma blp_product_finite [IsProbabilityMeasure PX] (eta : X → Euclid k) (heta : Measurable eta)
    (hmom : ∀ j, MemLp (fun x => eta x j) 2 PX) (r : ℝ≥0∞) (eg em Mm Mg : ℝ) :
    blp_product PX eta r em eg Mm Mg < ⊤ := by
  have hw : Integrable (whitenedFeature PX eta) PX := by
    apply integrable_piLp_iff.mpr
    intro i
    change Integrable (fun x => ∑ j, inverseSqrt (featureCovariance PX eta) i j * eta x j) PX
    exact integrable_finsetSum _ (fun j _ => (hmom j).integrable (by norm_num) |>.const_mul _)
  let C : ℝ≥0∞ := ENNReal.ofReal Mm * ENNReal.ofReal Mg
  let B : ℝ≥0∞ := C * ∫⁻ x, ‖whitenedFeature PX eta x‖ₑ ∂PX
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hB : B < ⊤ := ENNReal.mul_lt_top hC.lt_top
    (hasFiniteIntegral_iff_enorm.mp hw.hasFiniteIntegral)
  refine lt_of_le_of_lt ?_ hB
  unfold blp_product
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun hv => ?_
  have huBound : ∀ᵐ x ∂PX, ‖u x‖ₑ ≤ ENNReal.ofReal Mm :=
    (enorm_ae_le_eLpNormEssSup u PX).mono (fun x hx =>
      hx.trans (by simpa only [normBound, eLpNorm_exponent_top] using hu.2.2))
  have hvBound : ∀ᵐ x ∂PX, ‖v x‖ₑ ≤ ENNReal.ofReal Mg :=
    (enorm_ae_le_eLpNormEssSup v PX).mono (fun x hx =>
      hx.trans (by simpa only [normBound, eLpNorm_exponent_top] using hv.2.2))
  rw [ofReal_norm]
  calc
    _ ≤ ∫⁻ x, ‖(u x*v x) • whitenedFeature PX eta x‖ₑ ∂PX :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, C * ‖whitenedFeature PX eta x‖ₑ ∂PX := by
      apply lintegral_mono_ae
      filter_upwards [huBound, hvBound] with x hu' hv'
      simp only [enorm_smul, enorm_mul]
      exact mul_le_mul' (mul_le_mul' hu' hv') le_rfl
    _ = B := lintegral_const_mul' C _ hC
/-- For [a population measure](hyp:PX), [a Euclidean feature map](hyp:eta),
[a first-factor square-integrable norm radius](hyp:em),
[a second-factor square-integrable norm radius](hyp:eg),
[a first-factor essential supremum cap](hyp:Mm), and [a second-factor essential
supremum cap](hyp:Mg), the [exponent-two feature product functional](goal) is the
feature product supremum with both factors constrained by these square-integrable
norm radii and essential supremum caps. -/
abbrev blp_product_l2 (eta : X → Euclid k) (em eg Mm Mg : ℝ) := blp_product PX eta 2 em eg Mm Mg
/-- For [a Euclidean feature map on the covariate cube](hyp:eta), [a reference family](hyp:C),
[a sample size](hyp:n), [a tail probability](hyp:gamma), [an overlap margin](hyp:c),
[an outcome regression radius](hyp:eg), and [a propensity radius](hyp:em), the
[exponent-two global best linear predictor minimax risk](goal) is the global
reference-aware quantile risk after feature-span projection, using exponent two
for the nuisance norm constraints. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def blp_global_risk_l2 {d : ℕ} (eta : Cube d → Euclid k) (C : Set (Candidate (Cube d)))
    (n : ℕ) (gamma c eg em : ℝ) : ℝ≥0∞ := blp_global_risk eta C n gamma 2 c eg em

/-- If [the feature map is measurable](hyp:heta) and [its population second-moment
matrix is positive definite](hyp:hcov), then [every feature coordinate is
square-integrable under the population measure](goal). -/
lemma feature_memLp_of_posDef (eta : X → Euclid k) (heta : Measurable eta)
    (hcov : assumption_lr_blp_feature_covariance PX eta) :
    ∀ j, MemLp (fun x => eta x j) 2 PX := by
  intro j
  have hmeas : Measurable (fun x => eta x j) := by fun_prop
  have hdiag : 0 < ∫ x, eta x j * eta x j ∂PX := hcov.diag_pos
  have hint : Integrable (fun x => eta x j * eta x j) PX :=
    Integrable.of_integral_ne_zero (ne_of_gt hdiag)
  apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
  simpa only [pow_two] using hint
end
end Papers.CateLrNov22.Prior
