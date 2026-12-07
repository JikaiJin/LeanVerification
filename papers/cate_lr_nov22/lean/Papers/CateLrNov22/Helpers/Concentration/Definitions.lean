module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Prior.Helpers.ProcessDefinitions
public import Papers.CateLrNov22.Prior.Helpers.VectorBernstein

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- @env: S6
variable {Omega : Type*} [MeasurableSpace Omega]

-- PRIOR: Papers.CateLrNov22.Prior.assumption_local_loss_process_3
-- @node: ass:local-loss-noise
/-- For [a joint observation measure](hyp:P) and [a noise bound](hyp:A), the [local-loss noise assumption](goal) requires a nonnegative bound and an absolute noise coordinate no larger than that bound almost surely. -/
def Assumptions.localLossNoise := @Papers.CateLrNov22.Prior.assumption_local_loss_process_3 -- @realizes \xi(bounded real observation coordinate without a centering requirement)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_local_loss_process_radii
-- @node: ass:local-loss-radius
/-- For [a covariate measure](hyp:PX), [a function class](hyp:V), [a Rademacher comparison constant](hyp:cAB), [a confidence comparison constant](hyp:CAB), [a localization radius](hyp:rho), [a failure parameter](hyp:delta), and [a sample size](hyp:N), the [local-loss radius assumption](goal) requires [a positive failure parameter](step:1), [a failure parameter below one](step:2), and [a localized Rademacher average at most the Rademacher comparison constant times the squared radius, together with a confidence comparison constant times log of eight divided by the failure parameter, divided by sample size, at most the squared radius](step:3). -/
def Assumptions.localLossRadius {X : Type*} [MeasurableSpace X] (PX : Measure X)
    (V : Set (X → ℝ)) (cAB CAB rho delta : ℝ) (N : ℕ) : Prop :=
  0 < delta ∧ delta < 1 ∧ Prior.assumption_local_loss_process_radii PX V cAB CAB rho delta N

-- PRIOR: Papers.CateLrNov22.Prior.assumption_measurability_noise
-- @node: ass:measurability-noise
/-- For [an observation measure](hyp:P), [a noise function](hyp:xi), and [a bound](hyp:A), the [noise measurability assumption](goal) requires [a measurable noise function](step:1), [a nonnegative bound](step:2), and [absolute noise no larger than the bound at every observation](step:3). -/
def Assumptions.measurabilityNoise {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) (xi : Z → ℝ) (A : ℝ) : Prop :=
  Measurable xi ∧ 0 ≤ A ∧ ∀ z, |xi z| ≤ A

-- @node: ass:vector-independent
/-- For [a measure](hyp:mu) and [a finite family of Euclidean random vectors](hyp:W), the [vector independence assumption](goal) requires [at least one vector](step:1), [positive vector dimension](step:2), [measurable, integrable vectors with zero means](step:3), and [mutual independence under the measure](step:4). -/
def Assumptions.vectorIndependent {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω)
    {N k : ℕ} (W : Fin N → Ω → Euclid k) : Prop := -- @realizes W_i(independent measurable mean-zero random vectors)
  1 ≤ N ∧ 1 ≤ k ∧ (∀ i, Measurable (W i) ∧ Integrable (W i) mu ∧ (∫ w, W i w ∂mu) = 0) ∧
  ProbabilityTheory.iIndepFun W mu

-- @node: ass:vector-tails
/-- For [a measure](hyp:mu), [a finite family of Euclidean random vectors](hyp:W), and [a tail bound](hyp:A), the [vector tail assumption](goal) requires [a nonnegative bound](step:1) and [the subexponential norm of every unit-direction projection of each vector to be at most that bound](step:2). -/
def Assumptions.vectorTails {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω)
    {N k : ℕ} (W : Fin N → Ω → Euclid k) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ i, ∀ u : Euclid k, ‖u‖ = 1 →
    StatLean.ConcentrationInequalities.subExponentialNorm
      (fun w => inner ℝ u (W i w)) mu ≤ ENNReal.ofReal A

-- @node: ass:local-loss-sample
/-- For [a joint observation law](hyp:P), [a sample size](hyp:N) [at least one](hyp:hN), [a sampling-space measure](hyp:mu), [a sample map](hyp:sample), and [a sample-dependent measure](hyp:PN), the [local-loss sampling assumption](goal) requires [a population probability law](step:1), [a measurable sample map](step:2), [the independent product sampling law](step:3), and [a sample-dependent measure equal to the empirical measure of those observations for every sample outcome](step:4). -/
def Assumptions.localLossSample {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (P : Measure (X × ℝ)) (N : ℕ) (hN : 1 ≤ N) (mu : Measure Ω)
    (sample : Ω → Fin N → X × ℝ) (PN : Ω → Measure (X × ℝ)) : Prop :=
  IsProbabilityMeasure P ∧ -- @realizes P(joint population probability law of the observation pair)
  Measurable sample ∧ mu.map sample = sampleLaw P N ∧ -- @realizes N(positive count of independent copies with the specified joint product law)
  ∀ w, PN w = Prior.empiricalMeasure hN (sample w) -- @realizes P_N(empirical measure of exactly those copies)

-- @node: ass:local-loss-class
/-- For [a covariate measure](hyp:PX), [a real-valued function class](hyp:V), and [an envelope bound](hyp:B), the [local-loss class assumption](goal) requires [a nonnegative envelope](step:1), [measurability of every class member](step:2), [closure under multiplication by every scalar between zero and one](step:3), and [a single set of full measure on which every class member is bounded in absolute value by the envelope](step:4). -/
def Assumptions.localLossClass {X : Type*} [MeasurableSpace X] (PX : Measure X) -- @realizes \mathcal V(general measurable star-shaped class with one common a.e. envelope)
    (V : Set (X → ℝ)) (B : ℝ) : Prop :=
  0 ≤ B ∧ (∀ f ∈ V, Measurable f) ∧
  (∀ f ∈ V, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun x => t*f x) ∈ V) ∧
  ∀ᵐ x ∂PX, ∀ f ∈ V, |f x| ≤ B

-- @node: ass:local-loss-measurability
/-- For [a joint observation measure](hyp:P), [a function class](hyp:V), [a population L2 localization radius](hyp:rho), and [a sample size](hyp:N), the [local-loss measurability assumption](goal) requires measurability of the centered, signed Rademacher, absolute signed, signed-closure ghost, leave-one-out centered, and one-sided ghost suprema for the localized functions, their squares, and their products with noise, in both directions where applicable. -/
def Assumptions.localLossMeasurability {X : Type*} [MeasurableSpace X] (P : Measure (X × ℝ))
    (V : Set (X → ℝ)) (rho : ℝ) (N : ℕ) : Prop :=
  Prior.assumption_local_loss_process_5 P (P.map Prod.fst) V rho N

-- PRIOR: Papers.CateLrNov22.Prior.assumption_local_loss_process_5
-- @node: ass:bk-owner-3
/-- For [a joint observation measure](hyp:P), [a function class](hyp:V), [a population L2 localization radius](hyp:rho), and [a sample size](hyp:N), the [first auxiliary measurability condition](goal) requires measurable centered, signed Rademacher, absolute signed, signed-closure ghost, leave-one-out centered, and one-sided ghost suprema for the localized functions, their squares, and their products with noise, in both directions where applicable. -/
def Assumptions.bkOwner3 {X : Type*} [MeasurableSpace X] (P : Measure (X × ℝ))
    (V : Set (X → ℝ)) (rho : ℝ) (N : ℕ) : Prop :=
  Prior.assumption_local_loss_process_5 P (P.map Prod.fst) V rho N

-- PRIOR: Papers.CateLrNov22.Prior.assumption_local_loss_process_5
-- @node: ass:bk-owner-4
/-- For [a joint observation measure](hyp:P), [a function class](hyp:V), [a population L2 localization radius](hyp:rho), and [a sample size](hyp:N), the [second auxiliary measurability condition](goal) requires measurable centered, signed Rademacher, absolute signed, signed-closure ghost, leave-one-out centered, and one-sided ghost suprema for the localized functions, their squares, and their products with noise, in both directions where applicable. -/
def Assumptions.bkOwner4 {X : Type*} [MeasurableSpace X] (P : Measure (X × ℝ))
    (V : Set (X → ℝ)) (rho : ℝ) (N : ℕ) : Prop :=
  Prior.assumption_local_loss_process_5 P (P.map Prod.fst) V rho N

-- @node: def:rademacher-average
/-- For [a covariate measure](hyp:PX), [a sample size](hyp:N), and [a function class](hyp:V) [with square-integrable members](hyp:hV) [that are measurable](hyp:hmeas), the [Rademacher average](goal) is the extended nonnegative expectation of the supremum of absolute signed sample means, averaged over independent covariate draws and independent symmetric signs. -/
def rademacherAverage {X : Type*} [MeasurableSpace X] (PX : Measure X) (N : ℕ) -- @realizes \mathfrak R_N(extended expected absolute signed supremum on measurable L2 representatives, averaged over both iid covariates and independent symmetric signs)
    (V : Set (X → ℝ)) (hV : ∀ f ∈ V, MemLp f 2 PX)
    (hmeas : ∀ f ∈ V, Measurable f) : ℝ≥0∞ :=
  ∫⁻ s, ∑ eps : Fin N → Bool, Prior.signedSupremum V s eps / (2 : ℝ≥0∞)^N ∂sampleLaw PX N -- @realizes \epsilon_i(independent uniform Bool signs interpreted as minus or plus one)

/-- If [every member of a function class is measurable](hyp:hV), then [every member whose population L2 norm is bounded by the nonnegative part of the localization radius is square-integrable under the covariate measure](goal). -/
lemma localizedClass_memLp {X : Type*} [MeasurableSpace X] (PX : Measure X)
    (V : Set (X → ℝ)) (rho : ℝ) (hV : ∀ f ∈ V, Measurable f) :
    ∀ f ∈ Prior.localizedClass PX V rho, MemLp f 2 PX := by
  intro f hf
  exact ⟨(hV f hf.1).aestronglyMeasurable, lt_of_le_of_lt hf.2 ENNReal.ofReal_lt_top⟩

/-- For [a covariate probability measure](hyp:PX), [a function class](hyp:V), [a localization radius](hyp:rho), and [measurability of every class member](hyp:hV), the [localization construction](goal) pairs the members with population L2 norm at most the nonnegative part of the radius with their expected absolute Rademacher average at every positive sample size. -/
def localLossLocalizationConstruction {X : Type*} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
    (V : Set (X → ℝ)) (rho : ℝ) (hV : ∀ f ∈ V, Measurable f) :=
  (Prior.localizedClass PX V rho,
    fun (N : ℕ) (_hN : 1 ≤ N) => rademacherAverage PX N (Prior.localizedClass PX V rho)
      (localizedClass_memLp PX V rho hV) (fun f hf => hV f hf.1))

-- @node: def:local-loss-localization
/-- For [a covariate probability measure](hyp:PX), [a function class](hyp:V), [a localization radius](hyp:rho) [that is positive](hyp:hrho), and [measurability of every class member](hyp:hV), a [local-loss localization](goal) stores the exact population L2 localized class together with its expected absolute Rademacher average at every positive sample size, constrained to equal the canonical construction. -/
structure localLossLocalization {X : Type*} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
    (V : Set (X → ℝ)) (rho : ℝ) (hrho : 0 < rho)
    (hV : ∀ f ∈ V, Measurable f) where
  classAndAverage : {data : Set (X → ℝ) × ((N : ℕ) → 1 ≤ N → ℝ≥0∞) //
    data = localLossLocalizationConstruction PX V rho hV} -- @realizes \mathcal V_\rho(exact localized class bundled with its expected absolute Rademacher average at every N) ; @realizes \mathfrak R_N(expected absolute average over the explicit iid sample law and independent symmetric signs)

/-- For [a covariate probability measure](hyp:PX), [a function class](hyp:V), [a localization radius](hyp:rho) [that is positive](hyp:hrho), and [measurability of every class member](hyp:hV), the [canonical local-loss localization](goal) bundles the population L2 localized class and its expected absolute Rademacher averages with the equality certifying their construction. -/
def localLossLocalization.canonical {X : Type*} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
    (V : Set (X → ℝ)) (rho : ℝ) (hrho : 0 < rho) (hV : ∀ f ∈ V, Measurable f) :
    localLossLocalization PX V rho hrho hV :=
  ⟨⟨localLossLocalizationConstruction PX V rho hV, rfl⟩⟩

/-- For [a covariate probability measure](hyp:PX), [a function class](hyp:V), [a localization radius](hyp:rho) [that is positive](hyp:hrho), [measurability of every class member](hyp:hV), and [a sample size](hyp:N) [at least one](hyp:hN), the [localized Rademacher average](goal) is the expected absolute signed supremum over functions in the class whose population L2 norm is at most the radius, averaging over independent observations and symmetric signs. -/
def localLossLocalization.rademacherAverage {X : Type*} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
    (V : Set (X → ℝ)) (rho : ℝ) (hrho : 0 < rho) (hV : ∀ f ∈ V, Measurable f)
    (N : ℕ) (hN : 1 ≤ N) : ℝ≥0∞ :=
  (localLossLocalizationConstruction PX V rho hV).2 N hN -- @realizes \mathfrak R_N(defined on classes of actual measurable real-valued functions with finite L_2 norm under P_X, evaluated pointwise at the sample points as in the formula of the paper. The symbol table defines the class V as a class of measurable real-valued functions of X, so L_2 in the declared domain names square-integrable functions and not almost-everywhere equivalence classes. Values are extended nonnegative reals)

/-- For [a sample size of at least one](hyp:hN) and [a finite sample](hyp:s), the [empirical measure](goal) assigns equal mass, the reciprocal of the sample size, to each sampled observation. -/
abbrev empiricalMeasure := @Prior.empiricalMeasure -- @realizes P_N(empirical measure given by the finite sample mean on the same iid sample)

end
end Papers.CateLrNov22
