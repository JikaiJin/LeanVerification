module
public import Papers.CateLrNov22.Prior.Helpers.SpectralTrace
public import Papers.CateLrNov22.Prior.Helpers.ScalarCriticalRadius
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.Observation
public import Causalean.Stat.Concentration.Localization.CriticalRadius
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X]
/-- For [a population measure](hyp:PX), [a function class](hyp:V), and [a localization radius](hyp:rho), the [localized class](goal) consists of functions [belonging to the original class](step:1) whose [population L2 norm is at most the nonnegative part of the radius](step:2). -/
def localizedClass (PX : Measure X) (V : Set (X → ℝ)) (rho : ℝ) : Set (X → ℝ) :=
  {f | f ∈ V ∧ normBound PX 2 f rho}
/-- Given [a sample with at least one observation](hyp:hN) and [its observations](hyp:s), the [empirical measure](goal) assigns equal mass to each observation, counting repetitions. -/
def empiricalMeasure {N : ℕ} (hN : 1 ≤ N) (s : Fin N → X) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (s i)
/-- If [the sample has at least one observation](hyp:hN), then [its empirical measure is a probability measure](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma empiricalMeasure_probability {N : ℕ} (hN : 1 ≤ N) (s : Fin N → X) :
    IsProbabilityMeasure (empiricalMeasure hN s) := by
  apply isProbabilityMeasure_iff.mpr
  have hNz : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simpa [empiricalMeasure, Measure.finsetSum_apply] using
    ENNReal.inv_mul_cancel hNz (by simp)
/-- For [a real-valued function](hyp:f) and [a sample](hyp:s), the [empirical mean](goal) is the sum of the function's sample values divided by the sample size, with value zero for an empty sample. -/
def empiricalMean {N : ℕ} (f : X → ℝ) (s : Fin N → X) : ℝ := (N : ℝ)⁻¹*∑ i, f (s i)
/-- For [a function class](hyp:V), [a sample](hyp:s), and [a choice of signs](hyp:eps), the [absolute signed supremum](goal) is the supremum over the class of the absolute signed sample mean, allowing positive infinity. -/
def signedSupremum {N : ℕ} (V : Set (X → ℝ)) (s : Fin N → X) (eps : Fin N → Bool) : ℝ≥0∞ :=
  ⨆ f : V, ENNReal.ofReal |(N : ℝ)⁻¹*∑ i, sign (eps i)*f.1 (s i)|
/-- For [a function class](hyp:V), [a sample](hyp:s), and [a choice of signs](hyp:eps), the [signed Rademacher supremum](goal) is the supremum of signed sample means in the extended real line; it equals negative infinity for an empty class. -/
def signedRademacherSupremum {N : ℕ} (V : Set (X → ℝ))
    (s : Fin N → X) (eps : Fin N → Bool) : EReal :=
  ⨆ f : V, (((N : ℝ)⁻¹*∑ i, sign (eps i)*f.1 (s i) : ℝ) : EReal)
/-- For [a function class](hyp:V), [a first sample](hyp:s), [a second sample](hyp:t), and [a choice of signs](hyp:eps), the [ghost supremum](goal) is the supremum of the absolute signed mean of the differences between function values at paired observations, allowing positive infinity. -/
def ghostSupremum {N : ℕ} (V : Set (X → ℝ))
    (s t : Fin N → X) (eps : Fin N → Bool) : ℝ≥0∞ :=
  ⨆ f : V, ENNReal.ofReal |(N : ℝ)⁻¹*∑ i, sign (eps i)*(f.1 (s i)-f.1 (t i))|
/-- For [a population measure](hyp:PX), [a sample size](hyp:N), and [a function class](hyp:V), the [Rademacher average](goal) is the expected absolute signed supremum over independent population observations and uniformly distributed signs, converted from a nonnegative extended value to a real number. -/
def rademacherAverage (PX : Measure X) (N : ℕ) (V : Set (X → ℝ)) : ℝ :=
  (∫⁻ s, ∑ eps : Fin N → Bool,
    signedSupremum V s eps / (2 : ℝ≥0∞)^N ∂sampleLaw PX N).toReal
/-- For [a population measure](hyp:PX), [a sample size](hyp:N), and [a function class](hyp:F), the [signed Rademacher average](goal) integrates the real conversion of the signed supremum over independent population observations and uniformly distributed signs. -/
def signedRademacherAverage (PX : Measure X) (N : ℕ) (F : Set (X → ℝ)) : ℝ :=
  ∫ s, (2 : ℝ)^(- (N : ℤ)) * ∑ eps : Fin N → Bool,
    (signedRademacherSupremum F s eps).toReal ∂sampleLaw PX N
/-- For [a population measure](hyp:PX), [an RKHS ball radius](hyp:R), [a center in that ball](hyp:center), and [a localization radius](hyp:rho) [that is positive](hyp:hrho), the [ball localization](goal) consists of differences between ball functions and the center whose population L2 norm is at most the localization radius. -/
def ballRademacherLocalization {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (PX : Measure X) (R : ℝ)
    (center : rkhs_ball H R) (rho : ℝ) (hrho : 0 < rho) : Set (X → ℝ) :=
  localizedClass PX {f | ∃ theta : H, ‖theta‖ ≤ R ∧ f = fun x => theta x-center.element.1 x} rho
/-- For [a population probability measure](hyp:PX), [an RKHS ball radius](hyp:R) [that is positive](hyp:hR), [measurable, square-integrable RKHS functions](hyp:hH), [a closed convex target equal to the population L2 image of the ball](hyp:target), [a population CATE in L2](hyp:theta0), and [a center in the ball](hyp:center) [representing the CATE's metric projection almost everywhere](hyp:hcenter), the [Rademacher localization](goal) consists of ball functions minus that center with population L2 norm at most [a localization radius](hyp:rho) [that is positive](hyp:hrho). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def rademacher_localization {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (PX : Measure X) [IsProbabilityMeasure PX] (R : ℝ) (hR : 0 < R)
    (hH : ∀ theta : H, Measurable (fun x => theta x) ∧ MemLp (fun x => theta x) 2 PX)
    (target : {target : MetricProjection PX //
      target.1 = kernelL2 PX '' {theta : H | ‖theta‖ ≤ R}})
    (theta0 : L2 PX)
    (center : rkhs_ball H R)
    (hcenter : (fun x => center.element.1 x) =ᵐ[PX] (target.1 theta0))
    (rho : ℝ) (hrho : 0 < rho) :
    Set (X → ℝ) :=
  ballRademacherLocalization PX R center rho hrho
/-- For [an eigenvalue sequence](hyp:lambda), [an RKHS radius](hyp:R), [a complexity constant](hyp:C0), [a fold count](hyp:L), [a sample size](hyp:n), and [a confidence parameter](hyp:delta), the [pair of critical radii](goal) is obtained by [taking the infimum of positive radii whose squared value dominates the complexity constant times the square root of the sum of eigenvalues truncated at the squared radius, after scaling eigenvalues by four times the squared RKHS radius and dividing the sum by sample size](step:1), then [returning this radius together with the radius plus the square root of the complexity constant times the logarithm of eight times the fold count divided by the confidence parameter, divided by sample size](step:2). -/
def critical_radius (lambda : ℕ → ℝ) (R C0 : ℝ) (L n : ℕ) (delta : ℝ) : ℝ × ℝ :=
  let rn := Causalean.Stat.Concentration.criticalRadius
    (fun rho => C0*Real.sqrt ((∑' j, min (rho^2) (4*R^2*lambda j))/(n : ℝ)))
  (rn, rn + Real.sqrt (C0*Real.log (8*(L : ℝ)/delta)/(n : ℝ)))
/-- For [a population probability measure on the cube](hyp:PX), [an ordered Mercer system](hyp:eigen), [a diagonal kernel bound](hyp:kappa) [satisfying the RKHS setup assumption](hyp:hk), and [at least one positive eigenvalue](hyp:hnonzero), the [pair of critical radii on the nonzero-spectrum domain](goal) is the critical radius and its confidence adjustment for [an RKHS radius](hyp:R) [that is positive](hyp:hR), [a complexity constant](hyp:C0) [that is positive](hyp:hC0), [a fold count](hyp:L) [of at least one](hyp:hL), [a sample size](hyp:n) [of at least one](hyp:hn), and [a confidence parameter](hyp:delta) [greater than zero](hyp:hd) [and less than one](hyp:hd1). -/
def positive_critical_radius {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d)) [IsProbabilityMeasure PX]
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data})
    (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (hnonzero : Nonempty {j : ℕ // 0 < eigen.1.1 j})
    (R C0 : ℝ) (hR : 0 < R) (hC0 : 0 < C0)
    (L n : ℕ) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (delta : ℝ) (hd : 0 < delta) (hd1 : delta < 1) : ℝ × ℝ :=
  critical_radius eigen.1.1 R C0 L n delta
/-- Under [the RKHS setup assumption with the given diagonal kernel bound](hyp:hk), [existence of a positive Mercer eigenvalue](hyp:hnonzero), [a positive RKHS radius](hyp:hR), [a positive complexity constant](hyp:hC0), [at least one fold](hyp:hL), [at least one observation](hyp:hn), and [a confidence parameter greater than zero](hyp:hd) [and less than one](hyp:hd1), [both defined radii are positive; the first is the least positive radius whose square dominates the spectral complexity computed from the positive Mercer modes, and the second adds the prescribed square-root logarithmic confidence term](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma positive_critical_radius_spec {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d)) [IsProbabilityMeasure PX]
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data})
    (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (hnonzero : Nonempty {j : ℕ // 0 < eigen.1.1 j})
    (R C0 : ℝ) (hR : 0 < R) (hC0 : 0 < C0)
    (L n : ℕ) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (delta : ℝ) (hd : 0 < delta) (hd1 : delta < 1) :
    let radii := positive_critical_radius PX eigen kappa hk hnonzero R C0 hR hC0 L n hL hn delta hd hd1
    0 < radii.1 ∧ 0 < radii.2 ∧
    C0*Real.sqrt ((∑' j, min (radii.1^2) (4*R^2*(positive_mercer_system PX eigen).1 j))/n) ≤ radii.1^2 ∧
    (∀ rho : ℝ, 0 < rho →
      C0*Real.sqrt ((∑' j, min (rho^2) (4*R^2*(positive_mercer_system PX eigen).1 j))/n) ≤ rho^2 →
        radii.1 ≤ rho) ∧
    radii.2 = radii.1 + Real.sqrt (C0*Real.log (8*(L : ℝ)/delta)/n)  := by
  have hs := spectral_eigenvalues_summable (PX := PX) kappa hk eigen
  have hpos : ∃ j, 0 < eigen.1.1 j := by
    obtain ⟨j⟩ := hnonzero
    exact ⟨j.1, j.2⟩
  obtain ⟨r, hr⟩ := ScalarCriticalRadius.exists_least_positive_radius
    eigen.1.1 eigen.2.1 hs R C0 hR hC0 n (by omega) hpos
  have heq : Causalean.Stat.Concentration.criticalRadius
      (fun rho => C0*Real.sqrt ((∑' j, min (rho^2) (4*R^2*eigen.1.1 j))/(n : ℝ))) = r := by
    rw [Causalean.Stat.Concentration.criticalRadius]
    simpa only [ScalarCriticalRadius.admissible, ScalarCriticalRadius.profile,
      ScalarCriticalRadius.cutoffSum, div_eq_mul_inv, mul_comm] using hr.csInf_eq
  have hsum (rho : ℝ) :
      (∑' j, min (rho^2) (4*R^2*(positive_mercer_system PX eigen).1 j)) =
        ∑' j, min (rho^2) (4*R^2*eigen.1.1 j) :=
    positive_mercer_tsum PX eigen (fun t => min (rho^2) (4*R^2*t)) (by
      simp only [mul_zero, min_eq_right (sq_nonneg rho)])
  simp only [positive_critical_radius, critical_radius, heq, hsum]
  have hp : 0 < r := hr.1.1
  have hb : C0*Real.sqrt ((∑' j, min (r^2) (4*R^2*eigen.1.1 j))/(n : ℝ)) ≤ r^2 := by
    simpa only [ScalarCriticalRadius.admissible, Set.mem_ofPred_eq,
      ScalarCriticalRadius.profile, ScalarCriticalRadius.cutoffSum, div_eq_mul_inv,
      mul_comm] using hr.1.2
  refine ⟨hp, add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg _), hb, ?_, True.intro⟩
  intro rho hrho hbound
  apply hr.2
  refine ⟨hrho, ?_⟩
  simpa only [ScalarCriticalRadius.profile, ScalarCriticalRadius.cutoffSum,
    div_eq_mul_inv, mul_comm] using hbound
/-- For [a population measure](hyp:PX), [a function class](hyp:V), and [an envelope bound](hyp:B), the [zero-containing local loss class condition](goal) requires [a nonnegative envelope bound](step:1), [membership of the zero function](step:2), [measurability of every function](step:3), [closure under multiplication by every scalar between zero and one](step:4), and [a single population almost-sure event on which every function is bounded in absolute value by the envelope](step:5). -/
def localLossClassWithZero (PX : Measure X) (V : Set (X → ℝ)) (B : ℝ) : Prop :=
  0 ≤ B ∧ (fun _ => 0) ∈ V ∧ (∀ f ∈ V, Measurable f) ∧
  (∀ f ∈ V, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun x => t*f x) ∈ V) ∧
  ∀ᵐ x ∂PX, ∀ f ∈ V, |f x| ≤ B
/-- For [a population measure](hyp:PX), [a function class](hyp:V), and [an envelope bound](hyp:B), the [local loss class assumption](goal) requires [a nonnegative bound](step:1) and [either an empty class or a measurable, zero-containing class closed under scaling between zero and one and bounded by the envelope on one population almost-sure event](step:2). -/
def assumption_local_loss_process_2 (PX : Measure X) (V : Set (X → ℝ)) (B : ℝ) : Prop :=
  0 ≤ B ∧ (V = ∅ ∨ localLossClassWithZero PX V B)

/-- [The local loss class assumption is equivalent to nonnegativity of the envelope bound, measurability of every class function, closure under scaling by every scalar between zero and one, and a common almost-sure absolute envelope bound](goal). -/
lemma local_loss_class_iff_scaling (PX : Measure X) (V : Set (X → ℝ)) (B : ℝ) :
    assumption_local_loss_process_2 PX V B ↔
      0 ≤ B ∧ (∀ f ∈ V, Measurable f) ∧
      (∀ f ∈ V, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun x => t*f x) ∈ V) ∧
      ∀ᵐ x ∂PX, ∀ f ∈ V, |f x| ≤ B := by
  constructor
  · rintro ⟨hB, hV | hV⟩
    · subst V
      simpa using hB
    · exact ⟨hB, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2⟩
  · rintro ⟨hB, hmeas, hscale, henv⟩
    by_cases hV : V = ∅
    · exact ⟨hB, Or.inl hV⟩
    · obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr hV
      have hzero : (fun _ : X => (0 : ℝ)) ∈ V := by
        simpa using hscale f hf 0 (by norm_num) (by norm_num)
      exact ⟨hB, Or.inr ⟨hB, hzero, hmeas, hscale, henv⟩⟩

/-- If [the class contains zero, consists of measurable functions, is closed under scaling between zero and one, and has a nonnegative common almost-sure envelope](hyp:h), then [it satisfies the local loss class assumption](goal). -/
lemma local_loss_class_with_zero_source {PX : Measure X} {V : Set (X → ℝ)} {B : ℝ}
    (h : localLossClassWithZero PX V B) : assumption_local_loss_process_2 PX V B :=
  ⟨h.1, Or.inr h⟩

/-- For [a joint distribution of covariates and noise](hyp:P) and [a noise bound](hyp:A), the [bounded-noise assumption](goal) requires [a nonnegative bound](step:1) and [the absolute noise coordinate to be at most that bound almost surely](step:2). -/
def assumption_local_loss_process_3 (P : Measure (X × ℝ)) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ᵐ z ∂P, |z.2| ≤ A
/-- For [a population measure](hyp:P), [a function class](hyp:F), and [a sample](hyp:s), the [centered process supremum](goal) is the extended-real supremum of population integrals minus empirical means over the class. -/
def processSup {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (F : Set (Z → ℝ))
    {N : ℕ} (s : Fin N → Z) : EReal :=
  ⨆ f : F, (((∫ x, f.1 x ∂P)-empiricalMean f.1 s : ℝ) : EReal)
/-- For [a population measure](hyp:P), [a function class](hyp:F), [a set of retained sample indices](hyp:J), and [a sample](hyp:s), the [masked centered process supremum](goal) is the supremum of the retained sums of population integrals minus observed function values, divided by the original sample size. -/
def maskedProcessSup {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    (F : Set (Z → ℝ)) {N : ℕ} (J : Finset (Fin N)) (s : Fin N → Z) : EReal :=
  ⨆ f : F, (((N : ℝ)⁻¹ * ∑ i ∈ J, ((∫ z, f.1 z ∂P) - f.1 (s i)) : ℝ) : EReal)
/-- For [a function class](hyp:F), [a first sample](hyp:s), and [a second sample](hyp:t), the [one-sided ghost supremum](goal) is the extended-real supremum of the second empirical mean minus the first empirical mean over the class. -/
def oneSidedGhostSupremum {Z : Type*} (F : Set (Z → ℝ))
    {N : ℕ} (s t : Fin N → Z) : EReal :=
  ⨆ f : F, (((N : ℝ)⁻¹ * ∑ i, (f.1 (t i) - f.1 (s i)) : ℝ) : EReal)
/-- For [a function class](hyp:F), the [signed closure](goal) contains each original function and its pointwise negative. -/
def signedClosure {Z : Type*} (F : Set (Z → ℝ)) : Set (Z → ℝ) :=
  {g | g ∈ F ∨ ∃ f ∈ F, g = fun z => -f z}
/-- For [a population measure](hyp:PX), [a function class](hyp:V), and [a localization radius](hyp:rho), the [three process classes](goal) transform functions localized in population L2 into [the function of the covariates itself](step:1), [its square](step:2), or [its product with the noise coordinate](step:3), for the first, second, and third class respectively. -/
def processClasses (PX : Measure X) (V : Set (X → ℝ)) (rho : ℝ) :
    Fin 3 → Set ((X × ℝ) → ℝ) := fun j =>
  {g | ∃ f ∈ localizedClass PX V rho, g =
    if j = 0 then (fun z => f z.1) else if j = 1 then (fun z => (f z.1)^2)
      else (fun z => z.2*f z.1)}
/-- For [a joint observation measure](hyp:P), [a covariate measure](hyp:PX), [a function class](hyp:V), [a localization radius](hyp:rho), and [a fixed sample size](hyp:N), the [process measurability assumption](goal) requires, for each of the function, squared-function, and noise-product classes, [measurability of both the centered and signed Rademacher suprema in either direction](step:1), [the centered supremum over the signed closure](step:2), [the absolute signed supremum](step:3), [the signed ghost supremum over the signed closure](step:4), [every leave-one-out centered supremum in either direction](step:5), and [the one-sided ghost supremum in either direction](step:6). -/
def assumption_local_loss_process_5 (P : Measure (X × ℝ)) (PX : Measure X)
    (V : Set (X → ℝ)) (rho : ℝ) (N : ℕ) : Prop :=
  ∀ j : Fin 3,
    (∀ upper : Bool,
      Measurable (fun s : Fin N → X × ℝ => processSup P
        {g | ∃ f ∈ processClasses PX V rho j, g = fun z => if upper then f z else -f z} s) ∧
      Measurable (fun z : (Fin N → X × ℝ) × (Fin N → Bool) =>
        signedRademacherSupremum
          {g | ∃ f ∈ processClasses PX V rho j, g = fun x => if upper then f x else -f x}
          z.1 z.2)) ∧
    Measurable (fun s : Fin N → X × ℝ => processSup P (signedClosure (processClasses PX V rho j)) s) ∧
    Measurable (fun z : (Fin N → X × ℝ) × (Fin N → Bool) =>
      signedSupremum (processClasses PX V rho j) z.1 z.2) ∧
    Measurable (fun z : (Fin N → X × ℝ) × (Fin N → X × ℝ) × (Fin N → Bool) =>
      ghostSupremum (signedClosure (processClasses PX V rho j)) z.1 z.2.1 z.2.2) ∧
    -- The source's "suprema ... used below" includes these processes from the
    -- cited concentration proof (Bartlett et al., section 2, p.1503).
    (∀ upper : Bool, ∀ i : Fin N,
      Measurable (fun s : Fin N → X × ℝ => maskedProcessSup P
        {g | ∃ f ∈ processClasses PX V rho j,
          g = fun z => if upper then f z else -f z} (Finset.univ.erase i) s)) ∧
    (∀ upper : Bool,
      Measurable (fun z : (Fin N → X × ℝ) × (Fin N → X × ℝ) =>
        oneSidedGhostSupremum
          {g | ∃ f ∈ processClasses PX V rho j,
            g = fun x => if upper then f x else -f x} z.1 z.2))
/-- If [the function class is nonempty](hyp:hV) and [every absolute signed sample mean is bounded by the same finite constant](hyp:hbound), then [the absolute signed supremum is finite and its real conversion equals the real supremum of those absolute signed sample means](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma signedSupremum_toReal {N : ℕ} (V : Set (X → ℝ)) (s : Fin N → X)
    (eps : Fin N → Bool) (hV : V.Nonempty) (B : ℝ)
    (hbound : ∀ f ∈ V, |(N : ℝ)⁻¹*∑ i, sign (eps i)*f (s i)| ≤ B) :
    signedSupremum V s eps ≠ ⊤ ∧
    (signedSupremum V s eps).toReal =
      sSup {v : ℝ | ∃ f ∈ V, v = |(N : ℝ)⁻¹*∑ i, sign (eps i)*f (s i)|} := by
  have hfinite : signedSupremum V s eps ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (b := ENNReal.ofReal B)
    · exact iSup_le fun f => ENNReal.ofReal_le_ofReal (hbound f.1 f.2)
    · exact ENNReal.ofReal_lt_top
  refine ⟨hfinite, ?_⟩
  rw [signedSupremum, ENNReal.toReal_iSup (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [← sSup_range]
  congr 1
  ext v
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.1, f.2, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
/-- If [the function class is nonempty](hyp:hF) and [the absolute difference between each population integral and empirical mean is bounded by a common finite constant](hyp:hbound), then [the centered process supremum is neither negative nor positive infinity, and its real conversion equals the real supremum of those differences](goal). -/
lemma processSup_toReal {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    (F : Set (Z → ℝ)) {N : ℕ} (s : Fin N → Z) (hF : F.Nonempty) (B : ℝ)
    (hbound : ∀ f ∈ F, |(∫ z, f z ∂P)-empiricalMean f s| ≤ B) :
    processSup P F s ≠ ⊥ ∧ processSup P F s ≠ ⊤ ∧
    (processSup P F s).toReal =
      sSup {v : ℝ | ∃ f ∈ F, v = (∫ z, f z ∂P)-empiricalMean f s} := by
  letI : Nonempty F := hF.to_subtype
  have hbounded : BddAbove (Set.range (fun f : F =>
      (∫ z, f.1 z ∂P)-empiricalMean f.1 s)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨f, rfl⟩
    exact (le_abs_self _).trans (hbound f.1 f.2)
  have heq : processSup P F s =
      ((⨆ f : F, (∫ z, f.1 z ∂P)-empiricalMean f.1 s : ℝ) : EReal) := by
    change (⨆ f : F, (((∫ z, f.1 z ∂P)-empiricalMean f.1 s : ℝ) :
      WithTop ℝ) : WithBot (WithTop ℝ)) = _
    rw [← WithBot.coe_iSup (OrderTop.bddAbove _), ← WithTop.coe_iSup _ hbounded]
    rfl
  refine ⟨by rw [heq]; exact EReal.coe_ne_bot _,
    by rw [heq]; exact EReal.coe_ne_top _, ?_⟩
  rw [heq, EReal.toReal_coe, ← sSup_range]
  congr 1
  ext v
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.1, f.2, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
/-- If [the function's absolute value at every sampled observation is at most the envelope constant](hyp:hs), then [the absolute signed sample mean is at most the absolute reciprocal sample size times the sample size times that constant](goal). -/
lemma signedMean_abs_le_of_envelope {Z : Type*} {N : ℕ}
    (f : Z → ℝ) (s : Fin N → Z) (eps : Fin N → Bool) (C : ℝ)
    (hs : ∀ i, |f (s i)| ≤ C) :
    |(N : ℝ)⁻¹ * ∑ i, sign (eps i)*f (s i)| ≤ |(N : ℝ)⁻¹| * (N*C) := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    |∑ i, sign (eps i)*f (s i)| ≤ ∑ i, |sign (eps i)*f (s i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, C := by
      apply Finset.sum_le_sum
      intro i hi
      have he : |sign (eps i)| = 1 := by cases eps i <;> norm_num [sign]
      simpa only [abs_mul, he, one_mul] using hs i
    _ = N*C := by simp

/-- If [every class function is bounded in absolute value by the envelope at every sampled observation](hyp:hbound), then [the absolute signed supremum is at most the nonnegative extended-real conversion of the absolute reciprocal sample size times the sample size times the envelope](goal). -/
lemma signedSupremum_le_of_envelope {N : ℕ} (V : Set (X → ℝ))
    (B : ℝ) (s : Fin N → X) (eps : Fin N → Bool)
    (hbound : ∀ i, ∀ f ∈ V, |f (s i)| ≤ B) :
    signedSupremum V s eps ≤ ENNReal.ofReal (|(N : ℝ)⁻¹| * (N * B)) := by
  apply iSup_le
  intro f
  exact ENNReal.ofReal_le_ofReal
    (signedMean_abs_le_of_envelope f.1 s eps B (fun i => hbound i f.1 f.2))

/-- If [the class contains zero, consists of measurable functions, is closed under scaling between zero and one, and has a nonnegative common population almost-sure envelope](hyp:hclass), and [the sample size is at least one](hyp:hN), then [the nonnegative extended expectation of the absolute signed supremum over independent population observations and uniform signs is finite](goal). -/
lemma rademacherAverage_finite (P : Measure X) [IsProbabilityMeasure P]
    (V : Set (X → ℝ)) (B : ℝ) (hclass : localLossClassWithZero P V B)
    (N : ℕ) (hN : 1 ≤ N) :
    (∫⁻ s, ∑ eps : Fin N → Bool,
      signedSupremum V s eps / (2 : ℝ≥0∞)^N ∂sampleLaw P N) < ⊤ := by
  let : IsProbabilityMeasure (sampleLaw P N) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin N => P))
  have hsample : ∀ᵐ s ∂sampleLaw P N, ∀ i, ∀ f ∈ V, |f (s i)| ≤ B := by
    apply Filter.eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => P) (i := i)).eventually
      hclass.2.2.2.2
  let C : ℝ≥0∞ := ENNReal.ofReal (|(N : ℝ)⁻¹| * (N * B))
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hden : (2 : ℝ≥0∞)^N ≠ 0 := by positivity
  have hfinite : (∑ _eps : Fin N → Bool, C / (2 : ℝ≥0∞)^N) < ⊤ := by
    apply ENNReal.sum_lt_top.mpr
    intro eps heps
    exact lt_top_iff_ne_top.mpr (ENNReal.div_ne_top hC hden)
  calc
    (∫⁻ s, ∑ eps : Fin N → Bool,
        signedSupremum V s eps / (2 : ℝ≥0∞)^N ∂sampleLaw P N) ≤
        ∫⁻ _s, ∑ _eps : Fin N → Bool, C / (2 : ℝ≥0∞)^N ∂sampleLaw P N := by
      apply lintegral_mono_ae
      filter_upwards [hsample] with s hs
      apply Finset.sum_le_sum
      intro eps heps
      gcongr
      exact signedSupremum_le_of_envelope V B s eps hs
    _ = ∑ _eps : Fin N → Bool, C / (2 : ℝ≥0∞)^N := by simp
    _ < ⊤ := hfinite
/-- If [the class contains zero, consists of measurable functions, is closed under scaling between zero and one, and has a common nonnegative covariate envelope](hyp:hclass), and [the noise has a nonnegative almost-sure absolute bound](hyp:hnoise), then [on one joint almost-sure event, every function in each of the three localized process classes is bounded in absolute value by the envelope plus its square plus the noise bound times the envelope](goal). -/
lemma processClasses_envelope_ae (P : Measure (X × ℝ))
    (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) :
    ∀ᵐ z ∂P, ∀ j, ∀ g ∈ processClasses (P.map Prod.fst) V rho j,
      |g z| ≤ B + B^2 + A*B := by
  have hc : ∀ᵐ z ∂P, ∀ f ∈ V, |f z.1| ≤ B :=
    ae_of_ae_map measurable_fst.aemeasurable hclass.2.2.2.2
  filter_upwards [hc, hnoise.2] with z hz hnoisez
  intro j g hg
  obtain ⟨f, hf, rfl⟩ := hg
  have hb := hz f hf.1
  have hs : |f z.1|^2 ≤ B^2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hp : |z.2 * f z.1| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul hnoisez hb (abs_nonneg _) hnoise.1
  split_ifs
  · exact hb.trans (by nlinarith [hclass.1, mul_nonneg hnoise.1 hclass.1])
  · rw [abs_pow, sq_abs]
    rw [sq_abs] at hs
    exact hs.trans (by nlinarith [hclass.1, mul_nonneg hnoise.1 hclass.1])
  · exact hp.trans (by nlinarith [hclass.1, sq_nonneg B])

/-- If [the class contains zero, consists of measurable functions, is closed under scaling between zero and one, and has a nonnegative common population almost-sure envelope](hyp:hclass), and [the localization radius is nonnegative](hyp:hrho), then [each of the three localized process classes contains the zero function](goal). -/
lemma processClasses_zero (PX : Measure X) (V : Set (X → ℝ)) (B rho : ℝ)
    (hclass : localLossClassWithZero PX V B) (hrho : 0 ≤ rho)
    (j : Fin 3) : (fun _ => 0) ∈ processClasses PX V rho j := by
  refine ⟨fun _ => 0, ⟨hclass.2.1, ?_⟩, ?_⟩
  · simp [normBound]
  · split_ifs <;> simp

/-- If [every member of a nonempty real-valued family is bounded in absolute value by one finite constant](hyp:hu), then [the extended-real supremum of the family is neither negative nor positive infinity](goal). -/
lemma ereal_iSup_finite_of_abs_bound {ι : Type*} [Nonempty ι]
    (u : ι → ℝ) (C : ℝ) (hu : ∀ i, |u i| ≤ C) :
    (⨆ i, (u i : EReal)) ≠ ⊥ ∧ (⨆ i, (u i : EReal)) ≠ ⊤ := by
  have hb : BddAbove (Set.range u) := ⟨C, by
    rintro _ ⟨i, rfl⟩
    exact (le_abs_self _).trans (hu i)⟩
  have heq : (⨆ i, (u i : EReal)) = ((⨆ i, u i : ℝ) : EReal) := by
    change (⨆ i, ((u i : WithTop ℝ) : WithBot (WithTop ℝ))) = _
    rw [← WithBot.coe_iSup (OrderTop.bddAbove _), ← WithTop.coe_iSup _ hb]
    rfl
  rw [heq]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- If [the function class contains zero, is measurable and closed under scaling between zero and one, and has a common nonnegative covariate envelope](hyp:hclass), [the noise has a nonnegative almost-sure absolute bound](hyp:hnoise), [the localization radius is positive](hyp:hrho), and [the sample size is at least one](hyp:hN), then [almost every independent sample simultaneously has finite centered and signed Rademacher suprema in both directions, a finite centered supremum over the signed closure, and finite absolute signed suprema for every sign choice and all three process classes](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma canonicalSuprema_finite_ae (P : Measure (X × ℝ)) [IsProbabilityMeasure P]
    (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) (hrho : 0 < rho) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ s ∂sampleLaw P N, ∀ j : Fin 3,
      (∀ upper : Bool,
        let F := {g | ∃ f ∈ processClasses (P.map Prod.fst) V rho j,
          g = fun z => if upper then f z else -f z}
        processSup P F s ≠ ⊥ ∧ processSup P F s ≠ ⊤ ∧
        ∀ eps, signedRademacherSupremum F s eps ≠ ⊥ ∧
          signedRademacherSupremum F s eps ≠ ⊤) ∧
      processSup P (signedClosure (processClasses (P.map Prod.fst) V rho j)) s ≠ ⊥ ∧
      processSup P (signedClosure (processClasses (P.map Prod.fst) V rho j)) s ≠ ⊤ ∧
      ∀ eps, signedSupremum (processClasses (P.map Prod.fst) V rho j) s eps ≠ ⊤ := by
  let C := B + B^2 + A*B
  have he := processClasses_envelope_ae P V A B rho hclass hnoise
  have hs : ∀ᵐ s ∂sampleLaw P N, ∀ i, ∀ j,
      ∀ f ∈ processClasses (P.map Prod.fst) V rho j, |f (s i)| ≤ C := by
    apply Filter.eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => P) (i := i)).eventually he
  filter_upwards [hs] with s hs
  intro j
  have hz := processClasses_zero (P.map Prod.fst) V B rho hclass hrho.le j
  have finite (F : Set ((X × ℝ) → ℝ)) (hzero : (fun _ => 0) ∈ F)
      (hpoint : ∀ i, ∀ f ∈ F, |f (s i)| ≤ C)
      (hpop : ∀ᵐ z ∂P, ∀ f ∈ F, |f z| ≤ C) :
      (processSup P F s ≠ ⊥ ∧ processSup P F s ≠ ⊤) ∧
      ∀ eps, signedRademacherSupremum F s eps ≠ ⊥ ∧
        signedRademacherSupremum F s eps ≠ ⊤ := by
    letI : Nonempty F := ⟨⟨fun _ => 0, hzero⟩⟩
    constructor
    · have hbound (f : (X × ℝ) → ℝ) (hf : f ∈ F) :
          |(∫ z, f z ∂P)-empiricalMean f s| ≤ C + |(N : ℝ)⁻¹| *(N*C) := by
        have hi : |∫ z, f z ∂P| ≤ C := by
          have hi := norm_integral_le_of_norm_le_const
            (hpop.mono (fun z hz => show ‖f z‖ ≤ C from hz f hf))
          simpa [Real.norm_eq_abs, Measure.real] using hi
        have hm : |empiricalMean f s| ≤ |(N : ℝ)⁻¹| *(N*C) := by
          simpa only [empiricalMean, sign, if_true, one_mul] using
            signedMean_abs_le_of_envelope f s (fun _ => true) C (fun i => hpoint i f hf)
        exact (abs_sub _ _).trans (add_le_add hi hm)
      have hfinite := processSup_toReal P F s ⟨_, hzero⟩ _ hbound
      exact ⟨hfinite.1, hfinite.2.1⟩
    · intro eps
      exact ereal_iSup_finite_of_abs_bound _ _ (fun f : F =>
        signedMean_abs_le_of_envelope f.1 s eps C (fun i => hpoint i f.1 f.2))
  constructor
  · intro upper
    refine and_assoc.mp (finite _ ?_ ?_ ?_)
    · exact ⟨fun _ => 0, hz, by cases upper <;> simp⟩
    · rintro i g ⟨f, hf, rfl⟩
      cases upper <;> simpa only [Bool.false_eq_true, ite_false, ite_true, abs_neg] using hs i j f hf
    · filter_upwards [he] with z hz
      rintro g ⟨f, hf, rfl⟩
      cases upper <;> simpa only [Bool.false_eq_true, ite_false, ite_true, abs_neg] using hz j f hf
  · have hf := finite (signedClosure (processClasses (P.map Prod.fst) V rho j))
        (Or.inl hz) (by
          intro i f hf
          rcases hf with hf | ⟨g, hg, rfl⟩
          · exact hs i j f hf
          · simpa only [abs_neg] using hs i j g hg) (by
          filter_upwards [he] with z hz
          intro f hf
          rcases hf with hf | ⟨g, hg, rfl⟩
          · exact hz j f hf
          · simpa only [abs_neg] using hz j g hg)
    refine ⟨hf.1.1, hf.1.2, ?_⟩
    intro eps
    exact ne_of_lt ((signedSupremum_le_of_envelope _ C s eps
      (fun i f hf => hs i j f hf)).trans_lt ENNReal.ofReal_lt_top)

/-- If [the function class contains zero, is measurable and closed under scaling between zero and one, and has a common nonnegative covariate envelope](hyp:hclass), [the noise has a nonnegative almost-sure absolute bound](hyp:hnoise), [the localization radius is positive](hyp:hrho), and [the sample size is at least one](hyp:hN), then [for almost every pair of independent samples, the ghost supremum over the signed closure is finite for every sign choice and all three process classes](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma ghostSuprema_finite_ae (P : Measure (X × ℝ)) [IsProbabilityMeasure P]
    (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) (hrho : 0 < rho) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ st ∂(sampleLaw P N).prod (sampleLaw P N), ∀ j : Fin 3, ∀ eps,
      ghostSupremum (signedClosure (processClasses (P.map Prod.fst) V rho j)) st.1 st.2 eps ≠ ⊤ := by
  let C := B + B^2 + A*B
  have he := processClasses_envelope_ae P V A B rho hclass hnoise
  have hs : ∀ᵐ s ∂sampleLaw P N, ∀ i, ∀ j,
      ∀ f ∈ processClasses (P.map Prod.fst) V rho j, |f (s i)| ≤ C := by
    apply Filter.eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => P) (i := i)).eventually he
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs, Measure.quasiMeasurePreserving_snd.ae hs] with st hst hts
  intro j eps
  have hbound : ∀ i, ∀ f ∈ signedClosure (processClasses (P.map Prod.fst) V rho j),
      |f (st.1 i)-f (st.2 i)| ≤ C+C := by
    intro i f hf
    have hb (s : Fin N → X × ℝ)
        (h : ∀ i, ∀ j, ∀ g ∈ processClasses (P.map Prod.fst) V rho j, |g (s i)| ≤ C) :
        |f (s i)| ≤ C := by
      rcases hf with hf | ⟨g, hg, rfl⟩
      · exact h i j f hf
      · simpa only [abs_neg] using h i j g hg
    exact (abs_sub _ _).trans (add_le_add (hb st.1 hst) (hb st.2 hts))
  apply ne_of_lt
  apply lt_of_le_of_lt (b := ENNReal.ofReal (|(N : ℝ)⁻¹| *(N*(C+C))))
  · apply iSup_le
    intro f
    exact ENNReal.ofReal_le_ofReal (signedMean_abs_le_of_envelope
      (fun z : (X × ℝ) × (X × ℝ) => f.1 z.1-f.1 z.2)
      (fun i => (st.1 i, st.2 i)) eps (C+C) (fun i => hbound i f.1 f.2))
  · exact ENNReal.ofReal_lt_top

/-- For [a population measure](hyp:PX), [a function class](hyp:V), [a quadratic complexity coefficient](hyp:cAB), [a confidence coefficient](hyp:CAB), [a localization radius](hyp:rho), [a confidence parameter](hyp:delta), and [a sample size](hyp:N), the [radius assumption](goal) requires [the localized Rademacher average to be at most the quadratic complexity coefficient times the squared radius](step:1) and [the confidence coefficient times the logarithm of eight divided by the confidence parameter, divided by sample size, to be at most the squared radius](step:2). -/
def assumption_local_loss_process_radii (PX : Measure X) (V : Set (X → ℝ))
    (cAB CAB rho delta : ℝ) (N : ℕ) : Prop :=
  rademacherAverage PX N (localizedClass PX V rho) ≤ cAB*rho^2 ∧
  CAB*Real.log (8/delta)/(N : ℝ) ≤ rho^2
/-- For [a diagonal kernel bound](hyp:kappa), the [kernel measurability and boundedness assumption](goal) requires [separability of the RKHS](step:1), [continuity of the scalar kernel](step:2), [nonnegativity of the bound](step:3), [every square-root diagonal kernel value to be at most the bound](step:4), and [the bound to equal the supremum of these square-root diagonal values](step:5). -/
def assumption_measurability_kernel {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (kappa : ℝ) : Prop :=
  Nonempty (TopologicalSpace.SeparableSpace H) ∧
  Continuous (fun xy : X × X => StatLean.NonparametricStatistics.scalarKernel H xy.1 xy.2) ∧
  0 ≤ kappa ∧ (∀ x, Real.sqrt (StatLean.NonparametricStatistics.scalarKernel H x x) ≤ kappa) ∧
  kappa = sSup (Set.range (fun x => Real.sqrt (StatLean.NonparametricStatistics.scalarKernel H x x)))
/-- For [an observation measure](hyp:P), [a noise function](hyp:xi), and [a noise bound](hyp:A), the [noise measurability assumption](goal) requires [measurability of the noise function](step:1), [nonnegativity of the bound](step:2), and [the absolute noise to be at most the bound almost surely](step:3). -/
def assumption_measurability_noise {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) (xi : Z → ℝ) (A : ℝ) : Prop :=
  Measurable xi ∧ 0 ≤ A ∧ ∀ᵐ z ∂P, |xi z| ≤ A
/-- For [a joint observation measure](hyp:P), [a covariate measure](hyp:PX), [a function class](hyp:V), and [a localization radius](hyp:rho), the [countable determination assumption](goal) requires one fixed set of functions that [is countable](step:1), [is a subset of the original class](step:2), and, for every sample size, sample, direction, sign choice, and each of the three process classes as applicable, preserves [the centered supremum over the signed closure](step:3), [the absolute signed supremum](step:4), [the centered supremum in either direction](step:5), [the signed Rademacher supremum in either direction](step:6), and [the signed ghost supremum over the signed closure](step:7); it also requires [the original class to satisfy the process measurability assumption at every sample size](step:8). -/
def assumption_pin_36 (P : Measure (X × ℝ)) (PX : Measure X)
    (V : Set (X → ℝ)) (rho : ℝ) : Prop :=
    ∃ V0 : Set (X → ℝ), V0.Countable ∧ V0 ⊆ V ∧
      (∀ N : ℕ, ∀ j : Fin 3, ∀ s : Fin N → X × ℝ,
        processSup P (signedClosure (processClasses PX V rho j)) s =
          processSup P (signedClosure (processClasses PX V0 rho j)) s) ∧
      (∀ N : ℕ, ∀ j : Fin 3, ∀ s : Fin N → X × ℝ, ∀ eps : Fin N → Bool,
        signedSupremum (processClasses PX V rho j) s eps =
          signedSupremum (processClasses PX V0 rho j) s eps) ∧
      (∀ N : ℕ, ∀ j : Fin 3, ∀ upper : Bool, ∀ s : Fin N → X × ℝ,
        processSup P {g | ∃ f ∈ processClasses PX V rho j,
          g = fun z => if upper then f z else -f z} s =
        processSup P {g | ∃ f ∈ processClasses PX V0 rho j,
          g = fun z => if upper then f z else -f z} s) ∧
      (∀ N : ℕ, ∀ j : Fin 3, ∀ upper : Bool, ∀ s : Fin N → X × ℝ, ∀ eps : Fin N → Bool,
        signedRademacherSupremum
          {g | ∃ f ∈ processClasses PX V rho j, g = fun z => if upper then f z else -f z} s eps =
        signedRademacherSupremum
          {g | ∃ f ∈ processClasses PX V0 rho j, g = fun z => if upper then f z else -f z} s eps) ∧
      (∀ N : ℕ, ∀ j : Fin 3, ∀ s t : Fin N → X × ℝ, ∀ eps : Fin N → Bool,
        ghostSupremum (signedClosure (processClasses PX V rho j)) s t eps =
        ghostSupremum (signedClosure (processClasses PX V0 rho j)) s t eps) ∧
      (∀ N : ℕ, assumption_local_loss_process_5 P PX V rho N)

end
end Papers.CateLrNov22.Prior
