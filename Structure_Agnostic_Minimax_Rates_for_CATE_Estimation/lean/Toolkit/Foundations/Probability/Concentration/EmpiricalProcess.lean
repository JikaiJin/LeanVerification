module

public import FoML.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Logic.Function.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Toolkit.Foundations.Analysis.Normed.Ellipsoid
public import Toolkit.Foundations.Probability.Concentration.BousquetThreshold
public import Toolkit.Foundations.Probability.Concentration.CanonicalSuprema
public import Toolkit.Foundations.Probability.Concentration.EmpiricalProcessBousquet
public import Toolkit.Foundations.Probability.Concentration.EmpiricalSupremum
public import Toolkit.Foundations.Probability.Concentration.HilbertLocalization
public import Toolkit.Foundations.Probability.Concentration.Symmetrization
public import Toolkit.Foundations.Probability.Independence.ProductLaw
public import Toolkit.Foundations.Probability.Moments.Rademacher

/-!
# Variance-sensitive tail bounds through expected Rademacher complexity

High-probability bounds for the supremum of an empirical process over a bounded function
class, combining Bousquet's concentration inequality with symmetrization by Rademacher signs:
Bartlett, Bousquet and Mendelson (2005), *Local Rademacher complexities*, Annals of
Statistics 33(4), Theorem 2.1, first conclusion, printed p. 1503 (the ghost-sample and
sign-swap step is their Lemma A.5, p. 1530). For a class of measurable functions with values
in an interval of endpoints a ≤ b and variances at most r, with probability at least
1 − exp(−x) the one-sided uniform deviation is at most the infimum over α > 0 of
2(1 + α) E Rₙℱ + √(2rx/n) + (b − a)(1/3 + 1/α)x/n.

The main statement is on the canonical iid product space; a corollary transfers it to
arbitrary independent observations with the common law. Following the source's standing
convention, the empirical-process suprema are assumed measurable on their canonical sample
spaces (`CanonicalSupremaMeasurable`: the full and leave-one-out centered suprema, the signed
Rademacher suprema, and the joint ghost supremum); measurability after composition with the
realized observations is not a substitute. The class is indexed by an arbitrary type, with no
countability, separability, or measurable-maximizer assumption.

The Boolean direction selects empirical minus population when true and population minus
empirical when false; each direction carries its own probability guarantee. All tuning
parameters α are handled on one Bousquet event, so the infimum costs no probability.
-/

public section

open MeasureTheory ProbabilityTheory
open Toolkit.Foundations.Probability.Independence

namespace Toolkit.Foundations.Probability.Concentration

/-- **Bartlett–Bousquet–Mendelson variance-sensitive tail bound.** Draw
[a sample of positive size n](hyp:hn) from [a population probability law](hyp:P), and let
[a class of measurable functions take values in an interval with endpoints
a ≤ b](hyp:F,hab,hF,hbound) with [every variance at most a positive bound r](hyp:hr,hvar). Assume
[the full and leave-one-out centered suprema, the signed Rademacher suprema, and the
ghost-sample supremum are measurable on their canonical sample spaces](hyp:hcanonical).
Then for [every x > 0](hyp:hx), [the supremum over the class of the empirical-minus-population
means, or of the population-minus-empirical means](hyp:upper), [is at most the infimum over
α > 0 of 2(1 + α) E Rₙℱ + √(2rx/n) + (b − a)(1/3 + 1/α)x/n with probability at least
1 − exp(−x)](goal), where E Rₙℱ is the uncentered signed Rademacher supremum averaged over
the sample and independent uniform signs.

The probability is under the canonical iid product law. Each choice of direction gives a
separate guarantee with the exact constants of the source theorem. The positive subtype
indexes the real infimum, avoiding empty proposition-indexed infima.
-/
theorem sup_deviation_le_rademacher_variance_tail {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (F : ι → 𝒳 → ℝ)
    {n : ℕ} (hn : 0 < n) {a b r : ℝ} (hab : a ≤ b)
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (hr : 0 < r) (hvar : ∀ i, variance (F i) P ≤ r) (upper : Bool)
    (hcanonical : CanonicalSupremaMeasurable P F n upper) {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) ≤ (Measure.pi (fun _ : Fin n => P)).real {s |
      empiricalProcessSupremum P F n upper s ≤
        ⨅ α : {α : ℝ // 0 < α},
          2 * (1 + α.val) *
              (∫ t, empiricalRademacherComplexity_without_abs n F t
                ∂Measure.pi (fun _ : Fin n => P)) +
            Real.sqrt (2 * r * x / n) +
            (b - a) * (1 / 3 + 1 / α.val) * x / n} := by
  let μ : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => P)
  have hSup := hcanonical.empirical hn
  have hm := integral_empiricalProcessSupremum_nonneg μ P F hn
    (fun j s => s j) (fun j => measurable_pi_apply j)
    (fun j => (measurePreserving_eval (fun _ : Fin n => P) j).map_eq)
    hab hF hbound upper hSup
  have hmR := integral_empiricalProcessSupremum_le_pi P F hn hab hF hbound
    upper hSup hcanonical.2.1 hcanonical.2.2
  have hcompare := bousquet_threshold_le_rademacher_inf hm hmR
    (sub_nonneg.mpr hab) hr.le hn hx
  have htail := empiricalProcessSupremum_bousquet_tail_pi P F hn hab hF hbound
    hr hvar upper hcanonical.1.1 hcanonical.1.2 hx
  apply htail.trans
  apply measureReal_mono _ (by finiteness)
  intro s hs
  exact hs.trans hcompare

/-- For [sampling and population probability laws](hyp:μ,P),
[independent measurable observations with the common population law](hyp:X,hX,hindep,hlaw),
[a positive sample size](hyp:hn), and [a measurable function class in an ordered bounded
interval](hyp:F,hab,hF,hbound), assume [a positive uniform variance bound](hyp:hr,hvar) and
[canonical measurability of the full and leave-one-out centered suprema, signed Rademacher
suprema, and joint ghost supremum](hyp:hcanonical).
For [either direction](hyp:upper) and [each positive confidence parameter](hyp:hx),
[the supremum of empirical minus population means, or population minus empirical means,
is at most the infimum over α > 0 of
2(1 + α) E Rₙℱ + √(2rx/n) + (b − a)(1/3 + 1/α)x/n,
with probability at least 1 − exp(−x)](goal), where E Rₙℱ averages the uncentered signed
Rademacher supremum over both the observations and independent uniform signs.

This transfers the canonical theorem through the joint iid sample law. Measurability after
composition with the realized observations is not a substitute for the canonical assumptions.
-/
theorem sup_deviation_le_rademacher_variance_tail_iid {Ω 𝒳 ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (F : ι → 𝒳 → ℝ) {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → 𝒳)
    (hX : ∀ j, Measurable (X j)) (hindep : iIndepFun X μ)
    (hlaw : ∀ j, Measure.map (X j) μ = P)
    {a b r : ℝ} (hab : a ≤ b) (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) (hr : 0 < r)
    (hvar : ∀ i, variance (F i) P ≤ r) (upper : Bool)
    (hcanonical : CanonicalSupremaMeasurable P F n upper) {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) ≤ μ.real {ω |
      empiricalProcessSupremum P F n upper (fun j => X j ω) ≤
        ⨅ α : {α : ℝ // 0 < α},
          2 * (1 + α.val) *
              (∫ w, empiricalRademacherComplexity_without_abs n F (fun j => X j w) ∂μ) +
            Real.sqrt (2 * r * x / n) +
            (b - a) * (1 / 3 + 1 / α.val) * x / n} := by
  have hRad := measurable_empiricalRademacherComplexity_without_abs F n hcanonical.2.1
  simp_rw [integral_iid_eq_integral_pi hX hindep hlaw hRad]
  have htail := sup_deviation_le_rademacher_variance_tail P F hn hab hF hbound
    hr hvar upper hcanonical hx
  rw [measureReal_def] at htail
  nth_rw 1 [← iid_map_eq_pi hX hindep hlaw] at htail
  rw [Measure.map_apply (measurable_pi_lambda _ hX)
      (measurableSet_le (hcanonical.empirical hn) measurable_const)] at htail
  exact htail

end Toolkit.Foundations.Probability.Concentration


/-!
## Spectral bound for localized Rademacher averages

For a separable real Hilbert space, bounded measurable features, and their
complete positive second-moment spectrum, the expected absolute localized
signed supremum is at most the square root of twice the capped spectral sum
divided by sample size. Both the canonical product-law statement and transport
to independent observations and signs include sample size zero.

This is the upper bound of Bartlett, Bousquet and Mendelson (2005),
*Local Rademacher complexities*, Theorem 6.5, in Hilbert-feature form.
The population localization and its measurability are supplied by
`HilbertLocalization`; deterministic ellipsoid geometry and Rademacher moments
are reused from their respective Foundations topics.
-/

section

open StatLean.ConcentrationInequalities
open Toolkit.Foundations.Analysis.Normed
open Toolkit.Foundations.Probability.Moments

namespace Toolkit.Foundations.Probability.Concentration

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- For [a population probability law](hyp:μ),
[a strongly measurable, uniformly bounded feature map](hyp:hΦ,hbound),
[a sequence listing the positive eigenvalues of its second-moment operator
with multiplicity and optional zero padding](hyp:hspectrum),
[a nonnegative Hilbert radius](hyp:hR), [a nonnegative localization radius](hyp:hρ),
and [a sample size](hyp:n), [the expected supremum of absolute normalized
signed averages over vectors with norm at most the Hilbert radius and
population feature second moment at most the squared localization radius is
at most the square root of the quantity obtained by multiplying two divided
by sample size by the sum of the minima of the squared localization radius
and squared Hilbert radius times each eigenvalue](goal), under independent
population observations and independent uniform signs, with both sides zero
at zero sample size.

Choose the positive eigenfamily from hspectrum. Covariance gives summability and one
common almost-everywhere spectral span. Apply the deterministic ellipsoid
bound to every localized parameter on that event, then integrate using the
coordinate second-moment identity and integral_sqrt_tsum_sq_le. Finally use
eigenvalue * min(R², ρ² / eigenvalue) = min(R² * eigenvalue, ρ²) on positive
modes; zero modes contribute zero. Derive summability of the capped eigenvalue
series before using real tsum conversion. Support integrability is proved
without a spectral premise.
-/
theorem rademacher_average_le_spectral_sum_pi (μ : Measure X) [IsProbabilityMeasure μ]
    (Φ : X → H) (hΦ : StronglyMeasurable Φ)
    (hbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B) (eigenvalue : ℕ → ℝ)
    (hspectrum : IsSecondMomentSpectrum μ Φ eigenvalue) {R ρ : ℝ}
    (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (n : ℕ) :
    (∫ z : (Fin n → X) × (Fin n → ℝ),
      localizedHilbertSupport μ Φ R ρ
        ((n : ℝ)⁻¹ • ∑ i, z.2 i • Φ (z.1 i))
      ∂((Measure.pi (fun _ : Fin n => μ)).prod (signVec n))) ≤
        Real.sqrt (2 * (n : ℝ)⁻¹ * ∑' j, min (ρ ^ 2) (R ^ 2 * eigenvalue j)) := by
  /-
  Assembly uses only the closed prerequisite lemmas; keep hspectrum unchanged.
  Work on the positive-index subtype I = {j // 0 < eigenvalue j}, with its
  supplied orthonormal family e. Put a j = min (R²) (ρ² / eigenvalue j.val)
  and t j z = inner ℝ (e j) ((n : ℝ)⁻¹ • ∑ i, z.2 i • Φ (z.1 i)).

  1. Lift ae_feature_mem_spectral_span through each evaluation under the iid
     observation law and through the first product projection. Intersect the
     finitely many events before bounding the support. The closed submodule
     contains every normalized signed feature sum on this single event,
     regardless of the real sign values.
  2. For each localized u, secondMoment_spectral_energy_le supplies summability
     and energy at most ρ². Apply localized_inner_le_spectral_sum, and ciSup_le
     after installing nonemptiness from zero_mem_localizedHilbertParameters.
     These lemmas already handle R = 0 and ρ = 0.
  3. Get each coordinate's population second moment from
     inner_secondMomentOperator, heigen, and the unit norm of e j. Combine
     integral_sq_signed_feature_coordinate with measurable coordinates and
     integrability of their squares to establish MemLp (t j) 2. One can bound
     the squares on signVec_ae_pm; no additional moment assumption is needed.
  4. summable_secondMoment_eigenvalues and 0 ≤ a j ≤ R² give summable weighted
     coordinate second moments. Apply integral_sqrt_tsum_sq_le, then compare
     integrals using integrable_localizedHilbertSupport_signed_sum and the
     almost-everywhere support bound from step 2.
  5. For each positive mode, a j * eigenvalue j.val equals
     min (ρ²) (R² * eigenvalue j.val). Extract the constant inverse sample size
     using Summable.tsum_mul_left. Reindex using
     tsum_subtype_eq_of_support_subset: outside I, nonnegativity of eigenvalue
     forces eigenvalue j = 0, and the capped summand vanishes.
     The n = 0 branch may be discharged first using support bounds at zero.
  -/
  classical
  obtain ⟨hnonneg, e, he, heigen, hcomplete⟩ := hspectrum
  let I := {j : ℕ // 0 < eigenvalue j}
  let ev : I → ℝ := fun j => eigenvalue j.val
  have hpos (j : I) : 0 < ev j := j.property
  let a : I → ℝ := fun j => min (R ^ 2) (ρ ^ 2 / ev j)
  have ha (j : I) : 0 ≤ a j :=
    le_min (sq_nonneg R) (div_nonneg (sq_nonneg ρ) (hpos j).le)
  let P := Measure.pi (fun _ : Fin n => μ)
  let ν := P.prod (signVec n)
  let S : ((Fin n → X) × (Fin n → ℝ)) → H :=
    fun z => (n : ℝ)⁻¹ • ∑ i, z.2 i • Φ (z.1 i)
  let t : I → ((Fin n → X) × (Fin n → ℝ)) → ℝ :=
    fun j z => inner ℝ (e j) (S z)
  have hS : StronglyMeasurable S := by
    apply StronglyMeasurable.const_smul
    apply Finset.stronglyMeasurable_fun_sum
    intro i _
    exact ((measurable_pi_apply i).comp measurable_snd).stronglyMeasurable.smul
      (hΦ.comp_measurable ((measurable_pi_apply i).comp measurable_fst))
  have htmeas (j : I) : StronglyMeasurable (t j) :=
    stronglyMeasurable_const.inner hS
  -- The same population event works for all parameters and all signs.
  let K := (Submodule.span ℝ (Set.range e)).topologicalClosure
  have hspan := ae_feature_mem_spectral_span μ Φ hΦ hbound e hcomplete
  have heval (i : Fin n) : ∀ᵐ x ∂P, Φ (x i) ∈ K :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hspan
  have hsample : ∀ᵐ x ∂P, ∀ i, Φ (x i) ∈ K := ae_all_iff.mpr heval
  have hsumspan : ∀ᵐ z ∂ν, S z ∈ K := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsample] with z hz
    exact K.smul_mem _ (K.sum_mem (fun i _ => K.smul_mem _ (hz i)))
  have hsupport : ∀ᵐ z ∂ν, localizedHilbertSupport μ Φ R ρ (S z) ≤
      Real.sqrt (2 * ∑' j, a j * (t j z) ^ 2) := by
    let : Nonempty (localizedHilbertParameters μ Φ R ρ) :=
      ⟨⟨0, zero_mem_localizedHilbertParameters μ Φ hR ρ⟩⟩
    filter_upwards [hsumspan] with z hz
    apply ciSup_le
    intro u
    obtain ⟨huSum, huEnergy⟩ :=
      secondMoment_spectral_energy_le μ Φ hΦ hbound e ev he hpos heigen u.val
    exact localized_inner_le_spectral_sum e ev he hpos hR hρ u.val (S z)
      u.property.1 huSum (huEnergy.trans u.property.2) hz
  have hpopulation (j : I) : (∫ x, (inner ℝ (e j) (Φ x)) ^ 2 ∂μ) = ev j := by
    have h := inner_secondMomentOperator μ Φ hΦ hbound (e j) (e j)
    rw [heigen j, inner_smul_right, real_inner_self_eq_norm_sq, he.norm_eq_one] at h
    simpa only [pow_two, mul_one] using h.symm
  have hmoment (j : I) : (∫ z, (t j z) ^ 2 ∂ν) = (n : ℝ)⁻¹ * ev j := by
    exact (integral_sq_signed_feature_coordinate μ Φ hΦ hbound n (e j)).trans
      (congrArg ((n : ℝ)⁻¹ * ·) (hpopulation j))
  -- Bounded features and the two-point sign support give coordinate MemLp.
  have ht (j : I) : MemLp (t j) 2 ν := by
    obtain ⟨B, hB⟩ := hbound
    refine MemLp.of_bound (htmeas j).aestronglyMeasurable
      (‖e j‖ * (|(n : ℝ)⁻¹| * ((n : ℝ) * B))) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (signVec_ae_pm n)] with z hz
    apply (norm_inner_le_norm (e j) (S z)).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    dsimp [S]
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      ‖∑ i, z.2 i • Φ (z.1 i)‖ ≤ ∑ i, ‖z.2 i • Φ (z.1 i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, B := by
        apply Finset.sum_le_sum
        intro i _
        rcases hz i with hi | hi <;> simpa [hi] using hB (z.1 i)
      _ = (n : ℝ) * B := by simp
  have htrace : Summable ev :=
    summable_secondMoment_eigenvalues μ Φ hΦ hbound e ev he hpos heigen
  have hweighted : Summable (fun j => a j * ev j) := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (ha j) (hpos j).le)
      (fun j => mul_le_mul_of_nonneg_right (min_le_left _ _) (hpos j).le)
      (htrace.mul_left (R ^ 2))
  have hmomSum : Summable (fun j => a j * ∫ z, (t j z) ^ 2 ∂ν) := by
    simp_rw [hmoment]
    simpa only [mul_left_comm] using hweighted.mul_left ((n : ℝ)⁻¹)
  obtain ⟨hroot, hrootBound⟩ := integral_sqrt_tsum_sq_le ν a t ha ht hmomSum
  have hcap (j : I) : a j * ev j = min (ρ ^ 2) (R ^ 2 * eigenvalue j.val) := by
    dsimp [a, ev]
    rw [min_mul_of_nonneg _ _ (hpos j).le, div_mul_cancel₀ _ (ne_of_gt (hpos j)), min_comm]
  have hreindex : (∑' j : I, min (ρ ^ 2) (R ^ 2 * eigenvalue j.val)) =
      ∑' j, min (ρ ^ 2) (R ^ 2 * eigenvalue j) := by
    apply tsum_subtype_eq_of_support_subset
      (f := fun j => min (ρ ^ 2) (R ^ 2 * eigenvalue j))
      (s := {j : ℕ | 0 < eigenvalue j})
    intro j hj
    change 0 < eigenvalue j
    by_contra h
    have hz : eigenvalue j = 0 := le_antisymm (not_lt.mp h) (hnonneg j)
    exact hj (by simp [hz, min_eq_right (sq_nonneg ρ)])
  calc
    _ ≤ ∫ z, Real.sqrt (2 * ∑' j, a j * (t j z) ^ 2) ∂ν :=
      integral_mono_ae
        (integrable_localizedHilbertSupport_signed_sum μ Φ hΦ hbound hR ρ n)
        hroot hsupport
    _ ≤ Real.sqrt (2 * ∑' j, a j * ∫ z, (t j z) ^ 2 ∂ν) := hrootBound
    _ = _ := by
      simp_rw [hmoment, mul_left_comm (a _) (n : ℝ)⁻¹]
      rw [(hweighted.tsum_mul_left (n : ℝ)⁻¹), ← mul_assoc]
      simp_rw [hcap]
      rw [hreindex]

/-- In a separable real Hilbert space with [a population probability law](hyp:μ),
let [the feature map be strongly measurable and uniformly bounded](hyp:hΦ,hbound)
and [the eigenvalue sequence list the positive second-moment eigenvalues with
multiplicity, padded with zeros when necessary](hyp:hspectrum). For
[a nonnegative Hilbert radius](hyp:hR), [a nonnegative localization radius](hyp:hrho),
[independent measurable observations with the population law](hyp:hsample)
on [a sampling probability space](hyp:ν), and [independent measurable uniform signs,
independent of the observations](hyp:hsigns), [the expected supremum of absolute
normalized signed averages over vectors with norm at most the Hilbert radius
and population feature second moment at most the squared localization radius
is at most the square root of the quantity obtained by multiplying two divided
by sample size by the sum of the minima of the squared localization radius
and squared Hilbert radius times each eigenvalue](goal), with both sides zero at zero sample size.

The support function at the normalized signed feature sum is exactly the
supremum of the absolute normalized signed scalar averages. Sample and sign
independence are encoded by independent coordinates with their specified laws
and independence of the entire observation and sign vectors. Thus no pairing
of unrelated independence assumptions is silently treated as joint independence.
-/
theorem rademacher_average_le_spectral_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure X) [IsProbabilityMeasure μ] (Φ : X → H)
    (hΦ : StronglyMeasurable Φ) (hbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    (eigenvalue : ℕ → ℝ) (hspectrum : IsSecondMomentSpectrum μ Φ eigenvalue)
    {R ρ : ℝ} (hR : 0 ≤ R) (hrho : 0 ≤ ρ)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ)
    (Xsample : Fin n → Ω → X) (σ : Fin n → Ω → ℝ)
    (hsample : (∀ i, Measurable (Xsample i)) ∧ iIndepFun Xsample ν ∧
      ∀ i, ν.map (Xsample i) = μ)
    (hsigns : (∀ i, Measurable (σ i)) ∧ iIndepFun σ ν ∧
      (∀ i, ν.map (σ i) = radLaw) ∧
      IndepFun (fun ω i => Xsample i ω) (fun ω i => σ i ω) ν) :
    (∫ ω, localizedHilbertSupport μ Φ R ρ
      ((n : ℝ)⁻¹ • ∑ i, σ i ω • Φ (Xsample i ω)) ∂ν) ≤
        Real.sqrt (2 * (n : ℝ)⁻¹ * ∑' j, min (ρ ^ 2) (R ^ 2 * eigenvalue j)) := by
  have hX := measurable_pi_lambda _ hsample.1
  have hσ := measurable_pi_lambda _ hsigns.1
  have hXlaw := Independence.iid_map_eq_pi hsample.1 hsample.2.1 hsample.2.2
  have hσlaw : ν.map (fun ω i => σ i ω) = signVec n := by
    exact Independence.iid_map_eq_pi hsigns.1 hsigns.2.1 hsigns.2.2.1
  have hjoint := hsigns.2.2.2.map_prod_eq_prod_map_map hX.aemeasurable hσ.aemeasurable
  rw [hXlaw, hσlaw] at hjoint
  have hT := measurable_localizedHilbertSupport_signed_sum μ Φ hΦ hR ρ n
  have htransport := integral_map_of_stronglyMeasurable (μ := ν)
    (hX.prodMk hσ) hT.stronglyMeasurable
  rw [hjoint] at htransport
  exact htransport.symm.trans_le
    (rademacher_average_le_spectral_sum_pi μ Φ hΦ hbound eigenvalue hspectrum hR hrho n)

end Toolkit.Foundations.Probability.Concentration

end
