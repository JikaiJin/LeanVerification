module

public import Causalean.Stat.Concentration.VC.Separability
public import FoML.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.SetLike.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.SetNotation
public import Toolkit.Foundations.Probability.Concentration.EmpiricalSupremum

/-!
# Canonical sample processes and their measurability

Suprema of empirical processes over an arbitrary class need not be measurable. The standing
convention of Bartlett, Bousquet and Mendelson (2005) is that the suprema manipulated in the
proof are measurable as functions on the whole finite product sample space; measurability
after composition with one realized sample is not a substitute. This module defines the
processes involved and bundles exactly the measurability the concentration proof uses
(`CanonicalSupremaMeasurable`):

* the full centered supremum and each leave-one-out centered supremum
  (`maskedEmpiricalSupremum`), the only class suprema entering the entropy argument; fixing
  coordinates derives their recursive sections, and their increments, squares and tilted
  costs are compositions of measurable real functions;
* the signed Rademacher supremum for each fixed sign vector;
* the ghost supremum (`ghostSupremum`), jointly measurable in two complete samples.

Coordinate swaps (`swapSamples`) generate the signed ghost processes used in symmetrization;
their measurability follows from joint measurability of the ghost supremum. No measurable
maximizing index is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Toolkit.Foundations.Probability.Concentration

/-- For [a population law](hyp:P), [a function class](hyp:F), [a sample size](hyp:n),
[a deviation direction](hyp:upper), [a retained set of coordinates](hyp:J), and
[a sample](hyp:s), the [masked empirical supremum](goal) is the largest sum of centered
function values over those coordinates, divided by the original sample size.
-/
noncomputable def maskedEmpiricalSupremum {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (F : ι → 𝒳 → ℝ) (n : ℕ) (upper : Bool)
    (J : Finset (Fin n)) (s : Fin n → 𝒳) : ℝ :=
  ⨆ i, if upper then (n : ℝ)⁻¹ * ∑ j ∈ J, (F i (s j) - ∫ z, F i z ∂P)
    else -((n : ℝ)⁻¹ * ∑ j ∈ J, (F i (s j) - ∫ z, F i z ∂P))

/-- For [a function class](hyp:F), [a sample size](hyp:n), and [a pair of samples](hyp:q),
the [ghost supremum](goal) is the largest ghost empirical mean minus original empirical mean.
-/
noncomputable def ghostSupremum {𝒳 ι : Type*} (F : ι → 𝒳 → ℝ) (n : ℕ)
    (q : (Fin n → 𝒳) × (Fin n → 𝒳)) : ℝ :=
  ⨆ i, (n : ℝ)⁻¹ * ∑ j, (F i (q.2 j) - F i (q.1 j))

/-- For [a number of coordinates](hyp:n), [a sign vector](hyp:σ), and [two samples](hyp:q),
the [coordinate swap](goal) exchanges the two samples at every coordinate carrying a negative
sign and leaves the coordinates carrying a positive sign in place.
-/
noncomputable def swapSamples {𝒳 : Type*} (n : ℕ) (σ : Signs n)
    (q : (Fin n → 𝒳) × (Fin n → 𝒳)) : (Fin n → 𝒳) × (Fin n → 𝒳) :=
  (fun j => if (σ j : ℝ) = 1 then q.1 j else q.2 j,
   fun j => if (σ j : ℝ) = 1 then q.2 j else q.1 j)

/-- For [a population law](hyp:P), [a function class](hyp:F), [a sample size](hyp:n),
and [a deviation direction](hyp:upper), [canonical supremum measurability](goal) requires
[the full centered supremum and each leave-one-out centered supremum to be measurable
on the canonical sample space](step:1),
[each signed Rademacher supremum to be measurable there](step:2), and
[the ghost supremum to be jointly measurable in both samples](step:3).
-/
def CanonicalSupremaMeasurable {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (F : ι → 𝒳 → ℝ) (n : ℕ) (upper : Bool) : Prop :=
  (Measurable (maskedEmpiricalSupremum P F n upper Finset.univ) ∧
    ∀ j : Fin n, Measurable (maskedEmpiricalSupremum P F n upper (Finset.univ.erase j))) ∧
  (∀ σ : Signs n, Measurable (fun s => rademacherSupremum F n s σ)) ∧
  Measurable (ghostSupremum F n)

/-- For [a positive sample size](hyp:hn), [a population law](hyp:P),
[a function class](hyp:F), [a direction](hyp:upper), and [a sample](hyp:s),
[retaining every coordinate gives the original empirical supremum](goal).
-/
theorem maskedEmpiricalSupremum_univ {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (F : ι → 𝒳 → ℝ) {n : ℕ} (hn : 0 < n)
    (upper : Bool) (s : Fin n → 𝒳) :
    maskedEmpiricalSupremum P F n upper Finset.univ s =
      empiricalProcessSupremum P F n upper s := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold maskedEmpiricalSupremum empiricalProcessSupremum
  congr 1
  funext i
  simp [Causalean.Stat.Concentration.centeredEmpiricalAverage,
    Finset.sum_sub_distrib, mul_sub, hnR]

/-- If [the canonical processes are measurable](hyp:hcanonical) for
[a population law, class, and direction](hyp:P,F,upper) at [a positive sample size](hyp:hn),
then [the full empirical supremum is measurable on the canonical sample space](goal).
-/
theorem CanonicalSupremaMeasurable.empirical {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    {P : Measure 𝒳} {F : ι → 𝒳 → ℝ} {n : ℕ} {upper : Bool}
    (hcanonical : CanonicalSupremaMeasurable P F n upper) (hn : 0 < n) :
    Measurable (empiricalProcessSupremum P F n upper) := by
  have heq := funext (maskedEmpiricalSupremum_univ P F hn upper)
  exact heq ▸ hcanonical.1.1

/-- For [a population law](hyp:P), [a class](hyp:F), [a positive sample size](hyp:hn),
and [a direction](hyp:upper), if
[the full masked empirical supremum is canonically measurable](hyp:hFull),
then [the full empirical supremum is canonically measurable](goal).
-/
theorem measurable_empiricalProcessSupremum_of_masked {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (F : ι → 𝒳 → ℝ) {n : ℕ} (hn : 0 < n) (upper : Bool)
    (hFull : Measurable (maskedEmpiricalSupremum P F n upper Finset.univ)) :
    Measurable (empiricalProcessSupremum P F n upper) := by
  have heq := funext (maskedEmpiricalSupremum_univ P F hn upper)
  exact heq ▸ hFull

/-- For [any sample size](hyp:n) and [fixed sign vector](hyp:σ),
[swapping the corresponding sample coordinates is measurable](goal).
-/
theorem measurable_swapSamples {𝒳 : Type*} [MeasurableSpace 𝒳]
    (n : ℕ) (σ : Signs n) : Measurable (swapSamples (𝒳 := 𝒳) n σ) := by
  apply Measurable.prodMk
  all_goals
    apply measurable_pi_lambda
    intro j
    by_cases h : (σ j : ℝ) = 1
    all_goals first
      | simpa [swapSamples, h, Function.comp_def] using
          (measurable_pi_apply j).comp measurable_fst
      | simpa [swapSamples, h, Function.comp_def] using
          (measurable_pi_apply j).comp measurable_snd

/-- If [the ghost supremum is jointly measurable](hyp:hghost) for [a class](hyp:F)
and [sample size](hyp:n), then for [each fixed sign vector](hyp:σ),
[its coordinate-swapped ghost process is jointly measurable](goal).
-/
theorem measurable_ghostSupremum_swapSamples {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (F : ι → 𝒳 → ℝ) (n : ℕ) (hghost : Measurable (ghostSupremum F n))
    (σ : Signs n) : Measurable (fun q => ghostSupremum F n (swapSamples n σ q)) :=
  hghost.comp (measurable_swapSamples n σ)

end Toolkit.Foundations.Probability.Concentration
