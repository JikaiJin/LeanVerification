module
public import Papers.GeneralFunctional.Case1FeasibilityComponents

/-! Local measure domination follows from two-sided affine feasibility itself. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationAffineDomination
variable {X : Type*} [MeasurableSpace X]

/-- [An affine probability-law family on the full two-sided interval](hyp:hLaw)
is [dominated by twice its baseline throughout that interval](goal), for
[the baseline, signed direction, family and radius](hyp:P,D,F,a), at
[an admitted time](hyp:t,ht). No reference-density lower bound is needed. -/
-- keep: Public factor-two affine-law domination lemma retained for transport API
-- compatibility; no current proof use is claimed.
lemma affine_probability_le_twice_base
    (P : ProbabilityMeasure X) (D : SignedMeasure X)
    (F : ℝ → ProbabilityMeasure X) (a : ℝ)
    (hLaw : ∀ s : ℝ, |s| ≤ a →
      (F s : Measure X).toSignedMeasure = (P : Measure X).toSignedMeasure + s • D)
    (t : ℝ) (ht : |t| ≤ a) :
    (F t : Measure X) ≤ (2 : ℝ≥0∞) • (P : Measure X) := by
  have hNeg : |(-t)| ≤ a := by simpa only [abs_neg] using ht
  have hN : (0 : SignedMeasure X) ≤ (F (-t) : Measure X).toSignedMeasure := by
    have hz : (0 : Measure X) ≤ (F (-t) : Measure X) := bot_le
    simpa only [Measure.toSignedMeasure_zero] using
      (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr hz
  change (F t : Measure X) ≤ (2 : ℝ≥0) • (P : Measure X)
  apply (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp
  rw [Measure.toSignedMeasure_smul]
  calc
    (F t : Measure X).toSignedMeasure ≤
        (F t : Measure X).toSignedMeasure + (F (-t) : Measure X).toSignedMeasure :=
      le_add_of_nonneg_right hN
    _ = (P : Measure X).toSignedMeasure + (P : Measure X).toSignedMeasure := by
      rw [hLaw t ht,hLaw (-t) hNeg]
      module
    _ = (2 : ℝ≥0) • (P : Measure X).toSignedMeasure := (two_smul ℝ≥0 _).symm

/-- [A genuine two-sided affine probability-law family](hyp:hLaw) gives
[domination of its baseline by twice each law on the half interval](goal), for
[the baseline, signed direction, family and positive radius](hyp:P,D,F,a,ha)
and [the half-interval time](hyp:t,ht). This is the local reverse domination used for fixed-anchor L2 realization. -/
lemma base_le_twice_affine_probability
    (P : ProbabilityMeasure X) (D : SignedMeasure X)
    (F : ℝ → ProbabilityMeasure X) (a : ℝ) (ha : 0 < a)
    (hLaw : ∀ s : ℝ, |s| ≤ a →
      (F s : Measure X).toSignedMeasure = (P : Measure X).toSignedMeasure + s • D)
    (t : ℝ) (ht : |t| ≤ a / 2) :
    (P : Measure X) ≤ (2 : ℝ≥0∞) • (F t : Measure X) := by
  have htFull : |t| ≤ a := ht.trans (by linarith)
  have hDouble : |2*t| ≤ a := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hN : (0 : SignedMeasure X) ≤ (F (2*t) : Measure X).toSignedMeasure := by
    have hz : (0 : Measure X) ≤ (F (2*t) : Measure X) := bot_le
    simpa only [Measure.toSignedMeasure_zero] using
      (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr hz
  change (P : Measure X) ≤ (2 : ℝ≥0) • (F t : Measure X)
  apply (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp
  rw [Measure.toSignedMeasure_smul]
  calc
    (P : Measure X).toSignedMeasure ≤
        (P : Measure X).toSignedMeasure + (F (2*t) : Measure X).toSignedMeasure :=
      le_add_of_nonneg_right hN
    _ = (F t : Measure X).toSignedMeasure + (F t : Measure X).toSignedMeasure := by
      rw [hLaw (2*t) hDouble,hLaw t htFull,two_mul,add_smul]
      abel
    _ = (2 : ℝ≥0) • (F t : Measure X).toSignedMeasure := (two_smul ℝ≥0 _).symm
end Papers.GeneralFunctional.PopulationAffineDomination
