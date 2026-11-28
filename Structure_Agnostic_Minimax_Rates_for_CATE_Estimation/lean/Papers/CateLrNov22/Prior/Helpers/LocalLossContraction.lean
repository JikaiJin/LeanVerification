module

public import Toolkit.Foundations.Probability.Concentration.EmpiricalProcess
public import Papers.CateLrNov22.Prior.Helpers.LocalLossCoordinateContraction
public import Papers.CateLrNov22.Prior.Helpers.CitedConcentrationGood
public import Causalean.ML.Surrogate.ClampedSquare
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.FieldSimp

/-!
The fixed-radius concentration stage for the source localized-loss lemma.
The class index is arbitrary. This module works with pointwise envelopes,
which the separate common-envelope retraction derives from the source AE bounds.
It does not impose centering or independence on the multiplier.

Actual moments, variances, normalized absolute Rademacher averages, and the
finite ENNReal bridge are established before applying the Toolkit tail theorem.
Four separate directional events give the fixed-radius good event. The source
common-AE retraction and star-shaped extension remain separate assembly steps.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior.LocalizedProcessConcentration

open MeasureTheory ProbabilityTheory
open Causalean.Stat.Concentration
open Toolkit.Foundations.Probability.Concentration
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

variable {Z ι : Type*} [MeasurableSpace Z]

/-- For [a class of real functions on the observation space](hyp:F),
[a real multiplier on that space](hyp:ξ), and [a choice between squaring and
multiplication](hyp:square), the [transformed class](goal) consists of the
pointwise squares when squaring is selected and the multiplier times each
class member otherwise. -/
def transformedClass (F : ι → Z → ℝ) (ξ : Z → ℝ) (square : Bool) : ι → Z → ℝ :=
  fun i z => if square then (F i z) ^ 2 else ξ z * F i z

/-- If [the absolute value of x is at most H](hyp:h), then
[the square of x is at most the square of H](goal). -/
theorem square_le_of_abs_bound (x H : ℝ) (h : |x| ≤ H) : x ^ 2 ≤ H ^ 2 := by
  have hH : 0 ≤ H := (abs_nonneg x).trans h
  have hp := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hH (abs_nonneg x))
  nlinarith [sq_abs x]

/-- Under a probability measure, if [f is measurable](hyp:hf) and
[its absolute value is everywhere at most M](hyp:hb), then
[f is integrable](goal). -/
theorem bounded_integrable (P : Measure Z) [IsProbabilityMeasure P]
    (f : Z → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ z, |f z| ≤ M) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hb z))

/-- Under a probability measure, if [f is measurable](hyp:hf) and
[its absolute value is everywhere at most M](hyp:hb), then
[f is square-integrable](goal). -/
theorem bounded_memLp_two (P : Measure Z) [IsProbabilityMeasure P]
    (f : Z → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ z, |f z| ≤ M) : MemLp f 2 P :=
  MemLp.of_bound hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hb z))

/-- Under a probability measure P, if [f is measurable](hyp:hf),
[its absolute value is everywhere at most H](hyp:hb), [r is nonnegative](hyp:hr),
and [its extended-valued L2 norm is at most r](hyp:hrad), then
[the integral of its square is at most r²](goal). -/
theorem integral_square_le_radius (P : Measure Z) [IsProbabilityMeasure P]
    (f : Z → ℝ) (hf : Measurable f) (H : ℝ) (hb : ∀ z, |f z| ≤ H)
    (r : ℝ) (hr : 0 ≤ r) (hrad : eLpNorm f 2 P ≤ ENNReal.ofReal r) :
    (∫ z, f z ^ 2 ∂P) ≤ r ^ 2 := by
  exact integral_sq_le_of_normBound P f r hr hf hrad

/-- If [every member of F is measurable](hyp:hF) and
[the multiplier is measurable](hyp:hξ), then [each member of either the square
class or the multiplier class is measurable](goal). -/
@[fun_prop]
theorem measurable_transformedClass (F : ι → Z → ℝ) (ξ : Z → ℝ)
    (hF : ∀ i, Measurable (F i)) (hξ : Measurable ξ) (square : Bool) (i : ι) :
    Measurable (transformedClass F ξ square i) := by
  cases square
  · exact hξ.mul (hF i)
  · exact (hF i).pow_const 2

omit [MeasurableSpace Z] in
/-- If [H is nonnegative](hyp:hH), [every member of F is bounded in absolute
value by H everywhere](hyp:hF), and [the multiplier is bounded in absolute value
by H everywhere](hyp:hξ), then [each transformed value is bounded in absolute
value by H²](goal). -/
theorem transformedClass_bound (F : ι → Z → ℝ) (ξ : Z → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hF : ∀ i z, |F i z| ≤ H) (hξ : ∀ z, |ξ z| ≤ H) (square : Bool) (i : ι) (z : Z) :
    |transformedClass F ξ square i z| ≤ H ^ 2 := by
  cases square
  · change |ξ z * F i z| ≤ H ^ 2
    rw [abs_mul, pow_two]
    exact mul_le_mul (hξ z) (hF i z) (abs_nonneg _) hH
  · change |(F i z) ^ 2| ≤ H ^ 2
    rw [abs_of_nonneg (sq_nonneg _)]
    exact square_le_of_abs_bound _ H (hF i z)

omit [MeasurableSpace Z] in
/-- If [every member of F is bounded in absolute value by H everywhere](hyp:hF)
and [the multiplier is bounded in absolute value by H everywhere](hyp:hξ), then
[the square of each transformed value is at most H² times the square of the
corresponding base value](goal). -/
theorem transformedClass_square_le (F : ι → Z → ℝ) (ξ : Z → ℝ) (H : ℝ)
    (hF : ∀ i z, |F i z| ≤ H) (hξ : ∀ z, |ξ z| ≤ H) (square : Bool) (i : ι) (z : Z) :
    (transformedClass F ξ square i z) ^ 2 ≤ H ^ 2 * (F i z) ^ 2 := by
  cases square
  · change (ξ z * F i z) ^ 2 ≤ _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (square_le_of_abs_bound _ H (hξ z)) (sq_nonneg _)
  · change ((F i z) ^ 2) ^ 2 ≤ _
    simpa only [pow_two] using
      mul_le_mul_of_nonneg_right (square_le_of_abs_bound _ H (hF i z)) (sq_nonneg (F i z))

omit [MeasurableSpace Z] in
/-- If [the member indexed by i0 is identically zero](hyp:hzero), then
[its value in either transformed class is zero at every observation](goal). -/
theorem transformedClass_zero (F : ι → Z → ℝ) (ξ : Z → ℝ) (i0 : ι)
    (hzero : ∀ z, F i0 z = 0) (square : Bool) (z : Z) :
    transformedClass F ξ square i0 z = 0 := by
  simp [transformedClass, hzero]

/-- Under a probability measure P, suppose [every member of F is measurable](hyp:hF),
[the multiplier is measurable](hyp:hξ), [H is nonnegative](hyp:hH),
[every base function is bounded in absolute value by H everywhere](hyp:hFb),
[the multiplier has the same bound](hyp:hξb), [r is nonnegative](hyp:hr), and
[every base function has extended-valued L2 norm at most r](hyp:hrad).
Then [each square or multiplier transform has variance at most H²r²](goal). -/
theorem transformedClass_variance_le (P : Measure Z) [IsProbabilityMeasure P]
    (F : ι → Z → ℝ) (ξ : Z → ℝ) (hF : ∀ i, Measurable (F i)) (hξ : Measurable ξ)
    (H : ℝ) (hH : 0 ≤ H) (hFb : ∀ i z, |F i z| ≤ H) (hξb : ∀ z, |ξ z| ≤ H)
    (r : ℝ) (hr : 0 ≤ r) (hrad : ∀ i, eLpNorm (F i) 2 P ≤ ENNReal.ofReal r)
    (square : Bool) (i : ι) : variance (transformedClass F ξ square i) P ≤ H ^ 2 * r ^ 2 := by
  let T : Z → ℝ := transformedClass F ξ square i
  have hTm : Measurable T := measurable_transformedClass F ξ hF hξ square i
  have hTb : ∀ z, |T z| ≤ H ^ 2 := transformedClass_bound F ξ H hH hFb hξb square i
  have hTmem : MemLp T 2 P := bounded_memLp_two P T hTm (H ^ 2) hTb
  have hT2b (z : Z) : |T z ^ 2| ≤ (H ^ 2) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact square_le_of_abs_bound _ _ (hTb z)
  have hF2b (z : Z) : |F i z ^ 2| ≤ H ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact square_le_of_abs_bound _ H (hFb i z)
  have hT2I := bounded_integrable P (fun z => T z ^ 2) (hTm.pow_const 2) _ hT2b
  have hF2I := bounded_integrable P (fun z => F i z ^ 2) ((hF i).pow_const 2) _ hF2b
  calc
    variance T P = (∫ z, T z ^ 2 ∂P) - (∫ z, T z ∂P) ^ 2 := variance_eq_sub hTmem
    _ ≤ ∫ z, T z ^ 2 ∂P := sub_le_self _ (sq_nonneg _)
    _ ≤ ∫ z, H ^ 2 * (F i z) ^ 2 ∂P :=
      integral_mono hT2I (hF2I.const_mul (H ^ 2))
        (transformedClass_square_le F ξ H hFb hξb square i)
    _ = H ^ 2 * ∫ z, (F i z) ^ 2 ∂P := integral_const_mul _ _
    _ ≤ H ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left
      (integral_square_le_radius P (F i) (hF i) H (hFb i) r hr (hrad i)) (sq_nonneg H)

/-- If [y is nonnegative](hyp:hy), [u is nonnegative](hyp:hu),
[384HR is at most y](hyp:hRad), and [1152H²u is at most y](hyp:hScale), then
[16HR plus the square root of 2H²yu plus eight-thirds of H²u is at most y/8](goal). -/
theorem radius_arithmetic (H y u R : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hRad : 384 * H * R ≤ y) (hScale : 1152 * H ^ 2 * u ≤ y) :
    16 * H * R + Real.sqrt (2 * H ^ 2 * y * u) + (8 / 3 : ℝ) * H ^ 2 * u ≤ y / 8 := by
  have hfirst : 16 * H * R ≤ y / 24 := by linarith
  have hproduct := mul_nonneg hy (sub_nonneg.mpr hScale)
  have hsqrt : Real.sqrt (2 * H ^ 2 * y * u) ≤ y / 24 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [hproduct]
  have hnonneg : 0 ≤ H ^ 2 * u := mul_nonneg (sq_nonneg H) hu
  have hlast : (8 / 3 : ℝ) * H ^ 2 * u ≤ y / 24 := by nlinarith
  linarith

/-- For either sign, [its negation has real value equal to the negative of its
original real value](goal). -/
theorem sign_neg_coe_real (s : SignAtom) : ((-s : SignAtom) : ℝ) = -(s : ℝ) := by
  have h : ((-s : SignAtom) : ℤ) = -(s : ℤ) := by
    rcases s with ⟨s, hs⟩
    rfl
  change (((-s : SignAtom) : ℤ) : ℝ) = -((s : ℤ) : ℝ)
  rw [h, Int.cast_neg]

omit [MeasurableSpace Z] in
/-- If [M is nonnegative](hyp:hM) and [every class member is bounded in absolute
value by M everywhere](hyp:hb), then [the supremum of the absolute normalized
signed sample sums equals the maximum of the signed supremum for the chosen
signs and the signed supremum for their negations](goal). -/
theorem absSup_eq_max_signed (F : ι → Z → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i z, |F i z| ≤ M) (n : ℕ) (s : Fin n → Z) (σ : Signs n) :
    (⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * F i (s k)|) =
      max (rademacherSupremum F n s σ)
        (rademacherSupremum F n s (fun k => -σ k)) := by
  let v : ι → ℝ := fun i => (n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * F i (s k)
  have hv (i : ι) : |v i| ≤ M := absInner_le_of_bound F hM hb n s σ i
  have hp : BddAbove (Set.range v) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (le_abs_self _).trans (hv i)
  have hn : BddAbove (Set.range (fun i => -v i)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (neg_le_abs _).trans (hv i)
  have hmax : (⨆ i, |v i|) = max (⨆ i, v i) (⨆ i, -v i) := by
    have h := ciSup_sup_eq hp hn
    change (⨆ i, max (v i) (-v i)) = max (⨆ i, v i) (⨆ i, -v i) at h
    simpa only [← abs_eq_max_neg] using h
  have hflip : rademacherSupremum F n s (fun k => -σ k) = ⨆ i, -v i := by
    unfold rademacherSupremum
    apply congrArg (fun f : ι → ℝ => iSup f)
    funext i
    simp only [v, sign_neg_coe_real, neg_mul, Finset.sum_neg_distrib, mul_neg]
  change (⨆ i, |v i|) = max (⨆ i, v i) (rademacherSupremum F n s (fun k => -σ k))
  rw [hflip]
  exact hmax

/-- If [M is nonnegative](hyp:hM), [every class member is bounded in absolute
value by M everywhere](hyp:hb), and [the signed supremum is measurable as a
function of the sample for every sign vector](hyp:hRad), then
[the empirical absolute Rademacher average is measurable](goal). -/
theorem measurable_absoluteRad (F : ι → Z → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i z, |F i z| ≤ M) (n : ℕ)
    (hRad : ∀ σ : Signs n, Measurable (fun s => rademacherSupremum F n s σ)) :
    Measurable (empiricalRademacherComplexity n F) := by
  classical
  have hterm (σ : Signs n) : Measurable (fun s : Fin n → Z =>
      ⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * F i (s k)|) := by
    have heq : (fun s : Fin n → Z =>
        ⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * F i (s k)|) =
        (fun s => max (rademacherSupremum F n s σ)
          (rademacherSupremum F n s (fun k => -σ k))) := by
      funext s
      exact absSup_eq_max_signed F M hM hb n s σ
    rw [heq]
    exact (hRad σ).max (hRad (fun k => -σ k))
  unfold empiricalRademacherComplexity
  exact (Finset.measurable_sum Finset.univ (fun σ _ => hterm σ)).const_mul _

omit [MeasurableSpace Z] in
/-- For a class with a member indexed by i0, if [M is nonnegative](hyp:hM) and
[every class member is bounded in absolute value by M everywhere](hyp:hb), then
[the supremum of the absolute normalized signed sample sums lies between zero
and M](goal). -/
theorem absolute_inner_bounds (F : ι → Z → ℝ) (i0 : ι) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i z, |F i z| ≤ M) (n : ℕ) (s : Fin n → Z) (σ : Signs n) :
    0 ≤ (⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * F i (s k)|) ∧
      (⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * F i (s k)|) ≤ M := by
  let : Nonempty ι := ⟨i0⟩
  exact ⟨(abs_nonneg _).trans (le_ciSup (absInner_bddAbove F hM hb n s σ) i0),
    ciSup_le (fun i => absInner_le_of_bound F hM hb n s σ i)⟩

omit [MeasurableSpace Z] in
/-- For a class with a member indexed by i0, if [M is nonnegative](hyp:hM) and
[every class member is bounded in absolute value by M everywhere](hyp:hb), then
[the empirical absolute Rademacher average lies between zero and M](goal). -/
theorem absoluteRad_bounds (F : ι → Z → ℝ) (i0 : ι) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i z, |F i z| ≤ M) (n : ℕ) (s : Fin n → Z) :
    0 ≤ empiricalRademacherComplexity n F s ∧ empiricalRademacherComplexity n F s ≤ M := by
  classical
  let : Nonempty (Signs n) := ⟨fun _ => ⟨1, by decide⟩⟩
  have hc : (0 : ℝ) < (Fintype.card (Signs n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Signs n)
  have hi := absolute_inner_bounds F i0 M hM hb n s
  unfold empiricalRademacherComplexity
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg (fun σ _ => (hi σ).1))
  · calc
      _ ≤ (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ _σ : Signs n, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => (hi σ).2))
          (inv_nonneg.mpr hc.le)
      _ = M := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (ne_of_gt hc), one_mul]

omit [MeasurableSpace Z] in
/-- If [M is nonnegative](hyp:hM) and [every class member is bounded in absolute
value by M everywhere](hyp:hb), then [the empirical signed Rademacher average
is at most the empirical absolute Rademacher average](goal). -/
theorem signedRad_le_absoluteRad (F : ι → Z → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i z, |F i z| ≤ M) (n : ℕ) (s : Fin n → Z) :
    empiricalRademacherComplexity_without_abs n F s ≤ empiricalRademacherComplexity n F s := by
  classical
  unfold empiricalRademacherComplexity_without_abs empiricalRademacherComplexity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro σ _
  exact ciSup_mono (absInner_bddAbove F hM hb n s σ) (fun i => le_abs_self _)

omit [MeasurableSpace Z] in
/-- If [the class member indexed by i0 is identically zero](hyp:hzero),
[M is nonnegative](hyp:hM), and [every class member is bounded in absolute value
by M everywhere](hyp:hb), then [the empirical signed Rademacher average is
nonnegative](goal). -/
theorem signedRad_nonneg (F : ι → Z → ℝ) (i0 : ι) (hzero : ∀ z, F i0 z = 0)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ i z, |F i z| ≤ M) (n : ℕ) (s : Fin n → Z) :
    0 ≤ empiricalRademacherComplexity_without_abs n F s := by
  classical
  have hi (σ : Signs n) : 0 ≤ rademacherSupremum F n s σ := by
    have hbd : BddAbove (Set.range (fun i =>
        (n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * F i (s k))) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact (le_abs_self _).trans (absInner_le_of_bound F hM hb n s σ i)
    have h := le_ciSup hbd i0
    simpa only [hzero, mul_zero, Finset.sum_const_zero, rademacherSupremum] using h
  unfold empiricalRademacherComplexity_without_abs
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun σ _ => hi σ))

/-- For a class with a member indexed by i0 and a probability measure P, if
[M is nonnegative](hyp:hM), [every class member is bounded in absolute value by
M everywhere](hyp:hb), and [each signed supremum is measurable in the sample](hyp:hRad),
then [the empirical absolute Rademacher average is integrable under the law of
n independent draws from P](goal). -/
theorem absoluteRad_integrable (P : Measure Z) [IsProbabilityMeasure P]
    (F : ι → Z → ℝ) (i0 : ι) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ i z, |F i z| ≤ M)
    (n : ℕ) (hRad : ∀ σ : Signs n, Measurable (fun s => rademacherSupremum F n s σ)) :
    Integrable (empiricalRademacherComplexity n F) (Measure.pi (fun _ : Fin n => P)) := by
  apply bounded_integrable _ _ (measurable_absoluteRad F M hM hb n hRad) M
  intro s
  rw [abs_of_nonneg (absoluteRad_bounds F i0 M hM hb n s).1]
  exact (absoluteRad_bounds F i0 M hM hb n s).2

/-- Under a probability measure P, if [the class member indexed by i0 is
identically zero](hyp:hzero), [M is nonnegative](hyp:hM), [every class member
is bounded in absolute value by M everywhere](hyp:hb), and [each signed supremum
is measurable in the sample](hyp:hRad), then [the empirical signed Rademacher
average is integrable under the law of n independent draws from P](goal). -/
theorem signedRad_integrable (P : Measure Z) [IsProbabilityMeasure P]
    (F : ι → Z → ℝ) (i0 : ι) (hzero : ∀ z, F i0 z = 0)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ i z, |F i z| ≤ M) (n : ℕ)
    (hRad : ∀ σ : Signs n, Measurable (fun s => rademacherSupremum F n s σ)) :
    Integrable (empiricalRademacherComplexity_without_abs n F)
      (Measure.pi (fun _ : Fin n => P)) := by
  apply bounded_integrable _ _ (measurable_empiricalRademacherComplexity_without_abs F n hRad) M
  intro s
  rw [abs_of_nonneg (signedRad_nonneg F i0 hzero M hM hb n s)]
  exact (signedRad_le_absoluteRad F M hM hb n s).trans (absoluteRad_bounds F i0 M hM hb n s).2

/-- If [every value in a real family has absolute value at most M](hyp:hb), then
[converting the supremum of the absolute values to an extended nonnegative real
equals the supremum of their individual conversions](goal). -/
theorem ofReal_abs_iSup (v : ι → ℝ) (M : ℝ) (hb : ∀ i, |v i| ≤ M) :
    ENNReal.ofReal (⨆ i, |v i|) = ⨆ i, ENNReal.ofReal |v i| := by
  have hle : (⨆ i, ENNReal.ofReal |v i|) ≤ ENNReal.ofReal M :=
    iSup_le (fun i => ENNReal.ofReal_le_ofReal (hb i))
  have hfin : (⨆ i, ENNReal.ofReal |v i|) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hreal : (⨆ i, ENNReal.ofReal |v i|).toReal = ⨆ i, |v i| := by
    rw [ENNReal.toReal_iSup (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [← hreal, ENNReal.ofReal_toReal hfin]

omit [MeasurableSpace Z] in
/-- For a class with a member indexed by i0, if [M is nonnegative](hyp:hM) and
[every class member is bounded in absolute value by M everywhere](hyp:hb), then
[the extended nonnegative value of the empirical absolute Rademacher average
equals the uniform average over all sign vectors of the extended nonnegative
suprema of the absolute signed sample means](goal). -/
theorem empirical_absoluteRad_ennreal (F : ι → Z → ℝ) (i0 : ι)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ i z, |F i z| ≤ M) (n : ℕ) (s : Fin n → Z) :
    ENNReal.ofReal (empiricalRademacherComplexity n F s) =
      (Fintype.card (Signs n) : ℝ≥0∞)⁻¹ * ∑ σ : Signs n,
        ⨆ i, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * F i (s k)| := by
  classical
  let : Nonempty (Signs n) := ⟨fun _ => ⟨1, by decide⟩⟩
  have hc : (0 : ℝ) < (Fintype.card (Signs n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Signs n)
  unfold empiricalRademacherComplexity
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ENNReal.ofReal_inv_of_pos hc,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg
      (fun σ _ => (absolute_inner_bounds F i0 M hM hb n s σ).1)]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact ofReal_abs_iSup _ M (fun i => absInner_le_of_bound F hM hb n s σ i)

/-- For a class with a member indexed by i0 and a probability measure P, if
[M is nonnegative](hyp:hM), [every class member is bounded in absolute value by
M everywhere](hyp:hb), and [each signed supremum is measurable in the sample](hyp:hRad),
then [the extended nonnegative value of the expected empirical absolute
Rademacher average equals the nonnegative integral of the uniform sign average
of the extended nonnegative suprema of absolute signed sample means](goal). -/
theorem expected_absoluteRad_ennreal (P : Measure Z) [IsProbabilityMeasure P]
    (F : ι → Z → ℝ) (i0 : ι) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ i z, |F i z| ≤ M)
    (n : ℕ) (hRad : ∀ σ : Signs n, Measurable (fun s => rademacherSupremum F n s σ)) :
    ENNReal.ofReal (∫ s, empiricalRademacherComplexity n F s ∂Measure.pi (fun _ : Fin n => P)) =
      ∫⁻ s, (Fintype.card (Signs n) : ℝ≥0∞)⁻¹ * ∑ σ : Signs n,
        ⨆ i, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * F i (s k)|
        ∂Measure.pi (fun _ : Fin n => P) := by
  rw [ofReal_integral_eq_lintegral_ofReal (absoluteRad_integrable P F i0 M hM hb n hRad)
    (Filter.Eventually.of_forall (fun s => (absoluteRad_bounds F i0 M hM hb n s).1))]
  apply lintegral_congr
  intro s
  exact empirical_absoluteRad_ennreal F i0 M hM hb n s

omit [MeasurableSpace Z] in
/-- For a class with a member indexed by i0, if [H is nonnegative](hyp:hH),
[every base function is bounded in absolute value by H everywhere](hyp:hF),
[the multiplier has the same bound](hyp:hξ), and [the sample size is positive](hyp:hn),
then [the empirical absolute Rademacher average of either transformed class is
at most 4H times that of the base class](goal). -/
theorem transformed_absoluteRad_le (F : ι → Z → ℝ) (ξ : Z → ℝ) (i0 : ι)
    (H : ℝ) (hH : 0 ≤ H) (hF : ∀ i z, |F i z| ≤ H) (hξ : ∀ z, |ξ z| ≤ H)
    {n : ℕ} (hn : 0 < n) (s : Fin n → Z) (square : Bool) :
    empiricalRademacherComplexity n (transformedClass F ξ square) s ≤
      4 * H * empiricalRademacherComplexity n F s := by
  let : Nonempty ι := ⟨i0⟩
  cases square
  · have h := Papers.CateLrNov22.Prior.CoordinatewiseContraction.sampled_multiplier_contraction hn F s ξ H H
      (fun k => hξ (s k)) (fun i k => hF i (s k))
    have hR := (absoluteRad_bounds F i0 H hH hF n s).1
    change empiricalRademacherComplexity n (fun i z => ξ z * F i z) s ≤ _
    exact h.trans (by nlinarith [mul_nonneg hH hR])
  · have h := empiricalRademacherComplexity_contraction_abs_of_bddAbove
      (Causalean.ML.clampedSq H) (Causalean.ML.lipschitzAt0_clampedSq hH) F hH hF n s
    have heq : (fun i z => Causalean.ML.clampedSq H (F i z)) =
        transformedClass F ξ true := by
      funext i z
      exact Causalean.ML.clampedSq_eq_sq (hF i z)
    rw [heq] at h
    nlinarith

/-- Under a probability measure P, suppose [the class member indexed by i0 is
identically zero](hyp:hzero), [H is nonnegative](hyp:hH), [every base function is
bounded in absolute value by H everywhere](hyp:hFb), [the multiplier has the
same bound](hyp:hξb), [the sample size is positive](hyp:hn), [every base signed
supremum is measurable in the sample](hyp:hBaseRad), and [every signed supremum
of the selected transformed class is measurable in the sample](hyp:hTransRad).
Then [the expected signed Rademacher average of that transformed class is at
most 4H times the expected absolute Rademacher average of the base class](goal). -/
theorem expected_transformed_signedRad_le (P : Measure Z) [IsProbabilityMeasure P]
    (F : ι → Z → ℝ) (ξ : Z → ℝ) (i0 : ι) (hzero : ∀ z, F i0 z = 0)
    (H : ℝ) (hH : 0 ≤ H) (hFb : ∀ i z, |F i z| ≤ H) (hξb : ∀ z, |ξ z| ≤ H)
    {n : ℕ} (hn : 0 < n)
    (hBaseRad : ∀ σ : Signs n, Measurable (fun s => rademacherSupremum F n s σ))
    (square : Bool)
    (hTransRad : ∀ σ : Signs n,
      Measurable (fun s => rademacherSupremum (transformedClass F ξ square) n s σ)) :
    (∫ s, empiricalRademacherComplexity_without_abs n (transformedClass F ξ square) s
      ∂Measure.pi (fun _ : Fin n => P)) ≤
      4 * H * ∫ s, empiricalRademacherComplexity n F s ∂Measure.pi (fun _ : Fin n => P) := by
  have htBound := transformedClass_bound F ξ H hH hFb hξb square
  have htZero := transformedClass_zero F ξ i0 hzero square
  have hleft := signedRad_integrable P (transformedClass F ξ square) i0 htZero
    (H ^ 2) (sq_nonneg H) htBound n hTransRad
  have hright := (absoluteRad_integrable P F i0 H hH hFb n hBaseRad).const_mul (4 * H)
  calc
    _ ≤ ∫ s, 4 * H * empiricalRademacherComplexity n F s
        ∂Measure.pi (fun _ : Fin n => P) := by
      apply integral_mono hleft hright
      intro s
      exact (signedRad_le_absoluteRad (transformedClass F ξ square) (H ^ 2)
        (sq_nonneg H) htBound n s).trans
        (transformed_absoluteRad_le F ξ i0 H hH hFb hξb hn s square)
    _ = _ := integral_const_mul _ _

end

end Papers.CateLrNov22.Prior.LocalizedProcessConcentration
