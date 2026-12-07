module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.BinaryProbabilityComponents
variable {X : Type*} [MeasurableSpace X]

/-- Assume [`m` is measurable](hyp:hm); [for every `d`, `(g d)` is measurable](hyp:hg); [for every `x`, `m x` is nonnegative and `m x` is at most `1`](hyp:hmrange); [for every `d x`, `g d x` is nonnegative and `g d x` is at most `1`](hyp:hgrange). Then [The literal two-stage binary density is measurable and normalizes under the covariate law times the two Boolean counting measures](goal). -/
theorem binary_density_probability (PX : ProbabilityMeasure X)
    (m : X → ℝ) (g : Bool → X → ℝ)
    (hm : Measurable m) (hg : ∀ d, Measurable (g d))
    (hmrange : ∀ x, 0 ≤ m x ∧ m x ≤ 1)
    (hgrange : ∀ d x, 0 ≤ g d x ∧ g d x ≤ 1) :
    IsProbabilityMeasure
      ((((PX : Measure X).prod (Measure.count : Measure Bool)).prod
        (Measure.count : Measure Bool)).withDensity
          (fun o => ENNReal.ofReal
            ((if o.1.2 then m o.1.1 else 1 - m o.1.1) *
              (if o.2 then g o.1.2 o.1.1 else 1 - g o.1.2 o.1.1)))) := by
  let a : X × Bool → ℝ := fun xd => if xd.2 then m xd.1 else 1 - m xd.1
  let b : (X × Bool) × Bool → ℝ := fun o =>
    if o.2 then g o.1.2 o.1.1 else 1 - g o.1.2 o.1.1
  let p : (X × Bool) × Bool → ℝ := fun o => a o.1 * b o
  let ν := ((PX : Measure X).prod (Measure.count : Measure Bool)).prod
    (Measure.count : Measure Bool)
  have hd : MeasurableSet {xd : X × Bool | xd.2 = true} := by
    simpa only [Set.preimage, Set.mem_singleton_iff] using
      measurable_snd (measurableSet_singleton true)
  have hy : MeasurableSet {o : (X × Bool) × Bool | o.2 = true} := by
    simpa only [Set.preimage, Set.mem_singleton_iff] using
      measurable_snd (measurableSet_singleton true)
  have ha : Measurable a := _root_.Measurable.ite hd
    (hm.comp measurable_fst) (measurable_const.sub (hm.comp measurable_fst))
  have hgpair : Measurable (fun xd : X × Bool => g xd.2 xd.1) := by
    have heq : (fun xd : X × Bool => g xd.2 xd.1) =
        (fun xd => if xd.2 then g true xd.1 else g false xd.1) := by
      funext xd
      cases hd : xd.2 <;> simp
    rw [heq]
    exact _root_.Measurable.ite hd ((hg true).comp measurable_fst)
      ((hg false).comp measurable_fst)
  have hb : Measurable b := _root_.Measurable.ite hy
    (hgpair.comp measurable_fst) (measurable_const.sub (hgpair.comp measurable_fst))
  have hp : Measurable p := (ha.comp measurable_fst).mul hb
  have harange (xd : X × Bool) : 0 ≤ a xd ∧ a xd ≤ 1 := by
    rcases hmrange xd.1 with ⟨h0, h1⟩
    cases hd : xd.2 <;> simp [a, hd] <;> constructor <;> linarith
  have hbrange (o : (X × Bool) × Bool) : 0 ≤ b o ∧ b o ≤ 1 := by
    rcases hgrange o.1.2 o.1.1 with ⟨h0, h1⟩
    cases hy : o.2 <;> simp [b, hy] <;> constructor <;> linarith
  have hnonneg (o : (X × Bool) × Bool) : 0 ≤ p o :=
    mul_nonneg (harange o.1).1 (hbrange o).1
  have hi : Integrable p ν := by
    apply (integrable_const (1 : ℝ)).mono' hp.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun o => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg o)]
      simpa only [one_mul] using mul_le_mul (harange o.1).2 (hbrange o).2
        (hbrange o).1 (by norm_num : (0 : ℝ) ≤ 1)
  have hsum_y (xd : X × Bool) :
      (∫ y, p (xd, y) ∂(Measure.count : Measure Bool)) = a xd := by
    simp [integral_fintype .of_finite, p, b]
    ring
  have hnorm : (∫ o, p o ∂ν) = 1 := by
    change (∫ o, p o ∂(((PX : Measure X).prod (Measure.count : Measure Bool)).prod
      (Measure.count : Measure Bool))) = 1
    rw [integral_prod _ hi]
    simp_rw [hsum_y]
    have hai : Integrable a ((PX : Measure X).prod (Measure.count : Measure Bool)) := by
      simpa only [hsum_y] using hi.integral_prod_left
    rw [integral_prod _ hai]
    simp [integral_fintype .of_finite, a]
  change IsProbabilityMeasure (ν.withDensity (fun o => ENNReal.ofReal (p o)))
  apply isProbabilityMeasure_iff.mpr
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ o, ENNReal.ofReal (p o) ∂ν) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnonneg), hnorm]
  norm_num

end Papers.GeneralFunctional.BinaryProbabilityComponents
