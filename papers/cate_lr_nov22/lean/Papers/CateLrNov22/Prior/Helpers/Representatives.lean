module
public import Papers.CateLrNov22.Prior.Helpers.Common
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {X : Type*} [MeasurableSpace X]
/-- For [a covariate measure](hyp:PX), [a norm exponent](hyp:r), [a real-valued function](hyp:f)
on [the covariate space](hyp:X), and [a real bound](hyp:b), [the norm bound](goal)
requires the extended population norm to be at most the nonnegative part of the bound. -/
def normBound (PX : Measure X) (r : ℝ≥0∞) (f : X → ℝ) (b : ℝ) : Prop :=
  eLpNorm f r PX ≤ ENNReal.ofReal b
/-- For [a norm exponent, possibly infinity](hyp:r), if [the extended population norm is bounded by the nonnegative part of a real bound](hyp:h),
then [the extended population norm is finite](goal). -/
lemma normBound_finite (PX : Measure X) (r : ℝ≥0∞) (f : X → ℝ) (b : ℝ)
    (h : normBound PX r f b) : eLpNorm f r PX < ⊤ := by
  exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
/-- For [a norm exponent, possibly infinity](hyp:r) and [a nonnegative bound](hyp:hb), [the extended population norm bound holds exactly when
the extended norm is finite and the real-valued population norm is at most that bound](goal). -/
lemma normBound_toReal_iff (PX : Measure X) (r : ℝ≥0∞) (f : X → ℝ) (b : ℝ)
    (hb : 0 ≤ b) : normBound PX r f b ↔
      eLpNorm f r PX < ⊤ ∧ populationNorm PX r f ≤ b := by
  constructor
  · intro h
    exact ⟨normBound_finite PX r f b h, ENNReal.toReal_le_of_le_ofReal hb h⟩
  · rintro ⟨hfin, hbound⟩
    exact (ENNReal.le_ofReal_iff_toReal_le hfin.ne hb).2 hbound
/-- Given [a real cap](hyp:b), [a real-valued function](hyp:f) on [the covariate space](hyp:X),
and [an evaluation point](hyp:x), [the capped value](goal) is the minimum of the cap and
the maximum of the function value and the negative cap. -/
def capped (b : ℝ) (f : X → ℝ) (x : X) : ℝ := min (max (f x) (-b)) b
/-- If [the function is measurable](hyp:hf), then [its capped version is measurable](goal). -/
@[fun_prop] lemma measurable_capped (b : ℝ) (f : X → ℝ) (hf : Measurable f) :
    Measurable (capped b f) := by
  unfold capped
  fun_prop
/-- If [the cap is nonnegative](hyp:hb), then [the absolute value of the capped function
is at most the cap at every point](goal). -/
lemma capped_bounds (b : ℝ) (hb : 0 ≤ b) (f : X → ℝ) :
    ∀ x, |capped b f x| ≤ b := by
  intro x
  exact abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
/-- If [the cap is nonnegative](hyp:hb) and [the function's essential supremum norm is
bounded by that cap](hyp:h), then [capping leaves the function unchanged almost everywhere](goal). -/
lemma capped_ae (PX : Measure X) (b : ℝ) (hb : 0 ≤ b) (f : X → ℝ)
    (h : normBound PX ⊤ f b) : capped b f =ᵐ[PX] f := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := PX)] with x hx
  have hnorm : |f x| ≤ b := by
    apply (ENNReal.ofReal_le_ofReal_iff hb).mp
    rw [← Real.enorm_eq_ofReal_abs]
    exact hx.trans h
  exact min_eq_left (max_le (abs_le.mp hnorm).2 (by linarith)) |>.trans
    (max_eq_left (abs_le.mp hnorm).1)
/-- If [the cap is nonnegative](hyp:hb) and [the function's essential supremum norm is
bounded by that cap](hyp:h), then for [any norm exponent, including infinity](hyp:r),
[capping preserves the extended population norm](goal). -/
lemma capped_eLpNorm (PX : Measure X) (b : ℝ) (hb : 0 ≤ b) (f : X → ℝ)
    (h : normBound PX ⊤ f b) (r : ℝ≥0∞) :
    eLpNorm (capped b f) r PX = eLpNorm f r PX := by
  exact eLpNorm_congr_ae (capped_ae PX b hb f h)
/-- If [both caps are nonnegative](hyp:hb,ha), [the first function has essential supremum
norm at most its cap](hyp:hu), and [the second has essential supremum norm at most its cap](hyp:hv),
then [twice their product is unchanged almost everywhere by capping both factors, and its
extended population L2 norm is also unchanged](goal). -/
lemma capped_product (PX : Measure X) (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (u v : X → ℝ) (hu : normBound PX ⊤ u b) (hv : normBound PX ⊤ v a) :
    (fun x => 2 * capped b u x * capped a v x) =ᵐ[PX] (fun x => 2 * u x * v x) ∧
    eLpNorm (fun x => 2 * capped b u x * capped a v x) 2 PX =
      eLpNorm (fun x => 2 * u x * v x) 2 PX := by
  have heq : (fun x => 2 * capped b u x * capped a v x) =ᵐ[PX]
      (fun x => 2 * u x * v x) := by
    filter_upwards [capped_ae PX b hb u hu, capped_ae PX a ha v hv] with x hx hy
    rw [hx, hy]
  exact ⟨heq, eLpNorm_congr_ae heq⟩
/-- If [the cap is nonnegative](hyp:hb), [the function is almost everywhere strongly measurable](hyp:hf),
and [its essential supremum norm is bounded by the cap](hyp:hcap), then [there exists a measurable
function equal to it almost everywhere, bounded by the cap at every point, and having the
same extended population norm for every exponent](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma bounded_measurable_representative (PX : Measure X) (b : ℝ) (hb : 0 ≤ b)
    (f : X → ℝ) (hf : AEStronglyMeasurable f PX) (hcap : normBound PX ⊤ f b) :
    ∃ g : X → ℝ, Measurable g ∧ g =ᵐ[PX] f ∧ (∀ x, |g x| ≤ b) ∧
      ∀ r : ℝ≥0∞, eLpNorm g r PX = eLpNorm f r PX := by
  have hmk : normBound PX ⊤ (hf.mk f) b := by
    unfold normBound at *
    rwa [eLpNorm_congr_ae hf.ae_eq_mk.symm]
  have heq := (capped_ae PX b hb (hf.mk f) hmk).trans hf.ae_eq_mk.symm
  exact ⟨capped b (hf.mk f), measurable_capped b _ hf.measurable_mk,
    heq, capped_bounds b hb _, fun r => eLpNorm_congr_ae heq⟩
end
end Papers.CateLrNov22.Prior
