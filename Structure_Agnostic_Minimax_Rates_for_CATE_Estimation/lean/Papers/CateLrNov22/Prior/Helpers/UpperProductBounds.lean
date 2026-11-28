module
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Product and scalar bounds for the nuisance-interaction steps of the RKHS upper proof.
Adapted from the checked revised-paper support proofs; no old-paper imports. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.CateLrNov22.Prior

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f g : Ω → ℝ}

/-- For [almost-everywhere strongly measurable f](hyp:hf) and [almost-everywhere strongly measurable g](hyp:hg), with Hölder-compatible exponents p, q and s, [the Lˢ seminorm of their product is at most the Lᵖ seminorm of f times the Lᑫ seminorm of g](goal), including infinite exponents. -/
theorem product_holder {p q s : ℝ≥0∞} [ENNReal.HolderTriple p q s]
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) s μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm
    (p := p) (q := q) (r := s) hf hg (fun a b : ℝ => a * b) 1
    (Filter.Eventually.of_forall fun _ => by simp [nnnorm_mul])

/-- Under a probability measure, if [r is at least four](hyp:hr), [f is almost-everywhere strongly measurable](hyp:hf) and [g is almost-everywhere strongly measurable](hyp:hg), then [the L² seminorm of their product is at most the product of their Lʳ seminorms](goal). -/
theorem product_l2_of_four_le [IsProbabilityMeasure μ] {r : ℝ≥0∞}
    (hr : 4 ≤ r) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) 2 μ ≤ eLpNorm f r μ * eLpNorm g r μ := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    norm_num [ENNReal.toReal_add, ENNReal.toReal_inv]⟩
  exact (product_holder (p := 4) (q := 4) hf hg).trans
    (mul_le_mul' (eLpNorm_le_eLpNorm_of_exponent_le hr hf)
      (eLpNorm_le_eLpNorm_of_exponent_le hr hg))

/-- If [f is almost-everywhere strongly measurable](hyp:hf) and [g is almost-everywhere strongly measurable](hyp:hg), then [the L² seminorm of their product is at most the smaller of the L² seminorm of f times the essential supremum of g and the essential supremum of f times the L² seminorm of g](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
theorem product_l2_caps
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) 2 μ ≤
      min (eLpNorm f 2 μ * eLpNorm g ∞ μ)
        (eLpNorm f ∞ μ * eLpNorm g 2 μ) := by
  exact le_min (product_holder hf hg) (product_holder hf hg)

/-- For [any extended nonnegative exponent q](hyp:q), if [θ is positive](hyp:hθ), [θ is at most one](hyp:hθ1), [B is nonnegative](hyp:hB) and [the absolute value of f is at most B almost everywhere](hyp:hb), then [the Lᑫ seminorm of f is at most B raised to 1 − θ times its seminorm at exponent qθ raised to θ](goal). -/
theorem bounded_interpolation (q : ℝ≥0∞) {θ B : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    eLpNorm f q μ ≤ ENNReal.ofReal (B ^ (1 - θ)) *
      eLpNorm f (q * ENNReal.ofReal θ) μ ^ θ := by
  have hpoint : ∀ᵐ x ∂μ,
      ‖f x‖ ≤ ‖B ^ (1 - θ) * ‖f x‖ ^ θ‖ := by
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg (norm_nonneg _) _))]
    calc
      ‖f x‖ = ‖f x‖ ^ (1 - θ) * ‖f x‖ ^ θ := by
        rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hθ1) hθ.le]
        simp
      _ ≤ B ^ (1 - θ) * ‖f x‖ ^ θ :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.mpr hθ1))
          (Real.rpow_nonneg (norm_nonneg _) _)
  calc
    eLpNorm f q μ ≤ eLpNorm (fun x => B ^ (1 - θ) * ‖f x‖ ^ θ) q μ :=
      eLpNorm_mono_ae hpoint
    _ = ENNReal.ofReal (B ^ (1 - θ)) *
        eLpNorm f (q * ENNReal.ofReal θ) μ ^ θ := by
      rw [show (fun x => B ^ (1 - θ) * ‖f x‖ ^ θ) =
        B ^ (1 - θ) • (fun x => ‖f x‖ ^ θ) by rfl,
        eLpNorm_const_smul, eLpNorm_norm_rpow _ hθ,
        Real.enorm_eq_ofReal (Real.rpow_nonneg hB _)]

/-- If [r exceeds two](hyp:hr) and [is at most four](hyp:hr4), [B is nonnegative](hyp:hB), [f and g are almost-everywhere strongly measurable](hyp:hf,hg), and [the absolute value of g is at most B almost everywhere](hyp:hb), then [the L² seminorm of fg is at most the Lʳ seminorm of f times B raised to 2 − r/2 times the Lʳ seminorm of g raised to r/2 − 1](goal). -/
theorem product_l2_cap_of_two_lt {r B : ℝ}
    (hr : 2 < r) (hr4 : r ≤ 4) (hB : 0 ≤ B)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ B) :
    eLpNorm (fun x => f x * g x) 2 μ ≤
      eLpNorm f (ENNReal.ofReal r) μ *
        (ENNReal.ofReal (B ^ (2 - r / 2)) *
          eLpNorm g (ENNReal.ofReal r) μ ^ (r / 2 - 1)) := by
  have hrpos : 0 < r := by linarith
  have hden : 0 < r - 2 := by linarith
  have hqpos : 0 < 2 * r / (r - 2) := div_pos (by positivity) hden
  have hθ : 0 < r / 2 - 1 := by linarith
  have hθ1 : r / 2 - 1 ≤ 1 := by linarith
  have htr : Real.HolderTriple r (2 * r / (r - 2)) 2 := by
    refine ⟨?_, hrpos, hqpos⟩
    field_simp
    ring
  have : ENNReal.HolderTriple (ENNReal.ofReal r)
      (ENNReal.ofReal (2 * r / (r - 2))) 2 := by
    simpa using htr.ennrealOfReal
  have hid : ENNReal.ofReal (2 * r / (r - 2)) *
      ENNReal.ofReal (r / 2 - 1) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul hqpos.le]
    congr 1
    field_simp
  have hi := bounded_interpolation (f := g) (ENNReal.ofReal (2 * r / (r - 2)))
    hθ hθ1 hB hb
  rw [hid, show 1 - (r / 2 - 1) = 2 - r / 2 by ring] at hi
  exact (product_holder (p := ENNReal.ofReal r)
    (q := ENNReal.ofReal (2 * r / (r - 2))) hf hg).trans (mul_le_mul' le_rfl hi)

/-- If [r exceeds two](hyp:hr) and [is at most four](hyp:hr4), [Bf and Bg are nonnegative](hyp:hBf,hBg), [f and g are almost-everywhere strongly measurable](hyp:hf,hg), and [the absolute values of f and g are bounded almost everywhere by Bf and Bg respectively](hyp:hbf,hbg), then [the L² seminorm of fg is at most the smaller of ‖f‖ᵣ Bg^(2 − r/2) ‖g‖ᵣ^(r/2 − 1) and ‖g‖ᵣ Bf^(2 − r/2) ‖f‖ᵣ^(r/2 − 1)](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
theorem product_l2_two_caps_of_two_lt {r Bf Bg : ℝ}
    (hr : 2 < r) (hr4 : r ≤ 4) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hbf : ∀ᵐ x ∂μ, ‖f x‖ ≤ Bf) (hbg : ∀ᵐ x ∂μ, ‖g x‖ ≤ Bg) :
    eLpNorm (fun x => f x * g x) 2 μ ≤
      min (eLpNorm f (ENNReal.ofReal r) μ *
        (ENNReal.ofReal (Bg ^ (2 - r / 2)) *
          eLpNorm g (ENNReal.ofReal r) μ ^ (r / 2 - 1)))
        (eLpNorm g (ENNReal.ofReal r) μ *
          (ENNReal.ofReal (Bf ^ (2 - r / 2)) *
            eLpNorm f (ENNReal.ofReal r) μ ^ (r / 2 - 1))) := by
  have hrev := product_l2_cap_of_two_lt hr hr4 hBf hg hf hbf
  rw [show (fun x => g x * f x) = (fun x => f x * g x) from
    funext fun _ => mul_comm _ _] at hrev
  exact le_min (product_l2_cap_of_two_lt hr hr4 hBg hf hg hbg) hrev

end Papers.CateLrNov22.Prior

