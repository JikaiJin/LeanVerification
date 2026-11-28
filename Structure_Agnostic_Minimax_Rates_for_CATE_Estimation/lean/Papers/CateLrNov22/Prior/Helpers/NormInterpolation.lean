module
public import Papers.CateLrNov22.Prior.Helpers.Rates
public import Papers.CateLrNov22.Prior.Helpers.Representatives
public import Papers.CateLrNov22.Prior.Helpers.FourierInterpolation

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
/-- For [a real function h](hyp:h), if [q is positive](hyp:hq) and
[h has finite population Lq norm](hyp:hm), then [the q-th power of that norm
equals the integral of the q-th power of the absolute value of h](goal). -/
lemma populationNorm_rpow_moment {X : Type*} [MeasurableSpace X]
    (PX : Measure X) (h : X → ℝ) (q : ℝ) (hq : 0 < q)
    (hm : MemLp h (ENNReal.ofReal q) PX) :
    populationNorm PX (ENNReal.ofReal q) h ^ q = ∫ x, |h x| ^ q ∂PX := by
  unfold populationNorm
  rw [hm.eLpNorm_eq_integral_rpow_norm (by positivity) (by finiteness),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hq.le]
  simpa only [Real.norm_eq_abs] using
    Real.rpow_inv_rpow (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (h x)) q)) hq.ne'

/-- For [a real function h](hyp:h) that is [measurable](hyp:hh) and
[essentially bounded](hyp:hfinite) under a probability law, if
[ϑ is at least one](hyp:h1) and [at most two](hyp:h2), then
[its population Lϑ norm lies between $(\|h\|_2^2/\|h\|_\infty^{2-ϑ})^{1/ϑ}$
and $\|h\|_1^{(2-ϑ)/ϑ}\|h\|_2^{2(ϑ-1)/ϑ}$](goal). -/
lemma lt_sandwich_bound {X : Type*} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
    (h : X → ℝ) (hh : Measurable h) (hfinite : eLpNorm h ⊤ PX < ⊤)
    (vartheta : ℝ) (h1 : 1 ≤ vartheta) (h2 : vartheta ≤ 2) : ltSandwichInequalities PX h vartheta h1 h2 := by
  have ht : 0 < vartheta := by linarith
  have hm (q : ℝ≥0∞) : MemLp h q PX :=
    (show MemLp h ⊤ PX from ⟨hh.aestronglyMeasurable, hfinite⟩).mono_exponent le_top
  have hmoment (q : ℝ) (hq : 0 < q) :=
    populationNorm_rpow_moment PX h q hq (hm _)
  have hmoment1 : populationNorm PX 1 h = ∫ x, |h x| ∂PX := by
    simpa using hmoment 1 (by norm_num)
  have hmoment2 : populationNorm PX 2 h ^ 2 = ∫ x, |h x| ^ 2 ∂PX := by
    simpa only [ENNReal.ofReal_ofNat, Real.rpow_two] using hmoment 2 (by norm_num)
  have hmomentt := hmoment vartheta ht
  have hint (q : ℝ) (hq : 0 < q) : Integrable (fun x => |h x| ^ q) PX := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
      (hm (ENNReal.ofReal q)).integrable_norm_rpow (by positivity) (by finiteness)
  have hcap : ∀ᵐ x ∂PX, |h x| ≤ populationNorm PX ⊤ h := by
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := PX)] with x hx
    simpa [populationNorm, eLpNorm_exponent_top] using
      ENNReal.toReal_mono hfinite.ne hx
  have hnonneg (q : ℝ≥0∞) : 0 ≤ populationNorm PX q h := ENNReal.toReal_nonneg
  have hN1 := hnonneg 1
  have hN2 := hnonneg 2
  have hNt := hnonneg (ENNReal.ofReal vartheta)
  have hNi := hnonneg ⊤
  have hlow : populationNorm PX 2 h ^ 2 ≤
      populationNorm PX ⊤ h ^ (2-vartheta) *
        populationNorm PX (ENNReal.ofReal vartheta) h ^ vartheta := by
    rw [hmoment2, hmomentt, ← integral_const_mul]
    apply integral_mono_ae (by simpa only [Real.rpow_two] using hint 2 (by norm_num))
      ((hint vartheta ht).const_mul _)
    filter_upwards [hcap] with x hx
    calc
      |h x|^2 = |h x|^(2-vartheta) * |h x|^vartheta := by
        rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) ht.le]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) hx (by linarith))
        (Real.rpow_nonneg (abs_nonneg _) _)
  have hupper : populationNorm PX (ENNReal.ofReal vartheta) h ^ vartheta ≤
      populationNorm PX 1 h ^ (2-vartheta) * populationNorm PX 2 h ^ (2*(vartheta-1)) := by
    have hi := integral_geometric_mean_le
      (by simpa using hint 1 (by norm_num))
      (by simpa only [Real.rpow_two] using hint 2 (by norm_num))
      (fun x => abs_nonneg (h x)) (fun x => sq_nonneg |h x|)
      (t := vartheta-1) (by linarith) (by linarith)
    have heq (x : X) : |h x|^(1-(vartheta-1)) * (|h x|^2)^(vartheta-1) =
        |h x|^vartheta := by
      rw [← Real.rpow_natCast_mul (abs_nonneg _),
        ← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by positivity)]
      congr 1
      ring
    simp_rw [heq] at hi
    rw [← hmomentt, ← hmoment1, ← hmoment2] at hi
    simpa only [show 1-(vartheta-1) = 2-vartheta by ring,
      ← Real.rpow_natCast_mul (hnonneg 2), Nat.cast_ofNat] using hi
  constructor
  · have hdiv : populationNorm PX 2 h ^ 2 / populationNorm PX ⊤ h ^ (2-vartheta) ≤
        populationNorm PX (ENNReal.ofReal vartheta) h ^ vartheta := by
      by_cases hz : populationNorm PX ⊤ h ^ (2-vartheta) = 0
      · rw [hz, div_zero]
        positivity
      · exact (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr
          (by simpa only [mul_comm] using hlow)
    calc
      _ ≤ (populationNorm PX (ENNReal.ofReal vartheta) h ^ vartheta)^(1/vartheta) :=
        Real.rpow_le_rpow (by positivity) hdiv (by positivity)
      _ = _ := by rw [one_div, Real.rpow_rpow_inv (hnonneg _) ht.ne']
  · calc
      _ = (populationNorm PX (ENNReal.ofReal vartheta) h ^ vartheta)^(1/vartheta) := by
        rw [one_div, Real.rpow_rpow_inv (hnonneg _) ht.ne']
      _ ≤ (populationNorm PX 1 h ^ (2-vartheta) *
          populationNorm PX 2 h ^ (2*(vartheta-1)))^(1/vartheta) :=
        Real.rpow_le_rpow (by positivity) hupper (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (hnonneg _), ← Real.rpow_mul (hnonneg _)]
        congr 1 <;> congr 1 <;> ring
/-- For [a real function h](hyp:h) that is [measurable](hyp:hh) and
[essentially bounded](hyp:hfinite) under a probability law, with
[an exponent r](hyp:r) [at least two](hyp:hr) and [strictly positive L(r/2) norm](hyp:hnonzero),
[the squared Lr norm of the square root of its absolute value equals its L(r/2)
norm, and twice the pointwise product of the two square-root factors equals
$eg\,em\,h/(2\|h\|_{r/2})$](goal). -/
lemma sqrt_factorization_identities {X : Type*} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
    (h : X → ℝ) (hh : Measurable h) (hfinite : eLpNorm h ⊤ PX < ⊤)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (hnonzero : 0 < eLpNorm h (r/2) PX) (eg em : ℝ) :
    populationNorm PX r (fun x => Real.sqrt |h x|)^2 = populationNorm PX (r/2) h ∧
    ∀ x, 2*(sqrt_factorization r eg em PX h hr hh hfinite hnonzero).1 x*(sqrt_factorization r eg em PX h hr hh hfinite hnonzero).2 x =
      eg*em/(2*populationNorm PX (r/2) h)*h x := by
  have hnorm : eLpNorm (fun x => Real.sqrt |h x|) r PX =
      eLpNorm h (r/2) PX ^ (1/2 : ℝ) := by
    simpa only [Real.sqrt_eq_rpow, Real.norm_eq_abs, ENNReal.ofReal_div_of_pos
      (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      div_eq_mul_inv, one_mul] using
      (eLpNorm_norm_rpow (μ := PX) (p := r) h (by norm_num : (0 : ℝ) < 1/2))
  have hsquare : populationNorm PX r (fun x => Real.sqrt |h x|)^2 =
      populationNorm PX (r/2) h := by
    unfold populationNorm
    rw [hnorm, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt ENNReal.toReal_nonneg]
  refine ⟨hsquare, ?_⟩
  intro x
  dsimp only [sqrt_factorization]
  calc
    _ = eg*em/(2*populationNorm PX r (fun x => Real.sqrt |h x|)^2) *
        (Real.sign (h x) * (Real.sqrt |h x|)^2) := by ring
    _ = _ := by rw [hsquare, Real.sq_sqrt (abs_nonneg _), show Real.sign (h x) * |h x| = h x from by
      rcases lt_trichotomy (h x) 0 with hn | hz | hp
      · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
      · simp [hz]
      · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]]

end Papers.CateLrNov22.Prior
