module
public import Papers.CateLrNov22.Prior.Helpers.UpperProductBounds
public import Papers.CateLrNov22.Prior.Helpers.Representatives
public import Papers.CateLrNov22.Prior.Helpers.ObservationConsequences
public import Papers.CateLrNov22.Prior.Helpers.Rates
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Bounds on the actual nuisance interaction integrals in the RKHS upper proof.
All real bounds are obtained from finite extended norm bounds. -/

public section

set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {u v f : Ω → ℝ}

/-- If [B is nonnegative](hyp:hB) and [the L¹ seminorm of f is at most B](hyp:h), then [the absolute value of the integral of f is at most B](goal). -/
lemma abs_integral_of_normBound_one {B : ℝ} (hB : 0 ≤ B)
    (h : normBound μ 1 f B) : |∫ x, f x ∂μ| ≤ B := by
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  calc
    ENNReal.ofReal |∫ x, f x ∂μ| = ‖∫ x, f x ∂μ‖ₑ :=
      by rw [Real.enorm_eq_ofReal_abs]
    _ ≤ eLpNorm f 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm]
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ ENNReal.ofReal B := h

/-- For Hölder-compatible exponents p, q and s, if [u and v are almost-everywhere strongly measurable](hyp:hu,hv), [A and B are nonnegative](hyp:hA,hB), [the Lᵖ seminorm of u is at most A](hyp:hU) and [the Lᑫ seminorm of v is at most B](hyp:hV), then [the Lˢ seminorm of uv is at most AB](goal). -/
lemma normBound_product {p q s : ℝ≥0∞} [ENNReal.HolderTriple p q s]
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU : normBound μ p u A) (hV : normBound μ q v B) :
    normBound μ s (fun x => u x*v x) (A*B) := by
  exact (product_holder hu hv).trans (by
    rw [ENNReal.ofReal_mul hA]
    exact mul_le_mul' hU hV)

/-- If [u, v and f are almost-everywhere strongly measurable](hyp:hu,hv,hf), [B and t are nonnegative](hyp:hB,ht), [the L² seminorm of uv is at most B](hyp:hUV) and [the L² seminorm of f is at most t](hyp:hF), then [the absolute integral of uvf is at most Bt](goal). -/
lemma interaction_of_product_l2
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hf : AEStronglyMeasurable f μ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hUV : normBound μ 2 (fun x => u x*v x) B)
    (hF : normBound μ 2 f t) :
    |∫ x, u x*v x*f x ∂μ| ≤ B*t := by
  exact abs_integral_of_normBound_one (mul_nonneg hB ht)
    (normBound_product (hu.mul hv) hf hB ht hUV hF)

/-- If [u, v and f are almost-everywhere strongly measurable](hyp:hu,hv,hf), [A, B, U, V and t are nonnegative](hyp:hA,hB,hU,hV,ht), [u has L² seminorm at most A](hyp:hUr), [v has L² seminorm at most B](hyp:hVr), [u has essential supremum at most U](hyp:hUt), [v has essential supremum at most V](hyp:hVt) and [f has L² seminorm at most t](hyp:hF), then [the absolute integral of uvf is at most min(AV, UB)t](goal). -/
lemma interaction_l2_two_caps
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hf : AEStronglyMeasurable f μ) {A B U V t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : 0 ≤ V) (ht : 0 ≤ t)
    (hUr : normBound μ 2 u A) (hVr : normBound μ 2 v B)
    (hUt : normBound μ ⊤ u U) (hVt : normBound μ ⊤ v V)
    (hF : normBound μ 2 f t) :
    |∫ x, u x*v x*f x ∂μ| ≤ min (A*V) (U*B)*t := by
  have hprod : normBound μ 2 (fun x => u x*v x) (min (A*V) (U*B)) := by
    exact le_min
      (normBound_product hu hv hA hV hUr hVt)
      (normBound_product hu hv hU hB hUt hVr) |>.trans_eq
        (ENNReal.ofReal_min (A*V) (U*B)).symm
  exact interaction_of_product_l2 hu hv hf
    (le_min (mul_nonneg hA hV) (mul_nonneg hU hB)) ht hprod hF

/-- Under a probability measure, if [r is at least four](hyp:hr), [u, v and f are almost-everywhere strongly measurable](hyp:hu,hv,hf), [A, B and t are nonnegative](hyp:hA,hB,ht), [the Lʳ seminorm of u is at most A](hyp:hU), [the Lʳ seminorm of v is at most B](hyp:hV) and [the L² seminorm of f is at most t](hyp:hF), then [the absolute integral of uvf is at most ABt](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma interaction_of_four_le [IsProbabilityMeasure μ] {r : ℝ≥0∞}
    (hr : 4 ≤ r) (hu : AEStronglyMeasurable u μ)
    (hv : AEStronglyMeasurable v μ) (hf : AEStronglyMeasurable f μ)
    {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hU : normBound μ r u A) (hV : normBound μ r v B)
    (hF : normBound μ 2 f t) :
    |∫ x, u x*v x*f x ∂μ| ≤ A*B*t := by
  apply interaction_of_product_l2 hu hv hf (mul_nonneg hA hB) ht _ hF
  exact (product_l2_of_four_le hr hu hv).trans (by
    rw [ENNReal.ofReal_mul hA]
    exact mul_le_mul' hU hV)

/-- If [B is nonnegative](hyp:hB) and [the essential supremum of the absolute value of f is at most B](hyp:h), then [the absolute value of f is at most B almost everywhere](goal). -/
lemma normBound_ae_norm_le {B : ℝ} (hB : 0 ≤ B)
    (h : normBound μ ⊤ f B) : ∀ᵐ x ∂μ, ‖f x‖ ≤ B := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [Real.norm_eq_abs, ← Real.enorm_eq_ofReal_abs]
  exact hx.trans h

/-- For [any extended nonnegative exponent q](hyp:q), if [θ is positive](hyp:hθ), [θ is at most one](hyp:hθ1), [B and t are nonnegative](hyp:hB,ht), [f has essential supremum at most B](hyp:hcap) and [seminorm at exponent qθ at most t](hyp:hF), then [f has Lᑫ seminorm at most B^(1 − θ)t^θ](goal). -/
lemma normBound_interpolation (q : ℝ≥0∞) {θ B t : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hcap : normBound μ ⊤ f B)
    (hF : normBound μ (q * ENNReal.ofReal θ) f t) :
    normBound μ q f (B^(1-θ)*t^θ) := by
  have h := bounded_interpolation q hθ hθ1 hB (normBound_ae_norm_le hB hcap)
  refine h.trans ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hB _),
    ← ENNReal.ofReal_rpow_of_nonneg ht hθ.le]
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hF hθ.le)

/-- If [r exceeds two](hyp:hr) and [is at most four](hyp:hr4), [u, v and f are almost-everywhere strongly measurable](hyp:hu,hv,hf), [A, B, U, V and t are nonnegative](hyp:hA,hB,hU,hV,ht), [u has Lʳ seminorm at most A](hyp:hUr), [v has Lʳ seminorm at most B](hyp:hVr), [u has essential supremum at most U](hyp:hUt), [v has essential supremum at most V](hyp:hVt) and [f has L² seminorm at most t](hyp:hF), then [the absolute integral of uvf is at most the smaller of AV^(2 − r/2)B^(r/2 − 1) and BU^(2 − r/2)A^(r/2 − 1), multiplied by t](goal). -/
lemma interaction_two_caps_of_two_lt {r A B U V t : ℝ}
    (hr : 2 < r) (hr4 : r ≤ 4)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hf : AEStronglyMeasurable f μ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : 0 ≤ V) (ht : 0 ≤ t)
    (hUr : normBound μ (ENNReal.ofReal r) u A)
    (hVr : normBound μ (ENNReal.ofReal r) v B)
    (hUt : normBound μ ⊤ u U) (hVt : normBound μ ⊤ v V)
    (hF : normBound μ 2 f t) :
    |∫ x, u x*v x*f x ∂μ| ≤
      min (A*(V^(2-r/2)*B^(r/2-1))) (B*(U^(2-r/2)*A^(r/2-1)))*t := by
  have hβ : 0 ≤ r/2-1 := by linarith
  have hγ : 0 ≤ 2-r/2 := by linarith
  have hleft : eLpNorm (fun x => u x*v x) 2 μ ≤
      ENNReal.ofReal (A*(V^(2-r/2)*B^(r/2-1))) := by
    apply (product_l2_cap_of_two_lt hr hr4 hV hu hv
      (normBound_ae_norm_le hV hVt)).trans
    rw [ENNReal.ofReal_mul hA,
      ENNReal.ofReal_mul (Real.rpow_nonneg hV _),
      ← ENNReal.ofReal_rpow_of_nonneg hB hβ]
    exact mul_le_mul' hUr (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hVr hβ))
  have hright : eLpNorm (fun x => u x*v x) 2 μ ≤
      ENNReal.ofReal (B*(U^(2-r/2)*A^(r/2-1))) := by
    have h := product_l2_cap_of_two_lt hr hr4 hU hv hu
      (normBound_ae_norm_le hU hUt)
    simp only [mul_comm (v _) (u _)] at h
    apply h.trans
    rw [ENNReal.ofReal_mul hB,
      ENNReal.ofReal_mul (Real.rpow_nonneg hU _),
      ← ENNReal.ofReal_rpow_of_nonneg hA hβ]
    exact mul_le_mul' hVr (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hUr hβ))
  apply interaction_of_product_l2 hu hv hf
    (le_min (by positivity) (by positivity)) ht _ hF
  exact (le_min hleft hright).trans_eq (ENNReal.ofReal_min _ _).symm

/-- If [r is at least two](hyp:hr) and [at most four](hyp:hr4), [K, eg, em and t are nonnegative](hyp:hK,heg,hem,ht), [u, v and f are almost-everywhere strongly measurable](hyp:hu,hv,hf), [u has Lʳ seminorm at most K em](hyp:hUr), [v has Lʳ seminorm at most K eg](hyp:hVr), [u and v have essential suprema at most K](hyp:hUt,hVt), and [f has L² seminorm at most t](hyp:hF), then [the absolute integral of uvf is at most K² min(eg, em) max(eg, em)^(r/2 − 1)t](goal). -/
lemma interaction_common_cap {r K eg em t : ℝ}
    (hr : 2 ≤ r) (hr4 : r ≤ 4) (hK : 0 ≤ K)
    (heg : 0 ≤ eg) (hem : 0 ≤ em) (ht : 0 ≤ t)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hf : AEStronglyMeasurable f μ)
    (hUr : normBound μ (ENNReal.ofReal r) u (K*em))
    (hVr : normBound μ (ENNReal.ofReal r) v (K*eg))
    (hUt : normBound μ ⊤ u K) (hVt : normBound μ ⊤ v K)
    (hF : normBound μ 2 f t) :
    |∫ x, u x*v x*f x ∂μ| ≤ K^2*(min eg em*(max eg em)^(r/2-1))*t := by
  by_cases hr2 : r = 2
  · subst r
    have hh := interaction_l2_two_caps hu hv hf
      (mul_nonneg hK hem) (mul_nonneg hK heg) hK hK ht
      (by simpa using hUr) (by simpa using hVr) hUt hVt hF
    have heq : min (K*em*K) (K*(K*eg)) = K^2*min eg em := by
      rw [show K*em*K = K^2*em by ring, show K*(K*eg) = K^2*eg by ring]
      rcases le_total eg em with h | h
      · rw [min_eq_left h, min_eq_right (mul_le_mul_of_nonneg_left h (sq_nonneg K))]
      · rw [min_eq_right h, min_eq_left (mul_le_mul_of_nonneg_left h (sq_nonneg K))]
    simpa only [heq, div_self (by norm_num : (2 : ℝ) ≠ 0), sub_self,
      Real.rpow_zero, mul_one] using hh
  have hrpos : 2 < r := lt_of_le_of_ne hr (Ne.symm hr2)
  have hβ : 0 ≤ r/2-1 := by linarith
  have hγ : 0 ≤ 2-r/2 := by linarith
  have hsimp (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (K*a)*(K^(2-r/2)*(K*b)^(r/2-1)) = K^2*(a*b^(r/2-1)) := by
    rw [Real.mul_rpow hK hb]
    calc
      _ = (K*(K^(2-r/2)*K^(r/2-1)))*(a*b^(r/2-1)) := by ring
      _ = K^2*(a*b^(r/2-1)) := by
        rw [← Real.rpow_add_of_nonneg hK hγ hβ]
        rw [show 2-r/2+(r/2-1) = (1 : ℝ) by ring, Real.rpow_one]
        ring
  have hh := interaction_two_caps_of_two_lt hrpos hr4 hu hv hf
    (mul_nonneg hK hem) (mul_nonneg hK heg) hK hK ht hUr hVr hUt hVt hF
  rw [hsimp em eg hem heg, hsimp eg em heg hem] at hh
  rcases le_total eg em with he | he
  · rw [min_eq_left he, max_eq_right he]
    exact hh.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht)
  · rw [min_eq_right he, max_eq_left he]
    exact hh.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht)

/-- For exponents satisfying the two Hölder relations, if [u, v and f are almost-everywhere strongly measurable](hyp:hu,hv,hf), [A, B and F are nonnegative](hyp:hA,hB,hF), [u has Lᵖ seminorm at most A](hyp:hU), [v has Lᵖ seminorm at most B](hyp:hV) and [f has Lᑫ seminorm at most F](hyp:hFnorm), then [the absolute integral of uvf is at most ABF](goal). -/
lemma interaction_holder_three {p q s : ℝ≥0∞}
    [ENNReal.HolderTriple p p s] [ENNReal.HolderTriple s q 1]
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hf : AEStronglyMeasurable f μ) {A B F : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hU : normBound μ p u A) (hV : normBound μ p v B)
    (hFnorm : normBound μ q f F) :
    |∫ x, u x*v x*f x ∂μ| ≤ A*B*F := by
  exact abs_integral_of_normBound_one (mul_nonneg (mul_nonneg hA hB) hF)
    (normBound_product (p := s) (q := q) (hu.mul hv) hf (mul_nonneg hA hB) hF
      (normBound_product (s := s) hu hv hA hB hU hV) hFnorm)

/-- If [r is at least two](hyp:hr) and [at most four](hyp:hr4), [K, eg, em, B and t are nonnegative](hyp:hK,heg,hem,hB,ht), [u, v and f are almost-everywhere strongly measurable](hyp:hu,hv,hf), [u has Lʳ seminorm at most K em](hyp:hUr), [v has Lʳ seminorm at most K eg](hyp:hVr), [f has essential supremum at most B](hyp:hFtop) and [L² seminorm at most t](hyp:hF), then [the absolute integral of uvf is at most K² eg em B^(4/r − 1)t^(1 − (4/r − 1))](goal). -/
lemma interaction_interpolation {r K eg em B t : ℝ}
    (hr : 2 ≤ r) (hr4 : r ≤ 4) (hK : 0 ≤ K)
    (heg : 0 ≤ eg) (hem : 0 ≤ em) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hf : AEStronglyMeasurable f μ)
    (hUr : normBound μ (ENNReal.ofReal r) u (K*em))
    (hVr : normBound μ (ENNReal.ofReal r) v (K*eg))
    (hFtop : normBound μ ⊤ f B) (hF : normBound μ 2 f t) :
    |∫ x, u x*v x*f x ∂μ| ≤ K^2*(eg*em)*B^(4/r-1)*t^(1-(4/r-1)) := by
  by_cases hr2 : r = 2
  · subst r
    have hh := interaction_holder_three (p := 2) (q := ⊤) (s := 1) hu hv hf
      (mul_nonneg hK hem) (mul_nonneg hK heg) hB
      (by simpa using hUr) (by simpa using hVr) hFtop
    norm_num only [show (4 : ℝ)/2-1 = 1 by norm_num, sub_self,
      Real.rpow_zero, Real.rpow_one, mul_one]
    convert hh using 1 <;> ring
  have hrpos : 2 < r := lt_of_le_of_ne hr (Ne.symm hr2)
  have hr0 : 0 < r := by linarith
  have hd : 0 < r-2 := by linarith
  have hq0 : 0 < r/(r-2) := div_pos hr0 hd
  have hθ : 0 < 2-4/r := by
    have := (div_lt_iff₀ hr0).2 (show 4 < 2*r by linarith)
    linarith
  have hθ1 : 2-4/r ≤ 1 := by
    have := (le_div_iff₀ hr0).2 (show (1 : ℝ)*r ≤ 4 by simpa using hr4)
    linarith
  have hpp : Real.HolderTriple r r (r/2) := by
    refine ⟨?_,hr0,hr0⟩
    field_simp
    ring
  have hpq : Real.HolderTriple (r/2) (r/(r-2)) 1 := by
    refine ⟨?_,by positivity,hq0⟩
    field_simp
    ring
  let : ENNReal.HolderTriple (ENNReal.ofReal r) (ENNReal.ofReal r)
      (ENNReal.ofReal (r/2)) := hpp.ennrealOfReal
  let : ENNReal.HolderTriple (ENNReal.ofReal (r/2))
      (ENNReal.ofReal (r/(r-2))) 1 := by simpa using hpq.ennrealOfReal
  have hid : ENNReal.ofReal (r/(r-2))*ENNReal.ofReal (2-4/r) = 2 := by
    rw [← ENNReal.ofReal_mul hq0.le]
    have heq : r/(r-2)*(2-4/r) = 2 := by field_simp; ring
    rw [heq]
    norm_num
  have hnorm := normBound_interpolation (f := f) (ENNReal.ofReal (r/(r-2)))
    hθ hθ1 hB ht hFtop (by rwa [hid])
  have hh := interaction_holder_three (p := ENNReal.ofReal r)
    (q := ENNReal.ofReal (r/(r-2))) (s := ENNReal.ofReal (r/2)) hu hv hf
    (mul_nonneg hK hem) (mul_nonneg hK heg) (by positivity) hUr hVr hnorm
  have hα : 1-(2-4/r) = 4/r-1 := by ring
  have hα' : 2-4/r = 1-(4/r-1) := by ring
  rw [hα, hα'] at hh
  convert hh using 1 <;> ring

/-- For [an extended nonnegative exponent r](hyp:r) that [is at least two](hyp:hr), [its truncated exponent lies between two and four, and this finite exponent is no larger than r](goal). -/
lemma truncatedExponent_bounds (r : ℝ≥0∞) (hr : 2 ≤ r) :
    2 ≤ truncatedExponent r ∧ truncatedExponent r ≤ 4 ∧
      ENNReal.ofReal (truncatedExponent r) ≤ r := by
  unfold truncatedExponent
  by_cases ht : r = ⊤
  · norm_num [ht]
  · rw [if_neg ht]
    have hr' : (2 : ℝ) ≤ r.toReal := by
      simpa using ENNReal.toReal_mono ht hr
    refine ⟨le_min hr' (by norm_num), min_le_right _ _, ?_⟩
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq
      (ENNReal.ofReal_toReal ht)

/-- For [an observation system S](hyp:S), [a covariate function f](hyp:f) that [is measurable](hyp:hf), and [any extended nonnegative exponent p](hyp:p), [the Lᵖ seminorm of f under the joint treatment–covariate law equals its Lᵖ seminorm under the covariate law](goal). -/
lemma eLpNorm_treatmentDesignLaw_snd {P : Causalean.PO.POSystem}
    {X : Type*} [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    (f : X → ℝ) (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (fun dx : Bool × X => f dx.2) p (treatmentDesignLaw S) =
      eLpNorm f p (designLaw S) := by
  have hDX : Measurable (fun w => (observedD S w, observedX S w)) := by
    fun_prop [observedD, observedX]
  have hmap : (treatmentDesignLaw S).map Prod.snd = designLaw S := by
    rw [treatmentDesignLaw, Measure.map_map measurable_snd hDX]
    rfl
  rw [← hmap, eLpNorm_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable]
  rfl

/-- For [an observation system S](hyp:S) and [a square-integrable covariate function f](hyp:f), [the L² seminorm of f viewed as a function of treatment and covariates is bounded by its L² norm under the covariate law](goal). -/
lemma normBound_treatmentDesignLaw_L2 {P : Causalean.PO.POSystem}
    {X : Type*} [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    (f : Papers.CateLrNov22.Prior.L2 (designLaw S)) :
    normBound (treatmentDesignLaw S) 2 (fun dx : Bool × X => f dx.2) ‖f‖ := by
  unfold normBound
  rw [eLpNorm_treatmentDesignLaw_snd S f (Lp.stronglyMeasurable f).measurable 2,
    ← Lp.enorm_def, ← ofReal_norm]

/-- For [any extended nonnegative exponent r](hyp:r), [overlap constant co](hyp:co) and [outcome bound MY](hyp:MY), [there is a positive constant K that is at least co⁻², 2 raised to the reciprocal of the truncated exponent, 1/co and MY](goal). -/
lemma upper_interaction_constant (r : ℝ≥0∞) (co MY : ℝ) :
    ∃ K : ℝ, 0 < K ∧ co^(-2 : ℤ) ≤ K ∧
      (2 : ℝ)^(1/truncatedExponent r) ≤ K ∧ 1/co ≤ K ∧ MY ≤ K := by
  let K := max 1 (max (co^(-2 : ℤ))
    (max ((2 : ℝ)^(1/truncatedExponent r)) (max (1/co) MY)))
  have h1 : 1 ≤ K := le_max_left _ _
  refine ⟨K, zero_lt_one.trans_le h1, ?_, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

/-- For [an observation system S](hyp:S), [folds](hyp:fold), [fold-specific propensity estimators](hyp:rawM) that [are measurable](hyp:hprop), [clipping level co](hyp:co), [a sample](hyp:sample) and [fold k](hyp:k), [the difference between the induced weight from the clipped propensity estimator and the true weight is jointly measurable in treatment and covariates](goal). -/
@[fun_prop] lemma cross_fitting_weight_error_measurable {P : Causalean.PO.POSystem}
    {X : Type*} [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (rawM : FoldPropensity (X := X) fold) (hprop : ∀ k, Measurable (rawM k))
    (co : ℝ) (sample : Sample X n) (k : Fin L) :
    Measurable (fun dx : Bool × X =>
      inducedWeight (clippedPropensity fold rawM co sample k) dx.1 dx.2-
        trueWeight S dx.1 dx.2) := by
  have hMm : Measurable (clippedPropensity fold rawM co sample k) := by
    change Measurable (fun x => min (max (rawM k ((fun i => sample i.1), x)) co) (1-co))
    fun_prop
  have hPm : Measurable (propensity S) := S.2.2.1
  apply measurable_from_prod_countable_right
  intro b
  cases b <;> dsimp [inducedWeight, trueWeight] <;> fun_prop

/-- For [an observation system S](hyp:S), [folds](hyp:fold), [fold-specific regression estimators](hyp:rawG) that [are measurable](hyp:hreg), [lower](hyp:Ymin) and [upper](hyp:Ymax) clipping endpoints, [a sample](hyp:sample) and [fold k](hyp:k), [the difference between the clipped regression estimator and the outcome regression is jointly measurable in treatment and covariates](goal). -/
@[fun_prop] lemma cross_fitting_regression_error_measurable {P : Causalean.PO.POSystem}
    {X : Type*} [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (hreg : ∀ k, Measurable (rawG k))
    (Ymin Ymax : ℝ) (sample : Sample X n) (k : Fin L) :
    Measurable (fun dx : Bool × X =>
      clippedRegression fold rawG Ymin Ymax sample k dx.1 dx.2-outcomeRegression S dx.1 dx.2) := by
  have hGm (b : Bool) : Measurable (clippedRegression fold rawG Ymin Ymax sample k b) := by
    change Measurable (fun x => min (max (rawG k ((fun i => sample i.1), (b,x))) Ymin) Ymax)
    fun_prop
  have hQm (b : Bool) : Measurable (outcomeRegression S b) := S.2.1 b
  apply measurable_from_prod_countable_right
  intro b
  change Measurable (fun x => clippedRegression fold rawG Ymin Ymax sample k b x-
    outcomeRegression S b x)
  fun_prop

/-- For [an observation system S](hyp:S), [an exponent r](hyp:r) with [r at least two](hyp:hr), [a clipping level co](hyp:co), [outcome endpoints Ymin and Ymax](hyp:Ymin,Ymax), [an interval length MY](hyp:MY), and [a common constant K](hyp:K), suppose [K is nonnegative](hyp:hK), [K is at least co⁻²](hyp:hKA), [K is at least 2 raised to the reciprocal of the truncated exponent](hyp:hKB), [K is at least 1/co](hyp:hKU), [K is at least MY](hyp:hKV), [overlap holds at co](hyp:hoverlap), and [the outcome lies almost surely in the ordered interval with endpoints Ymin and Ymax and length MY](hyp:houtcome). For [folds](hyp:fold), [regression estimators](hyp:rawG), [propensity estimators](hyp:rawM), [measurable regression estimators in every fold](hyp:hreg), [measurable propensity estimators in every fold](hyp:hprop), [radii eg and em](hyp:eg,em) with [both radii nonnegative](hyp:hradii), [a failure bound deltaNuis](hyp:deltaNuis), and [an event E](hyp:E) such that [E is measurable, deltaNuis lies between zero and one, E has sampling probability at least 1 − deltaNuis, and every sample in E satisfies the clipped Lʳ regression and propensity error bounds eg and em in all folds and arms](hyp:hnuis), [a sample](hyp:sample) with [membership in E](hyp:hsample) and [fold k](hyp:k) have [weight and regression errors with truncated-exponent seminorms at most K em and K eg respectively and essential suprema both at most K under the joint treatment–covariate law](goal). -/
lemma cross_fitting_common_bounds {P : Causalean.PO.POSystem}
    {X : Type*} [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    (r : ℝ≥0∞) (hr : 2 ≤ r) (co Ymin Ymax MY K : ℝ)
    (hK : 0 ≤ K) (hKA : co^(-2 : ℤ) ≤ K)
    (hKB : (2 : ℝ)^(1/truncatedExponent r) ≤ K)
    (hKU : 1/co ≤ K) (hKV : MY ≤ K)
    (hoverlap : overlapAt S co) (houtcome : intervalOutcome S Ymin Ymax MY)
    {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (hreg : ∀ k, Measurable (rawG k)) (hprop : ∀ k, Measurable (rawM k))
    (eg em deltaNuis : ℝ) (E : Set (Sample X n))
    (hradii : assumption_nuisance_error_3 eg em)
    (hnuis : assumption_nuisance_error_2 S r (clippedRegression fold rawG Ymin Ymax)
      (clippedPropensity fold rawM co) eg em deltaNuis E)
    (sample : Sample X n) (hsample : sample ∈ E) (k : Fin L)
    : let err := crossFittingErrorValues S fold rawG rawM co Ymin Ymax sample
      normBound (treatmentDesignLaw S) (ENNReal.ofReal (truncatedExponent r))
        (fun dx => err.2.2 k dx.1 dx.2) (K*em) ∧
      normBound (treatmentDesignLaw S) (ENNReal.ofReal (truncatedExponent r))
        (fun dx => err.2.1 k dx.1 dx.2) (K*eg) ∧
      normBound (treatmentDesignLaw S) ⊤ (fun dx => err.2.2 k dx.1 dx.2) K ∧
      normBound (treatmentDesignLaw S) ⊤ (fun dx => err.2.1 k dx.1 dx.2) K := by
  have hb := truncatedExponent_bounds r hr
  let a := fun dx : Bool × X => inducedWeight (clippedPropensity fold rawM co sample k)
    dx.1 dx.2-trueWeight S dx.1 dx.2
  let g := fun dx : Bool × X => clippedRegression fold rawG Ymin Ymax sample k dx.1 dx.2-
    outcomeRegression S dx.1 dx.2
  obtain ⟨hA,hB,hU,hV⟩ := cross_fitting_norms S fold rawG rawM co Ymin Ymax MY
    hoverlap houtcome r eg em deltaNuis E hreg hprop (by exact le_trans (by norm_num) hr)
    hradii hnuis sample hsample k (ENNReal.ofReal (truncatedExponent r))
    (by simpa using (ENNReal.ofReal_le_ofReal
      (show (1 : ℝ) ≤ truncatedExponent r by linarith [hb.1]))) hb.2.2
  have hUr : normBound (treatmentDesignLaw S) (ENNReal.ofReal (truncatedExponent r)) a (K*em) :=
    hA.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKA hradii.2))
  have hVr : normBound (treatmentDesignLaw S) (ENNReal.ofReal (truncatedExponent r)) g (K*eg) := by
    apply hB.trans
    apply ENNReal.ofReal_le_ofReal
    simp only [ENNReal.ofReal_ne_top, if_false,
      ENNReal.toReal_ofReal (show 0 ≤ truncatedExponent r by linarith [hb.1])]
    exact mul_le_mul_of_nonneg_right hKB hradii.1
  have hUt : normBound (treatmentDesignLaw S) ⊤ a K :=
    hU.trans (ENNReal.ofReal_le_ofReal hKU)
  have hVt : normBound (treatmentDesignLaw S) ⊤ g K :=
    hV.trans (ENNReal.ofReal_le_ofReal hKV)
  exact ⟨hUr,hVr,hUt,hVt⟩

/-- For [an observation system S](hyp:S), [an exponent r](hyp:r) with [r at least two](hyp:hr), [clipping level co](hyp:co), [outcome endpoints](hyp:Ymin,Ymax), [interval length MY](hyp:MY), and [a constant K](hyp:K), assume [K is nonnegative](hyp:hK), [K bounds co⁻² from above](hyp:hKA), [K bounds 2 raised to the reciprocal of the truncated exponent from above](hyp:hKB), [K bounds 1/co from above](hyp:hKU), [K bounds MY from above](hyp:hKV), [overlap holds at co](hyp:hoverlap), and [the outcome lies almost surely in the ordered interval with those endpoints and length MY](hyp:houtcome). Given [folds](hyp:fold), [regression estimators](hyp:rawG) with [measurability in every fold](hyp:hreg), [propensity estimators](hyp:rawM) with [measurability in every fold](hyp:hprop), [radii eg and em](hyp:eg,em) that [are both nonnegative](hyp:hradii), [a failure bound deltaNuis](hyp:deltaNuis), [an event E](hyp:E) for which [E is measurable, deltaNuis lies between zero and one, E has sampling probability at least 1 − deltaNuis, and all clipped fold estimators satisfy the Lʳ regression and propensity error bounds eg and em on E](hyp:hnuis), [a sample](hyp:sample) that [belongs to E](hyp:hsample), [fold k](hyp:k) and [a square-integrable covariate function f](hyp:f), [the product of the weight error, regression error and f is integrable under the joint treatment–covariate law](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma cross_fitting_interaction_integrable {P : Causalean.PO.POSystem}
    {X : Type*} [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    (r : ℝ≥0∞) (hr : 2 ≤ r) (co Ymin Ymax MY K : ℝ)
    (hK : 0 ≤ K) (hKA : co^(-2 : ℤ) ≤ K)
    (hKB : (2 : ℝ)^(1/truncatedExponent r) ≤ K)
    (hKU : 1/co ≤ K) (hKV : MY ≤ K)
    (hoverlap : overlapAt S co) (houtcome : intervalOutcome S Ymin Ymax MY)
    {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (hreg : ∀ k, Measurable (rawG k)) (hprop : ∀ k, Measurable (rawM k))
    (eg em deltaNuis : ℝ) (E : Set (Sample X n))
    (hradii : assumption_nuisance_error_3 eg em)
    (hnuis : assumption_nuisance_error_2 S r (clippedRegression fold rawG Ymin Ymax)
      (clippedPropensity fold rawM co) eg em deltaNuis E)
    (sample : Sample X n) (hsample : sample ∈ E) (k : Fin L)
    (f : Papers.CateLrNov22.Prior.L2 (designLaw S)) :
    let err := crossFittingErrorValues S fold rawG rawM co Ymin Ymax sample
    Integrable (fun dx => err.2.2 k dx.1 dx.2*err.2.1 k dx.1 dx.2*f dx.2)
      (treatmentDesignLaw S) := by
  have hDX : Measurable (fun w => (observedD S w, observedX S w)) := by
    fun_prop [observedD, observedX]
  let : IsProbabilityMeasure (treatmentDesignLaw S) :=
    Measure.isProbabilityMeasure_map hDX.aemeasurable
  have ha := cross_fitting_weight_error_measurable S fold rawM hprop co sample k
  have hg := cross_fitting_regression_error_measurable S fold rawG hreg Ymin Ymax sample k
  have hf : Measurable f := (Lp.stronglyMeasurable f).measurable
  obtain ⟨-, -, hUt, hVt⟩ := cross_fitting_common_bounds S r hr co Ymin Ymax MY K
    hK hKA hKB hKU hKV hoverlap houtcome fold rawG rawM hreg hprop eg em deltaNuis E
    hradii hnuis sample hsample k
  have hU : MemLp (fun dx : Bool × X =>
      (crossFittingErrorValues S fold rawG rawM co Ymin Ymax sample).2.2 k dx.1 dx.2)
      ⊤ (treatmentDesignLaw S) :=
    ⟨ha.aestronglyMeasurable, normBound_finite _ _ _ _ hUt⟩
  have hV : MemLp (fun dx : Bool × X =>
      (crossFittingErrorValues S fold rawG rawM co Ymin Ymax sample).2.1 k dx.1 dx.2)
      ⊤ (treatmentDesignLaw S) :=
    ⟨hg.aestronglyMeasurable, normBound_finite _ _ _ _ hVt⟩
  have hF : MemLp (fun dx : Bool × X => f dx.2) 2 (treatmentDesignLaw S) :=
    ⟨(hf.comp measurable_snd).aestronglyMeasurable,
      normBound_finite _ _ _ _ (normBound_treatmentDesignLaw_L2 S f)⟩
  exact (hF.mul' (hV.mul' hU (r := ⊤)) (r := 2)).integrable (by norm_num)

/-- For [an observation system S](hyp:S), [an exponent r](hyp:r) with [r at least two](hyp:hr), [clipping level co](hyp:co), [outcome endpoints Ymin and Ymax](hyp:Ymin,Ymax), [interval length MY](hyp:MY), and [a constant K](hyp:K), suppose [K is nonnegative](hyp:hK), [K is at least co⁻²](hyp:hKA), [K is at least 2 raised to the reciprocal of the truncated exponent](hyp:hKB), [K is at least 1/co](hyp:hKU), [K is at least MY](hyp:hKV), [overlap holds at co](hyp:hoverlap), and [the outcome lies almost surely between the ordered endpoints whose difference is MY](hyp:houtcome). For [folds](hyp:fold), [regression estimators](hyp:rawG) that [are measurable in every fold](hyp:hreg), [propensity estimators](hyp:rawM) that [are measurable in every fold](hyp:hprop), [radii eg and em](hyp:eg,em) that [are both nonnegative](hyp:hradii), [a failure bound deltaNuis](hyp:deltaNuis), [an event E](hyp:E) such that [E is measurable, deltaNuis lies between zero and one, E has sampling probability at least 1 − deltaNuis, and all clipped fold estimators satisfy the Lʳ regression and propensity error bounds eg and em on E](hyp:hnuis), [a sample](hyp:sample) that [belongs to E](hyp:hsample), [fold k](hyp:k) and [a square-integrable covariate function f](hyp:f), [the absolute integral of the weight error times the regression error times f is at most K² min(eg, em) max(eg, em)^(s/2 − 1) times the L² norm of f, where s is the truncated exponent of r](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma cross_fitting_interaction_cap {P : Causalean.PO.POSystem}
    {X : Type*} [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    (r : ℝ≥0∞) (hr : 2 ≤ r) (co Ymin Ymax MY K : ℝ)
    (hK : 0 ≤ K) (hKA : co^(-2 : ℤ) ≤ K)
    (hKB : (2 : ℝ)^(1/truncatedExponent r) ≤ K)
    (hKU : 1/co ≤ K) (hKV : MY ≤ K)
    (hoverlap : overlapAt S co) (houtcome : intervalOutcome S Ymin Ymax MY)
    {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (hreg : ∀ k, Measurable (rawG k)) (hprop : ∀ k, Measurable (rawM k))
    (eg em deltaNuis : ℝ) (E : Set (Sample X n))
    (hradii : assumption_nuisance_error_3 eg em)
    (hnuis : assumption_nuisance_error_2 S r (clippedRegression fold rawG Ymin Ymax)
      (clippedPropensity fold rawM co) eg em deltaNuis E)
    (sample : Sample X n) (hsample : sample ∈ E) (k : Fin L)
    (f : Papers.CateLrNov22.Prior.L2 (designLaw S)) :
    let err := crossFittingErrorValues S fold rawG rawM co Ymin Ymax sample
    |∫ dx, err.2.2 k dx.1 dx.2*err.2.1 k dx.1 dx.2*f dx.2 ∂treatmentDesignLaw S| ≤
      K^2*(min eg em*(max eg em)^(truncatedExponent r/2-1))*‖f‖ := by
  have hb := truncatedExponent_bounds r hr
  have ha := cross_fitting_weight_error_measurable S fold rawM hprop co sample k
  have hg := cross_fitting_regression_error_measurable S fold rawG hreg Ymin Ymax sample k
  have hf : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hF := normBound_treatmentDesignLaw_L2 S f
  obtain ⟨hUr,hVr,hUt,hVt⟩ := cross_fitting_common_bounds S r hr co Ymin Ymax MY K
    hK hKA hKB hKU hKV hoverlap houtcome fold rawG rawM hreg hprop eg em deltaNuis E
    hradii hnuis sample hsample k
  exact interaction_common_cap hb.1 hb.2.1 hK hradii.1 hradii.2 (norm_nonneg _)
    ha.aestronglyMeasurable hg.aestronglyMeasurable
    (hf.comp measurable_snd).aestronglyMeasurable hUr hVr hUt hVt hF

/-- For [an observation system S](hyp:S), [an exponent r](hyp:r) with [r at least two](hyp:hr), [clipping level co](hyp:co), [outcome endpoints](hyp:Ymin,Ymax), [interval length MY](hyp:MY), and [K](hyp:K), assume [K is nonnegative](hyp:hK), [K bounds co⁻² from above](hyp:hKA), [K bounds 2 raised to the reciprocal of the truncated exponent from above](hyp:hKB), [K bounds 1/co from above](hyp:hKU), [K bounds MY from above](hyp:hKV), [overlap holds at co](hyp:hoverlap), and [the outcome lies almost surely between the ordered endpoints whose difference is MY](hyp:houtcome). Given [folds](hyp:fold), [regression estimators](hyp:rawG) that [are measurable in every fold](hyp:hreg), [propensity estimators](hyp:rawM) that [are measurable in every fold](hyp:hprop), [radii eg and em](hyp:eg,em) that [are both nonnegative](hyp:hradii), [a failure bound deltaNuis](hyp:deltaNuis), [an event E](hyp:E) such that [E is measurable, deltaNuis lies between zero and one, E has sampling probability at least 1 − deltaNuis, and all clipped fold estimators satisfy the Lʳ regression and propensity error bounds eg and em on E](hyp:hnuis), [a sample](hyp:sample) that [belongs to E](hyp:hsample), [fold k](hyp:k), [a square-integrable covariate function f](hyp:f) and [a bound B](hyp:B) with [B nonnegative](hyp:hB) and [the essential supremum of f at most B](hyp:hcap), [the absolute integral of the weight error times the regression error times f is at most K² eg em B^(4/s − 1) ‖f‖₂^(1 − (4/s − 1)), where s is the truncated exponent of r](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma cross_fitting_interaction_interpolation {P : Causalean.PO.POSystem}
    {X : Type*} [MeasurableSpace X] (S : ObservationSystem (P := P) (X := X))
    (r : ℝ≥0∞) (hr : 2 ≤ r) (co Ymin Ymax MY K : ℝ)
    (hK : 0 ≤ K) (hKA : co^(-2 : ℤ) ≤ K)
    (hKB : (2 : ℝ)^(1/truncatedExponent r) ≤ K)
    (hKU : 1/co ≤ K) (hKV : MY ≤ K)
    (hoverlap : overlapAt S co) (houtcome : intervalOutcome S Ymin Ymax MY)
    {n L : ℕ} (fold : Fin L → Finset (Fin n))
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (hreg : ∀ k, Measurable (rawG k)) (hprop : ∀ k, Measurable (rawM k))
    (eg em deltaNuis : ℝ) (E : Set (Sample X n))
    (hradii : assumption_nuisance_error_3 eg em)
    (hnuis : assumption_nuisance_error_2 S r (clippedRegression fold rawG Ymin Ymax)
      (clippedPropensity fold rawM co) eg em deltaNuis E)
    (sample : Sample X n) (hsample : sample ∈ E) (k : Fin L)
    (f : Papers.CateLrNov22.Prior.L2 (designLaw S)) (B : ℝ) (hB : 0 ≤ B)
    (hcap : normBound (designLaw S) ⊤ f B) :
    let err := crossFittingErrorValues S fold rawG rawM co Ymin Ymax sample
    |∫ dx, err.2.2 k dx.1 dx.2*err.2.1 k dx.1 dx.2*f dx.2 ∂treatmentDesignLaw S| ≤
      K^2*(eg*em)*B^(4/truncatedExponent r-1)*‖f‖^(1-(4/truncatedExponent r-1)) := by
  have hb := truncatedExponent_bounds r hr
  have ha := cross_fitting_weight_error_measurable S fold rawM hprop co sample k
  have hg := cross_fitting_regression_error_measurable S fold rawG hreg Ymin Ymax sample k
  have hf : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hF := normBound_treatmentDesignLaw_L2 S f
  have hFtop : normBound (treatmentDesignLaw S) ⊤ (fun dx : Bool × X => f dx.2) B := by
    unfold normBound
    rwa [eLpNorm_treatmentDesignLaw_snd S f hf ⊤]
  obtain ⟨hUr,hVr,-,-⟩ := cross_fitting_common_bounds S r hr co Ymin Ymax MY K
    hK hKA hKB hKU hKV hoverlap houtcome fold rawG rawM hreg hprop eg em deltaNuis E
    hradii hnuis sample hsample k
  exact interaction_interpolation hb.1 hb.2.1 hK hradii.1 hradii.2 hB (norm_nonneg _)
    ha.aestronglyMeasurable hg.aestronglyMeasurable
    (hf.comp measurable_snd).aestronglyMeasurable hUr hVr hFtop hF

end Papers.CateLrNov22.Prior
