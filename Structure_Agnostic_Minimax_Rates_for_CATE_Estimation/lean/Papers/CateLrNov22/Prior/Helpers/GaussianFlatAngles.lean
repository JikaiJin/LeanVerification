module
public import Papers.CateLrNov22.Prior.Helpers.LocalizedPolynomialNorms
public import Causalean.Mathlib.Analysis.Approximation.Chebyshev.Kernel_Part2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Translated angular packet estimates for the interior Gaussian flat family.
The filled polynomial packet is used at removable zeros throughout.
-/

public section

namespace Papers.CateLrNov22.Prior.GaussianFlatAngles
open MeasureTheory
open LocalizedPolynomialNorms

/-- [Reflecting the angle leaves the filled fourth-power angular packet unchanged](goal). -/
lemma anglePacket_even (m : ℕ) (t : ℝ) : anglePacket m (-t) = anglePacket m t := by
  simp only [anglePacket, cosineMap, Real.cos_neg]

/-- [The angular packet is periodic with period 2π](goal). -/
lemma anglePacket_periodic (m : ℕ) : Function.Periodic (anglePacket m) (2*Real.pi) := by
  intro t
  simp only [anglePacket, cosineMap, Real.cos_add_two_pi]

/-- [Replacing an angle by its absolute value leaves the angular packet unchanged](goal). -/
lemma anglePacket_abs (m : ℕ) (t : ℝ) : anglePacket m |t| = anglePacket m t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, anglePacket_even]

/-- If [m is at least two](hyp:hm), [ρ is positive](hyp:hrho), and [the absolute
angle is at least ρ](hyp:hlo) and [at most π](hyp:hhi), then [the angular packet
is at most the fourth power of π divided by mρ](goal). -/
lemma anglePacket_tail_of_distance (m : ℕ) (hm : 2 ≤ m)
    (t rho : ℝ) (hrho : 0 < rho) (hlo : rho ≤ |t|) (hhi : |t| ≤ Real.pi) :
    anglePacket m t ≤ (Real.pi/((m : ℝ)*rho))^4 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  calc
    anglePacket m t = anglePacket m |t| := (anglePacket_abs m t).symm
    _ ≤ Real.pi^4 / ((m : ℝ)*|t|)^4 := anglePacket_decay m hm (hrho.trans_le hlo) hhi
    _ = (Real.pi/((m : ℝ)*|t|))^4 := (div_pow _ _ _).symm
    _ ≤ (Real.pi/((m : ℝ)*rho))^4 := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos hmpos hrho)
        (mul_le_mul_of_nonneg_left hlo hmpos.le)

/-- If [m is at least two](hyp:hm), [t lies between zero and π](hyp:ht), and
[a lies between π/4 and 3π/4](hyp:ha), then [the angular packet at t+a is at
most the fourth power of 4/m](goal). -/
lemma anglePacket_reflected_tail (m : ℕ) (hm : 2 ≤ m) (t a : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) Real.pi)
    (ha : a ∈ Set.Icc (Real.pi/4) (3*Real.pi/4)) :
    anglePacket m (t+a) ≤ (4/(m : ℝ))^4 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hp : 0 < Real.pi/4 := by positivity
  have htail (u : ℝ) (hu : u ∈ Set.Icc (Real.pi/4) Real.pi) :
      anglePacket m u ≤ (4/(m : ℝ))^4 := by
    have h := anglePacket_tail_of_distance m hm u (Real.pi/4) hp
      (by rw [abs_of_nonneg (hp.le.trans hu.1)]; exact hu.1)
      (by rw [abs_of_nonneg (hp.le.trans hu.1)]; exact hu.2)
    have he : Real.pi/((m : ℝ)*(Real.pi/4)) = 4/(m : ℝ) := by
      field_simp
    simpa only [he] using h
  by_cases h : t+a ≤ Real.pi
  · exact htail (t+a) ⟨by linarith [ht.1, ha.1], h⟩
  · have he : anglePacket m (2*Real.pi-(t+a)) = anglePacket m (t+a) := by
      unfold anglePacket cosineMap
      rw [Real.cos_sub]
      norm_num
    rw [← he]
    exact htail _ ⟨by linarith [ht.2, ha.2], by linarith⟩

/-- If [m is at least two](hyp:hm), [a lies between zero and π](hyp:ha),
[b lies between zero and π](hyp:hb), [the centers a and b are distinct](hyp:hab),
and [t lies between zero and π](hyp:ht), then [the product of the packets
centered at a and b is at most their sum times the fourth power of
2π divided by the product of m and the distance between the centers](goal). -/
lemma anglePacket_separated_product (m : ℕ) (hm : 2 ≤ m)
    (a b t : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) Real.pi)
    (hb : b ∈ Set.Icc (0 : ℝ) Real.pi) (hab : a ≠ b)
    (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    anglePacket m (t-a)*anglePacket m (t-b) ≤
      (2*Real.pi/((m : ℝ)*|a-b|))^4 *
        (anglePacket m (t-a)+anglePacket m (t-b)) := by
  have hd : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hdist : |a-b| ≤ |t-a|+|t-b| := by
    calc
      |a-b| = |(t-b)-(t-a)| := by congr 1; ring
      _ ≤ |t-b|+|t-a| := abs_sub _ _
      _ = _ := add_comm _ _
  have htail (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) Real.pi)
      (hfar : |a-b|/2 ≤ |t-u|) :
      anglePacket m (t-u) ≤ (2*Real.pi/((m : ℝ)*|a-b|))^4 := by
    have hbound : |t-u| ≤ Real.pi := abs_le.mpr
      ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
    have he : Real.pi/((m : ℝ)*(|a-b|/2)) = 2*Real.pi/((m : ℝ)*|a-b|) := by ring
    simpa only [he] using anglePacket_tail_of_distance m hm (t-u) (|a-b|/2)
      (by positivity) hfar hbound
  have hpa := anglePacket_nonneg m (t-a)
  have hpb := anglePacket_nonneg m (t-b)
  have hD : 0 ≤ (2*Real.pi/((m : ℝ)*|a-b|))^4 := by positivity
  by_cases hfar : |a-b|/2 ≤ |t-a|
  · have h := mul_le_mul_of_nonneg_right (htail a ha hfar) hpb
    nlinarith [mul_nonneg hD hpa]
  · have hfarb : |a-b|/2 ≤ |t-b| := by linarith
    have h := mul_le_mul_of_nonneg_left (htail b hb hfarb) hpa
    nlinarith [mul_nonneg hD hpb]

/-- If [m is at least two](hyp:hm), [a lies between zero and π](hyp:ha),
[b lies between zero and π](hyp:hb), and [a and b are distinct](hyp:hab), then
[the integral over zero to π of the product of the two centered packets is at
most the sum of their integrals times the fourth power of 2π divided by the
product of m and the distance between the centers](goal). -/
lemma anglePacket_overlap_integral (m : ℕ) (hm : 2 ≤ m)
    (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) Real.pi)
    (hb : b ∈ Set.Icc (0 : ℝ) Real.pi) (hab : a ≠ b) :
    (∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m (t-a)*anglePacket m (t-b)) ≤
      (2*Real.pi/((m : ℝ)*|a-b|))^4 *
        ((∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m (t-a)) +
         (∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m (t-b))) := by
  have hca : Continuous (fun t : ℝ => anglePacket m (t-a)) := by fun_prop
  have hcb : Continuous (fun t : ℝ => anglePacket m (t-b)) := by fun_prop
  have hia := hca.integrableOn_Icc (μ := volume) (a := (0 : ℝ)) (b := Real.pi)
  have hib := hcb.integrableOn_Icc (μ := volume) (a := (0 : ℝ)) (b := Real.pi)
  calc
    _ ≤ ∫ t in Set.Icc (0 : ℝ) Real.pi,
        (2*Real.pi/((m : ℝ)*|a-b|))^4 *
          (anglePacket m (t-a)+anglePacket m (t-b)) := by
      apply setIntegral_mono_on
      · exact (hca.mul hcb).integrableOn_Icc
      · exact (hia.add hib).const_mul _
      · exact measurableSet_Icc
      · intro t ht
        exact anglePacket_separated_product m hm a b t ha hb hab ht
    _ = _ := by rw [integral_const_mul, integral_add hia hib]

/-- If [m is at least two](hyp:hm), [the integral of the angular packet from
−π to π is at most 2π/m](goal). -/
lemma anglePacket_period_mass (m : ℕ) (hm : 2 ≤ m) :
    (∫ t in Set.Icc (-Real.pi) Real.pi, anglePacket m t) ≤ 2*Real.pi/(m : ℝ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : (∫ t in Set.Icc (-Real.pi) Real.pi, anglePacket m t) =
      Causalean.Mathlib.Analysis.JacksonApproximation.jrawMass m / (m : ℝ)^4 := by
    simp_rw [anglePacket_eq_jraw m (by omega)]
    rw [integral_div]
    rfl
  rw [he]
  apply (div_le_iff₀ (pow_pos hmpos 4)).mpr
  calc
    _ ≤ 2*Real.pi*(m : ℝ)^3 :=
      Causalean.Mathlib.Analysis.JacksonApproximation.jrawMass_upper m (by omega)
    _ = (2*Real.pi/(m : ℝ))*(m : ℝ)^4 := by field_simp

/-- If [m is at least two](hyp:hm), [the integral from zero to π of the angular
packet translated by any a is at most 2π/m](goal). -/
lemma anglePacket_translated_mass (m : ℕ) (hm : 2 ≤ m) (a : ℝ) :
    (∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m (t-a)) ≤ 2*Real.pi/(m : ℝ) := by
  have hc : Continuous (fun t : ℝ => anglePacket m (t-a)) := by fun_prop
  have hfull : (∫ t in Set.Icc (0 : ℝ) (2*Real.pi), anglePacket m (t-a)) =
      ∫ t in Set.Icc (-Real.pi) Real.pi, anglePacket m t := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2*Real.pi),
      intervalIntegral.integral_comp_sub_right]
    have he := (anglePacket_periodic m).intervalIntegral_add_eq (-a) (-Real.pi)
    have he1 : -a+2*Real.pi = 2*Real.pi-a := by ring
    have he2 : -Real.pi+2*Real.pi = Real.pi := by ring
    simp only [zero_sub, he1, he2] at he ⊢
    rw [he, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ ∫ t in Set.Icc (0 : ℝ) (2*Real.pi), anglePacket m (t-a) := by
      apply setIntegral_mono_set (hc.integrableOn_Icc)
      · exact Filter.Eventually.of_forall fun t => anglePacket_nonneg m (t-a)
      · exact Filter.Eventually.of_forall fun t ht =>
          ⟨ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩
    _ = _ := hfull
    _ ≤ _ := anglePacket_period_mass m hm

/-- If [m is at least two](hyp:hm), [a lies between zero and π](hyp:ha),
[b lies between zero and π](hyp:hb), and [a and b are distinct](hyp:hab), then
[the integral from zero to π of the product of the centered angular packets
is at most 4π/m times the fourth power of 2π divided by the product of m and
the distance between the centers](goal). -/
lemma anglePacket_overlap_bound (m : ℕ) (hm : 2 ≤ m)
    (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) Real.pi)
    (hb : b ∈ Set.Icc (0 : ℝ) Real.pi) (hab : a ≠ b) :
    (∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m (t-a)*anglePacket m (t-b)) ≤
      (4*Real.pi/(m : ℝ))*(2*Real.pi/((m : ℝ)*|a-b|))^4 := by
  apply (anglePacket_overlap_integral m hm a b ha hb hab).trans
  have h := add_le_add (anglePacket_translated_mass m hm a)
    (anglePacket_translated_mass m hm b)
  have he : 2*Real.pi/(m : ℝ)+2*Real.pi/(m : ℝ) = 4*Real.pi/(m : ℝ) := by ring
  rw [he] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_comm _ _)

end Papers.CateLrNov22.Prior.GaussianFlatAngles
