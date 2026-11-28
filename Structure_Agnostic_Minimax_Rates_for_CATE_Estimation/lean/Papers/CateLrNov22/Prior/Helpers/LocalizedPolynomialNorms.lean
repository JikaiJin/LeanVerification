module

public import Papers.CateLrNov22.Prior.Helpers.LocalizedPolynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Actual Lebesgue unit-interval integral scales of the frozen endpoint polynomial.
The cosine substitution includes its sine Jacobian. The upper bound reuses the
actual Jackson first moment, while the lower bound uses a positive sine window
and its actual interval mass. Constants are fixed before every m >= 2.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior.LocalizedPolynomialNorms

open MeasureTheory
open Papers.CateLrNov22.Prior.LocalizedPolynomial
open Causalean.Mathlib.Analysis.JacksonApproximation
open scoped BigOperators ENNReal

noncomputable section

/-- For [an angle t](hyp:t), the [cosine coordinate](goal) is (1 + cos t)/2. -/
def cosineMap (t : ℝ) : ℝ := (1 + Real.cos t)/2

/-- [The cosine coordinate of any real angle lies between zero and one, inclusive](goal). -/
theorem cosineMap_mem (t : ℝ) : cosineMap t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cosineMap
  constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]

/-- [The cosine coordinate at angle zero is one](goal). -/
@[simp]
theorem cosineMap_zero : cosineMap 0 = 1 := by norm_num [cosineMap]
/-- [The cosine coordinate at angle π is zero](goal). -/
@[simp]
theorem cosineMap_pi : cosineMap Real.pi = 0 := by norm_num [cosineMap]

/-- [The cosine coordinate is continuous as a function of the angle](goal). -/
@[fun_prop] theorem cosineMap_continuous : Continuous cosineMap :=
  (continuous_const.add Real.continuous_cos).div_const 2

/-- [The derivative of the cosine coordinate at any real angle t is −sin(t)/2](goal). -/
theorem cosineMap_hasDerivAt (t : ℝ) : HasDerivAt cosineMap (-Real.sin t / 2) t := by
  exact ((Real.hasDerivAt_cos t).const_add 1).div_const 2

/-- If [g is continuous](hyp:hg), [its Lebesgue integral over the unit interval equals
one half of the integral of g((1 + cos t)/2) sin t over angles from zero to π](goal). -/
theorem integral_unitInterval_eq_angle (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x : unitInterval, g (x : ℝ)) =
      (1/2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) Real.pi, g (cosineMap t) * Real.sin t := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi)
    (fun t _ => cosineMap_hasDerivAt t) (by fun_prop) hg
  have hfun : (fun t => (g ∘ cosineMap) t * (-Real.sin t / 2)) =
      fun t => (-1/2 : ℝ) * (g (cosineMap t) * Real.sin t) := by
    funext t
    simp only [Function.comp_apply]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, cosineMap_zero, cosineMap_pi,
    intervalIntegral.integral_symm 0 1] at h
  have hleft : (∫ x : unitInterval, g (x : ℝ)) = ∫ x in (0 : ℝ)..1, g x := by
    calc
      _ = ∫ x in Set.Icc (0 : ℝ) 1, g x := integral_subtype measurableSet_Icc _
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
  have hright : (∫ t in Set.Icc (0 : ℝ) Real.pi, g (cosineMap t) * Real.sin t) =
      ∫ t in (0 : ℝ)..Real.pi, g (cosineMap t) * Real.sin t := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [hleft, hright]
  linarith

/-- For [a natural-number index m](hyp:m) and [a real angle t](hyp:t), the
[angular packet](goal) is the polynomial q of index m evaluated at (1 + cos t)/2. -/
def anglePacket (m : ℕ) (t : ℝ) : ℝ := (q m).eval (cosineMap t)

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
/-- [For every natural-number index, the angular packet is continuous in its angle](goal). -/
@[fun_prop] theorem anglePacket_continuous (m : ℕ) : Continuous (anglePacket m) :=
  (q m).continuous.comp cosineMap_continuous

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
/-- [The angular packet is nonnegative at every real angle for every natural-number index](goal). -/
theorem anglePacket_nonneg (m : ℕ) (t : ℝ) : 0 ≤ anglePacket m t :=
  q_eval_nonneg m _

/-- If [m is at least two](hyp:hm), [the angular packet is at most one at every real angle](goal). -/
theorem anglePacket_le_one (m : ℕ) (hm : 2 ≤ m) (t : ℝ) : anglePacket m t ≤ 1 :=
  q_eval_le_one m (by omega) (cosineMap_mem t)

/-- If [m is at least two](hyp:hm), [the angular packet at angle zero equals one](goal). -/
theorem anglePacket_zero (m : ℕ) (hm : 2 ≤ m) : anglePacket m 0 = 1 := by
  rw [anglePacket, cosineMap_zero]
  exact q_eval_one m (by omega)

/-- If [m is positive](hyp:hm), [the angular packet at every real angle equals the raw
Jackson kernel of index m divided by m to the fourth power](goal). -/
theorem anglePacket_eq_jraw (m : ℕ) (hm : 0 < m) (t : ℝ) :
    anglePacket m t = jraw m t / (m : ℝ)^4 := q_eval_eq_jraw m hm t

/-- If [m is positive](hyp:hm) and [sin(t/2) is nonzero](hyp:ht), [the angular packet
equals the fourth power of the ratio of sin(mt/2) to m sin(t/2)](goal). -/
theorem anglePacket_eq_sine_ratio (m : ℕ) (hm : 0 < m) (t : ℝ)
    (ht : Real.sin (t / 2) ≠ 0) :
    anglePacket m t = (Real.sin ((m : ℝ)*t / 2) / ((m : ℝ)*Real.sin (t / 2)))^4 := by
  rw [anglePacket_eq_jraw m hm t, jraw_eq_of_sin_ne_zero m ht]
  simp only [div_pow, mul_pow, div_div, mul_comm]

/-- If [m is at least two](hyp:hm) and [t is positive](hyp:ht) and
[at most π](hyp:htpi), [the angular packet is at most π to the fourth power
divided by (mt) to the fourth power](goal). -/
theorem anglePacket_decay (m : ℕ) (hm : 2 ≤ m) {t : ℝ}
    (ht : 0 < t) (htpi : t ≤ Real.pi) :
    anglePacket m t ≤ Real.pi^4 / ((m : ℝ)*t)^4 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsin : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hJordan : t/Real.pi ≤ Real.sin (t / 2) := by
    calc
      t/Real.pi = (2/Real.pi)*(t / 2) := by ring
      _ ≤ Real.sin (t / 2) := Real.mul_le_sin (by linarith) (by linarith)
  have hdenLower : ((m : ℝ)*t)/Real.pi ≤ (m : ℝ)*Real.sin (t / 2) := by
    calc
      ((m : ℝ)*t)/Real.pi = (m : ℝ)*(t/Real.pi) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJordan hmpos.le
  let r : ℝ := Real.sin ((m : ℝ)*t / 2) / ((m : ℝ)*Real.sin (t / 2))
  have hratio : |r| ≤ Real.pi/((m : ℝ)*t) := by
    calc
      |r| = |Real.sin ((m : ℝ)*t / 2)| / ((m : ℝ)*Real.sin (t / 2)) := by
        dsimp [r]
        rw [abs_div, abs_of_pos (mul_pos hmpos hsin)]
      _ ≤ 1 / (((m : ℝ)*t)/Real.pi) :=
        div_le_div₀ (by norm_num) (Real.abs_sin_le_one _)
          (div_pos (mul_pos hmpos ht) Real.pi_pos) hdenLower
      _ = Real.pi/((m : ℝ)*t) := one_div_div _ _
  rw [anglePacket_eq_sine_ratio m (by omega) t hsin.ne']
  change r^4 ≤ Real.pi^4 / ((m : ℝ)*t)^4
  calc
    r^4 = |r|^4 := (Even.pow_abs (by decide : Even (4 : ℕ)) r).symm
    _ ≤ (Real.pi/((m : ℝ)*t))^4 := pow_le_pow_left₀ (abs_nonneg r) hratio 4
    _ = Real.pi^4 / ((m : ℝ)*t)^4 := div_pow _ _ _

/-- If [m is at least two](hyp:hm) and [t is positive](hyp:ht) and
[at most π](hyp:htpi), [the angular packet is bounded above by the smaller of
one and π to the fourth power divided by (mt) to the fourth power](goal). -/
theorem anglePacket_le_min_one_decay (m : ℕ) (hm : 2 ≤ m) {t : ℝ}
    (ht : 0 < t) (htpi : t ≤ Real.pi) :
    anglePacket m t ≤ min (1 : ℝ) (Real.pi^4 / ((m : ℝ)*t)^4) :=
  le_min (anglePacket_le_one m hm t) (anglePacket_decay m hm ht htpi)

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
/-- If [m is at least two](hyp:hm), [the angular packet equals one at angle zero,
and at every angle t greater than zero and at most π it is bounded above by the
smaller of one and π to the fourth power divided by (mt) to the fourth power](goal). -/
theorem anglePacket_endpoint_and_decay (m : ℕ) (hm : 2 ≤ m) :
    anglePacket m 0 = 1 ∧ ∀ t ∈ Set.Ioc (0 : ℝ) Real.pi,
      anglePacket m t ≤ min (1 : ℝ) (Real.pi^4 / ((m : ℝ)*t)^4) :=
  ⟨anglePacket_zero m hm, fun _ ht => anglePacket_le_min_one_decay m hm ht.1 ht.2⟩

/-- The [fixed lower bound on the short angular window](goal) is (2/π) to the fourth power. -/
def windowLower : ℝ := (2 / Real.pi)^4

/-- [The fixed lower bound on the short angular window is strictly positive](goal). -/
theorem windowLower_pos : 0 < windowLower := by unfold windowLower; positivity

/-- [The fixed lower bound on the short angular window is at most one](goal). -/
theorem windowLower_le_one : windowLower ≤ 1 := by
  have hratio : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 Real.two_le_pi
  have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2/Real.pi) hratio 4
  simpa [windowLower] using h

/-- If [m is at least two](hyp:hm) and [t lies between zero and 1/m, inclusive](hyp:ht),
[the angular packet is at least the fixed window lower bound (2/π) to the fourth power](goal). -/
theorem anglePacket_lower_window (m : ℕ) (hm : 2 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / (m : ℝ))) : windowLower ≤ anglePacket m t := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hdelta : 1 / (m : ℝ) ≤ 1/2 := (div_le_iff₀ hmpos).2 (by linarith)
  by_cases hzero : t = 0
  · rw [hzero, anglePacket_zero m hm]
    exact windowLower_le_one
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
  have hmt : (m : ℝ)*t ≤ 1 := by
    have h := (le_div_iff₀ hmpos).1 ht.2
    nlinarith
  have hsin : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2, Real.two_le_pi])
  have hnum := Real.mul_le_sin (x := (m : ℝ)*t / 2)
    (by positivity) (by nlinarith [Real.two_le_pi])
  have hden := Real.sin_le (x := t / 2) (by linarith)
  have hratio : 2/Real.pi ≤ Real.sin ((m : ℝ)*t / 2) / ((m : ℝ)*Real.sin (t / 2)) := by
    apply (le_div_iff₀ (mul_pos hmpos hsin)).2
    have h := mul_le_mul_of_nonneg_left hden
      (show 0 ≤ (2/Real.pi)*(m : ℝ) by positivity)
    nlinarith
  rw [anglePacket_eq_sine_ratio m (by omega) t hsin.ne']
  exact pow_le_pow_left₀ (by positivity) hratio 4

/-- [For every natural-number index m, the packet's Lebesgue integral over the unit
interval equals one half of its angular representation integrated against sin t
from zero to π](goal). -/
theorem packet_integral_eq_angle (m : ℕ) :
    (∫ x : unitInterval, packet m x) =
      (1/2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m t * Real.sin t :=
  integral_unitInterval_eq_angle _ (q m).continuous

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
/-- [For every natural-number index m, the squared packet's Lebesgue integral over
the unit interval equals one half of the squared angular packet integrated against
sin t from zero to π](goal). -/
theorem packet_sq_integral_eq_angle (m : ℕ) :
    (∫ x : unitInterval, (packet m x)^2) =
      (1/2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) Real.pi, (anglePacket m t)^2 * Real.sin t :=
  integral_unitInterval_eq_angle _ ((q m).continuous.pow 2)

/-- If [m is positive](hyp:hm), [the integral of the raw Jackson kernel times the
absolute angle over −π to π is at most 64πm²](goal). -/
theorem raw_first_moment_le (m : ℕ) (hm : 0 < m) :
    (∫ t in Set.Icc (-Real.pi) Real.pi, |t| * jraw m t) ≤ 64*Real.pi*(m : ℝ)^2 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmass := jrawMass_pos m hm
  have hfun : (fun t : ℝ => |t| * jraw m t) =
      fun t => jrawMass m * (|t| * jackson m t) := by
    funext t
    calc
      |t| * jraw m t = |t| * ((jraw m t / jrawMass m) * jrawMass m) := by
        rw [div_mul_cancel₀ _ hmass.ne']
      _ = jrawMass m * (|t| * jackson m t) := by unfold jackson; ring
  rw [hfun, integral_const_mul]
  calc
    _ ≤ jrawMass m * (32/(m : ℝ)) :=
      mul_le_mul_of_nonneg_left (jackson_first_moment m hm) hmass.le
    _ ≤ (2*Real.pi*(m : ℝ)^3) * (32/(m : ℝ)) :=
      mul_le_mul_of_nonneg_right (jrawMass_upper m hm) (by positivity)
    _ = 64*Real.pi*(m : ℝ)^2 := by field_simp [hmpos.ne']; ring

/-- [For every natural-number index m, the integral of the raw Jackson kernel times
sin t over zero to π is at most the integral of the same kernel times the absolute
angle over −π to π](goal). -/
theorem sine_weighted_raw_le (m : ℕ) :
    (∫ t in Set.Icc (0 : ℝ) Real.pi, jraw m t * Real.sin t) ≤
      ∫ t in Set.Icc (-Real.pi) Real.pi, |t| * jraw m t := by
  have hi (a b : ℝ) : IntegrableOn (fun t => |t| * jraw m t) (Set.Icc a b) :=
    (continuous_abs.mul (continuous_jraw m)).continuousOn.integrableOn_compact isCompact_Icc
  calc
    _ ≤ ∫ t in Set.Icc (0 : ℝ) Real.pi, |t| * jraw m t := by
      apply setIntegral_mono_on
        (((continuous_jraw m).mul Real.continuous_sin).continuousOn
          |>.integrableOn_compact isCompact_Icc)
        (hi 0 Real.pi) measurableSet_Icc
      intro t ht
      have h := mul_le_mul_of_nonneg_left (Real.sin_le ht.1) (jraw_nonneg m t)
      rw [abs_of_nonneg ht.1]
      change jraw m t * Real.sin t ≤ t * jraw m t
      nlinarith
    _ ≤ _ := by
      have hnonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
          0 ≤ |t| * jraw m t :=
        Filter.Eventually.of_forall (fun t => mul_nonneg (abs_nonneg t) (jraw_nonneg m t))
      have hsubset : Set.Icc (0 : ℝ) Real.pi ⊆ Set.Icc (-Real.pi) Real.pi := by
        intro t ht
        exact ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      exact setIntegral_mono_set (hi (-Real.pi) Real.pi) hnonneg
        (Filter.Eventually.of_forall (fun t ht => hsubset ht))

/-- If [m is at least two](hyp:hm), [the packet's Lebesgue integral over the unit
interval is at most 32π/m²](goal). -/
theorem packet_integral_upper (m : ℕ) (hm : 2 ≤ m) :
    (∫ x : unitInterval, packet m x) ≤ (32*Real.pi)/(m : ℝ)^2 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hfun : (fun t => anglePacket m t * Real.sin t) =
      fun t => (jraw m t * Real.sin t)/(m : ℝ)^4 := by
    funext t
    rw [anglePacket_eq_jraw m (by omega) t]
    ring
  rw [packet_integral_eq_angle, hfun, integral_div]
  calc
    _ ≤ (1/2 : ℝ) * ((64*Real.pi*(m : ℝ)^2)/(m : ℝ)^4) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_right
        ((sine_weighted_raw_le m).trans (raw_first_moment_le m (by omega))) (by positivity)
    _ = (32*Real.pi)/(m : ℝ)^2 := by field_simp [hmpos.ne']; ring

/-- If [m is at least two](hyp:hm), [the squared packet's Lebesgue integral over the
unit interval is at most 32π/m²](goal). -/
theorem packet_sq_integral_upper (m : ℕ) (hm : 2 ≤ m) :
    (∫ x : unitInterval, (packet m x)^2) ≤ (32*Real.pi)/(m : ℝ)^2 := by
  apply le_trans _ (packet_integral_upper m hm)
  apply integral_mono_ae (packet_sq_integrable m) (packet_integrable m)
  exact Filter.Eventually.of_forall (fun x => by
    have hx := packet_bounds m hm x
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])

/-- Suppose [g is continuous](hyp:hg) and [nonnegative on the unit interval](hyp:hg0),
[m is at least two](hyp:hm), and [c is nonnegative](hyp:hc). If [g((1 + cos t)/2)
is at least c for every t between zero and 1/m, inclusive](hyp:hwindow), then
[the Lebesgue integral of g over the unit interval is at least c/(π²m²)](goal). -/
theorem integral_lower_of_window (g : ℝ → ℝ) (hg : Continuous g)
    (hg0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x)
    (m : ℕ) (hm : 2 ≤ m) (c : ℝ) (hc : 0 ≤ c)
    (hwindow : ∀ t ∈ Set.Icc (0 : ℝ) (1 / (m : ℝ)), c ≤ g (cosineMap t)) :
    c/(Real.pi^2*(m : ℝ)^2) ≤ ∫ x : unitInterval, g (x : ℝ) := by
  let δ : ℝ := 1 / (m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hδhalf : δ ≤ 1/2 := (div_le_iff₀ hmpos).2 (by linarith)
  have hδπ : δ ≤ Real.pi := by linarith [Real.two_le_pi]
  have hcos := Real.cos_le_one_sub_mul_cos_sq
    (show |δ| ≤ Real.pi by rw [abs_of_nonneg hδ0]; exact hδπ)
  have hi (a b : ℝ) : IntegrableOn (fun t => g (cosineMap t)*Real.sin t) (Set.Icc a b) :=
    ((hg.comp cosineMap_continuous).mul Real.continuous_sin).continuousOn
      |>.integrableOn_compact isCompact_Icc
  have hlocal : (∫ t in Set.Icc (0 : ℝ) δ, c*Real.sin t) ≤
      ∫ t in Set.Icc (0 : ℝ) δ, g (cosineMap t)*Real.sin t := by
    apply setIntegral_mono_on
      ((continuous_const.mul Real.continuous_sin).continuousOn.integrableOn_compact isCompact_Icc)
      (hi 0 δ) measurableSet_Icc
    intro t ht
    exact mul_le_mul_of_nonneg_right (hwindow t ht)
      (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hδπ))
  have hglobal : (∫ t in Set.Icc (0 : ℝ) δ, g (cosineMap t)*Real.sin t) ≤
      ∫ t in Set.Icc (0 : ℝ) Real.pi, g (cosineMap t)*Real.sin t := by
    have hnonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) Real.pi),
        0 ≤ g (cosineMap t) * Real.sin t := by
      apply (ae_restrict_iff' measurableSet_Icc).2
      exact Filter.Eventually.of_forall (fun t ht =>
        mul_nonneg (hg0 _ (cosineMap_mem t))
          (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2))
    have hsubset : Set.Icc (0 : ℝ) δ ⊆ Set.Icc (0 : ℝ) Real.pi :=
      fun t ht => ⟨ht.1, ht.2.trans hδπ⟩
    exact setIntegral_mono_set (hi 0 Real.pi) hnonneg
      (Filter.Eventually.of_forall (fun t ht => hsubset ht))
  have hsinIntegral : (∫ t in Set.Icc (0 : ℝ) δ, c*Real.sin t) = c*(1-Real.cos δ) := by
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hδ0, integral_sin, Real.cos_zero]
  calc
    c/(Real.pi^2*(m : ℝ)^2) = (1/2 : ℝ) * (c*((2/Real.pi^2)*δ^2)) := by
      dsimp [δ]
      field_simp [hmpos.ne', Real.pi_pos.ne']
    _ ≤ (1/2 : ℝ) * (c*(1-Real.cos δ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hc
      linarith
    _ = (1/2 : ℝ) * (∫ t in Set.Icc (0 : ℝ) δ, c*Real.sin t) := by rw [hsinIntegral]
    _ ≤ (1/2 : ℝ) * (∫ t in Set.Icc (0 : ℝ) Real.pi, g (cosineMap t)*Real.sin t) :=
      mul_le_mul_of_nonneg_left (hlocal.trans hglobal) (by norm_num)
    _ = ∫ x : unitInterval, g (x : ℝ) := (integral_unitInterval_eq_angle g hg).symm

/-- The [common integral lower constant](goal) is the square of the fixed window
lower bound divided by π². -/
def lowerConstant : ℝ := windowLower^2 / Real.pi^2

/-- [The common integral lower constant is strictly positive](goal). -/
theorem lowerConstant_pos : 0 < lowerConstant := by
  unfold lowerConstant
  exact div_pos (sq_pos_of_pos windowLower_pos) (sq_pos_of_pos Real.pi_pos)

/-- If [m is at least two](hyp:hm), [the packet's Lebesgue integral over the unit
interval is at least the common integral lower constant divided by m²](goal). -/
theorem packet_integral_lower (m : ℕ) (hm : 2 ≤ m) :
    lowerConstant/(m : ℝ)^2 ≤ ∫ x : unitInterval, packet m x := by
  have hw2 : windowLower^2 ≤ windowLower := by
    nlinarith [mul_nonneg windowLower_pos.le (sub_nonneg.mpr windowLower_le_one)]
  have h := integral_lower_of_window (fun x => (q m).eval x) (q m).continuous
    (fun x _ => q_eval_nonneg m x) m hm (windowLower^2) (sq_nonneg _)
    (fun t ht => hw2.trans (anglePacket_lower_window m hm ht))
  simpa only [lowerConstant, div_div, packet] using h

/-- If [m is at least two](hyp:hm), [the squared packet's Lebesgue integral over the
unit interval is at least the common integral lower constant divided by m²](goal). -/
theorem packet_sq_integral_lower (m : ℕ) (hm : 2 ≤ m) :
    lowerConstant/(m : ℝ)^2 ≤ ∫ x : unitInterval, (packet m x)^2 := by
  have h := integral_lower_of_window (fun x => ((q m).eval x)^2) ((q m).continuous.pow 2)
    (fun x _ => sq_nonneg _) m hm (windowLower^2) (sq_nonneg _)
    (fun t ht => pow_le_pow_left₀ windowLower_pos.le (anglePacket_lower_window m hm ht) 2)
  simpa only [lowerConstant, div_div, packet] using h

/-- [There are positive constants a and b such that, for every natural number m at
least two, the Lebesgue integrals over the unit interval of both the packet and its
square lie between a/m² and b/m²](goal). -/
theorem packet_integral_scales :
    ∃ a > 0, ∃ b > 0, ∀ m : ℕ, 2 ≤ m →
      a/(m : ℝ)^2 ≤ (∫ x : unitInterval, packet m x) ∧
      (∫ x : unitInterval, packet m x) ≤ b/(m : ℝ)^2 ∧
      a/(m : ℝ)^2 ≤ (∫ x : unitInterval, (packet m x)^2) ∧
      (∫ x : unitInterval, (packet m x)^2) ≤ b/(m : ℝ)^2 := by
  refine ⟨lowerConstant, lowerConstant_pos, 32*Real.pi, by positivity, ?_⟩
  intro m hm
  exact ⟨packet_integral_lower m hm, packet_integral_upper m hm,
    packet_sq_integral_lower m hm, packet_sq_integral_upper m hm⟩

end
end Papers.CateLrNov22.Prior.LocalizedPolynomialNorms
