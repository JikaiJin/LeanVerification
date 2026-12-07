module
public import Papers.CateLrNov22.Prior.Helpers.GaussianFlatAngles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Actual scalar packets for the Gaussian flat family. The cosine change of
variables, including its Jacobian, connects their Gram integrals to the filled
translated and reflected angular packets. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior.GaussianFlatScalar
open MeasureTheory LocalizedPolynomialNorms GaussianFlatAngles
noncomputable section

/-- For [a natural-number cutoff](hyp:m), [a center angle](hyp:a), and
[an evaluation angle](hyp:t), the [reflected packet](goal) is the sum of the
angular packet at the evaluation angle minus the center and at the evaluation
angle plus the center. -/
def reflectedPacket (m : ℕ) (a t : ℝ) : ℝ :=
  anglePacket m (t-a) + anglePacket m (t+a)

/-- [The reflected packet is continuous in its evaluation angle](goal) for any
cutoff and center angle. -/
@[fun_prop] lemma reflectedPacket_continuous (m : ℕ) (a : ℝ) :
    Continuous (reflectedPacket m a) := by
  unfold reflectedPacket
  fun_prop

/-- [The reflected packet is nonnegative](goal) at every angle, for any cutoff
and center angle. -/
lemma reflectedPacket_nonneg (m : ℕ) (a t : ℝ) : 0 ≤ reflectedPacket m a t :=
  add_nonneg (anglePacket_nonneg m _) (anglePacket_nonneg m _)

/-- For [a natural-number cutoff](hyp:m), [a Gaussian scale](hyp:sigma),
[a center angle](hyp:a), and [a real evaluation point](hyp:x), the
[raw scalar packet](goal) is the square root of the cutoff times the Gaussian
factor $\exp(-x^2/(2\sigma^2))$ times the reflected packet evaluated at
$\arccos(2x-1)$. -/
def scalarPacketRaw (m : ℕ) (sigma a x : ℝ) : ℝ :=
  Real.sqrt m * Real.exp (-x^2/(2*sigma^2)) *
    reflectedPacket m a (Real.arccos (2*x-1))

/-- [The raw scalar packet is continuous on the real line](goal) for any
cutoff, Gaussian scale, and center angle. -/
@[fun_prop] lemma scalarPacketRaw_continuous (m : ℕ) (sigma a : ℝ) :
    Continuous (scalarPacketRaw m sigma a) := by
  unfold scalarPacketRaw
  fun_prop

/-- For [a natural-number cutoff](hyp:m), [a Gaussian scale](hyp:sigma), and
[a center angle](hyp:a), the [scalar packet](goal) is the raw scalar packet
restricted to the unit interval, regarded as a continuous function. -/
def scalarPacket (m : ℕ) (sigma a : ℝ) : C(unitInterval, ℝ) :=
  ⟨fun x => scalarPacketRaw m sigma a x, by fun_prop⟩

/-- [The scalar packet is nonnegative at every point of the unit interval](goal)
for any cutoff, Gaussian scale, and center angle. -/
lemma scalarPacket_nonneg (m : ℕ) (sigma a : ℝ) (x : unitInterval) :
    0 ≤ scalarPacket m sigma a x :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    (reflectedPacket_nonneg m a _)

/-- If [the evaluation angle lies in $[0,\pi]$](hyp:ht), then
[evaluating the raw scalar packet at the cosine map gives the square root of
the cutoff times the Gaussian factor at that point times the reflected packet
at the original angle](goal). -/
lemma scalarPacket_cosineMap (m : ℕ) (sigma a t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    scalarPacketRaw m sigma a (cosineMap t) =
      Real.sqrt m * Real.exp (-(cosineMap t)^2/(2*sigma^2)) * reflectedPacket m a t := by
  unfold scalarPacketRaw
  have he : 2*cosineMap t-1 = Real.cos t := by unfold cosineMap; ring
  rw [he, Real.arccos_cos ht.1 ht.2]

/-- [The integral over the unit interval of the product of two scalar packets
equals half the cutoff times their reflected-packet product integrated over
$[0,\pi]$, weighted by $\exp(-((1+\cos t)/2)^2/\sigma^2)\sin t$](goal). -/
lemma scalarPacket_gram_eq_angle (m : ℕ) (sigma a b : ℝ) :
    (∫ x : unitInterval, scalarPacket m sigma a x * scalarPacket m sigma b x) =
      (m : ℝ)/2 * ∫ t in Set.Icc (0 : ℝ) Real.pi,
        Real.exp (-(cosineMap t)^2/sigma^2) *
          reflectedPacket m a t * reflectedPacket m b t * Real.sin t := by
  have h := integral_unitInterval_eq_angle
    (fun x => scalarPacketRaw m sigma a x * scalarPacketRaw m sigma b x) (by fun_prop)
  change (∫ x : unitInterval, scalarPacketRaw m sigma a x * scalarPacketRaw m sigma b x) = _
  rw [h]
  have he : (∫ t in Set.Icc (0 : ℝ) Real.pi,
      (scalarPacketRaw m sigma a (cosineMap t) * scalarPacketRaw m sigma b (cosineMap t)) * Real.sin t) =
      (m : ℝ) * ∫ t in Set.Icc (0 : ℝ) Real.pi,
        Real.exp (-(cosineMap t)^2/sigma^2) *
          reflectedPacket m a t * reflectedPacket m b t * Real.sin t := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [scalarPacket_cosineMap m sigma a t ht, scalarPacket_cosineMap m sigma b t ht]
    have hexp : Real.exp (-(cosineMap t)^2/(2*sigma^2)) *
        Real.exp (-(cosineMap t)^2/(2*sigma^2)) = Real.exp (-(cosineMap t)^2/sigma^2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (Real.sqrt (m : ℝ))^2 *
          (Real.exp (-(cosineMap t)^2/(2*sigma^2)) * Real.exp (-(cosineMap t)^2/(2*sigma^2))) *
          reflectedPacket m a t * reflectedPacket m b t * Real.sin t := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg m), hexp]; ring
  rw [he]
  ring

/-- If [the angle lies in $[0,\pi]$](hyp:ht), then
[the product of the Gaussian weight at the cosine map and the sine of the
angle lies between zero and one](goal). -/
lemma angularWeight_bounds (sigma t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    0 ≤ Real.exp (-(cosineMap t)^2/sigma^2) * Real.sin t ∧
      Real.exp (-(cosineMap t)^2/sigma^2) * Real.sin t ≤ 1 := by
  have hsin := Real.sin_nonneg_of_mem_Icc ht
  have he : Real.exp (-(cosineMap t)^2/sigma^2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)
  exact ⟨mul_nonneg (Real.exp_pos _).le hsin,
    (mul_le_mul_of_nonneg_right he hsin).trans (by simpa using Real.sin_le_one t)⟩

/-- If [the cutoff is at least two](hyp:hm), [the first center](hyp:ha) and
[the second center](hyp:hb) lie in $[\pi/4,3\pi/4]$, and
[the centers are distinct](hyp:hab), then [the integral of their reflected-packet
product over $[0,\pi]$ is at most
$(4\pi/m)(2\pi/(m|a-b|))^4+(4/m)^4(4\pi/m)+\pi(4/m)^8$](goal). -/
lemma reflectedPacket_overlap_bound (m : ℕ) (hm : 2 ≤ m) (a b : ℝ)
    (ha : a ∈ Set.Icc (Real.pi/4) (3*Real.pi/4))
    (hb : b ∈ Set.Icc (Real.pi/4) (3*Real.pi/4)) (hab : a ≠ b) :
    (∫ t in Set.Icc (0 : ℝ) Real.pi, reflectedPacket m a t * reflectedPacket m b t) ≤
      (4*Real.pi/(m : ℝ))*(2*Real.pi/((m : ℝ)*|a-b|))^4 +
        (4/(m : ℝ))^4 * (4*Real.pi/(m : ℝ)) + Real.pi*(4/(m : ℝ))^8 := by
  let q : ℝ := (4/(m : ℝ))^4
  have hc (c : ℝ) : Continuous (fun t => anglePacket m (t-c)) := by fun_prop
  have hi (c : ℝ) := (hc c).integrableOn_Icc (μ := volume) (a := (0 : ℝ)) (b := Real.pi)
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
      reflectedPacket m a t * reflectedPacket m b t ≤
        anglePacket m (t-a)*anglePacket m (t-b) +
          q*(anglePacket m (t-a)+anglePacket m (t-b)) + q^2 := by
    have hqa := anglePacket_reflected_tail m hm t a ht ha
    have hqb := anglePacket_reflected_tail m hm t b ht hb
    have hcross1 := mul_le_mul_of_nonneg_left hqb (anglePacket_nonneg m (t-a))
    have hcross2 := mul_le_mul_of_nonneg_right hqa (anglePacket_nonneg m (t-b))
    have hcross3 := mul_le_mul hqa hqb (anglePacket_nonneg m (t+b)) (by positivity : 0 ≤ q)
    dsimp only [reflectedPacket]
    dsimp only [q] at *
    nlinarith
  calc
    _ ≤ ∫ t in Set.Icc (0 : ℝ) Real.pi,
        anglePacket m (t-a)*anglePacket m (t-b) +
          q*(anglePacket m (t-a)+anglePacket m (t-b)) + q^2 := by
      apply setIntegral_mono_on
      · exact ((reflectedPacket_continuous m a).mul (reflectedPacket_continuous m b)).integrableOn_Icc
      · exact (((hc a).mul (hc b)).add (continuous_const.mul ((hc a).add (hc b)))).add
          continuous_const |>.integrableOn_Icc
      · exact measurableSet_Icc
      · exact hpoint
    _ = (∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m (t-a)*anglePacket m (t-b)) +
        q*((∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m (t-a)) +
          (∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m (t-b))) + Real.pi*q^2 := by
      have hip : IntegrableOn (fun t => anglePacket m (t-a)*anglePacket m (t-b))
          (Set.Icc (0 : ℝ) Real.pi) volume := ((hc a).mul (hc b)).integrableOn_Icc
      have hiq : IntegrableOn (fun t => q*(anglePacket m (t-a)+anglePacket m (t-b)))
          (Set.Icc (0 : ℝ) Real.pi) volume := ((hi a).add (hi b)).const_mul q
      rw [integral_add (f := fun t => anglePacket m (t-a)*anglePacket m (t-b) +
          q*(anglePacket m (t-a)+anglePacket m (t-b))) (g := fun _ => q^2)
          (hip.add hiq) (integrableOn_const (s := Set.Icc (0 : ℝ) Real.pi) (hs := isCompact_Icc.measure_lt_top.ne)),
        integral_add (f := fun t => anglePacket m (t-a)*anglePacket m (t-b))
          (g := fun t => q*(anglePacket m (t-a)+anglePacket m (t-b))) hip hiq, integral_const_mul, integral_add (hi a) (hi b)]
      simp [Real.pi_pos.le, smul_eq_mul]
    _ ≤ _ := by
      have haa : a ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2, Real.pi_pos]⟩
      have hbb : b ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩
      have hov := anglePacket_overlap_bound m hm a b haa hbb hab
      have hmass := add_le_add (anglePacket_translated_mass m hm a) (anglePacket_translated_mass m hm b)
      have hqm := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ q)
      have hpow : q^2 = (4/(m : ℝ))^8 := by dsimp only [q]; ring
      rw [hpow]
      have he : 2*Real.pi/(m : ℝ)+2*Real.pi/(m : ℝ) = 4*Real.pi/(m : ℝ) := by ring
      rw [he] at hqm
      exact add_le_add (add_le_add hov hqm) le_rfl

/-- [The integral over the unit interval of the product of two scalar packets
is at most half the cutoff times the integral of their reflected-packet product
over $[0,\pi]$](goal). -/
lemma scalarPacket_gram_le_unweighted (m : ℕ) (sigma a b : ℝ) :
    (∫ x : unitInterval, scalarPacket m sigma a x * scalarPacket m sigma b x) ≤
      (m : ℝ)/2 * ∫ t in Set.Icc (0 : ℝ) Real.pi,
        reflectedPacket m a t * reflectedPacket m b t := by
  rw [scalarPacket_gram_eq_angle]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_on
  · apply Continuous.integrableOn_Icc
    fun_prop
  · apply Continuous.integrableOn_Icc
    fun_prop
  · exact measurableSet_Icc
  · intro t ht
    have hp := mul_nonneg (reflectedPacket_nonneg m a t) (reflectedPacket_nonneg m b t)
    have h := mul_le_mul_of_nonneg_right (angularWeight_bounds sigma t ht).2 hp
    nlinarith only [h]

/-- [Every scalar-packet Gram entry, the integral of a product of two scalar
packets over the unit interval, is nonnegative](goal). -/
lemma scalarPacket_gram_nonneg (m : ℕ) (sigma a b : ℝ) :
    0 ≤ ∫ x : unitInterval, scalarPacket m sigma a x * scalarPacket m sigma b x :=
  integral_nonneg fun x => mul_nonneg (scalarPacket_nonneg m sigma a x) (scalarPacket_nonneg m sigma b x)

/-- If [the cutoff is at least two](hyp:hm), [the first center](hyp:ha) and
[the second center](hyp:hb) lie in $[\pi/4,3\pi/4]$, and
[the centers are distinct](hyp:hab), then [the absolute scalar-packet Gram entry
is at most $(m/2)((4\pi/m)(2\pi/(m|a-b|))^4+(4/m)^4(4\pi/m)+\pi(4/m)^8)$](goal). -/
lemma scalarPacket_gram_off_diagonal (m : ℕ) (hm : 2 ≤ m) (sigma a b : ℝ)
    (ha : a ∈ Set.Icc (Real.pi/4) (3*Real.pi/4))
    (hb : b ∈ Set.Icc (Real.pi/4) (3*Real.pi/4)) (hab : a ≠ b) :
    |∫ x : unitInterval, scalarPacket m sigma a x * scalarPacket m sigma b x| ≤
      (m : ℝ)/2 * ((4*Real.pi/(m : ℝ))*(2*Real.pi/((m : ℝ)*|a-b|))^4 +
        (4/(m : ℝ))^4 * (4*Real.pi/(m : ℝ)) + Real.pi*(4/(m : ℝ))^8) := by
  rw [abs_of_nonneg (scalarPacket_gram_nonneg m sigma a b)]
  exact (scalarPacket_gram_le_unweighted m sigma a b).trans
    (mul_le_mul_of_nonneg_left (reflectedPacket_overlap_bound m hm a b ha hb hab) (by positivity))

/-- If [the cutoff is at least two](hyp:hm), then [the integral of the squared
scalar packet over the unit interval is at most $4\pi$](goal), for any Gaussian
scale and center angle. -/
lemma scalarPacket_gram_diagonal_upper (m : ℕ) (hm : 2 ≤ m) (sigma a : ℝ) :
    (∫ x : unitInterval, (scalarPacket m sigma a x)^2) ≤ 4*Real.pi := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpoint (t : ℝ) : (reflectedPacket m a t)^2 ≤
      2*(anglePacket m (t-a)+anglePacket m (t+a)) := by
    have hn := anglePacket_nonneg m (t-a)
    have hn' := anglePacket_nonneg m (t+a)
    have hu := anglePacket_le_one m hm (t-a)
    have hu' := anglePacket_le_one m hm (t+a)
    dsimp only [reflectedPacket]
    nlinarith [sq_nonneg (anglePacket m (t-a)-anglePacket m (t+a)),
      mul_nonneg hn (sub_nonneg.mpr hu), mul_nonneg hn' (sub_nonneg.mpr hu')]
  have hi1 : IntegrableOn (fun t => anglePacket m (t-a)) (Set.Icc (0 : ℝ) Real.pi) volume :=
    Continuous.integrableOn_Icc (by fun_prop)
  have hi2 : IntegrableOn (fun t => anglePacket m (t+a)) (Set.Icc (0 : ℝ) Real.pi) volume :=
    Continuous.integrableOn_Icc (by fun_prop)
  have hangle : (∫ t in Set.Icc (0 : ℝ) Real.pi, reflectedPacket m a t * reflectedPacket m a t) ≤
      2*((∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m (t-a)) +
        (∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m (t+a))) := by
    rw [← integral_add hi1 hi2, ← integral_const_mul]
    apply setIntegral_mono_on
    · apply Continuous.integrableOn_Icc
      fun_prop
    · apply Continuous.integrableOn_Icc
      fun_prop
    · exact measurableSet_Icc
    · intro t _
      simpa only [pow_two] using hpoint t
  have hmass : (∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m (t-a)) +
      (∫ t in Set.Icc (0 : ℝ) Real.pi, anglePacket m (t+a)) ≤ 4*Real.pi/(m : ℝ) := by
    have h1 := anglePacket_translated_mass m hm a
    have h2 := anglePacket_translated_mass m hm (-a)
    simp only [sub_neg_eq_add] at h2
    calc
      _ ≤ 2*Real.pi/(m : ℝ)+2*Real.pi/(m : ℝ) := add_le_add h1 h2
      _ = _ := by ring
  calc
    _ = ∫ x : unitInterval, scalarPacket m sigma a x * scalarPacket m sigma a x := by simp only [pow_two]
    _ ≤ _ := scalarPacket_gram_le_unweighted m sigma a a
    _ ≤ (m : ℝ)/2 * (2*(4*Real.pi/(m : ℝ))) :=
      mul_le_mul_of_nonneg_left (hangle.trans (mul_le_mul_of_nonneg_left hmass (by norm_num))) (by positivity)
    _ = _ := by field_simp

/-- For [a Gaussian scale](hyp:sigma), the [diagonal lower constant](goal) is
$\exp(-1/\sigma^2)\sin(\pi/8)$ times the square of the angular packet's
window lower constant. -/
def diagonalLower (sigma : ℝ) : ℝ :=
  Real.exp (-1/sigma^2) * Real.sin (Real.pi/8) * windowLower^2

/-- [The diagonal lower constant is strictly positive](goal) for every real
Gaussian scale. -/
lemma diagonalLower_pos (sigma : ℝ) : 0 < diagonalLower sigma := by
  have hs : 0 < Real.sin (Real.pi/8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  unfold diagonalLower
  exact mul_pos (mul_pos (Real.exp_pos _) hs) (pow_pos windowLower_pos _)

/-- If [the cutoff is at least seven](hyp:hm),
[the center lies in $[\pi/4,3\pi/4]$](hyp:ha), and
[the evaluation angle is within one reciprocal cutoff of the center](hyp:ht),
then [the evaluation angle lies in $[\pi/8,7\pi/8]$](goal). -/
lemma scalarPacket_window_interior (m : ℕ) (hm : 7 ≤ m) (a t : ℝ)
    (ha : a ∈ Set.Icc (Real.pi/4) (3*Real.pi/4))
    (ht : t ∈ Set.Icc (a-1/(m : ℝ)) (a+1/(m : ℝ))) :
    t ∈ Set.Icc (Real.pi/8) (7*Real.pi/8) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmR : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have heps : 1/(m : ℝ) ≤ Real.pi/8 :=
    (div_le_iff₀ hmpos).mpr (by nlinarith [Real.two_le_pi])
  constructor <;> linarith [ha.1, ha.2, ht.1, ht.2]

/-- If [the angle lies in $[\pi/8,7\pi/8]$](hyp:ht), then
[its sine is at least $\sin(\pi/8)$](goal). -/
lemma sin_lower_interior_window (t : ℝ)
    (ht : t ∈ Set.Icc (Real.pi/8) (7*Real.pi/8)) :
    Real.sin (Real.pi/8) ≤ Real.sin t := by
  by_cases h : t ≤ Real.pi/2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h ht.1
  · rw [← Real.sin_pi_sub t]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith [ht.2])

/-- [The Gaussian weight at the cosine map is at least
$\exp(-1/\sigma^2)$](goal), for every real angle and Gaussian scale. -/
lemma angular_gaussian_weight_lower (sigma t : ℝ) :
    Real.exp (-1/sigma^2) ≤ Real.exp (-(cosineMap t)^2/sigma^2) := by
  apply Real.exp_le_exp.mpr
  have hx := cosineMap_mem t
  have hx2 : (cosineMap t)^2 ≤ 1 := by nlinarith [hx.1, hx.2]
  exact div_le_div_of_nonneg_right (by linarith : (-1 : ℝ) ≤ -(cosineMap t)^2) (sq_nonneg sigma)

/-- If [the cutoff is at least seven](hyp:hm) and
[the center lies in $[\pi/4,3\pi/4]$](hyp:ha), then
[the integral of the squared scalar packet over the unit interval is at least
the diagonal lower constant for its Gaussian scale](goal). -/
lemma scalarPacket_gram_diagonal_lower (m : ℕ) (hm : 7 ≤ m) (sigma a : ℝ)
    (ha : a ∈ Set.Icc (Real.pi/4) (3*Real.pi/4)) :
    diagonalLower sigma ≤ ∫ x : unitInterval, (scalarPacket m sigma a x)^2 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let W := Set.Icc (a-1/(m : ℝ)) (a+1/(m : ℝ))
  let f : ℝ → ℝ := fun t => Real.exp (-(cosineMap t)^2/sigma^2) *
    reflectedPacket m a t * reflectedPacket m a t * Real.sin t
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hwsub : W ⊆ Set.Icc (0 : ℝ) Real.pi := by
    intro t ht
    have h := scalarPacket_window_interior m hm a t ha ht
    exact ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩
  have hpoint (t : ℝ) (ht : t ∈ W) : diagonalLower sigma ≤ f t := by
    have hinterior := scalarPacket_window_interior m hm a t ha ht
    have ht0 := hwsub ht
    have hsin := sin_lower_interior_window t hinterior
    have hspos : 0 ≤ Real.sin (Real.pi/8) :=
      Real.sin_nonneg_of_mem_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hweight := mul_le_mul (angular_gaussian_weight_lower sigma t) hsin
      hspos (Real.exp_pos _).le
    have hp : windowLower ≤ reflectedPacket m a t := by
      have hdist : |t-a| ≤ 1/(m : ℝ) := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hlow := anglePacket_lower_window m (by omega) ⟨abs_nonneg (t-a), hdist⟩
      rw [anglePacket_abs] at hlow
      exact hlow.trans (le_add_of_nonneg_right (anglePacket_nonneg m (t+a)))
    have hsq := pow_le_pow_left₀ windowLower_pos.le hp 2
    have hmul := mul_le_mul hweight hsq (sq_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc ht0))
    dsimp only [diagonalLower, f]
    nlinarith only [hmul]
  have hwindow : diagonalLower sigma * (2/(m : ℝ)) ≤ ∫ t in W, f t := by
    have h := setIntegral_mono_on
      (f := fun _ : ℝ => diagonalLower sigma) (g := f)
      (integrableOn_const (μ := volume) (s := W) (hs := isCompact_Icc.measure_lt_top.ne))
        (hf.integrableOn_Icc (μ := volume))
      measurableSet_Icc hpoint
    have hlen : (a+1/(m : ℝ))-(a-1/(m : ℝ)) = 2/(m : ℝ) := by ring
    simpa only [integral_const, measureReal_def, Measure.restrict_apply_univ, W, Real.volume_Icc, hlen,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2/(m : ℝ)), smul_eq_mul, mul_comm] using h
  have hfull : (∫ t in W, f t) ≤ ∫ t in Set.Icc (0 : ℝ) Real.pi, f t := by
    apply setIntegral_mono_set hf.integrableOn_Icc
    · exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
        dsimp only [f]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (reflectedPacket_nonneg m a t)) (reflectedPacket_nonneg m a t))
          (Real.sin_nonneg_of_mem_Icc ht)
    · exact Filter.Eventually.of_forall fun t ht => hwsub ht
  rw [show (fun x : unitInterval => (scalarPacket m sigma a x)^2) =
    (fun x => scalarPacket m sigma a x * scalarPacket m sigma a x) by funext x; ring,
    scalarPacket_gram_eq_angle]
  change diagonalLower sigma ≤ (m : ℝ)/2 * ∫ t in Set.Icc (0 : ℝ) Real.pi, f t
  have h := mul_le_mul_of_nonneg_left (hwindow.trans hfull) (by positivity : 0 ≤ (m : ℝ)/2)
  have he : (m : ℝ)/2*(diagonalLower sigma*(2/(m : ℝ))) = diagonalLower sigma := by field_simp
  rwa [he] at h

end
end Papers.CateLrNov22.Prior.GaussianFlatScalar
