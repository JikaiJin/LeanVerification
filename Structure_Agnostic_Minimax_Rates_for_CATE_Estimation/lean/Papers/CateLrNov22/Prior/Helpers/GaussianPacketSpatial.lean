module

public import Papers.CateLrNov22.Prior.Helpers.LocalizedPolynomialNorms
public import Papers.CateLrNov22.Prior.Helpers.GaussianPolynomialCoercivity
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Spatial tensor packet for the actual Gaussian weight and uniform cube measure.
All norm constants precede the polynomial order. The multivariate polynomial
and its finite coefficients are constructed explicitly. This module supplies
spatial and polynomial data, not canonical-H realization or its RKHS norm bound.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior.GaussianPacketSpatial

open MeasureTheory Polynomial
open Papers.CateLrNov22.Prior.LegendreBounds
open Papers.CateLrNov22.Prior.LocalizedPolynomial
open scoped BigOperators ENNReal

noncomputable section

/-- For [dimension d](hyp:d), [order m](hyp:m), and [a point x in the unit cube](hyp:x),
the [tensor packet](goal) is the product of the one-dimensional order-m packets
evaluated at the coordinates of x. -/
def tensorPacket (d m : ℕ) (x : Cube d) : ℝ := ∏ j : Fin d, packet m (x j)

/-- For [dimension d](hyp:d), [Gaussian bandwidth σ](hyp:σ), [order m](hyp:m), and
[a point x in the unit cube](hyp:x), the [raw packet](goal) is the Gaussian weight
at x multiplied by the tensor packet at x. -/
def rawPacket (d : ℕ) (σ : ℝ) (m : ℕ) (x : Cube d) : ℝ :=
  WeightedPolynomial.weight d σ x * tensorPacket d m x

/-- For [dimension d](hyp:d) and [Gaussian bandwidth σ](hyp:σ), the
[weight lower bound](goal) is exp(−d/(2σ²)). -/
def weightLower (d : ℕ) (σ : ℝ) : ℝ := Real.exp (-(d : ℝ)/(2*σ^2))

/-- [The weight lower bound is strictly positive for every dimension and bandwidth](goal). -/
theorem weightLower_pos (d : ℕ) (σ : ℝ) : 0 < weightLower d σ := Real.exp_pos _

/-- [The tensor packet is nonnegative at every point of the unit cube, for every
dimension and order](goal). -/
theorem tensorPacket_nonneg (d m : ℕ) (x : Cube d) : 0 ≤ tensorPacket d m x :=
  Finset.prod_nonneg (fun j _ => q_eval_nonneg m (x j : ℝ))

/-- If [the order m is at least two](hyp:hm), [the tensor packet is at most one
at every point of the d-dimensional unit cube](goal). -/
theorem tensorPacket_le_one (d m : ℕ) (hm : 2 ≤ m) (x : Cube d) : tensorPacket d m x ≤ 1 := by
  calc
    _ ≤ ∏ _j : Fin d, (1 : ℝ) := Finset.prod_le_prod
      (fun j _ => (packet_bounds m hm (x j)).1) (fun j _ => (packet_bounds m hm (x j)).2)
    _ = 1 := by simp

/-- [The tensor packet is continuous on the unit cube for every dimension and order](goal). -/
@[fun_prop] theorem tensorPacket_continuous (d m : ℕ) : Continuous (tensorPacket d m) := by
  unfold tensorPacket
  exact continuous_finsetProd _ (fun j _ => (packet_continuous m).comp (continuous_apply j))

/-- If [the order m is at least two](hyp:hm), [the tensor packet equals one at
the cube corner whose coordinates are all one](goal). -/
theorem tensorPacket_endpoint (d m : ℕ) (hm : 2 ≤ m) : tensorPacket d m (fun _ => 1) = 1 := by
  simp [tensorPacket, packet_endpoint m hm]

/-- [The Gaussian-weighted raw packet is continuous on the unit cube for every
dimension, bandwidth, and order](goal). -/
@[fun_prop] theorem rawPacket_continuous (d : ℕ) (σ : ℝ) (m : ℕ) : Continuous (rawPacket d σ m) :=
  (WeightedPolynomial.continuous_weight d σ).mul (tensorPacket_continuous d m)

/-- For [any nonnegative extended-real exponent p](hyp:p), [the raw packet belongs
to Lᵖ under the uniform cube measure for every dimension, bandwidth, and order](goal). -/
theorem rawPacket_memLp (d : ℕ) (σ : ℝ) (m : ℕ) (p : ℝ≥0∞) :
    MemLp (rawPacket d σ m) p (WeightedPolynomial.cubeMeasure d) :=
  WeightedPolynomial.continuous_cube_memLp d _ (rawPacket_continuous d σ m) p

/-- [The raw packet is nonnegative at every point of the unit cube for every
dimension, bandwidth, and order](goal). -/
theorem rawPacket_nonneg (d : ℕ) (σ : ℝ) (m : ℕ) (x : Cube d) : 0 ≤ rawPacket d σ m x :=
  mul_nonneg (Real.exp_pos _).le (tensorPacket_nonneg d m x)

/-- If [the Gaussian bandwidth σ is positive](hyp:hσ), [the raw packet at any
cube point lies between the weight lower bound times the tensor packet and the
tensor packet itself](goal). -/
theorem rawPacket_comparison (d : ℕ) (σ : ℝ) (hσ : 0 < σ) (m : ℕ) (x : Cube d) :
    weightLower d σ * tensorPacket d m x ≤ rawPacket d σ m x ∧
      rawPacket d σ m x ≤ tensorPacket d m x := by
  have hw := WeightedPolynomial.weight_bounds d σ hσ x
  constructor
  · exact mul_le_mul_of_nonneg_right hw.1 (tensorPacket_nonneg d m x)
  · change WeightedPolynomial.weight d σ x * tensorPacket d m x ≤ tensorPacket d m x
    calc
      _ ≤ 1 * tensorPacket d m x := mul_le_mul_of_nonneg_right hw.2 (tensorPacket_nonneg d m x)
      _ = _ := one_mul _

/-- If [the Gaussian bandwidth σ is positive](hyp:hσ) and [the order m is at
least two](hyp:hm), [the raw packet is at most one at every cube point](goal). -/
theorem rawPacket_le_one (d : ℕ) (σ : ℝ) (hσ : 0 < σ) (m : ℕ) (hm : 2 ≤ m) (x : Cube d) :
    rawPacket d σ m x ≤ 1 :=
  ((rawPacket_comparison d σ hσ m x).2).trans (tensorPacket_le_one d m hm x)

/-- [The integral of the tensor packet under the uniform d-dimensional cube
measure equals the d-th power of the one-dimensional packet integral](goal). -/
theorem tensorPacket_integral (d m : ℕ) :
    (∫ x, tensorPacket d m x ∂WeightedPolynomial.cubeMeasure d) =
      (∫ t : unitInterval, packet m t)^d := by
  unfold tensorPacket WeightedPolynomial.cubeMeasure Papers.CateLrNov22.Prior.cubeMeasure
  rw [integral_fintype_prod_eq_prod]
  simp

/-- [The integral of the squared tensor packet under the uniform d-dimensional
cube measure equals the d-th power of the integral of the squared one-dimensional
packet](goal). -/
theorem tensorPacket_sq_integral (d m : ℕ) :
    (∫ x, (tensorPacket d m x)^2 ∂WeightedPolynomial.cubeMeasure d) =
      (∫ t : unitInterval, (packet m t)^2)^d := by
  have hfun : (fun x : Cube d => (tensorPacket d m x)^2) =
      fun x => ∏ j : Fin d, (packet m (x j))^2 := by
    funext x
    simp only [tensorPacket, pow_two, Finset.prod_mul_distrib]
  rw [hfun, WeightedPolynomial.cubeMeasure, Papers.CateLrNov22.Prior.cubeMeasure]
  rw [integral_fintype_prod_eq_prod (fun (_j : Fin d) (t : unitInterval) => (packet m t)^2)]
  simp

/-- [There are positive constants a and b, depending only on the dimension d,
such that for every order m at least two, both the integral of the tensor packet
and the integral of its square lie between a/m^(2d) and b/m^(2d)](goal). -/
theorem tensorPacket_integral_scales (d : ℕ) :
    ∃ a > 0, ∃ b > 0, ∀ m : ℕ, 2 ≤ m →
      a/(m : ℝ)^(2*d) ≤ (∫ x, tensorPacket d m x ∂WeightedPolynomial.cubeMeasure d) ∧
      (∫ x, tensorPacket d m x ∂WeightedPolynomial.cubeMeasure d) ≤ b/(m : ℝ)^(2*d) ∧
      a/(m : ℝ)^(2*d) ≤ (∫ x, (tensorPacket d m x)^2 ∂WeightedPolynomial.cubeMeasure d) ∧
      (∫ x, (tensorPacket d m x)^2 ∂WeightedPolynomial.cubeMeasure d) ≤ b/(m : ℝ)^(2*d) := by
  obtain ⟨a, ha, b, hb, h⟩ := LocalizedPolynomialNorms.packet_integral_scales
  refine ⟨a^d, pow_pos ha _, b^d, pow_pos hb _, ?_⟩
  intro m hm
  obtain ⟨h1, h2, h3, h4⟩ := h m hm
  rw [tensorPacket_integral, tensorPacket_sq_integral]
  have hp1 := pow_le_pow_left₀ (by positivity : 0 ≤ a/(m : ℝ)^2) h1 d
  have hp2 := pow_le_pow_left₀
    (integral_nonneg (fun x : unitInterval => (packet_bounds m hm x).1)) h2 d
  have hp3 := pow_le_pow_left₀ (by positivity : 0 ≤ a/(m : ℝ)^2) h3 d
  have hp4 := pow_le_pow_left₀
    (integral_nonneg (fun x : unitInterval => sq_nonneg (packet m x))) h4 d
  simpa only [div_pow, ← pow_mul] using And.intro hp1 (And.intro hp2 (And.intro hp3 hp4))

/-- If [the bandwidth σ is positive](hyp:hσ), [the raw packet integral lies
between the tensor packet integral times the weight lower bound and the tensor
packet integral itself, while the integral of the squared raw packet lies between
the integral of the squared tensor packet times the squared weight lower bound
and the integral of the squared tensor packet itself](goal). -/
theorem rawPacket_moment_comparison (d : ℕ) (σ : ℝ) (hσ : 0 < σ) (m : ℕ) :
    weightLower d σ * (∫ x, tensorPacket d m x ∂WeightedPolynomial.cubeMeasure d) ≤
      (∫ x, rawPacket d σ m x ∂WeightedPolynomial.cubeMeasure d) ∧
    (∫ x, rawPacket d σ m x ∂WeightedPolynomial.cubeMeasure d) ≤
      (∫ x, tensorPacket d m x ∂WeightedPolynomial.cubeMeasure d) ∧
    (weightLower d σ)^2 * (∫ x, (tensorPacket d m x)^2 ∂WeightedPolynomial.cubeMeasure d) ≤
      (∫ x, (rawPacket d σ m x)^2 ∂WeightedPolynomial.cubeMeasure d) ∧
    (∫ x, (rawPacket d σ m x)^2 ∂WeightedPolynomial.cubeMeasure d) ≤
      (∫ x, (tensorPacket d m x)^2 ∂WeightedPolynomial.cubeMeasure d) := by
  have ht := WeightedPolynomial.continuous_cube_integrable d _ (tensorPacket_continuous d m)
  have hr := WeightedPolynomial.continuous_cube_integrable d _ (rawPacket_continuous d σ m)
  have ht2 := WeightedPolynomial.continuous_cube_integrable d _
    ((tensorPacket_continuous d m).pow 2)
  have hr2 := WeightedPolynomial.continuous_cube_integrable d _ ((rawPacket_continuous d σ m).pow 2)
  have hl (x : Cube d) := (rawPacket_comparison d σ hσ m x).1
  have hu (x : Cube d) := (rawPacket_comparison d σ hσ m x).2
  constructor
  · rw [← integral_const_mul]
    exact integral_mono_ae (ht.const_mul _) hr (Filter.Eventually.of_forall hl)
  constructor
  · exact integral_mono_ae hr ht (Filter.Eventually.of_forall hu)
  constructor
  · rw [← integral_const_mul]
    apply integral_mono_ae (ht2.const_mul _) hr2
    exact Filter.Eventually.of_forall (fun x => by
      change (weightLower d σ)^2 * (tensorPacket d m x)^2 ≤ (rawPacket d σ m x)^2
      have h := pow_le_pow_left₀
        (mul_nonneg (weightLower_pos d σ).le (tensorPacket_nonneg d m x)) (hl x) 2
      rw [mul_pow] at h
      exact h)
  · exact integral_mono_ae hr2 ht2 (Filter.Eventually.of_forall (fun x =>
      pow_le_pow_left₀ (rawPacket_nonneg d σ m x) (hu x) 2))

/-- If [the bandwidth σ is positive](hyp:hσ), [there are positive constants a
and b, fixed before choosing the order m, such that for every m at least two both
the raw packet integral and the integral of its square lie between a/m^(2d) and
b/m^(2d)](goal). -/
theorem rawPacket_integral_scales (d : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ∃ a > 0, ∃ b > 0, ∀ m : ℕ, 2 ≤ m →
      a/(m : ℝ)^(2*d) ≤ (∫ x, rawPacket d σ m x ∂WeightedPolynomial.cubeMeasure d) ∧
      (∫ x, rawPacket d σ m x ∂WeightedPolynomial.cubeMeasure d) ≤ b/(m : ℝ)^(2*d) ∧
      a/(m : ℝ)^(2*d) ≤ (∫ x, (rawPacket d σ m x)^2 ∂WeightedPolynomial.cubeMeasure d) ∧
      (∫ x, (rawPacket d σ m x)^2 ∂WeightedPolynomial.cubeMeasure d) ≤ b/(m : ℝ)^(2*d) := by
  obtain ⟨a, ha, b, hb, h⟩ := tensorPacket_integral_scales d
  let L := weightLower d σ
  let c := min L (L^2)
  have hL : 0 < L := weightLower_pos d σ
  have hc : 0 < c := lt_min hL (sq_pos_of_pos hL)
  refine ⟨c*a, mul_pos hc ha, b, hb, ?_⟩
  intro m hm
  obtain ⟨h1,h2,h3,h4⟩ := h m hm
  obtain ⟨g1,g2,g3,g4⟩ := rawPacket_moment_comparison d σ hσ m
  have hlo1 : c*a/(m : ℝ)^(2*d) ≤ L*(a/(m : ℝ)^(2*d)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have hlo2 : c*a/(m : ℝ)^(2*d) ≤ L^2*(a/(m : ℝ)^(2*d)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  exact ⟨hlo1.trans ((mul_le_mul_of_nonneg_left h1 hL.le).trans g1),
    g2.trans h2, hlo2.trans ((mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans g3), g4.trans h4⟩

/-- For [dimension d](hyp:d), [bandwidth σ](hyp:σ), and [order m](hyp:m), the
[raw L² element](goal) is the equivalence class of the raw packet under the
uniform cube measure. -/
def rawL2 (d : ℕ) (σ : ℝ) (m : ℕ) : Lp ℝ 2 (WeightedPolynomial.cubeMeasure d) :=
  (rawPacket_memLp d σ m 2).toLp (rawPacket d σ m)

/-- [The squared norm of the raw L² element equals the integral of the squared
raw packet under the uniform cube measure](goal). -/
theorem rawL2_norm_sq (d : ℕ) (σ : ℝ) (m : ℕ) :
    ‖rawL2 d σ m‖^2 = ∫ x, (rawPacket d σ m x)^2 ∂WeightedPolynomial.cubeMeasure d :=
  WeightedPolynomial.norm_toLp_sq_eq_integral_sq d _ (rawPacket_memLp d σ m 2)

/-- [The norm of the raw L² element equals the L² seminorm of the raw packet
under the uniform cube measure, expressed as a real number](goal). -/
theorem rawL2_norm_eq_eLpNorm (d : ℕ) (σ : ℝ) (m : ℕ) :
    ‖rawL2 d σ m‖ = (eLpNorm (rawPacket d σ m) 2 (WeightedPolynomial.cubeMeasure d)).toReal := by
  rw [rawL2, Lp.norm_toLp]

/-- [The L¹ seminorm of the raw packet, expressed as a real number, equals its
integral under the uniform cube measure](goal). -/
theorem rawPacket_L1_eq_integral (d : ℕ) (σ : ℝ) (m : ℕ) :
    (eLpNorm (rawPacket d σ m) 1 (WeightedPolynomial.cubeMeasure d)).toReal =
      ∫ x, rawPacket d σ m x ∂WeightedPolynomial.cubeMeasure d := by
  have hm := rawPacket_memLp d σ m 1
  rw [toReal_eLpNorm hm.aestronglyMeasurable, lpNorm_one_eq_integral_norm hm.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => Real.norm_of_nonneg (rawPacket_nonneg d σ m x))

/-- If [the bandwidth σ is positive](hyp:hσ) and [the order m is at least
two](hyp:hm), [the essential supremum of the absolute raw packet under the
uniform cube measure lies between the weight lower bound and one](goal). -/
theorem rawPacket_Linfty_bounds (d : ℕ) (σ : ℝ) (hσ : 0 < σ) (m : ℕ) (hm : 2 ≤ m) :
    weightLower d σ ≤ (eLpNorm (rawPacket d σ m) ∞ (WeightedPolynomial.cubeMeasure d)).toReal ∧
      (eLpNorm (rawPacket d σ m) ∞ (WeightedPolynomial.cubeMeasure d)).toReal ≤ 1 := by
  let R := (eLpNorm (rawPacket d σ m) ∞ (WeightedPolynomial.cubeMeasure d)).toReal
  have hmem := rawPacket_memLp d σ m ∞
  have ha : ∀ᵐ x ∂WeightedPolynomial.cubeMeasure d, rawPacket d σ m x ≤ R := by
    have h := ae_le_lpNorm_exponent_top hmem
    rw [← toReal_eLpNorm hmem.aestronglyMeasurable] at h
    exact h.mono (fun x hx => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hx))
  have hmin : (fun x => min (rawPacket d σ m x) R) = rawPacket d σ m :=
    (Continuous.ae_eq_iff_eq (μ := WeightedPolynomial.cubeMeasure d)
      ((rawPacket_continuous d σ m).min continuous_const) (rawPacket_continuous d σ m)).1
      (ha.mono (fun x hx => min_eq_left hx))
  have hpoint (x : Cube d) : rawPacket d σ m x ≤ R := by
    calc
      _ = min (rawPacket d σ m x) R := (congrFun hmin x).symm
      _ ≤ R := min_le_right _ _
  constructor
  · have hcorner := (rawPacket_comparison d σ hσ m (fun _ => 1)).1
    rw [tensorPacket_endpoint d m hm, mul_one] at hcorner
    exact hcorner.trans (hpoint _)
  · have he : eLpNorm (rawPacket d σ m) ∞ (WeightedPolynomial.cubeMeasure d) ≤
        ENNReal.ofReal 1 := by
      rw [eLpNorm_exponent_top]
      apply eLpNormEssSup_le_of_ae_bound
      exact Filter.Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (rawPacket_nonneg d σ m x)] using
          rawPacket_le_one d σ hσ m hm x)
    have hr := (ENNReal.toReal_le_toReal hmem.eLpNorm_ne_top ENNReal.ofReal_ne_top).2 he
    simpa using hr

/-- If [the bandwidth σ is positive](hyp:hσ), [there are positive constants a
and b, fixed before choosing m, such that for every m at least two the raw
packet's L¹ norm lies between a/m^(2d) and b/m^(2d), its L² norm lies between
√a/m^d and √b/m^d, and its essential supremum lies between the weight lower
bound and one, all under the uniform cube measure](goal). -/
theorem spatial_norm_scales (d : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ∃ a > 0, ∃ b > 0, ∀ m : ℕ, 2 ≤ m →
      a/(m : ℝ)^(2*d) ≤ (eLpNorm (rawPacket d σ m) 1 (WeightedPolynomial.cubeMeasure d)).toReal ∧
      (eLpNorm (rawPacket d σ m) 1 (WeightedPolynomial.cubeMeasure d)).toReal ≤ b/(m : ℝ)^(2*d) ∧
      Real.sqrt a/(m : ℝ)^d ≤
        (eLpNorm (rawPacket d σ m) 2 (WeightedPolynomial.cubeMeasure d)).toReal ∧
      (eLpNorm (rawPacket d σ m) 2 (WeightedPolynomial.cubeMeasure d)).toReal ≤
        Real.sqrt b/(m : ℝ)^d ∧
      weightLower d σ ≤ (eLpNorm (rawPacket d σ m) ∞ (WeightedPolynomial.cubeMeasure d)).toReal ∧
      (eLpNorm (rawPacket d σ m) ∞ (WeightedPolynomial.cubeMeasure d)).toReal ≤ 1 := by
  obtain ⟨a, ha, b, hb, h⟩ := rawPacket_integral_scales d σ hσ
  refine ⟨a, ha, b, hb, ?_⟩
  intro m hm
  obtain ⟨h1,h2,h3,h4⟩ := h m hm
  have hpow : ((m : ℝ)^d)^2 = (m : ℝ)^(2*d) := by rw [← pow_mul]; congr 1; omega
  have hlow : Real.sqrt a/(m : ℝ)^d ≤ ‖rawL2 d σ m‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
    rw [div_pow, Real.sq_sqrt ha.le, hpow, rawL2_norm_sq]
    exact h3
  have hupp : ‖rawL2 d σ m‖ ≤ Real.sqrt b/(m : ℝ)^d := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [div_pow, Real.sq_sqrt hb.le, hpow, rawL2_norm_sq]
    exact h4
  rw [rawL2_norm_eq_eLpNorm] at hlow hupp
  rw [← rawPacket_L1_eq_integral] at h1 h2
  exact ⟨h1,h2,hlow,hupp,(rawPacket_Linfty_bounds d σ hσ m hm).1,
    (rawPacket_Linfty_bounds d σ hσ m hm).2⟩

/-- For [dimension d](hyp:d) and [order m](hyp:m), the [coefficient index
set](goal) consists of choices of one integer exponent per coordinate, each
between zero and the degree of the one-dimensional polynomial q of order m. -/
abbrev CoeffIndex (d m : ℕ) := Fin d → Fin ((q m).natDegree+1)

/-- For [dimension d](hyp:d), [order m](hyp:m), and [a choice a of a bounded
exponent for each coordinate](hyp:a), the [tensor exponent vector](goal) records
these choices as nonnegative integer exponents of a multivariate monomial. -/
def tensorExponent (d m : ℕ) (a : CoeffIndex d m) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (a j).val)

/-- [Coordinate j of the tensor exponent vector is exactly the integer exponent
chosen by the coefficient index at coordinate j](goal). -/
theorem tensorExponent_apply (d m : ℕ) (a : CoeffIndex d m) (j : Fin d) :
    tensorExponent d m a j = (a j).val := rfl

/-- [Distinct coefficient indices give distinct tensor exponent vectors for
every dimension and order](goal). -/
theorem tensorExponent_injective (d m : ℕ) : Function.Injective (tensorExponent d m) := by
  intro a b hab
  funext j
  apply Fin.ext
  exact congrArg (fun z : Fin d →₀ ℕ => z j) hab

/-- For [dimension d](hyp:d), [order m](hyp:m), and [a coordinatewise choice a
of exponents](hyp:a), the [tensor coefficient](goal) is the product of the
corresponding coefficients of the one-dimensional polynomial q of order m. -/
def tensorCoefficient (d m : ℕ) (a : CoeffIndex d m) : ℝ :=
  ∏ j : Fin d, (q m).coeff (a j).val

/-- For [dimension d](hyp:d) and [order m](hyp:m), the [tensor polynomial](goal)
is the sum over all coefficient indices of the monomial with that index's exponent
vector and tensor coefficient, including the empty tensor when d is zero. -/
def tensorPolynomial (d m : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ a : CoeffIndex d m, MvPolynomial.monomial (tensorExponent d m a) (tensorCoefficient d m a)

/-- [The coefficient of the tensor polynomial at the exponent vector associated
with a coefficient index equals that index's tensor coefficient](goal). -/
theorem tensorPolynomial_coeff (d m : ℕ) (a : CoeffIndex d m) :
    (tensorPolynomial d m).coeff (tensorExponent d m a) = tensorCoefficient d m a := by
  classical
  simp [tensorPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    (tensorExponent_injective d m).eq_iff]

/-- If [an exponent vector s has a nonzero coefficient in the tensor
polynomial](hyp:hs), [some coefficient index has tensor exponent vector exactly
equal to s](goal). -/
theorem tensorPolynomial_support (d m : ℕ) {s : Fin d →₀ ℕ}
    (hs : s ∈ (tensorPolynomial d m).support) : ∃ a : CoeffIndex d m, tensorExponent d m a = s := by
  classical
  by_contra h
  have hne : ∀ a : CoeffIndex d m, tensorExponent d m a ≠ s := by simpa using h
  have hz : (tensorPolynomial d m).coeff s = 0 := by
    simp [tensorPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hne]
  exact (MvPolynomial.mem_support_iff.mp hs) hz

/-- If [an exponent vector s has a nonzero coefficient in the tensor
polynomial](hyp:hs), [its exponent in every coordinate j is at most 2(m − 1),
with natural-number subtraction](goal). -/
theorem tensorPolynomial_support_degree (d m : ℕ) (s : Fin d →₀ ℕ)
    (hs : s ∈ (tensorPolynomial d m).support) (j : Fin d) : s j ≤ 2*(m-1) := by
  obtain ⟨a, rfl⟩ := tensorPolynomial_support d m hs
  exact (Nat.le_of_lt_succ (a j).isLt).trans (q_natDegree_le m)

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
/-- [The degree of the tensor polynomial in each coordinate j is at most
2(m − 1), with natural-number subtraction](goal). -/
theorem tensorPolynomial_degree (d m : ℕ) (j : Fin d) :
    (tensorPolynomial d m).degreeOf j ≤ 2*(m-1) :=
  MvPolynomial.degreeOf_le_iff.2 (fun s hs => tensorPolynomial_support_degree d m s hs j)

/-- [The value of the univariate packet polynomial of order m at x equals the
finite sum of its coefficients times the corresponding powers of x, from degree
zero through its natural degree](goal). -/
theorem q_eval_fin (m : ℕ) (x : ℝ) :
    (q m).eval x = ∑ k : Fin ((q m).natDegree+1), (q m).coeff k.val*x^k.val := by
  calc
    _ = ∑ k ∈ Finset.range ((q m).natDegree+1), (q m).coeff k*x^k := Polynomial.eval_eq_sum_range x
    _ = _ := (Fin.sum_univ_eq_sum_range (fun k => (q m).coeff k*x^k) _).symm

/-- [Evaluating the tensor polynomial at any point of the unit cube gives
exactly the tensor packet at that point](goal). -/
theorem tensorPolynomial_eval (d m : ℕ) (x : Cube d) :
    MvPolynomial.eval (fun j => (x j : ℝ)) (tensorPolynomial d m) = tensorPacket d m x := by
  classical
  calc
    _ = ∑ a : CoeffIndex d m,
        ∏ j : Fin d, (q m).coeff (a j).val * (x j : ℝ)^(a j).val := by
      rw [tensorPolynomial, MvPolynomial.eval_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
      simp only [tensorExponent_apply, tensorCoefficient, Finset.prod_mul_distrib]
    _ = ∏ j : Fin d, ∑ k : Fin ((q m).natDegree+1),
        (q m).coeff k.val * (x j : ℝ)^k.val :=
      (Fintype.prod_sum (fun (j : Fin d) (k : Fin ((q m).natDegree+1)) =>
        (q m).coeff k.val * (x j : ℝ)^k.val)).symm
    _ = tensorPacket d m x := by
      unfold tensorPacket packet
      apply Finset.prod_congr rfl
      intro j _
      exact (q_eval_fin m (x j : ℝ)).symm

/-- If [the order m is at least two](hyp:hm), [the sum of the absolute values of
all nonzero monomial coefficients of the tensor polynomial is at most
7^(2d(m − 1))](goal). -/
theorem tensorPolynomial_coeff_sum_le (d m : ℕ) (hm : 2 ≤ m) :
    (∑ s ∈ (tensorPolynomial d m).support, |(tensorPolynomial d m).coeff s|) ≤
      (7 : ℝ)^(2*d*(m-1)) := by
  classical
  have hsupp : (tensorPolynomial d m).support ⊆ Finset.univ.image (tensorExponent d m) := by
    intro s hs
    obtain ⟨a, ha⟩ := tensorPolynomial_support d m hs
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  have hsum : (∑ k : Fin ((q m).natDegree+1), |(q m).coeff k.val|) =
      Causalean.Mathlib.Analysis.Approximation.Chebyshev.polynomialCoeffOneNorm (q m) := by
    calc
      _ = ∑ k ∈ Finset.range ((q m).natDegree+1), |(q m).coeff k| :=
        Fin.sum_univ_eq_sum_range (fun k => |(q m).coeff k|) _
      _ = _ := (Causalean.Mathlib.Analysis.Approximation.Chebyshev.polynomialCoeffOneNorm_range
        (q m) (Nat.lt_succ_self _)).symm
  calc
    _ ≤ ∑ s ∈ Finset.univ.image (tensorExponent d m), |(tensorPolynomial d m).coeff s| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsupp (fun _ _ _ => abs_nonneg _)
    _ = ∑ a : CoeffIndex d m, |tensorCoefficient d m a| := by
      rw [Finset.sum_image (fun a _ b _ hab => tensorExponent_injective d m hab)]
      simp only [tensorPolynomial_coeff]
    _ = ∏ _j : Fin d, ∑ k : Fin ((q m).natDegree+1), |(q m).coeff k.val| := by
      simp only [tensorCoefficient, Finset.abs_prod]
      exact (Fintype.prod_sum (fun (_j : Fin d) (k : Fin ((q m).natDegree+1)) =>
        |(q m).coeff k.val|)).symm
    _ = (Causalean.Mathlib.Analysis.Approximation.Chebyshev.polynomialCoeffOneNorm (q m))^d := by
      simp only [hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ((7 : ℝ)^(2*(m-1)))^d := by
      apply pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      exact q_coeffOneNorm_le m (by omega)
    _ = (7 : ℝ)^(2*d*(m-1)) := by rw [← pow_mul]; congr 1; ring

/-- [At every cube point, the raw packet equals the Gaussian-weighted evaluation
of the tensor polynomial with the same dimension, bandwidth, and order](goal). -/
theorem rawPacket_eq_weightedEval (d : ℕ) (σ : ℝ) (m : ℕ) (x : Cube d) :
    rawPacket d σ m x = WeightedPolynomial.weightedEval d σ (tensorPolynomial d m) x := by
  rw [WeightedPolynomial.weightedEval]
  change WeightedPolynomial.weight d σ x * tensorPacket d m x =
    WeightedPolynomial.weight d σ x * MvPolynomial.eval (fun j => (x j : ℝ)) (tensorPolynomial d m)
  rw [tensorPolynomial_eval]

end
end Papers.CateLrNov22.Prior.GaussianPacketSpatial
