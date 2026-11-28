module

public import Papers.CateLrNov22.Prior.Helpers.PeriodicFourierPairing
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact integral eigenfunction identities for the source periodic kernel.
The real sine and cosine multiplicities and all closed-cube points are retained.
Proof patterns adapted locally from the preserved periodic kernel integral proofs. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate
noncomputable section
namespace Papers.CateLrNov22.Prior.PeriodicKernelIntegrals
open PeriodicRealFourier

/-- For [a real smoothness exponent s](hyp:s) and [an integer frequency vector k](hyp:k),
the [spectral weight](goal) is one plus four pi squared times the squared length
of k, all raised to the power minus s. -/
def weight {d : ℕ} (s : ℝ) (k : Fin d → ℤ) : ℝ :=
  PeriodicFourierPairing.multiplier (-s) k

/-- For every real smoothness exponent and integer frequency vector,
[the spectral weight is strictly positive](goal). -/
lemma weight_pos {d : ℕ} (s : ℝ) (k : Fin d → ℤ) : 0 < weight s k :=
  PeriodicFourierPairing.multiplier_pos (-s) k

/-- In any dimension, [the map from the closed unit cube to the unit torus
that identifies opposite faces is continuous](goal). -/
@[fun_prop] lemma periodicCubeQuotient_continuous (d : ℕ) :
    Continuous (periodicCubeQuotient (d := d)) := by
  unfold periodicCubeQuotient
  fun_prop

/-- For every integer frequency and every point of the unit torus,
[the complex Fourier character has modulus one](goal). -/
lemma character_norm {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp [UnitAddTorus.mFourier, fourier_apply, norm_prod, Circle.norm_coe]

/-- For any integer frequency and two points of the unit torus,
[the Fourier character at their difference equals its value at the first point
times the complex conjugate of its value at the second](goal). -/
lemma character_sub {d : ℕ} (k : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k (x-y) =
      UnitAddTorus.mFourier k x * conj (UnitAddTorus.mFourier k y) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
    fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, AddCircle.toCircle_add,
    AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj,
    Finset.prod_mul_distrib, map_prod]

/-- For any integer frequency and two closed-cube points,
[the cosine of two pi times the frequency's inner product with their difference
equals the real part of the Fourier character at the difference of their torus
images](goal). -/
lemma cosine_character (d : ℕ) (k : Fin d → ℤ) (x y : Cube d) :
    Real.cos (2*Real.pi*∑ j, (k j : ℝ)*((x j : ℝ)-(y j : ℝ))) =
      (UnitAddTorus.mFourier k (periodicCubeQuotient x-periodicCubeQuotient y)).re := by
  have he : UnitAddTorus.mFourier k (periodicCubeQuotient x-periodicCubeQuotient y) =
      Complex.exp (Complex.I * (2*Real.pi*∑ j, (k j : ℝ)*((x j : ℝ)-(y j : ℝ)) : ℝ)) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.sub_apply,
      periodicCubeQuotient, ← AddCircle.coe_sub, fourier_coe_apply, div_one]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

/-- For every dimension and real smoothness exponent, [the periodic kernel at
two cube points equals the sum over integer frequencies of the spectral weight
times the real part of the Fourier character at the difference of their torus
images](goal). -/
lemma kernel_series (d : ℕ) (s : ℝ) :
    periodicKernel d s = fun x y => ∑' k : Fin d → ℤ,
      weight s k * (UnitAddTorus.mFourier k (periodicCubeQuotient x-periodicCubeQuotient y)).re := by
  funext x y
  unfold periodicKernel
  simp_rw [cosine_character]
  rfl

/-- In [positive dimension](hyp:hd), when [the smoothness exponent exceeds half
the dimension](hyp:hs), [the spectral weights times the real parts of the Fourier
characters at the difference of any two torus points form a summable series
over integer frequencies](goal). -/
lemma summable_terms (d : ℕ) (s : ℝ) (hd : 0 < d) (hs : (d : ℝ)/2 < s)
    (x y : UnitAddTorus (Fin d)) :
    Summable (fun k : Fin d → ℤ => weight s k * (UnitAddTorus.mFourier k (x-y)).re) := by
  apply (periodic_weight_summable d s hs).of_norm_bounded
  intro k
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (weight_pos s k)]
  exact (mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans_eq (character_norm k _))
    (weight_pos s k).le).trans_eq (mul_one _)

/-- In [dimension d](hyp:d), for [an integer frequency vector k](hyp:k), the
[continuous real Fourier character on the cube](goal) takes [the real part of
the complex Fourier character at each point](step:1) and [is continuous on the
closed unit cube](step:2). -/
def reChar (d : ℕ) (k : Fin d → ℤ) : C(Cube d, ℝ) where
  toFun x := (PeriodicRealFourier.character d k x).re
  continuous_toFun := Complex.continuous_re.comp (PeriodicRealFourier.character d k).continuous

/-- In [dimension d](hyp:d), the [imaginary Fourier character](goal) with
[integer frequency k](hyp:k) takes [the imaginary part of the complex character at
each cube point](step:1) and [is continuous on the closed unit cube](step:2). -/
def imChar (d : ℕ) (k : Fin d → ℤ) : C(Cube d, ℝ) where
  toFun x := (PeriodicRealFourier.character d k x).im
  continuous_toFun := Complex.continuous_im.comp (PeriodicRealFourier.character d k).continuous

/-- In [dimension d](hyp:d), for [frequency k](hyp:k), the [square-integrable
equivalence class of the continuous real Fourier character equals the real
Fourier mode under the cube measure](goal). -/
lemma reChar_toLp (d : ℕ) (k : Fin d → ℤ) :
    ContinuousMap.toLp 2 (cubeMeasure d) ℝ (reChar d k) = reMode d k := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (cubeMeasure d) (reChar d k),
    Complex.reCLM.coeFn_compLp (PeriodicCubeTransport.cubeFourierBasis d k),
    PeriodicCubeTransport.cubeFourierBasis_coeFn d k] with x hc hr hb
  change _ = (Complex.reCLM.compLp (PeriodicCubeTransport.cubeFourierBasis d k)) x
  rw [hc,hr,hb]
  rfl

/-- In [dimension d](hyp:d), for [frequency k](hyp:k), the [square-integrable
equivalence class of the continuous imaginary Fourier character equals the
imaginary Fourier mode under the cube measure](goal). -/
lemma imChar_toLp (d : ℕ) (k : Fin d → ℤ) :
    ContinuousMap.toLp 2 (cubeMeasure d) ℝ (imChar d k) = imMode d k := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (cubeMeasure d) (imChar d k),
    Complex.imCLM.coeFn_compLp (PeriodicCubeTransport.cubeFourierBasis d k),
    PeriodicCubeTransport.cubeFourierBasis_coeFn d k] with x hc hi hb
  change _ = (Complex.imCLM.compLp (PeriodicCubeTransport.cubeFourierBasis d k)) x
  rw [hc,hi,hb]
  rfl

/-- In [dimension d](hyp:d), for [two integer frequencies k and l](hyp:k,l), the
[cube integral of the product of their real Fourier characters equals one half
for matching frequencies plus one half for opposite frequencies, with each
contribution zero when its condition fails](goal). -/
lemma integral_re_re (d : ℕ) (k l : Fin d → ℤ) :
    (∫ y, reChar d k y * reChar d l y ∂cubeMeasure d) =
      (if k=l then (1/2 : ℝ) else 0)+(if k = -l then (1/2 : ℝ) else 0) := by
  rw [← inner_re_re, ← reChar_toLp, ← reChar_toLp, ContinuousMap.inner_toLp]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by simp only [starRingEnd_apply,star_trivial];ring)

/-- In [dimension d](hyp:d), for [two integer frequencies k and l](hyp:k,l), the
[cube integral of the product of their imaginary Fourier characters equals one
half for matching frequencies minus one half for opposite frequencies, with each
contribution zero when its condition fails](goal). -/
lemma integral_im_im (d : ℕ) (k l : Fin d → ℤ) :
    (∫ y, imChar d k y * imChar d l y ∂cubeMeasure d) =
      (if k=l then (1/2 : ℝ) else 0)-(if k = -l then (1/2 : ℝ) else 0) := by
  rw [← inner_im_im, ← imChar_toLp, ← imChar_toLp, ContinuousMap.inner_toLp]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by simp only [starRingEnd_apply,star_trivial];ring)

/-- In [dimension d](hyp:d), for [any two integer frequencies k and l](hyp:k,l),
the [cube integral of the real character at k times the imaginary character at l
is zero](goal). -/
lemma integral_re_im (d : ℕ) (k l : Fin d → ℤ) :
    (∫ y, reChar d k y * imChar d l y ∂cubeMeasure d) = 0 := by
  rw [← inner_re_im d k l, ← reChar_toLp, ← imChar_toLp, ContinuousMap.inner_toLp]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by simp only [starRingEnd_apply,star_trivial];ring)

/-- In [dimension d](hyp:d), for [any two integer frequencies k and l](hyp:k,l),
the [cube integral of the imaginary character at k times the real character at l
is zero](goal). -/
lemma integral_im_re (d : ℕ) (k l : Fin d → ℤ) :
    (∫ y, imChar d k y * reChar d l y ∂cubeMeasure d) = 0 := by
  convert integral_re_im d l k using 1
  congr 1
  funext y
  ring

/-- In [dimension d](hyp:d), assume [the dimension is positive](hyp:hd) and
[the smoothness exponent s](hyp:s) [exceeds half the dimension](hyp:hs).
For [a fixed cube point x](hyp:x) and [a continuous real function g on the
cube](hyp:g), the [integral of the kernel times g equals the sum over frequencies
of the spectral weight times the integral of the real Fourier character of the
periodic difference from x times g](goal). -/
lemma integral_kernel_mul (d : ℕ) (s : ℝ) (hd : 0 < d) (hs : (d : ℝ)/2 < s)
    (x : Cube d) (g : C(Cube d, ℝ)) :
    (∫ y, periodicKernel d s x y * g y ∂cubeMeasure d) =
      ∑' k : Fin d → ℤ, weight s k *
        ∫ y, (UnitAddTorus.mFourier k ((periodicCubeQuotient (d := d)) x-(periodicCubeQuotient (d := d)) y)).re * g y ∂cubeMeasure d := by
  let F : (Fin d → ℤ) → Cube d → ℝ := fun k y => weight s k *
    (UnitAddTorus.mFourier k ((periodicCubeQuotient (d := d)) x-(periodicCubeQuotient (d := d)) y)).re * g y
  have hw := periodic_weight_summable d s hs
  have hmeas (k : Fin d → ℤ) : AEStronglyMeasurable (F k) (cubeMeasure d) := by
    exact ((continuous_const.mul (Complex.continuous_re.comp
      ((UnitAddTorus.mFourier k).continuous.comp
        (continuous_const.sub (periodicCubeQuotient_continuous d))))).mul g.continuous).aestronglyMeasurable
  have hbound (k : Fin d → ℤ) (y : Cube d) : ‖F k y‖ ≤ weight s k * ‖g‖ := by
    dsimp [F]
    rw [abs_mul,abs_mul,abs_of_pos (weight_pos s k)]
    have hc : |(UnitAddTorus.mFourier k ((periodicCubeQuotient (d := d)) x-(periodicCubeQuotient (d := d)) y)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (character_norm k _)
    calc
      _ ≤ weight s k * 1 * ‖g‖ := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hc (weight_pos s k).le)
          (by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm y)
          (abs_nonneg _) (mul_nonneg (weight_pos s k).le zero_le_one)
      _ = _ := by ring
  have hsum : HasSum (fun k => ∫ y, F k y ∂cubeMeasure d)
      (∫ y, periodicKernel d s x y * g y ∂cubeMeasure d) := by
    rw [kernel_series d s]
    apply hasSum_integral_of_dominated_convergence
      (fun k (_ : Cube d) => weight s k * ‖g‖) hmeas
    · exact fun k => ae_of_all _ (hbound k)
    · exact ae_of_all _ (fun _ => hw.mul_right ‖g‖)
    · exact integrable_const _
    · exact ae_of_all _ (fun y => (summable_terms d s hd hs
        ((periodicCubeQuotient (d := d)) x) ((periodicCubeQuotient (d := d)) y)).hasSum.mul_right (g y))
  rw [← hsum.tsum_eq]
  apply tsum_congr
  intro k
  simp only [F,mul_assoc]
  exact integral_const_mul _ _

/-- In [dimension d](hyp:d), for [any real smoothness exponent s](hyp:s) and
[integer frequency k](hyp:k), the [spectral weights at k and minus k are equal](goal). -/
lemma weight_neg (d : ℕ) (s : ℝ) (k : Fin d → ℤ) :
    weight s (-k) = weight s k := by
  exact PeriodicFourierPairing.multiplier_neg (-s) k

/-- In [dimension d](hyp:d), reversing [an integer frequency k](hyp:k)
[leaves its real Fourier character unchanged](goal). -/
lemma reChar_neg (d : ℕ) (k : Fin d → ℤ) : reChar d (-k) = reChar d k := by
  ext x
  change (UnitAddTorus.mFourier (-k) ((periodicCubeQuotient (d := d)) x)).re =
    (UnitAddTorus.mFourier k ((periodicCubeQuotient (d := d)) x)).re
  rw [UnitAddTorus.mFourier_neg]
  rfl

/-- In [dimension d](hyp:d), reversing [an integer frequency k](hyp:k)
[negates its imaginary Fourier character](goal). -/
lemma imChar_neg (d : ℕ) (k : Fin d → ℤ) : imChar d (-k) = -imChar d k := by
  ext x
  change (UnitAddTorus.mFourier (-k) ((periodicCubeQuotient (d := d)) x)).im =
    -(UnitAddTorus.mFourier k ((periodicCubeQuotient (d := d)) x)).im
  rw [UnitAddTorus.mFourier_neg]
  rfl

/-- In [dimension d](hyp:d), for [frequency k](hyp:k) and [two cube points](hyp:x,y),
the [real Fourier character of their periodic difference equals the product of
their real characters plus the product of their imaginary characters](goal). -/
lemma difference_re (d : ℕ) (k : Fin d → ℤ) (x y : Cube d) :
    (UnitAddTorus.mFourier k ((periodicCubeQuotient (d := d)) x-(periodicCubeQuotient (d := d)) y)).re =
      reChar d k x * reChar d k y + imChar d k x * imChar d k y := by
  rw [character_sub]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
  rfl

/-- In [dimension d](hyp:d), fix [frequencies k and l](hyp:k,l) and
[a cube point x](hyp:x). The [cube integral of the real character at frequency k
of the periodic difference from x, multiplied by the real character at frequency l,
equals the real character at k evaluated at x times the sum of two contributions:
one half if k equals l and one half if k equals minus l, each zero otherwise](goal). -/
lemma integral_difference_re (d : ℕ) (k l : Fin d → ℤ) (x : Cube d) :
    (∫ y, (UnitAddTorus.mFourier k ((periodicCubeQuotient (d := d)) x-(periodicCubeQuotient (d := d)) y)).re * reChar d l y ∂cubeMeasure d) =
      reChar d k x * ((if k=l then (1/2 : ℝ) else 0)+(if k = -l then (1/2 : ℝ) else 0)) := by
  have hrr : Integrable (fun y => reChar d k y * reChar d l y) (cubeMeasure d) :=
    memLp_one_iff_integrable.mp (ContinuousMap.memLp (p := 1) (μ := cubeMeasure d) ℝ
      (reChar d k * reChar d l))
  have hir : Integrable (fun y => imChar d k y * reChar d l y) (cubeMeasure d) :=
    memLp_one_iff_integrable.mp (ContinuousMap.memLp (p := 1) (μ := cubeMeasure d) ℝ
      (imChar d k * reChar d l))
  simp_rw [difference_re,add_mul,mul_assoc]
  rw [integral_add (hrr.const_mul _) (hir.const_mul _), integral_const_mul,
    integral_const_mul, integral_re_re, integral_im_re, mul_zero, add_zero]

/-- In [dimension d](hyp:d), fix [frequencies k and l](hyp:k,l) and
[a cube point x](hyp:x). The [cube integral of the real character at frequency k
of the periodic difference from x, multiplied by the imaginary character at
frequency l, equals the imaginary character at k evaluated at x times one half
if k equals l minus one half if k equals minus l, with each contribution zero
otherwise](goal). -/
lemma integral_difference_im (d : ℕ) (k l : Fin d → ℤ) (x : Cube d) :
    (∫ y, (UnitAddTorus.mFourier k ((periodicCubeQuotient (d := d)) x-(periodicCubeQuotient (d := d)) y)).re * imChar d l y ∂cubeMeasure d) =
      imChar d k x * ((if k=l then (1/2 : ℝ) else 0)-(if k = -l then (1/2 : ℝ) else 0)) := by
  have hri : Integrable (fun y => reChar d k y * imChar d l y) (cubeMeasure d) :=
    memLp_one_iff_integrable.mp (ContinuousMap.memLp (p := 1) (μ := cubeMeasure d) ℝ
      (reChar d k * imChar d l))
  have hii : Integrable (fun y => imChar d k y * imChar d l y) (cubeMeasure d) :=
    memLp_one_iff_integrable.mp (ContinuousMap.memLp (p := 1) (μ := cubeMeasure d) ℝ
      (imChar d k * imChar d l))
  simp_rw [difference_re,add_mul,mul_assoc]
  rw [integral_add (hri.const_mul _) (hii.const_mul _), integral_const_mul,
    integral_const_mul, integral_re_im, integral_im_im, mul_zero, zero_add]

/-- For [real weights A indexed by a set](hyp:A), [two selected indices l and r](hyp:l,r),
and [real coefficients a and b](hyp:a,b), the [sum of A times the sum of the
indicator of l scaled by a and the indicator of r scaled by b equals A at l times
a plus A at r times b](goal), including when the selected indices coincide. -/
lemma tsum_two_indicators {I : Type*} [DecidableEq I] (A : I → ℝ) (l r : I) (a b : ℝ) :
    (∑' k, A k * ((if k=l then a else 0)+(if k=r then b else 0))) = A l * a + A r * b := by
  have h := (hasSum_ite_eq l (A l*a)).add (hasSum_ite_eq r (A r*b))
  rw [← h.tsum_eq]
  apply tsum_congr
  intro k
  by_cases hl : k=l <;> by_cases hr : k=r
  all_goals simp only [hl,hr,if_true,if_false]
  all_goals simp_all only [mul_zero,zero_add,add_zero,if_true,if_false]
  all_goals ring

/-- In [dimension d](hyp:d), if [the dimension is positive](hyp:hd) and
[the smoothness exponent s](hyp:s) [exceeds half the dimension](hyp:hs), then for
[any cube point x](hyp:x) and [frequency l](hyp:l), the [cube integral of the
kernel from x times the real character at l equals the spectral weight at l
times that character evaluated at x](goal). -/
lemma kernel_re (d : ℕ) (s : ℝ) (hd : 0 < d) (hs : (d : ℝ)/2 < s)
    (x : Cube d) (l : Fin d → ℤ) :
    (∫ y, periodicKernel d s x y * reChar d l y ∂cubeMeasure d) =
      weight s l * reChar d l x := by
  rw [integral_kernel_mul d s hd hs]
  simp_rw [integral_difference_re]
  calc
    _ = ∑' k : Fin d → ℤ, (weight s k * reChar d k x) *
        ((if k=l then (1/2 : ℝ) else 0)+(if k = -l then (1/2 : ℝ) else 0)) := by
      apply tsum_congr
      intro k
      ring
    _ = (weight s l * reChar d l x)*(1/2) +
        (weight s (-l) * reChar d (-l) x)*(1/2) :=
      tsum_two_indicators _ l (-l) (1/2) (1/2)
    _ = _ := by rw [weight_neg,reChar_neg];ring

/-- In [dimension d](hyp:d), if [the dimension is positive](hyp:hd) and
[the smoothness exponent s](hyp:s) [exceeds half the dimension](hyp:hs), then for
[any cube point x](hyp:x) and [frequency l](hyp:l), the [cube integral of the
kernel from x times the imaginary character at l equals the spectral weight at l
times that character evaluated at x](goal). -/
lemma kernel_im (d : ℕ) (s : ℝ) (hd : 0 < d) (hs : (d : ℝ)/2 < s)
    (x : Cube d) (l : Fin d → ℤ) :
    (∫ y, periodicKernel d s x y * imChar d l y ∂cubeMeasure d) =
      weight s l * imChar d l x := by
  rw [integral_kernel_mul d s hd hs]
  simp_rw [integral_difference_im]
  calc
    _ = ∑' k : Fin d → ℤ, (weight s k * imChar d k x) *
        ((if k=l then (1/2 : ℝ) else 0)+(if k = -l then (-1/2 : ℝ) else 0)) := by
      apply tsum_congr
      intro k
      split_ifs <;> ring
    _ = (weight s l * imChar d l x)*(1/2) +
        (weight s (-l) * imChar d (-l) x)*(-1/2) :=
      tsum_two_indicators _ l (-l) (1/2) (-1/2)
    _ = _ := by rw [weight_neg,imChar_neg];simp only [ContinuousMap.neg_apply];ring

/-- In [dimension d](hyp:d), if [the dimension is positive](hyp:hd) and
[the smoothness exponent s](hyp:s) [exceeds half the dimension](hyp:hs), the
[periodic kernel on the closed unit cube is jointly continuous in its two
arguments](goal). -/
def frequency {d : ℕ} : PeriodicRealBasis.Index d → (Fin d → ℤ)
  | none => 0
  | some (k,_) => k.val

/-- The [kernel eigenvalue](goal) in [dimension d](hyp:d) with
[smoothness exponent s](hyp:s), assigned to [a real Fourier basis index i](hyp:i),
is the spectral weight of the frequency associated with that index. -/
def eigenvalue (d : ℕ) (s : ℝ) (i : PeriodicRealBasis.Index d) : ℝ :=
  weight s (frequency i)

/-- In [dimension d](hyp:d), for [any real smoothness exponent s](hyp:s) and
[real Fourier basis index i](hyp:i), the [assigned kernel eigenvalue is strictly
positive](goal). -/
lemma eigenvalue_pos (d : ℕ) (s : ℝ) (i : PeriodicRealBasis.Index d) : 0 < eigenvalue d s i :=
  weight_pos s (frequency i)

/-- In [dimension d](hyp:d), assume [the dimension is positive](hyp:hd) and
[the smoothness exponent s](hyp:s) [exceeds half the dimension](hyp:hs).
For [any real Fourier basis index i](hyp:i) and [cube point x](hyp:x), the
[cube integral of the kernel from x times the basis eigenfunction equals its
assigned eigenvalue times that eigenfunction evaluated at x](goal). -/
lemma integral_eigenfunction (d : ℕ) (s : ℝ) (hd : 0 < d) (hs : (d : ℝ)/2 < s)
    (i : PeriodicRealBasis.Index d) (x : Cube d) :
    (∫ y, periodicKernel d s x y * PeriodicRealBasis.eigenfunction d i y ∂cubeMeasure d) =
      eigenvalue d s i * PeriodicRealBasis.eigenfunction d i x := by
  have hscale (g : C(Cube d, ℝ)) :
      (∫ y, periodicKernel d s x y * (Real.sqrt 2 * g y) ∂cubeMeasure d) =
        Real.sqrt 2 * ∫ y, periodicKernel d s x y * g y ∂cubeMeasure d := by
    calc
      _ = ∫ y, Real.sqrt 2 * (periodicKernel d s x y * g y) ∂cubeMeasure d := by
        apply integral_congr_ae
        exact ae_of_all _ (fun y => by ring)
      _ = _ := integral_const_mul _ _
  rcases i with _ | ⟨k,b⟩
  · have hz : reChar d 0 = 1 := by
      ext y
      change (UnitAddTorus.mFourier (0 : Fin d → ℤ) ((periodicCubeQuotient (d := d)) y)).re = 1
      rw [UnitAddTorus.mFourier_zero]
      rfl
    change (∫ y, periodicKernel d s x y * 1 ∂cubeMeasure d) = weight s (0 : Fin d → ℤ) * 1
    simpa only [hz,ContinuousMap.one_apply] using kernel_re d s hd hs x 0
  · cases b
    · change (∫ y, periodicKernel d s x y * (Real.sqrt 2 * reChar d k.val y) ∂cubeMeasure d) =
        weight s k.val * (Real.sqrt 2 * reChar d k.val x)
      rw [hscale,kernel_re d s hd hs]
      ring
    · change (∫ y, periodicKernel d s x y * (Real.sqrt 2 * imChar d k.val y) ∂cubeMeasure d) =
        weight s k.val * (Real.sqrt 2 * imChar d k.val x)
      rw [hscale,kernel_im d s hd hs]
      ring

end Papers.CateLrNov22.Prior.PeriodicKernelIntegrals
