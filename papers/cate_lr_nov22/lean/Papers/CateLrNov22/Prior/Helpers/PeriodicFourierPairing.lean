module

public import Papers.CateLrNov22.Prior.Helpers.PeriodicRealBasis
public import Mathlib.Tactic

/-! Exact pairing of full complex Fourier energy and the real sine/cosine basis. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal
noncomputable section
namespace Papers.CateLrNov22.Prior.PeriodicFourierPairing
open PeriodicRealBasis PeriodicRealFourier

/-- The [signed frequency associated with a real Fourier basis index](goal) is
[zero for the constant mode](step:1); [for a nonconstant mode, it is the chosen
half-lattice frequency for the cosine index and its negative for the sine index](step:2). -/
def signedFrequency {d : ℕ} : Index d → (Fin d → ℤ)
  | none => 0
  | some (k,b) => if b then -k.val else k.val

/-- In dimension d, [distinct real Fourier basis indices have distinct signed frequencies](goal). -/
lemma signedFrequency_injective (d : ℕ) : Function.Injective (signedFrequency (d := d)) := by
  intro i j hij
  rcases i with _ | ⟨k,b⟩
  · rcases j with _ | ⟨l,c⟩
    · rfl
    · cases c
      · exact False.elim ((half_ne_zero l).symm hij)
      · exact False.elim ((neg_ne_zero.mpr (half_ne_zero l)).symm hij)
  · rcases j with _ | ⟨l,c⟩
    · cases b
      · exact False.elim (half_ne_zero k hij)
      · exact False.elim (neg_ne_zero.mpr (half_ne_zero k) hij)
    · cases b <;> cases c
      · exact congrArg (fun a : HalfFreq d => some (a,false)) (Subtype.ext hij)
      · exact False.elim (half_ne_neg k l hij)
      · exact False.elim (half_ne_neg l k hij.symm)
      · have hh : k.val=l.val := neg_injective hij
        exact congrArg (fun a : HalfFreq d => some (a,true)) (Subtype.ext hh)

/-- In dimension d, [every integer frequency vector is the signed frequency of some
real Fourier basis index](goal). -/
lemma signedFrequency_surjective (d : ℕ) : Function.Surjective (signedFrequency (d := d)) := by
  intro k
  rcases frequency_cases k with hk | ⟨l,hl⟩ | ⟨l,hl⟩
  · exact ⟨none,hk.symm⟩
  · exact ⟨some (l,false),hl.symm⟩
  · exact ⟨some (l,true),hl.symm⟩

/-- For [dimension d](hyp:d), the [bijection between real Fourier basis indices and
integer frequency vectors](goal) sends each index to its signed frequency. -/
def frequencyEquiv (d : ℕ) : Index d ≃ (Fin d → ℤ) :=
  Equiv.ofBijective signedFrequency ⟨signedFrequency_injective d,signedFrequency_surjective d⟩

/-- For [any nonnegative, possibly infinite array B indexed by the real Fourier basis](hyp:B),
[its total sum equals its constant-mode value plus the sum of its cosine and sine
values over the half-lattice](goal). -/
lemma tsum_index (d : ℕ) (B : Index d → ℝ≥0∞) :
    (∑' i, B i) = B none + ∑' k : HalfFreq d, (B (some (k,false))+B (some (k,true))) := by
  rw [← (Equiv.optionEquivSumPUnit.{0,0} (HalfFreq d × Bool)).symm.tsum_eq B,
    ENNReal.summable.tsum_sum ENNReal.summable]
  simp only [Equiv.optionEquivSumPUnit_symm_inl,Equiv.optionEquivSumPUnit_symm_inr]
  rw [ENNReal.tsum_prod']
  simp [tsum_fintype,Fintype.sum_bool,add_comm,add_left_comm,add_assoc]

/-- For [any nonnegative, possibly infinite array A on the integer frequency lattice](hyp:A),
[its total sum equals its value at zero plus the sum of the values at each
half-lattice frequency and its negative](goal). -/
lemma tsum_lattice (d : ℕ) (A : (Fin d → ℤ) → ℝ≥0∞) :
    (∑' k, A k) = A 0 + ∑' k : HalfFreq d, (A k.val + A (-k.val)) := by
  rw [← (frequencyEquiv d).tsum_eq A,tsum_index]
  rfl

/-- For [dimension d](hyp:d), [a square-integrable real function G on the cube](hyp:G),
and [an integer frequency vector k](hyp:k), the [complex Fourier coefficient](goal)
is the coordinate of G, viewed as a complex-valued function, in the complex Fourier basis at k. -/
def complexCoefficient (d : ℕ) (G : Lp ℝ 2 (cubeMeasure d)) (k : Fin d → ℤ) : ℂ :=
  (PeriodicCubeTransport.cubeFourierBasis d).repr (RealLpComplexification.complexify (cubeMeasure d) G) k

/-- For [dimension d](hyp:d), [a square-integrable real function G on the cube](hyp:G),
and [a real Fourier basis index i](hyp:i), the [real Fourier coefficient](goal)
is the coordinate of G in the real Fourier basis at i. -/
def realCoefficient (d : ℕ) (G : Lp ℝ 2 (cubeMeasure d)) (i : Index d) : ℝ :=
  (PeriodicRealBasis.basis d).repr G i

/-- For a square-integrable real function G, [the complex Fourier coefficient at k
equals the real inner product of the real part of the Fourier mode with G, minus
the imaginary unit times the real inner product of its imaginary part with G](goal). -/
lemma coefficient_parts (d : ℕ) (G : Lp ℝ 2 (cubeMeasure d)) (k : Fin d → ℤ) :
    complexCoefficient d G k = (⟪reMode d k,G⟫_ℝ : ℂ) - Complex.I * (⟪imMode d k,G⟫_ℝ : ℂ) := by
  rw [complexCoefficient,HilbertBasis.repr_apply_apply,PeriodicRealBasis.basis_eq_parts,
    inner_add_left,inner_smul_left,RealLpComplexification.complexify_inner,
    RealLpComplexification.complexify_inner]
  simp only [Complex.conj_I]
  ring

/-- For a square-integrable real function G, [the complex Fourier coefficient at
the negative of k is the complex conjugate of the coefficient at k](goal). -/
lemma coefficient_neg (d : ℕ) (G : Lp ℝ 2 (cubeMeasure d)) (k : Fin d → ℤ) :
    complexCoefficient d G (-k) = conj (complexCoefficient d G k) := by
  rw [coefficient_parts,coefficient_parts,reMode_neg,imMode_neg,inner_neg_left]
  simp

/-- For a square-integrable real function G, [the squared modulus of its complex
Fourier coefficient at k equals the sum of the squared real inner products of
the real and imaginary parts of the Fourier mode with G](goal). -/
lemma coefficient_norm_sq (d : ℕ) (G : Lp ℝ 2 (cubeMeasure d)) (k : Fin d → ℤ) :
    ‖complexCoefficient d G k‖^2 = ⟪reMode d k,G⟫_ℝ^2 + ⟪imMode d k,G⟫_ℝ^2 := by
  rw [coefficient_parts,Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im]
  ring

/-- For a square-integrable real function G, [its complex Fourier coefficient at
zero equals its real constant-mode coefficient, viewed as a complex number](goal). -/
lemma coefficient_zero (d : ℕ) (G : Lp ℝ 2 (cubeMeasure d)) :
    complexCoefficient d G 0 = (realCoefficient d G none : ℂ) := by
  rw [realCoefficient,HilbertBasis.repr_apply_apply,PeriodicRealBasis.basis_apply]
  change complexCoefficient d G 0 = (⟪reMode d 0,G⟫_ℝ : ℂ)
  rw [coefficient_parts,imMode_zero,inner_zero_left]
  simp

/-- At a half-lattice frequency k, [the real cosine coefficient of G equals the
square root of two times the real inner product of the real part of the complex
Fourier mode with G](goal). -/
lemma realCoefficient_re (d : ℕ) (G : Lp ℝ 2 (cubeMeasure d)) (k : HalfFreq d) :
    realCoefficient d G (some (k,false)) = Real.sqrt 2 * ⟪reMode d k.val,G⟫_ℝ := by
  rw [realCoefficient,HilbertBasis.repr_apply_apply,PeriodicRealBasis.basis_apply]
  simp only [mode,Bool.false_eq_true,if_false,inner_smul_left,starRingEnd_apply,star_trivial]

/-- At a half-lattice frequency k, [the real sine coefficient of G equals the
square root of two times the real inner product of the imaginary part of the
complex Fourier mode with G](goal). -/
lemma realCoefficient_im (d : ℕ) (G : Lp ℝ 2 (cubeMeasure d)) (k : HalfFreq d) :
    realCoefficient d G (some (k,true)) = Real.sqrt 2 * ⟪imMode d k.val,G⟫_ℝ := by
  rw [realCoefficient,HilbertBasis.repr_apply_apply,PeriodicRealBasis.basis_apply]
  simp only [mode,if_true,inner_smul_left,starRingEnd_apply,star_trivial]

/-- At a half-lattice frequency k, [twice the squared modulus of the complex Fourier
coefficient of G equals the sum of its squared real cosine and sine coefficients](goal). -/
lemma paired_norm_sq (d : ℕ) (G : Lp ℝ 2 (cubeMeasure d)) (k : HalfFreq d) :
    2*‖complexCoefficient d G k.val‖^2 =
      realCoefficient d G (some (k,false))^2 + realCoefficient d G (some (k,true))^2 := by
  rw [coefficient_norm_sq,realCoefficient_re,realCoefficient_im]
  simp only [mul_pow,Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  ring

/-- For [a real exponent s](hyp:s) and [an integer frequency vector k](hyp:k),
the [Fourier multiplier](goal) is one plus four pi squared times the sum of squared
coordinates of k, all raised to the power s. -/
def multiplier {d : ℕ} (s : ℝ) (k : Fin d → ℤ) : ℝ :=
  (1+4*Real.pi^2*∑ j,(k j : ℝ)^2)^s

/-- For every real exponent s and integer frequency vector k, [the Fourier
multiplier is strictly positive](goal). -/
lemma multiplier_pos {d : ℕ} (s : ℝ) (k : Fin d → ℤ) : 0 < multiplier s k := by
  unfold multiplier
  positivity

/-- For every real exponent s, [negating an integer frequency vector leaves its
Fourier multiplier unchanged](goal). -/
lemma multiplier_neg {d : ℕ} (s : ℝ) (k : Fin d → ℤ) : multiplier s (-k) = multiplier s k := by
  unfold multiplier
  simp only [Pi.neg_apply,Int.cast_neg,neg_sq]

/-- For [dimension d](hyp:d), [a real smoothness exponent s](hyp:s), and
[a square-integrable real function G on the cube](hyp:G), the
[full Fourier energy](goal) is the sum over all integer frequencies of the squared
modulus of each complex Fourier coefficient, weighted by one plus four pi squared
times the squared frequency length, raised to s; the sum may be infinite. -/
def fullEnergy (d : ℕ) (s : ℝ) (G : Lp ℝ 2 (cubeMeasure d)) : ℝ≥0∞ :=
  ∑' k : Fin d → ℤ, ENNReal.ofReal (multiplier s k * ‖complexCoefficient d G k‖^2)

/-- For [dimension d](hyp:d), [a real smoothness exponent s](hyp:s), and
[a square-integrable real function G on the cube](hyp:G), the
[real Fourier energy](goal) is the sum of the squared coefficients in the real
Fourier basis, each weighted by one plus four pi squared times its squared
frequency length, raised to s, including the constant, cosine, and sine modes;
the sum may be infinite. -/
def realEnergy (d : ℕ) (s : ℝ) (G : Lp ℝ 2 (cubeMeasure d)) : ℝ≥0∞ :=
  ∑' i : Index d, ENNReal.ofReal
    (multiplier s (signedFrequency i) * realCoefficient d G i^2)

/-- For a square-integrable real function on the cube and any real smoothness
exponent, [the weighted energy of the zero complex frequency equals that of the
constant mode in the real Fourier basis](goal). -/
lemma energy_zero (d : ℕ) (s : ℝ) (G : Lp ℝ 2 (cubeMeasure d)) :
    ENNReal.ofReal (multiplier s (0 : Fin d → ℤ) * ‖complexCoefficient d G 0‖^2) =
      ENNReal.ofReal (multiplier s (signedFrequency (none : Index d)) *
        realCoefficient d G none^2) := by
  rw [coefficient_zero]
  simp [signedFrequency, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For a square-integrable real function and any real smoothness exponent,
[the combined weighted energy at a chosen half-lattice frequency and its negative
equals the combined energy of the corresponding real cosine and sine modes](goal). -/
lemma energy_pair (d : ℕ) (s : ℝ) (G : Lp ℝ 2 (cubeMeasure d)) (k : HalfFreq d) :
    ENNReal.ofReal (multiplier s k.val * ‖complexCoefficient d G k.val‖^2) +
      ENNReal.ofReal (multiplier s (-k.val) * ‖complexCoefficient d G (-k.val)‖^2) =
    ENNReal.ofReal (multiplier s (signedFrequency (some (k,false))) *
      realCoefficient d G (some (k,false))^2) +
    ENNReal.ofReal (multiplier s (signedFrequency (some (k,true))) *
      realCoefficient d G (some (k,true))^2) := by
  rw [coefficient_neg, multiplier_neg, Complex.norm_conj]
  simp only [signedFrequency, Bool.false_eq_true, if_false, if_true, multiplier_neg]
  have hm := (multiplier_pos s k.val).le
  rw [← ENNReal.ofReal_add (mul_nonneg hm (sq_nonneg _)) (mul_nonneg hm (sq_nonneg _)),
    ← ENNReal.ofReal_add (mul_nonneg hm (sq_nonneg _)) (mul_nonneg hm (sq_nonneg _))]
  congr 1
  nlinarith [paired_norm_sq d G k]

/-- For any dimension, real smoothness exponent, and square-integrable real
function on the cube, [the full complex Fourier energy equals the real Fourier
basis energy, including when these energies are infinite](goal). -/
lemma fullEnergy_eq_realEnergy (d : ℕ) (s : ℝ) (G : Lp ℝ 2 (cubeMeasure d)) :
    fullEnergy d s G = realEnergy d s G := by
  rw [fullEnergy, tsum_lattice, realEnergy, tsum_index, energy_zero]
  congr 1
  apply tsum_congr
  intro k
  exact energy_pair d s G k

/-- For a continuous real function on Euclidean space and any integer frequency,
[the complex Fourier coordinate of its cube restriction viewed in L2 equals
its periodic Fourier coefficient computed by integration over the cube](goal). -/
lemma complexCoefficient_toLp (d : ℕ) (F : C(Euclid d, ℝ)) (k : Fin d → ℤ) :
    complexCoefficient d
      (ContinuousMap.toLp 2 (cubeMeasure d) ℝ
        ⟨fun x => F (cubeEuclid d x), by unfold cubeEuclid; fun_prop⟩) k =
      periodicFourierCoefficient d F k := by
  let G : C(Cube d, ℝ) := ⟨fun x => F (cubeEuclid d x), by unfold cubeEuclid; fun_prop⟩
  rw [complexCoefficient, PeriodicCubeTransport.cubeFourierBasis_repr_integral]
  apply integral_congr_ae
  filter_upwards [RealLpComplexification.complexify_ae (cubeMeasure d) (ContinuousMap.toLp 2 (cubeMeasure d) ℝ G),
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (cubeMeasure d) G] with x hc hg
  rw [hc, hg]
  rfl

/-- If [a continuous real function is invariant under integer translations and
its weighted squared Fourier coefficients are summable](hyp:hF),
[its squared periodic Fourier norm, viewed as a nonnegative extended real number,
equals the real Fourier energy of its cube restriction in L2](goal). -/
lemma periodicNorm_sq_eq_realEnergy (d : ℕ) (s : ℝ) (F : C(Euclid d, ℝ))
    (hF : assumption_pin_23 d s F) :
    ENNReal.ofReal (periodicNorm d s F ^ 2) =
      realEnergy d s (ContinuousMap.toLp 2 (cubeMeasure d) ℝ
        ⟨fun x => F (cubeEuclid d x), by unfold cubeEuclid; fun_prop⟩) := by
  rw [← fullEnergy_eq_realEnergy, fullEnergy]
  simp_rw [complexCoefficient_toLp]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (multiplier_pos s k).le (sq_nonneg _)) hF.2]
  congr 1
  exact Real.sq_sqrt (tsum_nonneg (fun k =>
    mul_nonneg (multiplier_pos s k).le (sq_nonneg _)))

end Papers.CateLrNov22.Prior.PeriodicFourierPairing
