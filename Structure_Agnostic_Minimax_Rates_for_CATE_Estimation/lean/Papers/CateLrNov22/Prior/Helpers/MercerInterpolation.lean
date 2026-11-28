module
public import Papers.CateLrNov22.Prior.Helpers.InterpolationNumeric

/-! Mercer coefficient and finite spectral estimates used by polynomial interpolation. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- If [every RKHS function is reconstructed in the RKHS by its population L2
coefficients in the given eigenfunctions](hyp:hexpand), then [every RKHS function
is square-integrable under the population measure](goal). -/
lemma orderedMercer_memLp (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H))
    (hexpand : assumption_pin_20 PX data) (f : H) : MemLp (fun x => f x) 2 PX := by
  classical
  by_contra hf
  have hz : kernelL2 PX f = 0 := by simp [kernelL2, hf]
  have hs := hexpand f
  simp only [hz, inner_zero_right, zero_smul] at hs
  have hf0 : f = 0 := by simpa using hs.tsum_eq.symm
  subst f
  exact hf (by simpa only [RKHS.coe_zero] using (MemLp.zero : MemLp (0 : X → ℝ) 2 PX))

/-- If [every RKHS function has the given reconstruction by population L2
coefficients](hyp:hexpand), then [the norm of the L2 image of f equals its
population L2 norm](goal). -/
lemma orderedMercer_norm_L2 (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H))
    (hexpand : assumption_pin_20 PX data) (f : H) :
    ‖kernelL2 PX f‖ = kernelNorm PX 2 f := by
  rw [kernelL2, dif_pos (orderedMercer_memLp PX data hexpand f)]
  exact Lp.norm_toLp _ _

/-- If [the eigenvalues and eigenfunctions form an ordered Mercer system under the
population measure](hyp:hd) and [the j-th eigenvalue is zero](hyp:hj), then [the
population L2 inner product of the j-th eigenfunction with any RKHS function f
is zero](goal). -/
lemma orderedMercer_coeff_zero (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H))
    (hd : orderedMercer PX data) (f : H) (j : ℕ) (hj : data.1 j = 0) :
    inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f) = 0 := by
  rw [(hd.2.2.1 j).mp hj]
  have hz : kernelL2 PX (0 : H) = 0 := by
    simp [kernelL2, RKHS.coe_zero]
    rfl
  rw [hz, inner_zero_left]

/-- If [the eigenvalues and eigenfunctions form an ordered Mercer system under the
population measure](hyp:hd), then [for every RKHS function f, both the squared
population L2 coefficients and those squared coefficients divided by their
respective eigenvalues are summable](goal).

Division by a zero eigenvalue is interpreted as zero. -/
lemma orderedMercer_coeff_summable (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H))
    (hd : orderedMercer PX data) (f : H) :
    Summable (fun j => (inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f))^2) ∧
    Summable (fun j => (inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f))^2 / data.1 j) := by
  classical
  obtain ⟨hpos, hanti, hzero, horth, heigen, hexpand, hparseval, henergy⟩ := (id hd)
  constructor
  · by_cases hz : kernelL2 PX f = 0
    · simp only [hz, inner_zero_right, zero_pow (by decide : 2 ≠ 0)]
      exact summable_zero
    · by_contra hs
      have he := hparseval f
      rw [tsum_eq_zero_of_not_summable hs] at he
      exact hz (norm_eq_zero.mp (by nlinarith [norm_nonneg (kernelL2 PX f)]))
  · by_cases hz : f = 0
    · subst f
      have hkz : kernelL2 PX (0 : H) = 0 := by
        simp [kernelL2, RKHS.coe_zero]
        rfl
      simp only [hkz, inner_zero_right, zero_pow (by decide : 2 ≠ 0), zero_div]
      exact summable_zero
    · by_contra hs
      have he := henergy f
      rw [tsum_eq_zero_of_not_summable hs] at he
      exact hz (norm_eq_zero.mp (by nlinarith [norm_nonneg f]))

/-- If [every RKHS function is reconstructed in the RKHS from its population L2
coefficients in the given eigenfunctions](hyp:hexpand), then [at every x, the
series of those coefficients times the eigenfunction values converges to f(x)](goal). -/
lemma orderedMercer_pointwise_hasSum (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H))
    (hexpand : assumption_pin_20 PX data) (f : H) (x : X) :
    HasSum (fun j => inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f) * data.2 j x)
      (f x) := by
  have hs := ((ContinuousLinearMap.proj x).comp
    (RKHS.coeCLM ℝ : H →L[ℝ] (X → ℝ))).hasSum (hexpand f)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    RKHS.coeCLM_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul] using hs

/-- If [the eigenvalues and eigenfunctions form an ordered Mercer system under the
population measure](hyp:hd), then [over any finite set of indices, the sum of
squared population L2 coefficients of f is at most its squared population L2
norm, and the sum of those squares divided by their respective eigenvalues is
at most its squared RKHS norm](goal).

Division by a zero eigenvalue is interpreted as zero. -/
lemma orderedMercer_coeff_bounds (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H))
    (hd : orderedMercer PX data) (f : H) (s : Finset ℕ) :
    (∑ j ∈ s, (inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f))^2) ≤
      ‖kernelL2 PX f‖^2 ∧
    (∑ j ∈ s, (inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f))^2 / data.1 j) ≤
      ‖f‖^2 := by
  obtain ⟨hpos, hanti, hzero, horth, heigen, hexpand, hparseval, henergy⟩ := (id hd)
  have hs := orderedMercer_coeff_summable PX data hd f
  constructor
  · exact (hs.1.sum_le_tsum s (fun j _ => sq_nonneg _)).trans_eq (hparseval f).symm
  · exact (hs.2.sum_le_tsum s (fun j _ => div_nonneg (sq_nonneg _) (hpos j))).trans_eq
      (henergy f).symm

/-- If [every RKHS function has the given reconstruction by population L2
coefficients](hyp:hexpand) and [f is nonzero in the RKHS](hyp:hf), then [its image
in population L2 is nonzero](goal). -/
lemma orderedMercer_L2_ne_zero (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H))
    (hexpand : assumption_pin_20 PX data) (f : H) (hf : f ≠ 0) : kernelL2 PX f ≠ 0 := by
  intro hz
  have hs := hexpand f
  simp only [hz, inner_zero_right, zero_smul] at hs
  exact hf (by simpa using hs.tsum_eq.symm)

/-- If [the eigenvalues and eigenfunctions form an ordered Mercer system](hyp:hd)
and [the eigenvalues satisfy the polynomial capacity bound with exponent p and
constant C](hyp:hcap), then [the population L2 norm of every RKHS function f is
at most the square root of C times its RKHS norm](goal). -/
lemma orderedMercer_embedding_le (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H))
    (hd : orderedMercer PX data) (p C : ℝ) (hcap : capacityAt data.1 p C) (f : H) :
    ‖kernelL2 PX f‖ ≤ Real.sqrt C * ‖f‖ := by
  obtain ⟨hpos, hanti, hzero, horth, heigen, hexpand, hparseval, henergy⟩ := (id hd)
  have hs := orderedMercer_coeff_summable PX data hd f
  have hC : 0 < C := hcap.2.2.1
  have hlambda (j : ℕ) : data.1 j ≤ C := by
    have hz := hcap.2.2.2 0
    simp only [zero_add, Nat.cast_one, Real.one_rpow, mul_one] at hz
    exact (hanti (Nat.zero_le j)).trans hz
  have hterm (j : ℕ) :
      (inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f))^2 ≤
      C * ((inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f))^2 / data.1 j) := by
    by_cases hz : data.1 j = 0
    · simp [orderedMercer_coeff_zero PX data hd f j hz]
    · have hj : 0 < data.1 j := lt_of_le_of_ne (hpos j) (Ne.symm hz)
      calc
        _ = ((inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f))^2 / data.1 j) *
            data.1 j := (div_mul_cancel₀ _ hz).symm
        _ ≤ ((inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f))^2 / data.1 j) * C :=
          mul_le_mul_of_nonneg_left (hlambda j) (div_nonneg (sq_nonneg _) hj.le)
        _ = _ := by ring
  have hb := hs.1.tsum_le_tsum hterm (hs.2.mul_left C)
  rw [← hparseval f, tsum_mul_left, ← henergy f] at hb
  have hsqrt := Real.sq_sqrt hC.le
  have hprod : 0 ≤ Real.sqrt C * ‖f‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)
  nlinarith [sq_nonneg (‖kernelL2 PX f‖ - Real.sqrt C * ‖f‖)]

/-- If [the eigenvalues and eigenfunctions form an ordered Mercer system](hyp:hd)
and [B is the nonnegative exact supremum of the essential suprema of the
positive-eigenvalue eigenfunctions, each essentially bounded by B](hyp:hb), then
[outside a single population-null set, every eigenfunction has absolute value
at most B](goal). -/
lemma orderedMercer_eigenfunctions_bound_ae (PX : Measure X)
    (data : (ℕ → ℝ) × (ℕ → H)) (hd : orderedMercer PX data) (B : ℝ)
    (hb : assumption_bounded_eigen_interp_eigenfunctions PX data B) :
    ∀ᵐ x ∂PX, ∀ j, |data.2 j x| ≤ B := by
  apply ae_all_iff.mpr
  intro j
  by_cases hz : data.1 j = 0
  · filter_upwards [] with x
    simpa only [(hd.2.2.1 j).mp hz, RKHS.coe_zero, Pi.zero_apply, abs_zero] using hb.1
  · have hj : 0 < data.1 j := lt_of_le_of_ne (hd.1 j) (Ne.symm hz)
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => data.2 j x) (μ := PX)] with x hx
    apply (ENNReal.ofReal_le_ofReal_iff hb.1).mp
    rw [← Real.enorm_eq_ofReal_abs]
    exact hx.trans (hb.2.2 j hj)

/-- If [the eigenvalues and eigenfunctions form an ordered Mercer system](hyp:hd)
and [the eigenvalues satisfy the polynomial capacity bound with exponent p
strictly between zero and one and positive constant C](hyp:hcap), then [the
eigenvalues are summable](goal). -/
lemma orderedMercer_eigenvalues_summable (PX : Measure X)
    (data : (ℕ → ℝ) × (ℕ → H)) (hd : orderedMercer PX data)
    (p C : ℝ) (hcap : capacityAt data.1 p C) : Summable data.1 := by
  have hs : 1 < 1 / p := (lt_div_iff₀ hcap.1).mpr (by linarith [hcap.2.1])
  have hb : Summable (fun j : ℕ => C * ((j + 1 : ℕ) : ℝ)^(-1/p)) := by
    simpa only [Nat.add_comm, neg_div] using
      (StatLean.NonparametricStatistics.summable_nat_add_rpow_neg hs 1).mul_left C
  exact Summable.of_nonneg_of_le hd.1 hcap.2.2.2 hb

/-- If [the eigenvalues and eigenfunctions form an ordered Mercer system](hyp:hd),
[B is nonnegative](hyp:hB), and [every eigenfunction has absolute value at most B
at x](hyp:hphi), then [the absolute value of the expansion of f over a finite
set of indices at x is at most B times the square root of the number of indices
times the population L2 norm of f](goal). -/
lemma orderedMercer_finite_head_bound (PX : Measure X)
    (data : (ℕ → ℝ) × (ℕ → H)) (hd : orderedMercer PX data)
    (B : ℝ) (hB : 0 ≤ B) (f : H) (s : Finset ℕ) (x : X)
    (hphi : ∀ j, |data.2 j x| ≤ B) :
    |∑ j ∈ s, inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f) * data.2 j x| ≤
      B * Real.sqrt (s.card : ℝ) * ‖kernelL2 PX f‖ := by
  let β := fun j => inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f)
  have hsq (j : ℕ) : (data.2 j x)^2 ≤ B^2 := by
    have h := hphi j
    have hp := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hB (abs_nonneg (data.2 j x)))
    nlinarith [sq_abs (data.2 j x)]
  have hsum : (∑ j ∈ s, (data.2 j x)^2) ≤ (s.card : ℝ) * B^2 := by
    calc
      _ ≤ ∑ _j ∈ s, B^2 := Finset.sum_le_sum (fun j _ => hsq j)
      _ = _ := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s β (fun j => data.2 j x)
  have hs : (∑ j ∈ s, β j * data.2 j x)^2 ≤
      ‖kernelL2 PX f‖^2 * ((s.card : ℝ) * B^2) :=
    hcs.trans (mul_le_mul (orderedMercer_coeff_bounds PX data hd f s).1 hsum
      (Finset.sum_nonneg fun j _ => sq_nonneg _) (sq_nonneg _))
  calc
    _ ≤ Real.sqrt (‖kernelL2 PX f‖^2 * ((s.card : ℝ) * B^2)) :=
      Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hs)
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]
      ring

/-- If [the eigenvalues and eigenfunctions form an ordered Mercer system](hyp:hd),
[B is nonnegative](hyp:hB), and [every eigenfunction has absolute value at most B
at x](hyp:hphi), then [the absolute value of the expansion of f over a finite
set of indices at x is at most B times the RKHS norm of f times the square root
of the sum of the eigenvalues over those indices](goal). -/
lemma orderedMercer_finite_tail_bound (PX : Measure X)
    (data : (ℕ → ℝ) × (ℕ → H)) (hd : orderedMercer PX data)
    (B : ℝ) (hB : 0 ≤ B) (f : H) (s : Finset ℕ) (x : X)
    (hphi : ∀ j, |data.2 j x| ≤ B) :
    |∑ j ∈ s, inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f) * data.2 j x| ≤
      B * ‖f‖ * Real.sqrt (∑ j ∈ s, data.1 j) := by
  have hsq (j : ℕ) : (data.2 j x)^2 ≤ B^2 := by
    have h := hphi j
    have hp := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hB (abs_nonneg (data.2 j x)))
    nlinarith [sq_abs (data.2 j x)]
  have hscore : (∑ j ∈ s, data.1 j * (data.2 j x)^2) ≤
      B^2 * ∑ j ∈ s, data.1 j := by
    calc
      _ ≤ ∑ j ∈ s, data.1 j * B^2 :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hsq j) (hd.1 j))
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have hcs := PolynomialInterpolation.finite_weighted_cauchy_sq_nonneg s data.1
    (fun j => inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f))
    (fun j => data.2 j x) hd.1 (orderedMercer_coeff_zero PX data hd f)
  have hs := hcs.trans (mul_le_mul (orderedMercer_coeff_bounds PX data hd f s).2 hscore
    (Finset.sum_nonneg fun j _ => mul_nonneg (hd.1 j) (sq_nonneg _)) (sq_nonneg _))
  calc
    _ ≤ Real.sqrt (‖f‖^2 * (B^2 * ∑ j ∈ s, data.1 j)) :=
      Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hs)
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
      ring

/-- Suppose [the eigenvalues and eigenfunctions form an ordered Mercer system](hyp:hd),
[every RKHS function has the given reconstruction by population L2
coefficients](hyp:hexpand), [the eigenvalues are summable](hyp:hlambda), [B is
nonnegative](hyp:hB), and [all eigenfunctions have absolute value at most B at
x](hyp:hphi). Then [the absolute error in reconstructing f(x) using any finite
set of indices is at most B times its RKHS norm times the square root of the
sum of eigenvalues outside that set](goal). -/
lemma orderedMercer_tail_bound (PX : Measure X)
    (data : (ℕ → ℝ) × (ℕ → H)) (hd : orderedMercer PX data)
    (hexpand : assumption_pin_20 PX data) (hlambda : Summable data.1)
    (B : ℝ) (hB : 0 ≤ B) (f : H) (s : Finset ℕ) (x : X)
    (hphi : ∀ j, |data.2 j x| ≤ B) :
    |f x - ∑ j ∈ s, inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f) * data.2 j x| ≤
      B * ‖f‖ * Real.sqrt (∑' j : {j : ℕ // j ∉ s}, data.1 j.1) := by
  classical
  let I := {j : ℕ // j ∉ s}
  let e : I ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have he (j : I) : e j = j.1 := rfl
  have hlam : Summable (fun j : I => data.1 j.1) := hlambda.subtype _
  have hpart (F : Finset I) :
      |∑ j ∈ F, inner ℝ (kernelL2 PX (data.2 j.1)) (kernelL2 PX f) * data.2 j.1 x| ≤
      B * ‖f‖ * Real.sqrt (∑' j : I, data.1 j.1) := by
    have hf := orderedMercer_finite_tail_bound PX data hd B hB f (F.map e) x hphi
    have hf' :
        |∑ j ∈ F, inner ℝ (kernelL2 PX (data.2 j.1)) (kernelL2 PX f) * data.2 j.1 x| ≤
        B * ‖f‖ * Real.sqrt (∑ j ∈ F, data.1 j.1) := by
      simpa only [Finset.sum_map, he] using hf
    exact hf'.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hlam.sum_le_tsum F (fun j _ => hd.1 j.1)))
      (mul_nonneg hB (norm_nonneg f)))
  have hfull := orderedMercer_pointwise_hasSum PX data hexpand f x
  have heq :
      (∑' j : I, inner ℝ (kernelL2 PX (data.2 j.1)) (kernelL2 PX f) * data.2 j.1 x) =
      f x - ∑ j ∈ s, inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f) * data.2 j x := by
    have h := hfull.summable.sum_add_tsum_compl (s := s)
    rw [hfull.tsum_eq] at h
    change (∑ j ∈ s, inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f) * data.2 j x) +
      (∑' j : I, inner ℝ (kernelL2 PX (data.2 j.1)) (kernelL2 PX f) * data.2 j.1 x) =
      f x at h
    linarith only [h]
  have ht := (hfull.summable.subtype (fun j => j ∉ s)).hasSum
  change HasSum (fun j : I =>
    inner ℝ (kernelL2 PX (data.2 j.1)) (kernelL2 PX f) * data.2 j.1 x)
    (∑' j : I, inner ℝ (kernelL2 PX (data.2 j.1)) (kernelL2 PX f) * data.2 j.1 x) at ht
  rw [heq] at ht
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp ht)
    (Filter.Eventually.of_forall hpart)

/-- Suppose [the eigenvalues and eigenfunctions form an ordered Mercer system](hyp:hd),
[every RKHS function has the given reconstruction by population L2
coefficients](hyp:hexpand), [the eigenvalues satisfy the polynomial capacity
bound with exponent p and constant C](hyp:hcap), [B is nonnegative](hyp:hB),
[N is at least one](hyp:hN), and [every eigenfunction has absolute value at most
B at x](hyp:hphi). Then [the absolute value of f(x) is at most B times the square
root of N times its population L2 norm, plus B times its RKHS norm times the
square root of the product of C/(1 − p) and N to the power 1 − 1/p](goal). -/
lemma orderedMercer_polynomial_split_bound (PX : Measure X)
    (data : (ℕ → ℝ) × (ℕ → H)) (hd : orderedMercer PX data)
    (hexpand : assumption_pin_20 PX data) (p C : ℝ) (hcap : capacityAt data.1 p C)
    (B : ℝ) (hB : 0 ≤ B) (f : H) (N : ℕ) (hN : 1 ≤ N) (x : X)
    (hphi : ∀ j, |data.2 j x| ≤ B) :
    |f x| ≤ B * Real.sqrt (N : ℝ) * ‖kernelL2 PX f‖ +
      B * ‖f‖ * Real.sqrt ((C / (1-p)) * (N : ℝ)^(1-1/p)) := by
  classical
  let head := ∑ j ∈ Finset.range N,
    inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f) * data.2 j x
  have hlambda := orderedMercer_eigenvalues_summable PX data hd p C hcap
  have hhead : |head| ≤ B * Real.sqrt (N : ℝ) * ‖kernelL2 PX f‖ := by
    simpa only [Finset.card_range] using
      orderedMercer_finite_head_bound PX data hd B hB f (Finset.range N) x hphi
  have htail := orderedMercer_tail_bound PX data hd hexpand hlambda B hB f
    (Finset.range N) x hphi
  have heq : (∑' j : {j : ℕ // j ∉ Finset.range N}, data.1 j.1) =
      ∑' k : ℕ, data.1 (N + k) := by
    have hleft := hlambda.sum_add_tsum_compl (s := Finset.range N)
    change (∑ j ∈ Finset.range N, data.1 j) +
      (∑' j : {j : ℕ // j ∉ Finset.range N}, data.1 j.1) = ∑' j, data.1 j at hleft
    have hright : (∑ j ∈ Finset.range N, data.1 j) +
        (∑' k : ℕ, data.1 (N + k)) = ∑' j, data.1 j := by
      simpa only [Nat.add_comm] using hlambda.sum_add_tsum_nat_add N
    linarith only [hleft, hright]
  rw [heq] at htail
  have hpoly : (∑' k : ℕ, data.1 (N+k)) ≤ C / (1-p) * (N : ℝ)^(1-1/p) :=
    PolynomialInterpolation.polynomial_sequence_tail_le data.1 hlambda p C hcap.1
      hcap.2.1 hcap.2.2.1.le (by simpa only [neg_div] using hcap.2.2.2) N hN
  calc
    |f x| = |head + (f x - head)| := by congr 1; ring
    _ ≤ |head| + |f x - head| := abs_add_le _ _
    _ ≤ B * Real.sqrt (N : ℝ) * ‖kernelL2 PX f‖ +
        B * ‖f‖ * Real.sqrt (∑' k : ℕ, data.1 (N+k)) := add_le_add hhead htail
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpoly)
      (mul_nonneg hB (norm_nonneg f)))

end Papers.CateLrNov22.Prior
