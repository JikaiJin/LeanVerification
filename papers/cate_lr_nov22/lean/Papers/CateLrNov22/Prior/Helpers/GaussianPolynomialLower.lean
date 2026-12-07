module
public import Papers.CateLrNov22.Prior.Helpers.GaussianPolynomialCoercivity
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
namespace Papers.CateLrNov22.Prior.GaussianPolynomialLower
open MeasureTheory Module StatLean.NonparametricStatistics
open LegendreBounds LegendreBounds.PolynomialCoefficientNorm
open GaussianPolynomialCoercivity GaussianPolynomialGrowth
open scoped BigOperators InnerProductSpace
noncomputable section
/-- For [dimension d and coordinate degree bound m](hyp:d,m) and
[real coefficients c indexed by exponent vectors with every coordinate between
zero and m](hyp:c), [the box polynomial](goal) is the sum of the corresponding
monomials with coefficients c. -/
def boxPolynomial (d m : ℕ) (c : WeightedPolynomial.Box d m → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ a : WeightedPolynomial.Box d m, MvPolynomial.monomial (boxExponent d m a) (c a)

/-- [The coefficient of the box polynomial at the exponent indexed by a is exactly
the input coefficient at a](goal). -/
theorem boxPolynomial_coeff (d m : ℕ) (c : WeightedPolynomial.Box d m → ℝ)
    (a : WeightedPolynomial.Box d m) :
    (boxPolynomial d m c).coeff (boxExponent d m a) = c a := by
  classical
  simp [boxPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    (boxExponent_injective d m).eq_iff]

/-- If [an exponent s has a nonzero coefficient in the box polynomial](hyp:hs),
then [s is the exponent of some index in the coordinate box](goal). -/
theorem boxPolynomial_support (d m : ℕ) (c : WeightedPolynomial.Box d m → ℝ)
    {s : Fin d →₀ ℕ} (hs : s ∈ (boxPolynomial d m c).support) :
    ∃ a : WeightedPolynomial.Box d m, boxExponent d m a = s := by
  classical
  by_contra h
  have hne : ∀ a : WeightedPolynomial.Box d m, boxExponent d m a ≠ s := by
    simpa using h
  have hz : (boxPolynomial d m c).coeff s = 0 := by
    simp [boxPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hne]
  exact (MvPolynomial.mem_support_iff.mp hs) hz

/-- [The degree of the box polynomial in coordinate j is at most m](goal). -/
theorem boxPolynomial_degree (d m : ℕ) (c : WeightedPolynomial.Box d m → ℝ)
    (j : Fin d) : (boxPolynomial d m c).degreeOf j ≤ m := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro s hs
  obtain ⟨a, rfl⟩ := boxPolynomial_support d m c hs
  exact Nat.le_of_lt_succ (a j).isLt

/-- For [dimension d and coordinate degree bound m](hyp:d,m), the [linear map from
real coefficient arrays to polynomials](goal) sends each array to its box polynomial. -/
def boxPolynomialLinear (d m : ℕ) :
    (WeightedPolynomial.Box d m → ℝ) →ₗ[ℝ] MvPolynomial (Fin d) ℝ where
  toFun := boxPolynomial d m
  map_add' c e := by
    simp only [boxPolynomial, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [boxPolynomial, Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
/-- [Two coefficient arrays that produce the same box polynomial are equal](goal). -/
theorem boxPolynomial_injective (d m : ℕ) : Function.Injective (boxPolynomial d m) := by
  intro c e h
  funext a
  have hc := congrArg (fun P : MvPolynomial (Fin d) ℝ => P.coeff (boxExponent d m a)) h
  simpa only [boxPolynomial_coeff] using hc


variable (d : ℕ) (σ : ℝ) [hσ : Fact (0 < σ)]
/-- For [dimension d](hyp:d) and [positive Gaussian bandwidth σ](hyp:σ),
[the linear map from polynomials to the Gaussian reproducing kernel Hilbert space](goal)
sends each polynomial to its canonical Gaussian-weighted representative. -/
def polynomialMemberLinear : MvPolynomial (Fin d) ℝ →ₗ[ℝ] GaussianH d σ where
  toFun := polynomialMember d σ
  map_add' P Q := by
    apply RKHS.ext
    intro x
    calc
      polynomialMember d σ (P + Q) x =
          polynomialMember d σ P x + polynomialMember d σ Q x := by
        simp only [polynomialMember_apply, WeightedPolynomial.weightedEval,
          WeightedPolynomial.evalCube, map_add, mul_add]
      _ = (polynomialMember d σ P + polynomialMember d σ Q) x :=
        (congrFun (RKHS.coe_add _ _) x).symm
  map_smul' r P := by
    apply RKHS.ext
    intro x
    calc
      polynomialMember d σ (r • P) x = r * polynomialMember d σ P x := by
        simp only [polynomialMember_apply, WeightedPolynomial.weightedEval,
          WeightedPolynomial.evalCube, MvPolynomial.smul_eq_C_mul, map_mul,
          MvPolynomial.eval_C]
        ring
      _ = (r • polynomialMember d σ P) x :=
        (congrFun (RKHS.coe_smul _ r) x).symm

/-- If [P has degree at most m in every coordinate](hyp:hdeg) and
[its canonical Gaussian Hilbert space representative is zero](hyp:hP), then
[P is the zero polynomial](goal). -/
theorem polynomial_eq_zero_of_member_eq_zero (m : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ j, P.degreeOf j ≤ m) (hP : polynomialMember d σ P = 0) : P = 0 := by
  have hw : WeightedPolynomial.weightedPolyL2 d σ P = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← population_polynomialMember d σ P, hP]
    simp [kernelL2, RKHS.coe_zero]
  have hnorm : ‖WeightedPolynomial.polyL2 d P‖ = 0 := by
    have h := WeightedPolynomial.polynomial_l2_le_weighted d σ hσ.out P
    rw [hw, norm_zero, mul_zero] at h
    exact le_antisymm h (norm_nonneg _)
  have hs : (∑ a ∈ P.support, |P.coeff a|) ^ 2 ≤ 0 := by
    simpa only [hnorm, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      coefficient_support_sum_sq_le d m P hdeg
  have hsum : (∑ a ∈ P.support, |P.coeff a|) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))
  apply MvPolynomial.ext
  intro a
  simp only [MvPolynomial.coeff_zero]
  by_cases ha : a ∈ P.support
  · have hterm : |P.coeff a| ≤ ∑ b ∈ P.support, |P.coeff b| :=
      Finset.single_le_sum (fun b _ => abs_nonneg (P.coeff b)) ha
    rw [hsum] at hterm
    exact abs_eq_zero.mp (le_antisymm hterm (abs_nonneg _))
  · simpa only [MvPolynomial.mem_support_iff, not_not] using ha

/-- For [dimension d](hyp:d), [positive Gaussian bandwidth σ](hyp:σ), and
[coordinate degree bound m](hyp:m), [the linear map from box coefficients to
Gaussian Hilbert space members](goal) forms the box polynomial and then takes
its canonical Gaussian-weighted representative. -/
def memberMap (m : ℕ) : (WeightedPolynomial.Box d m → ℝ) →ₗ[ℝ] GaussianH d σ :=
  (polynomialMemberLinear d σ).comp (boxPolynomialLinear d m)

-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
/-- [Applying the coefficient-to-member map to c gives the canonical Gaussian space
member of the box polynomial with coefficients c](goal). -/
theorem memberMap_apply (m : ℕ) (c : WeightedPolynomial.Box d m → ℝ) :
    memberMap d σ m c = polynomialMember d σ (boxPolynomial d m c) := rfl

/-- [The Gaussian space member generated by c is zero if and only if every
coefficient in c is zero](goal). -/
theorem memberMap_eq_zero_iff (m : ℕ) (c : WeightedPolynomial.Box d m → ℝ) :
    memberMap d σ m c = 0 ↔ c = 0 := by
  constructor
  · intro hc
    have hP := polynomial_eq_zero_of_member_eq_zero d σ m (boxPolynomial d m c)
      (boxPolynomial_degree d m c) hc
    funext a
    have hcoeff := congrArg (fun P : MvPolynomial (Fin d) ℝ => P.coeff (boxExponent d m a)) hP
    simpa only [boxPolynomial_coeff, MvPolynomial.coeff_zero, Pi.zero_apply] using hcoeff
  · intro hc
    rw [hc, map_zero]

/-- [Two box coefficient arrays that generate the same Gaussian space member are
equal](goal). -/
theorem memberMap_injective (m : ℕ) : Function.Injective (memberMap d σ m) := by
  intro c e h
  apply sub_eq_zero.mp
  apply (memberMap_eq_zero_iff d σ m (c - e)).mp
  rw [map_sub, h, sub_self]

/-- For [dimension d](hyp:d), [positive Gaussian bandwidth σ](hyp:σ), and
[coordinate degree bound m](hyp:m), the [polynomial subspace of the Gaussian
reproducing kernel Hilbert space](goal) is the range of the linear map from box
coefficients to canonical Gaussian space members. -/
def polynomialSpace (m : ℕ) : Submodule ℝ (GaussianH d σ) :=
  LinearMap.range (memberMap d σ m)

/-- Finite dimensionality is proved from the finite coefficient domain before any finrank statement. -/
instance polynomialSpace_finiteDimensional (m : ℕ) :
    FiniteDimensional ℝ (polynomialSpace d σ m) := by
  unfold polynomialSpace
  infer_instance

/-- [The real dimension of the Gaussian polynomial subspace with coordinate degree
bound m is (m + 1) to the power d](goal). -/
theorem polynomialSpace_finrank (m : ℕ) :
    finrank ℝ (polynomialSpace d σ m) = (m + 1) ^ d := by
  unfold polynomialSpace
  rw [LinearMap.finrank_range_of_inj (memberMap_injective d σ m), Module.finrank_pi]
  simp [WeightedPolynomial.Box]

/-- If [f belongs to the Gaussian polynomial subspace with coordinate degree bound
m](hyp:hf), then [its squared Gaussian space norm is at most the polynomial factor
for d, σ, and m times its squared population L² norm](goal). -/
theorem polynomialSpace_norm_sq_le (m : ℕ) (f : GaussianH d σ)
    (hf : f ∈ polynomialSpace d σ m) :
    ‖f‖ ^ 2 ≤ polynomialFactor d σ m * ‖kernelL2 (cubeMeasure d) f‖ ^ 2 := by
  obtain ⟨c, rfl⟩ := hf
  exact polynomialMember_norm_sq_le_factor d σ m (boxPolynomial d m c)
    (boxPolynomial_degree d m c)

/-- If [f belongs to the Gaussian polynomial subspace with coordinate degree bound
m](hyp:hf), then [its squared population L² norm is at least its squared Gaussian
space norm divided by the polynomial factor for d, σ, and m](goal). -/
theorem polynomialSpace_population_lower (m : ℕ) (f : GaussianH d σ)
    (hf : f ∈ polynomialSpace d σ m) :
    (polynomialFactor d σ m)⁻¹ * ‖f‖ ^ 2 ≤ ‖kernelL2 (cubeMeasure d) f‖ ^ 2 := by
  have hp := polynomialFactor_pos d σ m
  calc
    _ ≤ (polynomialFactor d σ m)⁻¹ * (polynomialFactor d σ m * ‖kernelL2 (cubeMeasure d) f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (polynomialSpace_norm_sq_le d σ m f hf) (inv_nonneg.mpr hp.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]


/-- If [n is less than (m+1) raised to d](hyp:hn), then [the n-th eigenvalue
in any ordered Mercer system for the Gaussian space under the uniform distribution
on the unit cube is at least the reciprocal of the polynomial comparison factor
for d, σ, and m](goal). -/
lemma gaussian_mercer_polynomial_lower
    (eigen : {data : (ℕ → ℝ) × (ℕ → GaussianH d σ) // orderedMercer (cubeMeasure d) data})
    (m n : ℕ) (hn : n < (m+1)^d) :
    (polynomialFactor d σ m)⁻¹ ≤ eigen.1.1 n := by
  apply mercer_finite_subspace_lower 1 (gaussian_setup d σ hσ.out) eigen n
    (polynomialSpace d σ m)
  · rw [polynomialSpace_finrank]
    exact hn
  · exact fun f hf => polynomialSpace_population_lower d σ m f hf
end
end Papers.CateLrNov22.Prior.GaussianPolynomialLower
