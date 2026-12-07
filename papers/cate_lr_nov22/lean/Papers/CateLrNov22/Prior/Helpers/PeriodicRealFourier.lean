module

public import Papers.CateLrNov22.Prior.Helpers.PeriodicRepresentatives
public import Papers.CateLrNov22.Prior.Helpers.RealLpComplexification
public import Mathlib.Tactic

/-! Real and imaginary Fourier modes of the current transported cube basis. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Papers.CateLrNov22.Prior.PeriodicRealFourier

/-- For [dimension d](hyp:d) and [an integer frequency vector](hyp:k), the
[complex Fourier character on the unit cube](goal) is the torus Fourier
character at that frequency evaluated after identifying opposite cube faces. -/
def character (d : ℕ) (k : Fin d → ℤ) : C(Cube d, ℂ) :=
  (UnitAddTorus.mFourier k).comp ⟨periodicCubeQuotient, by
    unfold periodicCubeQuotient
    fun_prop⟩

/-- In every dimension and at every integer frequency, [the uniform norm of the
complex Fourier character on the unit cube is at most one](goal). -/
lemma character_norm_le (d : ℕ) (k : Fin d → ℤ) : ‖character d k‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  exact ((UnitAddTorus.mFourier k).norm_coe_le_norm _).trans_eq
    (UnitAddTorus.mFourier_norm (n := k))

/-- For [dimension d](hyp:d) and [an integer frequency vector k](hyp:k), the
[real Fourier mode](goal) is the real part of the complex Fourier basis function,
viewed as a real square-integrable function on the cube. -/
def reMode (d : ℕ) (k : Fin d → ℤ) : Lp ℝ 2 (cubeMeasure d) :=
  Complex.reCLM.compLp (PeriodicCubeTransport.cubeFourierBasis d k)

/-- For [dimension d](hyp:d) and [an integer frequency vector k](hyp:k), the
[imaginary Fourier mode](goal) is the imaginary part of the complex Fourier basis
function, viewed as a real square-integrable function on the cube. -/
def imMode (d : ℕ) (k : Fin d → ℤ) : Lp ℝ 2 (cubeMeasure d) :=
  Complex.imCLM.compLp (PeriodicCubeTransport.cubeFourierBasis d k)

/-- The complex conjugate of a Fourier basis function on the cube [equals the
Fourier basis function at the negative frequency](goal). -/
lemma conjugate_basis (d : ℕ) (k : Fin d → ℤ) :
    RealLpComplexification.conjugate (cubeMeasure d) (PeriodicCubeTransport.cubeFourierBasis d k) =
      PeriodicCubeTransport.cubeFourierBasis d (-k) := by
  apply Lp.ext
  filter_upwards [RealLpComplexification.conjugate_ae (cubeMeasure d)
      (PeriodicCubeTransport.cubeFourierBasis d k), PeriodicCubeTransport.cubeFourierBasis_coeFn d k,
      PeriodicCubeTransport.cubeFourierBasis_coeFn d (-k)] with x hc hk hn
  rw [hc, hk, hn]
  exact UnitAddTorus.mFourier_neg.symm

/-- The real part of a Fourier mode, embedded into the complex function space,
[equals one half of the sum of the complex Fourier basis functions at its
frequency and the negative frequency](goal). -/
lemma complexify_reMode (d : ℕ) (k : Fin d → ℤ) :
    RealLpComplexification.complexify (cubeMeasure d) (reMode d k) =
      (1 / 2 : ℂ) • (PeriodicCubeTransport.cubeFourierBasis d k + PeriodicCubeTransport.cubeFourierBasis d (-k)) := by
  rw [reMode, RealLpComplexification.complexify_re_eq_half, conjugate_basis]

/-- The imaginary part of a Fourier mode, embedded into the complex function space,
[equals minus one half of the imaginary unit times the difference between the
complex Fourier basis functions at its frequency and the negative frequency](goal). -/
lemma complexify_imMode (d : ℕ) (k : Fin d → ℤ) :
    RealLpComplexification.complexify (cubeMeasure d) (imMode d k) =
      (-Complex.I / 2 : ℂ) • (PeriodicCubeTransport.cubeFourierBasis d k - PeriodicCubeTransport.cubeFourierBasis d (-k)) := by
  rw [imMode, RealLpComplexification.complexify_im_eq_half, conjugate_basis]

/-- The complex inner product of two Fourier basis functions on the cube [is one
when their frequencies coincide and zero otherwise](goal). -/
lemma inner_basis (d : ℕ) (k l : Fin d → ℤ) :
    ⟪PeriodicCubeTransport.cubeFourierBasis d k, PeriodicCubeTransport.cubeFourierBasis d l⟫_ℂ =
      if k=l then 1 else 0 := by
  exact orthonormal_iff_ite.mp (PeriodicCubeTransport.cubeFourierBasis d).orthonormal k l

/-- The real inner product of the real parts of two Fourier modes [equals one half
if their frequencies coincide, plus one half if their frequencies are negatives
of one another, with each contribution zero when its condition fails](goal). -/
lemma inner_re_re (d : ℕ) (k l : Fin d → ℤ) :
    ⟪reMode d k, reMode d l⟫_ℝ =
      (if k=l then (1/2 : ℝ) else 0) + (if k = -l then (1/2 : ℝ) else 0) := by
  apply Complex.ofReal_injective
  rw [← RealLpComplexification.complexify_inner, complexify_reMode, complexify_reMode]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_basis, neg_eq_iff_eq_neg, neg_neg, neg_inj]
  split_ifs <;> norm_num [map_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The real inner product of the imaginary parts of two Fourier modes [equals one
half if their frequencies coincide, minus one half if their frequencies are
negatives of one another, with each contribution zero when its condition fails](goal). -/
lemma inner_im_im (d : ℕ) (k l : Fin d → ℤ) :
    ⟪imMode d k, imMode d l⟫_ℝ =
      (if k=l then (1/2 : ℝ) else 0) - (if k = -l then (1/2 : ℝ) else 0) := by
  apply Complex.ofReal_injective
  rw [← RealLpComplexification.complexify_inner, complexify_imMode, complexify_imMode]
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_basis, neg_eq_iff_eq_neg, neg_neg, neg_inj]
  split_ifs <;> norm_num [map_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The real part of any Fourier mode [has zero real inner product with the
imaginary part of any Fourier mode on the cube](goal). -/
lemma inner_re_im (d : ℕ) (k l : Fin d → ℤ) :
    ⟪reMode d k, imMode d l⟫_ℝ = 0 := by
  apply Complex.ofReal_injective
  rw [← RealLpComplexification.complexify_inner, complexify_reMode, complexify_imMode]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_basis, neg_eq_iff_eq_neg, neg_neg, neg_inj]
  split_ifs <;> norm_num [map_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq]

end Papers.CateLrNov22.Prior.PeriodicRealFourier
