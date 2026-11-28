module

public import Papers.CateLrNov22.Prior.Helpers.PeriodicMercerSystem
public import Papers.CateLrNov22.Prior.Helpers.CompactMercerCoordinates

/-! Native Hilbert coordinates for the actual periodic kernel, with exact normalization. -/

@[expose] public section

open MeasureTheory StatLean.NonparametricStatistics
open scoped BigOperators InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.PeriodicNativeSpectrum
variable (d : ℕ) (s : ℝ) (hd : d ≠ 0) (hs : (d : ℝ)/2 < s)

/-- If the dimension d is positive and s exceeds d/2,
[the reproducing kernel of the periodic native space equals the periodic
cube kernel](goal). -/
lemma kernel_eq : scalarKernel (𝕜 := ℝ) (PeriodicH d s hs) = periodicKernel d s := by
  letI : Fact (IsKernelFun (periodicKernel d s)) := ⟨periodicKernel_positive d s hs⟩
  exact scalarKernel_ofScalarKernel _

/-- If the dimension d is positive and s exceeds d/2,
[the reproducing kernel of the periodic native space is jointly continuous
in its two cube arguments](goal). -/
lemma continuous_kernel : Continuous (fun p : Cube d × Cube d =>
    scalarKernel (𝕜 := ℝ) (PeriodicH d s hs) p.1 p.2) := by
  rw [kernel_eq]
  exact periodicKernel_continuous d s hs

/-- For [dimension d](hyp:d) and [smoothness s](hyp:s), with [d positive](hyp:hd)
and [s greater than d/2](hyp:hs), the [Mercer eigensystem of the native-space
kernel](goal) uses [real Fourier indices](step:1), [a countable index
set](step:2), [real Fourier eigenfunctions](step:3), and [periodic spectral
weights as eigenvalues](step:4), with [positive eigenvalues](step:5),
[orthonormality in cube L²](step:6), [the pointwise integral eigenfunction
identity](step:7), and [an eigenfunction series expansion of the integral
operator](step:8). -/
abbrev system : MercerEigensystem (cubeMeasure d)
    (scalarKernel (𝕜 := ℝ) (PeriodicH d s hs)) (continuous_kernel d s hs) where
  ι := PeriodicRealBasis.Index d
  countable := inferInstance
  eigfun := PeriodicRealBasis.eigenfunction d
  eigval := PeriodicKernelIntegrals.eigenvalue d s
  eigval_pos := PeriodicKernelIntegrals.eigenvalue_pos d s
  orthonormal := (PeriodicMercerSystem.eigensystem d s (Nat.pos_of_ne_zero hd) hs).orthonormal
  eigen_eq := by
    intro i x
    rw [kernel_eq]
    exact (PeriodicMercerSystem.eigensystem d s (Nat.pos_of_ne_zero hd) hs).eigen_eq i x
  opExpansion := by
    intro g
    have hT : mercerCLM (cubeMeasure d) (continuous_kernel d s hs) g =
        mercerCLM (cubeMeasure d)
          (periodicKernel_continuous d s hs) g := by
      apply Lp.ext
      filter_upwards [mercerCLM_coeFn_ae (continuous_kernel d s hs) g,
        mercerCLM_coeFn_ae (periodicKernel_continuous d s hs) g]
        with x hc hm
      rw [hc,hm,kernel_eq]
    rw [hT]
    exact (PeriodicMercerSystem.eigensystem d s (Nat.pos_of_ne_zero hd) hs).opExpansion g

/-- For [dimension d](hyp:d), the [population L² basis](goal) is the
complete orthonormal real Fourier basis under the cube measure. -/
def populationBasis : HilbertBasis (PeriodicRealBasis.Index d) ℝ
    (Lp ℝ 2 (cubeMeasure d)) := PeriodicRealBasis.basis d

/-- For [dimension d](hyp:d) and [smoothness s](hyp:s), with [d positive](hyp:hd)
and [s greater than d/2](hyp:hs), the [native-space Hilbert basis](goal) is
the complete orthonormal basis obtained from the periodic Mercer eigensystem. -/
def basis : HilbertBasis (PeriodicRealBasis.Index d) ℝ (PeriodicH d s hs) :=
  CompactMercerCoordinates.basis (cubeMeasure d) (continuous_kernel d s hs) (system d s hd hs)

/-- If the dimension d is positive and s exceeds d/2,
[the i-th native-space basis function at a cube point x equals the i-th
real Fourier eigenfunction at x multiplied by the square root of its
kernel eigenvalue](goal). -/
lemma basis_apply (i : PeriodicRealBasis.Index d) (x : Cube d) :
    basis d s hd hs i x = Real.sqrt (PeriodicKernelIntegrals.eigenvalue d s i) *
      PeriodicRealBasis.eigenfunction d i x := by
  exact CompactMercerCoordinates.basis_apply (cubeMeasure d) (continuous_kernel d s hs) (system d s hd hs) i x

/-- For [dimension d](hyp:d) and [smoothness s](hyp:s) satisfying
[s > d/2](hyp:hs), the [continuous linear embedding of the periodic native
space into cube L²](goal) sends each function to its equivalence class
under equality almost everywhere. -/
def embedding : PeriodicH d s hs →L[ℝ] Lp ℝ 2 (cubeMeasure d) :=
  CompactMercerCoordinates.embedding (cubeMeasure d) (continuous_kernel d s hs)
    (periodicKappa d s hs) (periodicKappa_setup d s hs).2.2.1
    (periodicKappa_setup d s hs).2.2.2.1

/-- If s > d/2, then [the L² embedding of any periodic native-space
function agrees with that function almost everywhere under the cube
measure](goal). -/
lemma embedding_ae (f : PeriodicH d s hs) :
    embedding d s hs f =ᵐ[cubeMeasure d] (fun x => f x) :=
  CompactMercerCoordinates.embedding_ae _ _ _ _ _ f

/-- If the dimension d is nonzero and s > d/2, then
[embedding a native-space basis function into cube L² gives the corresponding
real Fourier basis function multiplied by the square root of its kernel
eigenvalue](goal). -/
lemma embedding_basis (i : PeriodicRealBasis.Index d) :
    embedding d s hs (basis d s hd hs i) =
      Real.sqrt (PeriodicKernelIntegrals.eigenvalue d s i) • populationBasis d i := by
  rw [embedding, basis, CompactMercerCoordinates.embedding_basis]
  rw [populationBasis, PeriodicRealBasis.basis_eq_toLp]

/-- If the dimension d is nonzero and s > d/2, then
[the population Fourier coefficient of a periodic native-space function
equals its coefficient in the native-space orthonormal basis multiplied
by the square root of the corresponding kernel eigenvalue](goal). -/
lemma coefficient_relation (f : PeriodicH d s hs) (i : PeriodicRealBasis.Index d) :
    ⟪populationBasis d i, embedding d s hs f⟫_ℝ =
      Real.sqrt (PeriodicKernelIntegrals.eigenvalue d s i) * (basis d s hd hs).repr f i := by
  have h := CompactMercerCoordinates.coefficient_relation (cubeMeasure d)
    (continuous_kernel d s hs) (periodicKappa d s hs)
    (periodicKappa_setup d s hs).2.2.1 (periodicKappa_setup d s hs).2.2.2.1
    (system d s hd hs) f i
  simpa only [CompactMercerCoordinates.coefficient, HilbertBasis.repr_apply_apply,
    basis, populationBasis, PeriodicRealBasis.basis_eq_toLp, embedding] using h

include hd in
/-- If the dimension d is nonzero and s > d/2, then
[the sum over all real Fourier modes of the squared population Fourier
coefficients divided by their kernel eigenvalues converges to the squared
native-space norm of the function](goal). -/
lemma native_norm_series (f : PeriodicH d s hs) :
    HasSum (fun i : PeriodicRealBasis.Index d =>
      ⟪populationBasis d i, embedding d s hs f⟫_ℝ ^ 2 /
        PeriodicKernelIntegrals.eigenvalue d s i) (‖f‖^2) := by
  have h := CompactMercerCoordinates.energy (cubeMeasure d)
    (continuous_kernel d s hs) (periodicKappa d s hs)
    (periodicKappa_setup d s hs).2.2.1 (periodicKappa_setup d s hs).2.2.2.1
    (system d s hd hs) f
  simpa only [CompactMercerCoordinates.coefficient, populationBasis,
    PeriodicRealBasis.basis_eq_toLp, embedding] using h

end Papers.CateLrNov22.Prior.PeriodicNativeSpectrum
