module

public import Papers.CateLrNov22.Prior.Helpers.PeriodicKernelIntegrals
public import StatLean.NonparametricStatistics.RKHS.Mercer.Theorem

/-! The actual real Fourier Mercer eigensystem of the source periodic kernel. -/

@[expose] public section

open MeasureTheory StatLean.NonparametricStatistics
open scoped BigOperators InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.PeriodicMercerSystem
open PeriodicKernelIntegrals PeriodicRealFourier

/-- If [the dimension d is positive](hyp:hd) and [s exceeds d/2](hyp:hs),
[integrating the periodic kernel against the i-th real Fourier basis element
gives its eigenvalue times the corresponding eigenfunction at every cube
point x](goal). -/
lemma operator_basis_pointwise (d : ℕ) (s : ℝ) (hd : 0 < d) (hs : (d : ℝ)/2 < s)
    (i : PeriodicRealBasis.Index d) (x : Cube d) :
    integralOp (cubeMeasure d) (periodicKernel d s) (PeriodicRealBasis.basis d i) x =
      eigenvalue d s i * PeriodicRealBasis.eigenfunction d i x := by
  have hb : (PeriodicRealBasis.basis d i) =ᵐ[cubeMeasure d] PeriodicRealBasis.eigenfunction d i := by
    rw [PeriodicRealBasis.basis_apply]
    exact PeriodicRealBasis.mode_coeFn d i
  calc
    _ = ∫ y, periodicKernel d s x y * PeriodicRealBasis.eigenfunction d i y ∂cubeMeasure d := by
      apply integral_congr_ae
      filter_upwards [hb] with y hy
      rw [hy]
    _ = _ := integral_eigenfunction d s hd hs i x

/-- If [the dimension d is positive](hyp:hd) and [s exceeds d/2](hyp:hs),
[the periodic kernel's integral operator sends each real Fourier basis
element to its eigenvalue times that same element in L² of the cube](goal). -/
lemma operator_basis (d : ℕ) (s : ℝ) (hd : 0 < d) (hs : (d : ℝ)/2 < s)
    (i : PeriodicRealBasis.Index d) :
    mercerCLM (cubeMeasure d) (periodicKernel_continuous d s hs) (PeriodicRealBasis.basis d i) =
      eigenvalue d s i • PeriodicRealBasis.basis d i := by
  have hb : (PeriodicRealBasis.basis d i) =ᵐ[cubeMeasure d] PeriodicRealBasis.eigenfunction d i := by
    rw [PeriodicRealBasis.basis_apply]
    exact PeriodicRealBasis.mode_coeFn d i
  apply Lp.ext
  filter_upwards [mercerCLM_coeFn_ae (periodicKernel_continuous d s hs) (PeriodicRealBasis.basis d i),
    Lp.coeFn_smul (eigenvalue d s i) (PeriodicRealBasis.basis d i), hb] with x ht hscl he
  rw [ht,hscl]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact operator_basis_pointwise d s hd hs i x

/-- For [dimension d](hyp:d) and [smoothness s](hyp:s), with [d positive](hyp:hd)
and [s greater than d/2](hyp:hs), the [periodic Mercer eigensystem](goal) uses
[real Fourier indices](step:1), [a countable index set](step:2), [real Fourier
eigenfunctions](step:3), and [periodic spectral weights as eigenvalues](step:4),
with [positive eigenvalues](step:5), [orthonormal eigenfunctions in L² of the
cube](step:6), [the pointwise integral eigenfunction identity](step:7), and
[an eigenfunction series expansion of the integral operator](step:8). -/
def eigensystem (d : ℕ) (s : ℝ) (hd : 0 < d) (hs : (d : ℝ)/2 < s) :
    MercerEigensystem (cubeMeasure d) (periodicKernel d s) (periodicKernel_continuous d s hs) where
  ι := PeriodicRealBasis.Index d
  countable := inferInstance
  eigfun := PeriodicRealBasis.eigenfunction d
  eigval := eigenvalue d s
  eigval_pos := eigenvalue_pos d s
  orthonormal := by
    have he : (fun i => ContinuousMap.toLp 2 (cubeMeasure d) ℝ (PeriodicRealBasis.eigenfunction d i)) =
        (PeriodicRealBasis.basis d) := funext (fun i => (PeriodicRealBasis.basis_eq_toLp d i).symm)
    rw [he]
    exact (PeriodicRealBasis.basis d).orthonormal
  eigen_eq := by
    intro i x
    rw [← PeriodicRealBasis.basis_eq_toLp]
    exact operator_basis_pointwise d s hd hs i x
  opExpansion := by
    intro g
    have hh := (mercerCLM (cubeMeasure d) (periodicKernel_continuous d s hs)).hasSum
      ((PeriodicRealBasis.basis d).hasSum_repr g)
    apply hh.congr_fun
    intro i
    rw [map_smul,operator_basis d s hd hs,HilbertBasis.repr_apply_apply]
    simp only [PeriodicRealBasis.basis_eq_toLp,smul_smul]
    module

/-- If [the dimension d is positive](hyp:hd) and [s exceeds d/2](hyp:hs),
[every eigenfunction of the periodic Mercer eigensystem has essential
supremum at most √2 under the cube measure](goal). -/
lemma envelope (d : ℕ) (s : ℝ) (hd : 0 < d) (hs : (d : ℝ)/2 < s)
    (i : (eigensystem d s hd hs).ι) :
    eLpNorm ((eigensystem d s hd hs).eigfun i) ⊤ (cubeMeasure d) ≤ ENNReal.ofReal (Real.sqrt 2) :=
  PeriodicRealBasis.eigenfunction_envelope d i

/-- If [the dimension d is positive](hyp:hd) and [s exceeds d/2](hyp:hs),
[the periodic kernel has a Mercer eigensystem whose eigenfunctions all have
essential supremum at most √2 under the cube measure](goal). -/
lemma exists_system (d : ℕ) (s : ℝ) (hd : 0 < d) (hs : (d : ℝ)/2 < s) :
    ∃ E : MercerEigensystem (cubeMeasure d) (periodicKernel d s) (periodicKernel_continuous d s hs),
      ∀ i : E.ι, eLpNorm (E.eigfun i) ⊤ (cubeMeasure d) ≤ ENNReal.ofReal (Real.sqrt 2) :=
  ⟨eigensystem d s hd hs,envelope d s hd hs⟩

end Papers.CateLrNov22.Prior.PeriodicMercerSystem
