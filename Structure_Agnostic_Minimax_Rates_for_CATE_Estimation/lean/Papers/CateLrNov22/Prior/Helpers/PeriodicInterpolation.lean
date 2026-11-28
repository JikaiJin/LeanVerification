module
public import Papers.CateLrNov22.Prior.Helpers.PeriodicCapacity
public import Papers.CateLrNov22.Prior.Helpers.PolynomialInterpolation

/-! Multiplicative interpolation in the periodic RKHS using its canonical real
Fourier eigenfunctions, ordered without rotating tied eigenspaces. -/

public section

noncomputable section
namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal

/-- In [dimension at least one](hyp:hd), when [the smoothness exponent s exceeds
half the dimension](hyp:hs), [there is a positive constant such that every periodic
RKHS function's essential supremum on the cube is bounded by that constant times
its RKHS norm to the power d/(2s) times its cube L2 norm to the power
1 minus d/(2s)](goal). -/
lemma periodic_interpolation (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : (d : ℝ)/2 < s) :
    ∃ C : ℝ, assumption_l_infty (cubeMeasure d) (PeriodicH d s hs)
      ((d : ℝ)/(2*s)) C := by
  classical
  let H := PeriodicH d s hs
  let setup := periodicKappa_setup d s hs
  let E := PeriodicNativeSpectrum.system d s (by omega : d ≠ 0) hs
  let w := E.eigval
  have hw : Summable w := E.summable_eigval
    ⟨PeriodicNativeSpectrum.continuous_kernel d s hs, isKernelFun_scalarKernel H⟩
  let e := CompactMercerCoordinates.eigenfunction (cubeMeasure d)
    (PeriodicNativeSpectrum.continuous_kernel d s hs) E
  let data : (ℕ → ℝ) × (ℕ → H) :=
    (PositiveSpectralOrdering.orderedValue w hw, PositiveSpectralOrdering.reindex w hw e)
  have hordered : orderedMercer (cubeMeasure d) data :=
    orderedMercer_of_eigensystem H (cubeMeasure d) (periodicKappa d s hs) setup E
  have hbound (j : ℕ) : eLpNorm (fun x => data.2 j x) ⊤ (cubeMeasure d) ≤
      ENNReal.ofReal (Real.sqrt 2) := by
    change eLpNorm (fun x => PositiveSpectralOrdering.reindex w hw e j x) ⊤ _ ≤ _
    cases hj : PositiveSpectralOrdering.selected w hw j with
    | none =>
      simp only [PositiveSpectralOrdering.reindex, hj, RKHS.coe_zero, Pi.zero_apply]
      change eLpNorm (0 : Cube d → ℝ) ⊤ (cubeMeasure d) ≤ _
      rw [eLpNorm_zero]
      exact bot_le
    | some i =>
      have he : (fun x => e i x) = E.eigfun i := by
        funext x
        exact CompactMercerCoordinates.eigenfunction_apply _ _ _ i x
      simpa only [PositiveSpectralOrdering.reindex, hj, he] using
        PeriodicRealBasis.eigenfunction_envelope d i
  let B : ℝ := (⨆ j : {j : ℕ // 0 < data.1 j},
    eLpNorm (fun x => data.2 j.1 x) ⊤ (cubeMeasure d)).toReal
  have hfinite : (⨆ j : {j : ℕ // 0 < data.1 j},
      eLpNorm (fun x => data.2 j.1 x) ⊤ (cubeMeasure d)) < ⊤ :=
    lt_of_le_of_lt (iSup_le fun j => hbound j.1) ENNReal.ofReal_lt_top
  have hB : assumption_bounded_eigen_interp_eigenfunctions (cubeMeasure d) data B := by
    refine ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hfinite.ne).symm, ?_⟩
    intro j hj
    unfold normBound
    change eLpNorm (fun x => data.2 j x) ⊤ (cubeMeasure d) ≤ _
    rw [show ENNReal.ofReal B = _ from ENNReal.ofReal_toReal hfinite.ne]
    exact le_iSup (fun j : {j : ℕ // 0 < data.1 j} =>
      eLpNorm (fun x => data.2 j.1 x) ⊤ (cubeMeasure d)) ⟨j, hj⟩
  obtain ⟨c, C, hcap, htwo⟩ := periodic_capacity d hd s hs ⟨data, hordered⟩
  obtain ⟨Ci, hCi, hinterp⟩ := bounded_eigen_interp ((d : ℝ)/(2*s)) C B
  exact ⟨Ci, hinterp (Cube d) H (cubeMeasure d) data hordered hcap hB
    hordered.2.2.2.2.2.1⟩

end Papers.CateLrNov22.Prior
