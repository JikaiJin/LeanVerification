module

public import Papers.CateLrNov22.Prior.Helpers.PeriodicNativeSpectrum
public import Mathlib.Tactic

/-! Finite Fourier energy is exactly the range of the periodic native embedding. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal
noncomputable section
namespace Papers.CateLrNov22.Prior.PeriodicNativeRange
open PeriodicNativeSpectrum
variable (d : ℕ) (s : ℝ) (hd : d ≠ 0) (hs : (d : ℝ)/2 < s)

/-- For [dimension d](hyp:d), [smoothness s](hyp:s), and [a real L² function G
on the cube](hyp:G), the [spectral energy](goal) is the possibly infinite
sum of squared real Fourier coefficients divided by their periodic kernel
eigenvalues. -/
def energy (G : Lp ℝ 2 (cubeMeasure d)) : ℝ≥0∞ :=
  ∑' i : PeriodicRealBasis.Index d, ENNReal.ofReal
    (((populationBasis d).repr G i)^2 / PeriodicKernelIntegrals.eigenvalue d s i)

/-- If the dimension d is positive and s exceeds d/2,
[the spectral energy of a cube L² function G equals its real Fourier
energy at smoothness s](goal). -/
lemma energy_eq_realEnergy (G : Lp ℝ 2 (cubeMeasure d)) :
    energy d s G = PeriodicFourierPairing.realEnergy d s G := by
  apply tsum_congr
  intro i
  congr 1
  have hw : (PeriodicKernelIntegrals.eigenvalue d s i)⁻¹ =
      PeriodicFourierPairing.multiplier s (PeriodicFourierPairing.signedFrequency i) := by
    rcases i with _ | ⟨k,b⟩
    · simp [PeriodicKernelIntegrals.eigenvalue, PeriodicKernelIntegrals.frequency,
        PeriodicKernelIntegrals.weight, PeriodicFourierPairing.multiplier,
        PeriodicFourierPairing.signedFrequency]
    · cases b <;> simp only [PeriodicKernelIntegrals.eigenvalue, PeriodicKernelIntegrals.frequency,
        PeriodicKernelIntegrals.weight, PeriodicFourierPairing.signedFrequency,
        Bool.false_eq_true, if_false, if_true, PeriodicFourierPairing.multiplier_neg]
      all_goals unfold PeriodicFourierPairing.multiplier
      all_goals rw [Real.rpow_neg (by positivity), inv_inv]
  rw [div_eq_mul_inv, hw]
  change _ * _ = _ * _
  unfold populationBasis PeriodicFourierPairing.realCoefficient
  ring

include hd in
/-- If the dimension d is positive and s exceeds d/2,
[the spectral energy of a native-space function f embedded in cube L²
equals its squared native norm](goal). -/
lemma native_energy (f : PeriodicH d s hs) :
    energy d s (embedding d s hs f) =
      ENNReal.ofReal (‖f‖^2) := by
  unfold energy
  simp only [HilbertBasis.repr_apply_apply]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i => div_nonneg (sq_nonneg _) (PeriodicKernelIntegrals.eigenvalue_pos d s i).le)
    (native_norm_series d s hd hs f).summable, (native_norm_series d s hd hs f).tsum_eq]

include hd in
/-- If the dimension d is positive, s exceeds d/2, and
[the cube L² function G has finite spectral energy](hyp:hfinite), [G is
the L² image of a native-space function whose squared norm equals that
energy](goal). -/
lemma realize (G : Lp ℝ 2 (cubeMeasure d)) (hfinite : energy d s G < ⊤) :
    ∃ f : PeriodicH d s hs, embedding d s hs f = G ∧
      energy d s G = ENNReal.ofReal (‖f‖^2) := by
  let a : PeriodicRealBasis.Index d → ℝ := fun i => (populationBasis d).repr G i
  let c : PeriodicRealBasis.Index d → ℝ := fun i => a i / Real.sqrt (PeriodicKernelIntegrals.eigenvalue d s i)
  have hcSq (i : PeriodicRealBasis.Index d) : c i^2 = a i^2 / PeriodicKernelIntegrals.eigenvalue d s i := by
    dsimp only [c]
    rw [div_pow,Real.sq_sqrt (PeriodicKernelIntegrals.eigenvalue_pos d s i).le]
  have hfin : (∑' i : PeriodicRealBasis.Index d, ENNReal.ofReal (c i^2)) < ⊤ := by
    simp_rw [hcSq]
    exact hfinite
  have hsum : Summable (fun i => c i^2) := by
    have ht := ENNReal.summable_toReal (ne_of_lt hfin)
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ht
  have hmem : Memℓp c 2 := memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hsum)
  let v : lp (fun _ : PeriodicRealBasis.Index d => ℝ) 2 := ⟨c,hmem⟩
  let f : PeriodicH d s hs := (basis d s hd hs).repr.symm v
  have hb : (basis d s hd hs).repr f = v := (basis d s hd hs).repr.apply_symm_apply v
  have hcoeff (i : PeriodicRealBasis.Index d) :
      ⟪populationBasis d i,embedding d s hs f⟫_ℝ =
        ⟪populationBasis d i,G⟫_ℝ := by
    rw [coefficient_relation d s hd hs f i,hb]
    change Real.sqrt (PeriodicKernelIntegrals.eigenvalue d s i) *
      (a i / Real.sqrt (PeriodicKernelIntegrals.eigenvalue d s i)) = _
    rw [← HilbertBasis.repr_apply_apply]
    change Real.sqrt (PeriodicKernelIntegrals.eigenvalue d s i) *
      (a i / Real.sqrt (PeriodicKernelIntegrals.eigenvalue d s i)) = a i
    field_simp [(Real.sqrt_pos.mpr (PeriodicKernelIntegrals.eigenvalue_pos d s i)).ne']
  have hJ : embedding d s hs f = G := by
    apply (populationBasis d).repr.injective
    apply lp.ext
    funext i
    simp only [HilbertBasis.repr_apply_apply]
    exact hcoeff i
  refine ⟨f,hJ,?_⟩
  rw [← hJ]
  exact native_energy d s hd hs f

end Papers.CateLrNov22.Prior.PeriodicNativeRange
