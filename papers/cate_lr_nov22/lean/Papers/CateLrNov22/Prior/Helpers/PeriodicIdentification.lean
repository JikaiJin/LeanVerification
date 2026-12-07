module

public import Papers.CateLrNov22.Prior.Helpers.PeriodicNativeRange

/-! Pointwise periodic Sobolev/native identification with the literal source norm. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open PeriodicNativeSpectrum PeriodicNativeRange PeriodicFourierPairing
open scoped BigOperators ENNReal
noncomputable section

/-- When [the smoothness exponent exceeds half the dimension](hyp:hs), if
[a continuous function agrees with a periodic RKHS function at every closed-cube
point](hyp:hF), [the RKHS function's L2 embedding equals the L2 equivalence class
of that continuous function restricted to the cube](goal). -/
lemma periodic_embedding_eq_toLp {d : ℕ} (s : ℝ) (hs : (d : ℝ)/2 < s)
    (f : PeriodicH d s hs) (F : C(Euclid d, ℝ))
    (hF : ∀ x : Cube d, F (cubeEuclid d x) = f x) :
    embedding d s hs f = ContinuousMap.toLp 2 (cubeMeasure d) ℝ
      ⟨fun x => F (cubeEuclid d x), by unfold cubeEuclid; fun_prop⟩ := by
  apply Lp.ext
  filter_upwards [embedding_ae d s hs f,
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (cubeMeasure d)
      (⟨fun x => F (cubeEuclid d x), by unfold cubeEuclid; fun_prop⟩ : C(Cube d, ℝ))]
      with x hf hg
  rw [hf, hg]
  exact (hF x).symm

/-- If [the cube restriction of a continuous real function has finite real
Fourier energy at smoothness s](hyp:hfinite), [the squared moduli of its periodic
Fourier coefficients, weighted by one plus four pi squared times the squared
frequency length raised to s, form a summable series](goal). -/
lemma periodic_summable_of_realEnergy_finite {d : ℕ} (s : ℝ) (F : C(Euclid d, ℝ))
    (hfinite : realEnergy d s (ContinuousMap.toLp 2 (cubeMeasure d) ℝ
      ⟨fun x => F (cubeEuclid d x), by unfold cubeEuclid; fun_prop⟩) < ⊤) :
    Summable (fun k : Fin d → ℤ =>
      (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^s * ‖periodicFourierCoefficient d F k‖^2) := by
  rw [← fullEnergy_eq_realEnergy, fullEnergy] at hfinite
  simp_rw [complexCoefficient_toLp] at hfinite
  have h := ENNReal.summable_toReal (ne_of_lt hfinite)
  apply h.congr
  intro k
  exact ENNReal.toReal_ofReal (mul_nonneg (multiplier_pos s k).le (sq_nonneg _))

/-- In [nonzero dimension](hyp:hd), when [the smoothness exponent exceeds half
the dimension](hyp:hs), suppose [a continuous real function is invariant under
integer translations and has summable weighted squared Fourier coefficients](hyp:hF)
and [agrees with a periodic RKHS function at every closed-cube point](hyp:hvalues).
Then [its periodic Fourier norm equals the RKHS norm of that function](goal). -/
lemma periodic_norm_eq_native {d : ℕ} (s : ℝ) (hd : d ≠ 0) (hs : (d : ℝ)/2 < s)
    (f : PeriodicH d s hs) (F : C(Euclid d, ℝ)) (hF : assumption_pin_23 d s F)
    (hvalues : ∀ x : Cube d, F (cubeEuclid d x) = f x) : periodicNorm d s F = ‖f‖ := by
  have he := periodicNorm_sq_eq_realEnergy d s F hF
  rw [← periodic_embedding_eq_toLp s hs f F hvalues,
    ← energy_eq_realEnergy, native_energy d s hd hs] at he
  have he' : periodicNorm d s F ^ 2 = ‖f‖^2 :=
    (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp he
  have hn : 0 ≤ periodicNorm d s F := Real.sqrt_nonneg _
  nlinarith [norm_nonneg f]

/-- In [nonzero dimension](hyp:hd), when [the smoothness exponent exceeds half
the dimension](hyp:hs), [every periodic RKHS function has a continuous real
representative on Euclidean space that is invariant under integer translations,
has summable weighted squared Fourier coefficients, agrees at every closed-cube
point, and has periodic Fourier norm equal to its RKHS norm; conversely, every
such continuous periodic function with summable weighted squared Fourier
coefficients represents a periodic RKHS function with the same values and norm](goal). -/
lemma periodic_positive_dimension_identification (d : ℕ) (s : ℝ) (hd : d ≠ 0)
    (hs : (d : ℝ)/2 < s) :
    (∀ f : PeriodicH d s hs, ∃ F : C(Euclid d, ℝ),
      assumption_pin_23 d s F ∧ (∀ x : Cube d, F (cubeEuclid d x) = f x) ∧
        periodicNorm d s F = ‖f‖) ∧
    (∀ F : C(Euclid d, ℝ), assumption_pin_23 d s F → ∃ f : PeriodicH d s hs,
      (∀ x : Cube d, F (cubeEuclid d x) = f x) ∧ periodicNorm d s F = ‖f‖) := by
  constructor
  · intro f
    obtain ⟨F, hper, hvalues⟩ := periodic_native_representative s hs f
    have hfinite : realEnergy d s (ContinuousMap.toLp 2 (cubeMeasure d) ℝ
        ⟨fun x => F (cubeEuclid d x), by unfold cubeEuclid; fun_prop⟩) < ⊤ := by
      rw [← periodic_embedding_eq_toLp s hs f F hvalues,
        ← energy_eq_realEnergy, native_energy d s hd hs]
      exact ENNReal.ofReal_lt_top
    have hF : assumption_pin_23 d s F :=
      ⟨hper, periodic_summable_of_realEnergy_finite s F hfinite⟩
    exact ⟨F, hF, hvalues, periodic_norm_eq_native s hd hs f F hF hvalues⟩
  · intro F hF
    let G : C(Cube d, ℝ) := ⟨fun x => F (cubeEuclid d x), by unfold cubeEuclid; fun_prop⟩
    have hfinite : energy d s (ContinuousMap.toLp 2 (cubeMeasure d) ℝ G) < ⊤ := by
      rw [energy_eq_realEnergy, ← periodicNorm_sq_eq_realEnergy d s F hF]
      exact ENNReal.ofReal_lt_top
    obtain ⟨f, hJ, hnorm⟩ := PeriodicNativeRange.realize d s hd hs
      (ContinuousMap.toLp 2 (cubeMeasure d) ℝ G) hfinite
    have hae : (fun x : Cube d => f x) =ᵐ[cubeMeasure d] G := by
      have h := embedding_ae d s hs f
      rw [hJ] at h
      exact h.symm.trans (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (cubeMeasure d) G)
    have hvalues : ∀ x : Cube d, F (cubeEuclid d x) = f x := by
      have hc : Continuous (fun x : Cube d => f x) := by
        exact continuous_coe_of_continuous_scalarKernel (continuous_kernel d s hs) f
      have he := Measure.eq_of_ae_eq hae hc G.continuous
      intro x
      exact (congrFun he x).symm
    exact ⟨f, hvalues, periodic_norm_eq_native s hd hs f F hF hvalues⟩

end
end Papers.CateLrNov22.Prior
