module
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternSpectralEnergyComparison
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.SchwartzSobolevBridge
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternNativeSobolevUpper
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternSobolevNativeReverse
public import Mathlib.Tactic
@[expose] public section
namespace Papers.CateLrNov22.Prior.NativeFourier
open MeasureTheory StatLean.NonparametricStatistics RKHS
open scoped ENNReal NNReal
noncomputable section
/-- For [a real spectral density mu](hyp:mu) and [a real function f](hyp:f), the
[extended inverse-density Fourier energy](goal) is the Lebesgue integral, valued in
the extended nonnegative reals, of the squared angular Fourier magnitude of f divided
by the nonnegative part of mu. -/
def nativeFourierNormSq {d : ℕ} (mu : Euclid d → ℝ) (f : Euclid d → ℝ) : ℝ≥0∞ :=
  ∫⁻ xi, ‖angularFourier (fun x => (f x : ℂ)) xi‖ₑ ^ 2 / ENNReal.ofReal (mu xi)
/-- Suppose [s exceeds half the dimension](hyp:hs), [c is positive](hyp:hc),
[c is at most C](hyp:hCC), [the translation-invariant kernel function k is continuous](hyp:hkc),
and [its spectral density is measurable](hyp:hm), [integrable](hyp:hi), and
[strictly positive everywhere](hyp:hp). If [k is the inverse angular Fourier transform
of that density](hyp:hInv) and [the density lies between c and C times one plus squared
frequency norm raised to minus s](hyp:hBounds), then [there are positive constants a
and A such that every real Schwartz function has a pointwise equal representative
in the RKHS of k, whose squared RKHS norm lies between a and A times its extended
inverse-density Fourier energy](goal). -/
lemma schwartz_native_comparison {d : ℕ} (k μ : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y : Euclid d => k (x-y)))]
    (s c C : ℝ) (hs : (d : ℝ)/2 < s) (hc : 0 < c) (hCC : c ≤ C)
    (hkc : Continuous k) (hm : Measurable μ) (hi : Integrable μ) (hp : ∀ x, 0 < μ x)
    (hInv : (fun x => (k x : ℂ)) = inverseAngularFourier d μ)
    (hBounds : ∀ xi, c*(1+‖xi‖^2)^(-s) ≤ μ xi ∧ μ xi ≤ C*(1+‖xi‖^2)^(-s)) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ f : SchwartzMap (Euclid d) ℝ,
      ∃ F : OfScalarKernel ℝ (fun x y : Euclid d => k (x-y)),
        (∀ x, F x = f x) ∧
        ENNReal.ofReal a * nativeFourierNormSq μ f ≤ ENNReal.ofReal (‖F‖^2) ∧
        ENNReal.ofReal (‖F‖^2) ≤ ENNReal.ofReal A * nativeFourierNormSq μ f := by
  have hC : 0 < C := hc.trans_le hCC
  let J : ℝ := (2 * Real.pi)^d
  let κ : ℝ := J⁻¹
  have hJ : 0 < J := by dsimp [J]; positivity
  have hκ : 0 < κ := inv_pos.mpr hJ
  let a : ℝ := κ * c / C
  let A : ℝ := κ * C / c
  refine ⟨a, A,
    div_pos (mul_pos hκ hc) hC, div_pos (mul_pos hκ hC) hc, ?_⟩
  intro f
  let Φ : SchwartzMap (Euclid d) ℂ := f.postcompCLM Complex.ofRealCLM
  have hΦ (x : Euclid d) : Φ x = (f x : ℂ) := rfl
  obtain ⟨G, hG, hEnergy⟩ := SchwartzSobolevBridge.representative s hs f Φ hΦ
  obtain ⟨F, hF, hFN⟩ := MaternSobolevNativeReverse.sobolev_native_representative
    k μ hm hi hInv s c hs hc (fun ξ => (hBounds ξ).1) G
  obtain ⟨G1, hG1, hG1N⟩ := MaternNativeSobolevUpper.native_sobolev_representative
    k μ hm hi (fun ξ => (hp ξ).le) hInv hkc s C hs hC.le (fun ξ => (hBounds ξ).2) F
  have hMap : G1.toContinuousMap = G.toContinuousMap := by
    ext x
    rw [hG1, hF]
  have hNorm : G1.norm = G.norm := G1.norm_eq_of_continuousMap_eq G hMap
  rw [hNorm] at hG1N
  have hGn : 0 ≤ G.norm := Real.sqrt_nonneg _
  have hUpSq : ‖F‖^2 ≤ (κ / c) * G.norm^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg F) hFN 2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ((2 * Real.pi)^d)⁻¹ / c)] at h
    exact h
  have hLoSq : G.norm^2 ≤ (C * J) * ‖F‖^2 := by
    have h := pow_le_pow_left₀ hGn hG1N 2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ C * (2 * Real.pi)^d)] at h
    exact h
  have hLoReal : (κ / C) * G.norm^2 ≤ ‖F‖^2 := by
    have hProduct : G.norm^2 ≤ ‖F‖^2 * (C * J) :=
      hLoSq.trans_eq (mul_comm (C * J) (‖F‖^2))
    have h := (div_le_iff₀ (mul_pos hC hJ)).mpr hProduct
    have he : G.norm^2 / (C * J) = (κ / C) * G.norm^2 := by
      dsimp [κ]
      field_simp [hC.ne', hJ.ne'] <;> ring
    rw [he] at h
    exact h
  let E : ℝ≥0∞ := ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2)^s) *
    ‖angularFourier (fun x => (f x : ℂ)) ξ‖ₑ^2
  let N : ℝ≥0∞ := nativeFourierNormSq μ f
  have hLoE : ENNReal.ofReal (κ / C) * E ≤ ENNReal.ofReal (‖F‖^2) := by
    dsimp only [E]
    rw [← hEnergy, ← ENNReal.ofReal_mul (div_pos hκ hC).le]
    exact ENNReal.ofReal_le_ofReal hLoReal
  have hUpE : ENNReal.ofReal (‖F‖^2) ≤ ENNReal.ofReal (κ / c) * E := by
    dsimp only [E]
    rw [← hEnergy, ← ENNReal.ofReal_mul (div_pos hκ hc).le]
    exact ENNReal.ofReal_le_ofReal hUpSq
  have hN : N ≤ ENNReal.ofReal c⁻¹ * E :=
    MaternSpectralEnergyComparison.inverse_weight_integral_upper μ s c hc hp
      (fun ξ => (hBounds ξ).1) (angularFourier (fun x => (f x : ℂ)))
  have hE : E ≤ ENNReal.ofReal C * N :=
    MaternSpectralEnergyComparison.weight_inverse_integral_upper μ s C hC.le hp
      (fun ξ => (hBounds ξ).2) (angularFourier (fun x => (f x : ℂ)))
  have hcN : ENNReal.ofReal c * N ≤ E := by
    calc
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * E) :=
        mul_le_mul_of_nonneg_left hN zero_le
      _ = E := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]
  refine ⟨F, fun x => (hF x).trans (hG x), ?_, ?_⟩
  · change ENNReal.ofReal a * N ≤ ENNReal.ofReal (‖F‖^2)
    calc
      _ = ENNReal.ofReal (κ / C) * (ENNReal.ofReal c * N) := by
        have he : a = (κ / C) * c := by dsimp [a]; ring
        rw [he, ENNReal.ofReal_mul (div_pos hκ hC).le, mul_assoc]
      _ ≤ ENNReal.ofReal (κ / C) * E := mul_le_mul_of_nonneg_left hcN zero_le
      _ ≤ _ := hLoE
  · change ENNReal.ofReal (‖F‖^2) ≤ ENNReal.ofReal A * N
    calc
      _ ≤ ENNReal.ofReal (κ / c) * E := hUpE
      _ ≤ ENNReal.ofReal (κ / c) * (ENNReal.ofReal C * N) :=
        mul_le_mul_of_nonneg_left hE zero_le
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_pos hκ hc).le]
        have he : (κ / c) * C = A := by dsimp [A]; ring
        rw [he]

end
end Papers.CateLrNov22.Prior.NativeFourier
