module
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.SchwartzNormComparison
public import Mathlib.Tactic
public section
namespace Papers.CateLrNov22.Prior.NativeFourier
open MeasureTheory FourierTransform
open scoped FourierTransform ENNReal
/-- [The angular Fourier transform of a real function f at frequency xi equals
the integral of f(x) times the complex exponential of minus i times the Euclidean
inner product of x and xi](goal). -/
lemma angularFourier_eq_integral {d : ℕ} (f : Euclid d → ℝ) (xi : Euclid d) :
    angularFourier (fun x => (f x : ℂ)) xi =
      ∫ x, Complex.exp (-Complex.I * (inner ℝ x xi : ℂ)) * (f x : ℂ) := by
  unfold angularFourier
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [real_inner_smul_right]
  have hc : (-2*Real.pi*((2*Real.pi)⁻¹ * inner ℝ x xi) : ℝ) = -inner ℝ x xi := by
    field_simp
  rw [hc]
  simp only [Complex.ofReal_neg]
  congr 2
  ring
/-- [The inverse angular Fourier transform of a real spectral function mu at x
equals the integral of mu(xi) times the complex exponential of i times the Euclidean
inner product of x and xi, multiplied by 2 pi raised to minus the dimension](goal). -/
lemma inverseAngularFourier_eq_integral {d : ℕ} (mu : Euclid d → ℝ) (x : Euclid d) :
    inverseAngularFourier d mu x =
      (2*Real.pi : ℂ)^(-(d : ℤ)) *
        ∫ xi, Complex.exp (Complex.I * (inner ℝ x xi : ℂ)) * (mu xi : ℂ) := by
  unfold inverseAngularFourier
  rw [Real.fourierInv_eq']
  have he (xi : Euclid d) :
      2*Real.pi*inner ℝ xi ((2*Real.pi)⁻¹ • x) = inner ℝ x xi := by
    rw [inner_smul_right, real_inner_comm xi x]
    field_simp
  simp_rw [he, smul_eq_mul]
  simp only [Complex.real_smul, zpow_neg, zpow_natCast]
  congr 1
  · simp
  · apply integral_congr_ae
    filter_upwards [] with xi
    congr 2
    ring
end Papers.CateLrNov22.Prior.NativeFourier
