module
public import Papers.CateLrNov22.Prior.Helpers.Common
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace Papers.CateLrNov22.Prior.NativeFourier
open MeasureTheory FourierTransform
noncomputable section
/-- For [dimension d](hyp:d), [a real spectral function mu](hyp:mu), and
[a spatial point x](hyp:x), the [inverse angular Fourier transform](goal) is the
inverse Fourier transform of mu evaluated at x divided by 2 pi, multiplied by
the inverse of 2 pi raised to dimension d. -/
def inverseAngularFourier (d : ℕ) (mu : Euclid d → ℝ) (x : Euclid d) : ℂ :=
  ((2 * Real.pi) ^ d)⁻¹ • (𝓕⁻ (fun xi => (mu xi : ℂ)) ((2 * Real.pi)⁻¹ • x))
end
end Papers.CateLrNov22.Prior.NativeFourier
