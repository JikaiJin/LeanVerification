module

public import Papers.CateLrNov22.Prior.Helpers.SobolevDefinitions
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.MaternNativeRepresentation

/-! Exact spectral coefficients for cube-native functions and their whole-native
extensions. This controls the native norm only, not the whole-space L2 norm. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior

open MeasureTheory StatLean.NonparametricStatistics
open NativeFourier
open scoped InnerProductSpace

noncomputable section

/-- If the spectral density is [measurable](hyp:hm), [integrable](hyp:hi), and
[nonnegative everywhere](hyp:hp), and [the kernel is its inverse angular Fourier
transform](hyp:hPhi), then [every cube-native function has spectral coefficients
with exactly its native norm whose pairing with the spectral feature equals
the function at every cube point](goal). -/
lemma cubeNative_spectral_coefficients {d : ℕ} (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x - y)))]
    (hm : Measurable mu) (hi : Integrable mu) (hp : ∀ xi, 0 ≤ mu xi)
    (hPhi : (fun x => (Phi x : ℂ)) = inverseAngularFourier d mu)
    (f : CubeNativeH d Phi) :
    ∃ a : MaternNativeRepresentation.spectralSpace mu, ‖a‖ = ‖f‖ ∧
      ∀ x : Cube d,
        ⟪MaternNativeRepresentation.featureMap mu hi hp (cubeEuclid d x), a⟫_ℝ = f x := by
  let : Fact (IsKernelFun (fun x y : Cube d => Phi (cubeEuclid d x - cubeEuclid d y))) :=
    ⟨cubeNative_positive d Phi⟩
  let phi := fun x : Cube d => MaternNativeRepresentation.featureMap mu hi hp (cubeEuclid d x)
  let K := fun x y : Cube d => Phi (cubeEuclid d x - cubeEuclid d y)
  have hK : ∀ x y, ⟪phi x, phi y⟫_ℝ = K x y :=
    fun x y => MaternNativeRepresentation.featureMap_kernel Phi mu hm hi hp hPhi _ _
  refine ⟨RealFeatureNative.coeff phi K hK f, RealFeatureNative.coeff_norm phi K hK f, ?_⟩
  exact RealFeatureNative.coeff_apply phi K hK f

/-- If the spectral density is [measurable](hyp:hm), [integrable](hyp:hi), and
[nonnegative everywhere](hyp:hp), and [the kernel is its inverse angular Fourier
transform](hyp:hPhi), then [every cube-native function extends pointwise to the
whole-space native RKHS with no increase in native norm](goal). -/
lemma cubeNative_whole_extension {d : ℕ} (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x - y)))]
    (hm : Measurable mu) (hi : Integrable mu) (hp : ∀ xi, 0 ≤ mu xi)
    (hPhi : (fun x => (Phi x : ℂ)) = inverseAngularFourier d mu)
    (f : CubeNativeH d Phi) :
    ∃ F : OfScalarKernel ℝ (fun x y : Euclid d => Phi (x - y)),
      ‖F‖ ≤ ‖f‖ ∧ ∀ x : Cube d, F (cubeEuclid d x) = f x := by
  obtain ⟨a, ha, heval⟩ := cubeNative_spectral_coefficients Phi mu hm hi hp hPhi f
  refine ⟨MaternNativeRepresentation.realize Phi mu hm hi hp hPhi a,
    (MaternNativeRepresentation.realize_norm_le Phi mu hm hi hp hPhi a).trans_eq ha, ?_⟩
  intro x
  rw [MaternNativeRepresentation.realize_apply]
  exact heval x

end
end Papers.CateLrNov22.Prior
