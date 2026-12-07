module
public import Papers.CateLrNov22.Prior.Helpers.CubeNativeExtension
public import Papers.CateLrNov22.Prior.Helpers.CubeLocalAverage
public import Papers.CateLrNov22.Prior.Helpers.CubeFourierRemainder
public import Papers.CateLrNov22.Prior.Helpers.SobolevSpaces
public import Papers.CateLrNov22.Prior.Helpers.LocalAverageOptimization
public import Papers.CateLrNov22.Prior.Helpers.MercerInterpolationCapacity

/-! Sharp multiplicative interpolation for the actual cube-native RKHS. -/

public section

namespace Papers.CateLrNov22.Prior

open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal

noncomputable section

/-- Suppose [the kernel is continuous](hyp:hcont), its spectral density is
[measurable](hyp:hm), [integrable](hyp:hi), and [nonnegative](hyp:hp), and
[the kernel is the inverse angular Fourier transform of that density](hyp:hPhi).
If [the smoothness exceeds half the dimension](hyp:hs), [the spectral upper
constant is nonnegative](hyp:hc), [the smoothness is at most $m+1$](hyp:horder),
and [the density is bounded above by $cPlus(1+\|\xi\|^2)^{-s}$](hyp:hbound), then
[there is a positive constant such that, at every cube point and every positive
scale at most one, the absolute value of any cube-native function is bounded
by $(m+1)^d$ times the scale to $-d/2$ times its cube L2 norm, plus that constant
times the scale to $s-d/2$ times its native norm](goal). -/
theorem cubeNative_local_average_split (d m : ℕ) (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x - y)))]
    (hcont : Continuous Phi) (hm : Measurable mu) (hi : Integrable mu)
    (hp : ∀ xi, 0 ≤ mu xi)
    (hPhi : (fun x => (Phi x : ℂ)) = NativeFourier.inverseAngularFourier d mu)
    (s cPlus : ℝ) (hs : (d : ℝ) / 2 < s) (hc : 0 ≤ cPlus)
    (horder : s ≤ (m + 1 : ℕ))
    (hbound : ∀ xi, mu xi ≤ cPlus * (1 + ‖xi‖ ^ 2) ^ (-s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (eps : ℝ), 0 < eps → eps ≤ 1 →
      ∀ (f : CubeNativeH d Phi) (x : Cube d),
      |f x| ≤ ((m : ℝ) + 1) ^ d * eps ^ (-(d : ℝ) / 2) *
        kernelNorm (cubeMeasure d) 2 f + C * eps ^ (s - (d : ℝ) / 2) * ‖f‖ := by
  obtain ⟨C, hC, herror⟩ := CubePolynomialAverage.native_local_average_error
    d m Phi mu hm hi hp hPhi s cPlus hs hc horder hbound
  refine ⟨C, hC, ?_⟩
  intro eps heps heps1 f x
  obtain ⟨F, hFn, hF⟩ := cubeNative_whole_extension Phi mu hm hi hp hPhi f
  let G : C(Euclid d, ℝ) := ⟨fun z => F z, native_continuous d Phi hcont F⟩
  let avg := ∫ y : Cube d, CubePolynomialAverage.evaluationKernel d m x y *
    F ((1 - eps) • cubeEuclid d x + eps • cubeEuclid d y) ∂cubeMeasure d
  have herr : |f x - avg| ≤ C * eps ^ (s - (d : ℝ) / 2) * ‖f‖ := by
    have h := herror eps heps x F
    rw [hF x] at h
    exact h.trans (mul_le_mul_of_nonneg_left hFn (by positivity))
  have hmem : MemLp (fun y => f y) 2 (cubeMeasure d) := by
    obtain ⟨hmf, hfin⟩ := kernel_measurable_memLp (CubeNativeH d Phi)
      (Real.sqrt (Phi 0)) (cubeNative_setup d Phi hcont) f 2
    exact ⟨hmf.aestronglyMeasurable, hfin⟩
  have hnorm : Real.sqrt (∫ y : Cube d, (F (cubeEuclid d y)) ^ 2 ∂cubeMeasure d) =
      kernelNorm (cubeMeasure d) 2 f := by
    simp_rw [hF]
    rw [← LegendreBounds.WeightedPolynomial.norm_toLp_sq_eq_integral_sq d _ hmem,
      Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp]
    rfl
  have havg : |avg| ≤ ((m : ℝ) + 1) ^ d * eps ^ (-(d : ℝ) / 2) *
      kernelNorm (cubeMeasure d) 2 f := by
    have h := CubePolynomialAverage.cube_local_average_abs d m G x eps heps heps1
    change |avg| ≤ ((m : ℝ) + 1) ^ d * eps ^ (-(d : ℝ) / 2) *
      Real.sqrt (∫ y : Cube d, (F (cubeEuclid d y)) ^ 2 ∂cubeMeasure d) at h
    rwa [hnorm] at h
  calc
    |f x| = |(f x - avg) + avg| := by congr 1; ring
    _ ≤ |f x - avg| + |avg| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- If [the kernel and spectral density satisfy the Sobolev kernel assumptions
with smoothness s and the given lower and upper constants](hyp:hkernel), then,
for the given ordered Mercer expansion, [there is a positive constant bounding
the essential supremum norm of every cube-native function by its native norm
to the power $d/(2s)$ times its cube L2 norm to the power $1-d/(2s)$](goal). -/
theorem cubeNative_interpolation (d : ℕ) (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x - y)))]
    (s cMinus cPlus : ℝ)
    (hkernel : assumption_sobolev_as_propti_kernel d Phi mu s cMinus cPlus)
    (eigen : {data : (ℕ → ℝ) × (ℕ → CubeNativeH d Phi) //
      orderedMercer (cubeMeasure d) data}) :
    ∃ C : ℝ, assumption_l_infty (cubeMeasure d) (CubeNativeH d Phi)
      ((d : ℝ) / (2 * s)) C := by
  rcases hkernel with ⟨⟨hcont, hPSD, hm, hp, hi, hInv⟩, hs, hc, hCC, hbound⟩
  have hspos : 0 < s := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2) hs
  have hPhi : (fun x => (Phi x : ℂ)) = NativeFourier.inverseAngularFourier d mu := by
    funext x
    exact (hInv x).trans (NativeFourier.inverseAngularFourier_eq_integral mu x).symm
  obtain ⟨m, hmorder⟩ := exists_nat_ge s
  obtain ⟨D, hD, hsplit⟩ := cubeNative_local_average_split d m Phi mu hcont hm hi
    (fun xi => (hp xi).le) hPhi s cPlus hs (by linarith)
    (by push_cast; linarith) (fun xi => (hbound xi).2)
  let B : ℝ := ((m : ℝ) + 1) ^ d
  let k : ℝ := Real.sqrt (Phi 0)
  let C : ℝ := B + D + k + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hC : 0 < C := by dsimp [C]; linarith
  have hpexp : (d : ℝ) / 2 / s = (d : ℝ) / (2 * s) := by ring
  refine ⟨C, hC, ?_⟩
  intro f
  unfold normBound
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  by_cases hf : f = 0
  · subst f
    simp only [RKHS.coe_zero, Pi.zero_apply, abs_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  · have hR : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have ht : 0 < kernelNorm (cubeMeasure d) 2 f := by
      rw [← orderedMercer_norm_L2 (cubeMeasure d) eigen.1 eigen.2.2.2.2.2.2.1]
      exact norm_pos_iff.mpr
        (orderedMercer_L2_ne_zero (cubeMeasure d) eigen.1 eigen.2.2.2.2.2.2.1 f hf)
    have hpoint : |f x| ≤ k * ‖f‖ := by
      have hnorm : ‖kernelFun (CubeNativeH d Phi) x‖ =
          Real.sqrt (scalarKernel (CubeNativeH d Phi) x x) := by
        rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq,
          Real.sqrt_sq (norm_nonneg _)]
      have heval := (norm_apply_le f x).trans
        (mul_le_mul_of_nonneg_right
          (hnorm ▸ (cubeNative_setup d Phi hcont).2.2.2.1 x) (norm_nonneg f))
      simpa only [Real.norm_eq_abs] using heval
    have h := local_average_optimization |f x| ‖f‖
      (kernelNorm (cubeMeasure d) 2 f) B D k s ((d : ℝ) / 2)
      hR ht hB hD.le hk (by positivity) hs hpoint
      (fun eps heps heps1 => by simpa only [neg_div] using hsplit eps heps heps1 f x)
    simpa only [hpexp] using h

/-- If [the dimension is at least one](hyp:hd) and [the kernel and spectral
density satisfy the Sobolev kernel assumptions with smoothness s and the given
lower and upper constants](hyp:hkernel), then [there are constants giving both
the capacity bound for the supplied ordered Mercer eigenvalues and the
native-norm versus cube-L2-norm supremum interpolation bound, both with
exponent $d/(2s)$](goal). -/
theorem cubeNative_capacity_interpolation (d : ℕ) (hd : 1 ≤ d)
    (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x - y)))]
    (s cMinus cPlus : ℝ)
    (hkernel : assumption_sobolev_as_propti_kernel d Phi mu s cMinus cPlus)
    (eigen : {data : (ℕ → ℝ) × (ℕ → CubeNativeH d Phi) //
      orderedMercer (cubeMeasure d) data}) :
    ∃ CLambda CInfinity : ℝ,
      capacityAt eigen.1.1 ((d : ℝ) / (2 * s)) CLambda ∧
      assumption_l_infty (cubeMeasure d) (CubeNativeH d Phi)
        ((d : ℝ) / (2 * s)) CInfinity := by
  have hs : (d : ℝ) / 2 < s := hkernel.2.1
  have hspos : 0 < s := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2) hs
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hp : 0 < (d : ℝ) / (2 * s) := div_pos hdpos (by positivity)
  have hp1 : (d : ℝ) / (2 * s) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨C, hC⟩ := cubeNative_interpolation d Phi mu s cMinus cPlus hkernel eigen
  exact ⟨(C ^ 2) ^ (1 / ((d : ℝ) / (2 * s))), C,
    mercer_capacity_of_interpolation (Real.sqrt (Phi 0))
      (cubeNative_setup d Phi hkernel.1.1) eigen _ C hp hp1 hC, hC⟩

end
end Papers.CateLrNov22.Prior
