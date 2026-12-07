module
public import Papers.CateLrNov22.Prior.Helpers.SobolevSpaces

/-! Whole-space Fourier realizations and their pointwise restriction norm comparison. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics FourierTransform
open scoped ENNReal
noncomputable section

/-- For [a nonnegative order s](hyp:s), [taking the real part of a real order-s Sobolev element and embedding it back into complex L2 recovers the original L2 element](goal). -/
lemma sobolev_complexify_real_part {d : ℕ} (s : {s : ℝ // 0 ≤ s})
    (u : sobolev_bessel d s) :
    NativeFourier.complexifyL2 (Complex.reCLM.compLp u.element.1) = u.element.1 := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp u.element.1),
    Complex.reCLM.coeFn_compLp u.element.1, u.element.2.1] with x hc hr hi
  change Complex.ofRealCLM.compLp (Complex.reCLM.compLp u.element.1) x = u.element.1 x
  rw [hc, hr]
  exact Complex.ext rfl (by simpa using hi.symm)

/-- For [a nonnegative order s](hyp:s), [the real part of a real order-s Sobolev element belongs to the real whole-space Sobolev space, and the square root of its squared Bessel norm equals the original Sobolev norm](goal). -/
lemma sobolev_real_part_energy {d : ℕ} (s : {s : ℝ // 0 ≤ s})
    (u : sobolev_bessel d s) :
    let r := Complex.reCLM.compLp u.element.1
    r ∈ NativeFourier.wholeSobolev d s.1 ∧
      Real.sqrt (NativeFourier.besselNormSq s.1 r).toReal = sobolevNorm d s u := by
  dsimp only
  have hc := sobolev_complexify_real_part s u
  have hint := (sobolevNorm_sq d s u).1
  have he : NativeFourier.besselNormSq s.1 (Complex.reCLM.compLp u.element.1) =
      ENNReal.ofReal (sobolevFourierEnergy d s.1 u.element.1) := by
    unfold sobolevFourierEnergy
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun xi =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)))]
    unfold NativeFourier.besselNormSq
    rw [hc]
    apply lintegral_congr
    intro xi
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  constructor
  · change NativeFourier.besselNormSq _ _ < ⊤
    rw [he]
    exact ENNReal.ofReal_lt_top
  · rw [he, ENNReal.toReal_ofReal]
    · rfl
    · exact integral_nonneg (fun xi => mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (sq_nonneg _))

/-- For [a nonnegative order s](hyp:s), if [s exceeds half the dimension](hyp:hs), then [every real order-s Sobolev element has a continuous representative in the real whole-space Sobolev model that agrees everywhere with its chosen continuous representative and has the same norm](goal). -/
lemma sobolev_native_model {d : ℕ} (s : {s : ℝ // 0 ≤ s})
    (hs : (d : ℝ)/2 < s.1) (u : sobolev_bessel d s) :
    ∃ G : NativeFourier.ContinuousSobolevRepresentative d s.1 hs,
      (∀ x, G.toContinuousMap x = sobolevContinuous d s hs u x) ∧
      G.norm = sobolevNorm d s u := by
  let r := Complex.reCLM.compLp u.element.1
  have hr := sobolev_real_part_energy s u
  let G : NativeFourier.ContinuousSobolevRepresentative d s.1 hs :=
    ⟨sobolevContinuous d s hs u, r, hr.1, by
      filter_upwards [(sobolevContinuous_spec d s hs u).1,
        Complex.reCLM.coeFn_compLp u.element.1] with x hx hreal
      exact (congrArg Complex.re hx).trans hreal.symm⟩
  exact ⟨G, fun _ => rfl, hr.2⟩

/-- For [a nonnegative order s](hyp:s), if [s exceeds half the dimension](hyp:hs), then [every continuous representative in the real whole-space order-s Sobolev model comes from a real Sobolev element with the same continuous values and the same norm](goal). -/
lemma native_model_sobolev {d : ℕ} (s : {s : ℝ // 0 ≤ s})
    (hs : (d : ℝ)/2 < s.1)
    (G : NativeFourier.ContinuousSobolevRepresentative d s.1 hs) :
    ∃ u : sobolev_bessel d s,
      (∀ x, sobolevContinuous d s hs u x = G.toContinuousMap x) ∧
      sobolevNorm d s u = G.norm := by
  let z := NativeFourier.complexifyL2 G.lp
  have hint := NativeFourier.SobolevFourierEnergy.weighted_integrable s.1 G.lp G.mem_wholeSobolev
  have hw (xi : Euclid d) : ((1+‖xi‖^2)^(s.1/2))^2 = (1+‖xi‖^2)^s.1 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  have hmeas : Measurable (fun xi => (1+‖xi‖^2)^(s.1/2)*‖angularL2Fourier d z xi‖) := by
    unfold angularL2Fourier
    fun_prop
  have hmem : MemLp (fun xi => (1+‖xi‖^2)^(s.1/2)*‖angularL2Fourier d z xi‖) 2 volume := by
    apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
    simpa only [mul_pow, hw, NativeFourier.SobolevFourierEnergy.l2Angular,
      angularL2Fourier, z] using hint
  let u : sobolev_bessel d s := ⟨⟨z, by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp G.lp] with x hx
    change (Complex.ofRealCLM.compLp G.lp x).im = 0
    rw [hx]
    rfl, hmem⟩⟩
  have he : G.toContinuousMap = sobolevContinuous d s hs u := by
    apply (sobolevContinuous_spec d s hs u).2
    filter_upwards [G.ae_eq, Complex.ofRealCLM.coeFn_compLp G.lp] with x hx hz
    change (G.toContinuousMap x : ℂ) = Complex.ofRealCLM.compLp G.lp x
    rw [hx, hz]
    rfl
  refine ⟨u, fun x => congrArg (fun F : C(Euclid d, ℝ) => F x) he.symm, ?_⟩
  unfold sobolevNorm sobolevFourierEnergy NativeFourier.ContinuousSobolevRepresentative.norm
  congr 1
  exact NativeFourier.SobolevFourierEnergy.integral_eq_bessel_toReal s.1 G.lp G.mem_wholeSobolev

/-- For [a nonnegative order s](hyp:s), suppose [s exceeds half the dimension](hyp:hs) and [the continuous stationary kernel is the angular inverse Fourier transform of a positive measurable integrable density bounded above and below by the given positive constants times (1 + squared frequency norm) raised to minus s](hyp:hkernel). Then [every whole-space native RKHS function has an everywhere equal continuous Sobolev representative whose Sobolev norm is at most the native norm times the square root of the product of the upper spectral constant and (2π) raised to d](goal). -/
lemma matern_native_to_sobolev {d : ℕ} (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (s : {s : ℝ // 0 ≤ s}) (hs : (d : ℝ)/2 < s.1) (cMinus cPlus : ℝ)
    (hkernel : assumption_sobolev_as_propti_kernel d Phi mu s.1 cMinus cPlus)
    (F : WholeNative d Phi) :
    ∃ u : sobolev_bessel d s, (∀ x, sobolevContinuous d s hs u x = F x) ∧
      sobolevNorm d s u ≤ Real.sqrt (cPlus*(2*Real.pi)^d)*‖F‖ := by
  rcases hkernel with ⟨⟨hcont, hpos, hm, hp, hi, hInv⟩, hspectral⟩
  have hC : 0 < cPlus := hspectral.2.1.trans_le hspectral.2.2.1
  have hInv' : (fun x => (Phi x : ℂ)) = NativeFourier.inverseAngularFourier d mu := by
    funext x
    rw [NativeFourier.inverseAngularFourier_eq_integral]
    exact hInv x
  obtain ⟨G, hG, hGN⟩ := NativeFourier.MaternNativeSobolevUpper.native_sobolev_representative
    Phi mu hm hi (fun xi => (hp xi).le) hInv' hcont s.1 cPlus hs hC.le
    (fun xi => (hspectral.2.2.2 xi).2) F
  obtain ⟨u, hu, huN⟩ := native_model_sobolev s hs G
  exact ⟨u, fun x => (hu x).trans (hG x), huN.trans_le hGN⟩

/-- For [a nonnegative order s](hyp:s), suppose [s exceeds half the dimension](hyp:hs) and [the continuous stationary kernel is the angular inverse Fourier transform of a positive measurable integrable density bounded above and below by the given positive constants times (1 + squared frequency norm) raised to minus s](hyp:hkernel). Then [every real order-s Sobolev element has a native RKHS function equal everywhere to its continuous representative, with native norm at most its Sobolev norm times the square root of the quotient of the reciprocal of (2π) raised to d by the lower spectral constant](goal). -/
lemma matern_sobolev_to_native {d : ℕ} (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (s : {s : ℝ // 0 ≤ s}) (hs : (d : ℝ)/2 < s.1) (cMinus cPlus : ℝ)
    (hkernel : assumption_sobolev_as_propti_kernel d Phi mu s.1 cMinus cPlus)
    (u : sobolev_bessel d s) :
    ∃ F : WholeNative d Phi, (∀ x, F x = sobolevContinuous d s hs u x) ∧
      ‖F‖ ≤ Real.sqrt (((2*Real.pi)^d)⁻¹/cMinus)*sobolevNorm d s u := by
  have hK := hkernel.1
  have hS := hkernel.2
  have hInv : (fun x => (Phi x : ℂ)) = NativeFourier.inverseAngularFourier d mu := by
    funext x
    rw [NativeFourier.inverseAngularFourier_eq_integral]
    exact hK.2.2.2.2.2 x
  obtain ⟨G, hG, hGN⟩ := sobolev_native_model s hs u
  obtain ⟨F, hF, hFN⟩ := NativeFourier.MaternSobolevNativeReverse.sobolev_native_representative
    Phi mu hK.2.2.1 hK.2.2.2.2.1 hInv s.1 cMinus hs hS.2.1
    (fun xi => (hS.2.2.2 xi).1) G
  rw [hGN] at hFN
  exact ⟨F, fun x => (hF x).trans (hG x), hFN⟩

/-- For [a nonnegative order s](hyp:s), if [s exceeds half the dimension](hyp:hs) and [the continuous stationary kernel is the angular inverse Fourier transform of a positive measurable integrable density comparable, with the given positive bounds, to (1 + squared frequency norm) raised to minus s](hyp:hkernel), then [its native RKHS restrictions and the continuous order-s Sobolev restrictions coincide on every set](goal). -/
lemma matern_sobolev_restrictions_eq {d : ℕ} (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (s : {s : ℝ // 0 ≤ s}) (hs : (d : ℝ)/2 < s.1) (cMinus cPlus : ℝ)
    (hkernel : assumption_sobolev_as_propti_kernel d Phi mu s.1 cMinus cPlus)
    (Omega : Set (Euclid d)) :
    matern_rkhs d Phi Omega = sobolevRestriction d s hs Omega := by
  apply Set.Subset.antisymm
  · rintro f ⟨F, hF⟩
    obtain ⟨u, hu, _⟩ := matern_native_to_sobolev Phi mu s hs cMinus cPlus hkernel F
    exact ⟨u, fun x => (hu x.1).trans (hF x)⟩
  · rintro f ⟨u, hu⟩
    obtain ⟨F, hF, _⟩ := matern_sobolev_to_native Phi mu s hs cMinus cPlus hkernel u
    exact ⟨F, fun x => (hF x.1).trans (hu x)⟩

/-- For [a nonnegative order s](hyp:s), if [s exceeds half the dimension](hyp:hs) and [the continuous stationary kernel is the angular inverse Fourier transform of a positive measurable integrable density comparable, with the given positive bounds, to (1 + squared frequency norm) raised to minus s](hyp:hkernel), then [there are two positive constants bounding the native restriction norm below and above by multiples of the Sobolev restriction norm, uniformly over all Sobolev restrictions to the given set](goal). -/
lemma matern_sobolev_restriction_norms {d : ℕ} (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (s : {s : ℝ // 0 ≤ s}) (hs : (d : ℝ)/2 < s.1) (cMinus cPlus : ℝ)
    (hkernel : assumption_sobolev_as_propti_kernel d Phi mu s.1 cMinus cPlus)
    (Omega : Set (Euclid d)) :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ f ∈ sobolevRestriction d s hs Omega,
      c1*sobolevRestrictionNorm d s hs Omega f ≤ nativeRestrictionNorm d Phi Omega f ∧
      nativeRestrictionNorm d Phi Omega f ≤ c2*sobolevRestrictionNorm d s hs Omega f := by
  let B := Real.sqrt (cPlus*(2*Real.pi)^d)
  let D := Real.sqrt (((2*Real.pi)^d)⁻¹/cMinus)
  have hc : 0 < cMinus := hkernel.2.2.1
  have hC : 0 < cPlus := hc.trans_le hkernel.2.2.2.1
  have hB : 0 < B := Real.sqrt_pos.mpr (mul_pos hC (by positivity))
  have hD : 0 < D := Real.sqrt_pos.mpr (div_pos (by positivity) hc)
  refine ⟨B⁻¹, D, inv_pos.mpr hB, hD, ?_⟩
  intro f hf
  have hn : f ∈ matern_rkhs d Phi Omega := by
    rw [matern_sobolev_restrictions_eq Phi mu s hs cMinus cPlus hkernel Omega]
    exact hf
  have hSn : Set.Nonempty {t | ∃ u : sobolev_bessel d s,
      (∀ x : Omega, sobolevContinuous d s hs u x.1 = f x) ∧ t = sobolevNorm d s u} := by
    obtain ⟨u, hu⟩ := hf
    exact ⟨_, u, hu, rfl⟩
  have hNn : Set.Nonempty {t | ∃ F : WholeNative d Phi,
      (∀ x : Omega, F x.1 = f x) ∧ t = ‖F‖} := by
    obtain ⟨F, hF⟩ := hn
    exact ⟨_, F, hF, rfl⟩
  have hSb : BddBelow {t | ∃ u : sobolev_bessel d s,
      (∀ x : Omega, sobolevContinuous d s hs u x.1 = f x) ∧ t = sobolevNorm d s u} := by
    refine ⟨0, ?_⟩
    rintro t ⟨u, _, rfl⟩
    exact Real.sqrt_nonneg _
  have hNb : BddBelow {t | ∃ F : WholeNative d Phi,
      (∀ x : Omega, F x.1 = f x) ∧ t = ‖F‖} := by
    refine ⟨0, ?_⟩
    rintro t ⟨F, _, rfl⟩
    exact norm_nonneg F
  constructor
  · have hdiv : sobolevRestrictionNorm d s hs Omega f / B ≤
        nativeRestrictionNorm d Phi Omega f := by
      apply le_csInf hNn
      rintro t ⟨F, hF, rfl⟩
      obtain ⟨u, hu, huN⟩ := matern_native_to_sobolev Phi mu s hs cMinus cPlus hkernel F
      have hInf : sobolevRestrictionNorm d s hs Omega f ≤ sobolevNorm d s u :=
        csInf_le hSb ⟨u, fun x => (hu x.1).trans (hF x), rfl⟩
      apply (div_le_iff₀ hB).mpr
      exact (hInf.trans huN).trans_eq (mul_comm B ‖F‖)
    simpa only [div_eq_inv_mul] using hdiv
  · have hdiv : nativeRestrictionNorm d Phi Omega f / D ≤
        sobolevRestrictionNorm d s hs Omega f := by
      apply le_csInf hSn
      rintro t ⟨u, hu, rfl⟩
      obtain ⟨F, hF, hFN⟩ := matern_sobolev_to_native Phi mu s hs cMinus cPlus hkernel u
      have hInf : nativeRestrictionNorm d Phi Omega f ≤ ‖F‖ :=
        csInf_le hNb ⟨F, fun x => (hF x.1).trans (hu x), rfl⟩
      apply (div_le_iff₀ hD).mpr
      exact (hInf.trans hFN).trans_eq (mul_comm D (sobolevNorm d s u))
    exact ((div_le_iff₀ hD).mp hdiv).trans_eq (mul_comm _ D)

end
end Papers.CateLrNov22.Prior
