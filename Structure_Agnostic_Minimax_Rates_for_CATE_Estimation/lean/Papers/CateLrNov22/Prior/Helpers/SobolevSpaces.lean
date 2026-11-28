module
public import Papers.CateLrNov22.Prior.Helpers.SobolevDefinitions
public import Papers.CateLrNov22.Prior.Helpers.SobolevDistribution
public import Papers.CateLrNov22.Prior.Helpers.PeriodicFourierPairing
public import Papers.CateLrNov22.Prior.Helpers.PeriodicIdentification

/-! Distributional Sobolev identifications and consequences for native restrictions. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics FourierTransform
open scoped ENNReal BigOperators Topology
noncomputable section
variable (d : ℕ)
/-- For [a nonnegative order s](hyp:s), [an L2 function has square-integrable angular Fourier magnitude weighted by (1 + squared frequency norm) raised to s/2 exactly when its associated distribution belongs to the order-s L2 Sobolev space](goal). -/
lemma angular_sobolev_membership (s : {s : ℝ // 0 ≤ s})
    (u : Lp ℂ 2 (volume : Measure (Euclid d))) :
    MemLp (fun xi => (1+‖xi‖^2)^(s.1/2)*‖angularL2Fourier d u xi‖) 2 volume ↔
      TemperedDistribution.MemSobolev s.1 2 (MeasureTheory.Lp.toTemperedDistribution u) := by
  exact sobolev_angular_membership d s.1 s.2 u
/-- For [a nonnegative order s](hyp:s), suppose [a tempered distribution is real-valued on every real-valued Schwartz test function](hyp:hreal). Then [it belongs to the order-s L2 Sobolev space exactly when it is represented by a real Sobolev element of that order](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma sobolev_tempered_correspondence (s : {s : ℝ // 0 ≤ s})
    (T : TemperedDistribution (Euclid d) ℂ)
    (hreal : ∀ phi : SchwartzMap (Euclid d) ℂ,
      (∀ x, (phi x).im = 0) → (T phi).im = 0) :
    TemperedDistribution.MemSobolev s.1 2 T ↔
      ∃ u : sobolev_bessel d s, MeasureTheory.Lp.toTemperedDistribution u.element.1 = T := by
  constructor
  · intro hT
    obtain ⟨z, hz⟩ := TemperedDistribution.memSobolev_zero_iff.mp (hT.mono s.2)
    have hzreal : ∀ phi : SchwartzMap (Euclid d) ℂ,
        (∀ x, (phi x).im = 0) → ((z : TemperedDistribution (Euclid d) ℂ) phi).im = 0 := by
      rw [← hz]
      exact hreal
    have him := sobolev_distribution_im_zero z hzreal
    have hmem := (angular_sobolev_membership d s z).mpr (hz ▸ hT)
    let u : sobolev_bessel d s := ⟨⟨z, him, hmem⟩⟩
    exact ⟨u, hz.symm⟩
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact (angular_sobolev_membership d s u.element.1).mp u.element.2.2
/-- For [a nonnegative order s](hyp:s) that [exceeds half the dimension](hyp:hs), [the chosen continuous representative of a Sobolev element agrees with its L2 values almost everywhere, and every continuous real function with that almost-everywhere agreement equals the chosen representative](goal). -/
lemma sobolevContinuous_spec (s : {s : ℝ // 0 ≤ s}) (hs : (d : ℝ)/2 < s.1)
    (u : sobolev_bessel d s) :
    (∀ᵐ x ∂(volume : Measure (Euclid d)), (sobolevContinuous d s hs u x : ℂ) = u.element.1 x) ∧
    ∀ F : C(Euclid d, ℝ), (∀ᵐ x ∂(volume : Measure (Euclid d)), (F x : ℂ) = u.element.1 x) →
      F = sobolevContinuous d s hs u := by
  have hex := sobolevContinuous_exists d s hs u
  have hchosen := Classical.choose_spec (ExistsUnique.exists hex)
  exact ⟨hchosen, fun F hF => hex.unique hF hchosen⟩
/-- If [s is positive](hyp:hs) and [does not exceed the integer order barS](hyp:hst), then [the ratio s/barS lies in $(0,1]$, and the order-s Fourier energy of an order-barS Sobolev element is at most the geometric interpolation of its order-zero and order-barS energies with weights 1 − s/barS and s/barS](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma sobolev_energy_interpolation (s : ℝ) (barS : ℕ) (hs : 0 < s) (hst : s ≤ barS)
    (u : sobolev_bessel d ⟨(barS : ℝ), Nat.cast_nonneg barS⟩) :
    let vartheta := s/(barS : ℝ)
    0 < vartheta ∧ vartheta ≤ 1 ∧
    sobolevFourierEnergy d s u.element.1 ≤
      (sobolevFourierEnergy d 0 u.element.1)^(1-vartheta) *
        (sobolevFourierEnergy d (barS : ℝ) u.element.1)^vartheta := by
  have hb : 0 < (barS : ℝ) := lt_of_lt_of_le hs hst
  refine ⟨div_pos hs hb, (div_le_one hb).mpr hst, ?_⟩
  have hint := (sobolevNorm_sq d ⟨(barS : ℝ), Nat.cast_nonneg barS⟩ u).1
  have h := integral_weight_rpow_interpolation
    (μ := (volume : Measure (Euclid d)))
    (w := fun xi : Euclid d => 1+‖xi‖^2)
    (f := fun xi => ‖angularL2Fourier d u.element.1 xi‖^2)
    (by fun_prop) (fun xi => le_add_of_nonneg_right (sq_nonneg _))
    (fun xi => sq_nonneg _)
    hs.le hst hb hint
  simpa only [sobolevFourierEnergy, Real.rpow_zero, one_mul] using h
/-- If [alpha is nonnegative](hyp:ha) and [is not an integer](hyp:hnotint), then [its fractional part lies strictly between zero and one, and the order-alpha angular Fourier energy of a real Schwartz function is at most the geometric interpolation of its energies at the floor of alpha and the next integer, weighted by one minus that fractional part and by that fractional part](goal). -/
lemma tiled_fractional_energy (alpha : ℝ) (ha : 0 ≤ alpha) (hnotint : alpha ≠ ⌊alpha⌋)
    (f : SchwartzMap (Euclid d) ℝ) :
    let j := ⌊alpha⌋
    let vartheta := alpha-(j : ℝ)
    0 < vartheta ∧ vartheta < 1 ∧
    (∫ xi, (1+‖xi‖^2)^alpha * ‖angularFourier d f xi‖^2) ≤
      (∫ xi, (1+‖xi‖^2)^(j : ℝ) * ‖angularFourier d f xi‖^2)^(1-vartheta) *
      (∫ xi, (1+‖xi‖^2)^((j : ℝ)+1) * ‖angularFourier d f xi‖^2)^vartheta := by
  dsimp only
  let t := alpha - (⌊alpha⌋ : ℝ)
  have ht : 0 < t := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le alpha) (Ne.symm hnotint))
  have ht1 : t < 1 := by
    change alpha - (⌊alpha⌋ : ℝ) < 1
    linarith [Int.lt_floor_add_one alpha]
  refine ⟨ht, ht1, ?_⟩
  obtain ⟨G, hG⟩ := real_angular_fourier_schwartz f
  have hG' (xi : Euclid d) : G xi = angularFourier d f xi := hG xi
  have hint (a : ℝ) : Integrable
      (fun xi => (1+‖xi‖^2)^a * ‖angularFourier d f xi‖^2) volume := by
    simpa only [hG'] using schwartz_weighted_energy_integrable G a
  have h := integral_geometric_mean_le (hint (⌊alpha⌋ : ℝ)) (hint ((⌊alpha⌋ : ℝ)+1))
    (fun xi => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
    (fun xi => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) ht.le ht1.le
  have hid (xi : Euclid d) :
      ((1+‖xi‖^2)^(⌊alpha⌋ : ℝ) * ‖angularFourier d f xi‖^2)^(1-t) *
        ((1+‖xi‖^2)^((⌊alpha⌋ : ℝ)+1) * ‖angularFourier d f xi‖^2)^t =
      (1+‖xi‖^2)^alpha * ‖angularFourier d f xi‖^2 := by
    have hw : 0 < 1+‖xi‖^2 := by positivity
    have hv := sq_nonneg ‖angularFourier d f xi‖
    rw [Real.mul_rpow (Real.rpow_nonneg hw.le _) hv,
      Real.mul_rpow (Real.rpow_nonneg hw.le _) hv,
      ← Real.rpow_mul hw.le, ← Real.rpow_mul hw.le]
    calc
      _ = ((1+‖xi‖^2)^((⌊alpha⌋ : ℝ)*(1-t)) *
          (1+‖xi‖^2)^(((⌊alpha⌋ : ℝ)+1)*t)) *
          ((‖angularFourier d f xi‖^2)^(1-t) * (‖angularFourier d f xi‖^2)^t) := by ring
      _ = (1+‖xi‖^2)^alpha * ‖angularFourier d f xi‖^2 := by
        rw [← Real.rpow_add hw, ← Real.rpow_add_of_nonneg hv (by linarith) ht.le]
        have he : (⌊alpha⌋ : ℝ)*(1-t) + ((⌊alpha⌋ : ℝ)+1)*t = alpha := by
          change (⌊alpha⌋ : ℝ)*(1-(alpha-(⌊alpha⌋ : ℝ))) +
            ((⌊alpha⌋ : ℝ)+1)*(alpha-(⌊alpha⌋ : ℝ)) = alpha
          ring
        rw [he, sub_add_cancel, Real.rpow_one]
  simpa only [hid] using h
/-- If [a set has nonempty interior](hyp:h), then [there exist a center and a positive radius such that the closure of the corresponding open Euclidean ball lies inside that interior](goal). -/
lemma bump_placement (Omega : Set (Euclid d)) (h : (interior Omega).Nonempty) :
    ∃ x : Euclid d, ∃ a : ℝ, 0 < a ∧
      let B := Metric.ball x a
      closure B ⊆ interior Omega := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  refine ⟨x, r / 2, half_pos hr, ?_⟩
  exact Metric.closure_ball_subset_closedBall.trans
    ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)
/-- In [dimension d](hyp:d), for [a stationary kernel profile with positive semidefinite difference kernel](hyp:Phi) and [a spectral density](hyp:mu), the [Fourier transform and native-energy comparison pair](goal) consists of [the angular Fourier transform](step:1) and [the assertion that two positive constants bound the squared native RKHS norm of an everywhere equal extension of every real Schwartz function below and above by its integrated squared Fourier magnitude divided by the spectral density](step:2).

The norm comparison is proved by native_schwartz_energy. -/
def ti_packet_fourier (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] :
    ((Euclid d → ℝ) → Euclid d → ℂ) × Prop :=
  (angularFourier d,
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ f : SchwartzMap (Euclid d) ℝ,
      ∃ F : WholeNative d Phi, (∀ x, F x = f x) ∧
      c1*(∫ xi, ‖angularFourier d f xi‖^2/mu xi) ≤ ‖F‖^2 ∧
      ‖F‖^2 ≤ c2*(∫ xi, ‖angularFourier d f xi‖^2/mu xi))
/-- If [the profile and density satisfy the stationary kernel assumptions, including continuity, positive semidefiniteness, positivity, integrability, and the angular inverse Fourier identity](hyp:hK), and [the density has two-sided polynomial decay of order alpha greater than half the dimension with the given positive bounds](hyp:hS), then [every real Schwartz function has an everywhere equal native RKHS extension whose squared norm is bounded above and below by fixed positive multiples of its integrated squared angular Fourier magnitude divided by the density](goal). -/
lemma native_schwartz_energy (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (alpha cMinus cPlus : ℝ)
    (hK : assumption_ti_packet_kernel d Phi mu)
    (hS : assumption_ti_packet_spectrum d mu alpha cMinus cPlus) :
    (ti_packet_fourier d Phi mu).2 := by
  rcases hK with ⟨hcont, hPSD, hm, hp, hi, hInv⟩
  rcases hS with ⟨hs, hc, hCC, hBounds⟩
  have hInv' : (fun x => (Phi x : ℂ)) = NativeFourier.inverseAngularFourier d mu := by
    funext x
    exact (hInv x).trans (NativeFourier.inverseAngularFourier_eq_integral mu x).symm
  obtain ⟨a, A, ha, hA, h⟩ := NativeFourier.schwartz_native_real_comparison
    Phi mu alpha cMinus cPlus hs hc hCC hcont hm hi hp hInv' hBounds
  refine ⟨a, A, ha, hA, ?_⟩
  intro f
  obtain ⟨F, hF, hlo, hup⟩ := h f
  refine ⟨F, hF, ?_, ?_⟩
  · simpa only [NativeFourier.angularFourier_eq_integral, angularFourier] using hlo
  · simpa only [NativeFourier.angularFourier_eq_integral, angularFourier] using hup
/-- If [the design measure, domain, kernel profile, spectral density, order, and spectral constants satisfy the Sobolev cube setting](hyp:h), then [the kernel profile is continuous](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma sobolev_setting_continuous (PX : Measure (Euclid d)) (Omega : Set (Euclid d))
    (Phi mu : Euclid d → ℝ) (s cMinus cPlus : ℝ)
    (h : assumption_sobolev_cube_setting d PX Omega Phi mu s cMinus cPlus) : Continuous Phi := by
  exact h.2.2.1.1
/-- If [a whole-space native RKHS function agrees with a given function at every point of the restriction domain](hyp:hF), then [the native restriction norm of that function is at most the whole-space norm of this extension](goal). -/
lemma nativeRestrictionNorm_le (Phi : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (Omega : Set (Euclid d))
    (f : Omega → ℝ) (F : WholeNative d Phi) (hF : ∀ x : Omega, F x.1 = f x) :
    nativeRestrictionNorm d Phi Omega f ≤ ‖F‖ := by
  exact csInf_le ⟨0, by rintro t ⟨G, _, rfl⟩; exact norm_nonneg G⟩ ⟨F, hF, rfl⟩

/-- If [a function belongs to the restricted native RKHS](hyp:hf), then [its native restriction norm is nonnegative](goal). -/
lemma nativeRestrictionNorm_nonneg (Phi : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (Omega : Set (Euclid d))
    (f : Omega → ℝ) (hf : f ∈ matern_rkhs d Phi Omega) :
    0 ≤ nativeRestrictionNorm d Phi Omega f := by
  obtain ⟨F, hF⟩ := hf
  exact le_csInf ⟨‖F‖, F, hF, rfl⟩ (by rintro t ⟨G, _, rfl⟩; exact norm_nonneg G)

/-- If [the stationary kernel profile is continuous](hyp:hc), then [every function in its whole-space native RKHS is continuous](goal). -/
@[fun_prop] lemma native_continuous (Phi : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (hc : Continuous Phi)
    (F : WholeNative d Phi) : Continuous (fun x => F x) := by
  apply continuous_coe_of_continuous_scalarKernel
  simpa only [WholeNative, scalarKernel_ofScalarKernel, Function.comp_def, Pi.sub_apply] using
    hc.comp (continuous_fst.sub continuous_snd)

/-- [The closure of the open unit cube in d-dimensional Euclidean space is the closed unit cube](goal). -/
lemma euclid_cube_closure :
    closure {x : Euclid d | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1} =
      {x : Euclid d | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by
  have hpi := closure_pi_set (Set.univ : Set (Fin d)) (fun _ => Set.Ioo (0 : ℝ) 1)
  simp only [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at hpi
  have h := (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).preimage_closure
    (Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) 1))
  rw [hpi] at h
  simpa [Set.pi, Set.preimage, PiLp.homeomorph] using h.symm

/-- If [the stationary kernel profile is continuous](hyp:hc) and [the domain is the open unit cube](hyp:hOmega), then [every function in the restricted native RKHS has exactly one continuous real extension to the closed unit cube](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma native_closed_cube_representative (Phi : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (hc : Continuous Phi)
    (Omega : Set (Euclid d)) (hOmega : Omega = {x | ∀ j, x j ∈ Set.Ioo 0 1}) :
    ∀ f ∈ matern_rkhs d Phi Omega, assumption_pin_12 d Omega f := by
  subst Omega
  rintro f ⟨G, hG⟩
  have hcont := native_continuous d Phi hc G
  let F : C(({x : Euclid d | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}), ℝ) :=
    ⟨fun x => G x.1, by fun_prop⟩
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    exact hG x
  · intro F' hF'
    have hsub : {x : Euclid d | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1} ⊆
        {x : Euclid d | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} :=
      fun x hx j => ⟨(hx j).1.le, (hx j).2.le⟩
    have hdense : DenseRange (Set.inclusion hsub) :=
      (denseRange_inclusion_iff hsub).mpr (by rw [euclid_cube_closure])
    apply DFunLike.coe_injective
    apply hdense.equalizer F'.continuous F.continuous
    funext x
    exact (hF' x (hsub x.2)).trans (hG x).symm
/-- If [s exceeds half the dimension](hyp:hs), then [every element of the periodic order-s Sobolev Hilbert space has a continuous integer-periodic representative on Euclidean space with finite order-s Fourier energy, agreeing on the cube and with equal norm; conversely, every such continuous function is represented on the cube by an element of that Hilbert space with equal norm](goal). -/
lemma periodic_space_identification (s : ℝ) (hs : (d : ℝ)/2 < s) :
    (∀ f : PeriodicH d s hs, ∃ F : C(Euclid d, ℝ),
      assumption_pin_23 d s F ∧ (∀ x : Cube d, F (cubeEuclid d x) = f x) ∧ periodicNorm d s F = ‖f‖) ∧
    (∀ F : C(Euclid d, ℝ), assumption_pin_23 d s F → ∃ f : PeriodicH d s hs,
      (∀ x : Cube d, F (cubeEuclid d x) = f x) ∧ periodicNorm d s F = ‖f‖) := by
  by_cases hd : d = 0
  · subst d
    exact periodic_zero_dimension_identification s hs
  · exact periodic_positive_dimension_identification d s hd hs
end
end Papers.CateLrNov22.Prior
