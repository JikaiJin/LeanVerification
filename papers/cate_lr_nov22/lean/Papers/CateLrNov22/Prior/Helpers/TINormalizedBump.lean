module
public import Papers.CateLrNov22.Prior.Helpers.TIBumpEnergy

/-! Exact native-norm normalization of translated TI bumps. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal InnerProductSpace ContDiff
noncomputable section

/-- For [a positive scale a](hyp:ha), [the square of a raised to half the
dimension minus alpha equals a raised to the dimension minus twice alpha](goal). -/
lemma ti_normalization_power (a alpha : ℝ) (d : ℕ) (ha : 0 < a) :
    (a^((d:ℝ)/2-alpha))^2 = a^((d:ℝ)-2*alpha) := by
  rw [← Real.rpow_two, ← Real.rpow_mul ha.le]
  congr 1
  ring

/-- In [dimension at least one](hyp:hd), assume [the stationary kernel is
continuous and positive definite, with positive measurable integrable spectral
density and the angular inverse Fourier representation](hyp:hK), and
[that density has positive two-sided polynomial bounds of order alpha greater
than half the dimension](hyp:hS). For a real Schwartz profile
[that is nonnegative](hyp:hf), [has closed support in the open quarter-radius
ball about zero](hyp:hs), [has positive integral](hyp:hi), and
[has compact support](hyp:hc), [there exist positive constants b and B such
that every translated dilation at a scale a between zero and one has a positive
amplitude between b and B times a raised to alpha minus half the dimension,
and the resulting function belongs to the whole native space with norm at most one](goal). -/
lemma ti_normalized_bump_family {d : ℕ} (hd : 1 ≤ d)
    (Phi mu : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (alpha cMinus cPlus : ℝ)
    (hK : assumption_ti_packet_kernel d Phi mu)
    (hS : assumption_ti_packet_spectrum d mu alpha cMinus cPlus)
    (f : SchwartzMap (Euclid d) ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : tsupport f ⊆ Metric.ball 0 (1/4)) (hi : 0 < ∫ x, f x)
    (hc : HasCompactSupport (f : Euclid d → ℝ)) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
      ∀ (x0 : Euclid d) (a : ℝ), 0 < a → a ≤ 1 →
      ∃ (F : WholeNative d Phi) (amp : ℝ), ‖F‖ ≤ 1 ∧ 0 < amp ∧
        b*a^(alpha-(d:ℝ)/2) ≤ amp ∧ amp ≤ B*a^(alpha-(d:ℝ)/2) ∧
        ∀ x, F x = amp*f (a⁻¹ • (x-x0)) := by
  obtain ⟨n1, n2, hn1, hn2, hnative⟩ :=
    native_schwartz_energy d Phi mu alpha cMinus cPlus hK hS
  let e1 := cPlus⁻¹*(4:ℝ)^(-alpha)*
    (∫ xi in {xi : Euclid d | 1/2 ≤ ‖xi‖ ∧ ‖xi‖ ≤ 1}, ‖angularFourier d f xi‖^2)
  let e2 := cMinus⁻¹*(∫ xi, (1+‖xi‖^2)^alpha*‖angularFourier d f xi‖^2)
  have he1 : 0 < e1 := mul_pos (mul_pos (inv_pos.mpr (hS.2.1.trans_le hS.2.2.1))
    (Real.rpow_pos_of_pos (by norm_num) _)) (ti_bump_annulus_energy_pos hd f hf hs hi)
  have he12 : e1 ≤ e2 := by
    have h := ti_packet_fourier_energy_bounds hK.2.2.1 hS f (0 : Euclid d) 1
      (by norm_num) (by norm_num)
    simpa only [Real.one_rpow, mul_one] using h.1.trans h.2
  have he2 : 0 < e2 := he1.trans_le he12
  let l := Real.sqrt (n1*e1)
  let u := Real.sqrt (n2*e2)
  have hl : 0 < l := Real.sqrt_pos.mpr (mul_pos hn1 he1)
  have hu : 0 < u := Real.sqrt_pos.mpr (mul_pos hn2 he2)
  refine ⟨u⁻¹, l⁻¹, inv_pos.mpr hu, inv_pos.mpr hl, ?_⟩
  intro x0 a ha ha1
  let e : Euclid d ≃ₜ Euclid d := (Homeomorph.subRight x0).trans
    (Homeomorph.smul (Units.mk0 a⁻¹ (inv_ne_zero ha.ne')))
  let g : Euclid d → ℝ := fun x => f (a⁻¹ • (x-x0))
  have hgc : HasCompactSupport g := hc.comp_homeomorph e
  have hgs : ContDiff ℝ ∞ g := f.smooth'.comp (by fun_prop)
  let G : SchwartzMap (Euclid d) ℝ := hgc.toSchwartzMap hgs
  obtain ⟨F, hF, hnlo, hnup⟩ := hnative G
  have henergy := ti_packet_fourier_energy_bounds hK.2.2.1 hS f x0 a ha ha1
  have hloSq : (l*a^((d:ℝ)/2-alpha))^2 ≤ ‖F‖^2 := by
    rw [mul_pow, ti_normalization_power a alpha d ha, Real.sq_sqrt (mul_pos hn1 he1).le]
    calc
      _ = n1*(e1*a^((d:ℝ)-2*alpha)) := by ring
      _ ≤ n1*(∫ xi, ‖angularFourier d g xi‖^2/mu xi) :=
        mul_le_mul_of_nonneg_left henergy.1 hn1.le
      _ ≤ _ := hnlo
  have hupSq : ‖F‖^2 ≤ (u*a^((d:ℝ)/2-alpha))^2 := by
    rw [mul_pow, ti_normalization_power a alpha d ha, Real.sq_sqrt (mul_pos hn2 he2).le]
    calc
      _ ≤ n2*(∫ xi, ‖angularFourier d g xi‖^2/mu xi) := hnup
      _ ≤ n2*(e2*a^((d:ℝ)-2*alpha)) :=
        mul_le_mul_of_nonneg_left henergy.2 hn2.le
      _ = _ := by ring
  have hpow : 0 < a^((d:ℝ)/2-alpha) := Real.rpow_pos_of_pos ha _
  have hlo : l*a^((d:ℝ)/2-alpha) ≤ ‖F‖ :=
    (sq_le_sq₀ (mul_pos hl hpow).le (norm_nonneg F)).mp hloSq
  have hup : ‖F‖ ≤ u*a^((d:ℝ)/2-alpha) :=
    (sq_le_sq₀ (norm_nonneg F) (mul_pos hu hpow).le).mp hupSq
  have hFn : 0 < ‖F‖ := (mul_pos hl hpow).trans_le hlo
  have hexp : (a^((d:ℝ)/2-alpha))⁻¹ = a^(alpha-(d:ℝ)/2) := by
    rw [← Real.rpow_neg ha.le]
    congr 1
    ring
  refine ⟨‖F‖⁻¹ • F, ‖F‖⁻¹, ?_, inv_pos.mpr hFn, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hFn).le, inv_mul_cancel₀ hFn.ne']
  · have h := one_div_le_one_div_of_le hFn hup
    simpa only [one_div, mul_inv, hexp] using h
  · have h := one_div_le_one_div_of_le (mul_pos hl hpow) hlo
    simpa only [one_div, mul_inv, hexp] using h
  · intro x
    rw [RKHS.coe_smul]
    change ‖F‖⁻¹ * F x = _
    rw [hF x]
    rfl

end
end Papers.CateLrNov22.Prior
