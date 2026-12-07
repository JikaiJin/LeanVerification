module
public import Papers.CateLrNov22.Prior.Helpers.CrossFitMaster
public import Papers.CateLrNov22.Prior.Helpers.UpperInteractionBounds
public import Papers.CateLrNov22.Prior.Helpers.UpperRateAlgebra
public import Papers.CateLrNov22.Prior.T20

/-! Supremum bounds for the actual RKHS difference in the upper-rate proof. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- For [a kernel bound κ](hyp:kappa) and [an RKHS function h](hyp:h), if [the RKHS is separable, its kernel is continuous, and κ is the nonnegative supremum of the square roots of its diagonal kernel values](hyp:hk), then [the norm of the L² representation of h under the uniform covariate law equals its population L² kernel norm](goal). -/
lemma upper_kernelL2_norm (kappa : ℝ) (hk : assumption_rkhs_setup H kappa) (h : H) :
    ‖kernelL2 (cubeMeasure d) h‖ = kernelNorm (cubeMeasure d) 2 h := by
  have hm : MemLp (fun x => h x) 2 (cubeMeasure d) :=
    ⟨(kernel_measurable_memLp H kappa hk h 2).1.aestronglyMeasurable,
      (kernel_measurable_memLp H kappa hk h 2).2⟩
  simp only [kernelL2, dif_pos hm, Lp.norm_toLp, kernelNorm, populationNorm]

/-- For [a kernel bound κ](hyp:kappa) and [RKHS functions h and g](hyp:h,g), if [the RKHS is separable, its kernel is continuous, and κ is the nonnegative supremum of the square roots of its diagonal kernel values](hyp:hk), then [the L² representation of h − g equals the difference of their L² representations](goal). -/
lemma upper_kernelL2_sub (kappa : ℝ) (hk : assumption_rkhs_setup H kappa) (h g : H) :
    kernelL2 (cubeMeasure d) (h-g) = kernelL2 (cubeMeasure d) h-kernelL2 (cubeMeasure d) g := by
  exact ((kernelL2_linear H kappa hk).mk' _).map_sub h g

/-- For [a kernel bound κ](hyp:kappa), [an RKHS function h](hyp:h) and [a real bound B](hyp:B), assume [the RKHS is separable, its kernel is continuous, and κ is the nonnegative supremum of the square roots of its diagonal kernel values](hyp:hk). If [h has essential supremum at most the nonnegative part of B under the uniform covariate law](hyp:hb), then [its L² representation also has essential supremum at most the nonnegative part of B](goal). -/
lemma upper_kernelL2_normBound (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (h : H) (B : ℝ) (hb : normBound (cubeMeasure d) ⊤ (fun x => h x) B) :
    normBound (cubeMeasure d) ⊤ (kernelL2 (cubeMeasure d) h) B := by
  unfold normBound at *
  rwa [eLpNorm_congr_ae (master_kernelL2_coe kappa hk h)]

/-- For [a kernel bound κ](hyp:kappa), [radius R](hyp:R), [exponent p](hyp:p) and [interpolation constant CInfinity](hyp:CInfinity), assume [the RKHS is separable, its kernel is continuous, and κ is the nonnegative supremum of the square roots of its diagonal kernel values](hyp:hk), [R is nonnegative](hyp:hR), [p is nonnegative](hyp:hp), [p is at most one](hyp:hp1) and [CInfinity is positive and every RKHS function’s essential supremum is at most CInfinity times its RKHS norm raised to p times its population L² norm raised to 1 − p](hyp:hi). For [an RKHS function h](hyp:h) with [RKHS norm at most 2R](hyp:hh), [the essential supremum of its L² representation is at most CInfinity (2R)^p times its L² norm raised to 1 − p](goal). -/
lemma upper_polynomial_supremum (kappa R p CInfinity : ℝ)
    (hk : assumption_rkhs_setup H kappa) (hR : 0 ≤ R) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hi : assumption_l_infty (cubeMeasure d) H p CInfinity)
    (h : H) (hh : ‖h‖ ≤ 2*R) :
    normBound (cubeMeasure d) ⊤ (kernelL2 (cubeMeasure d) h)
      (CInfinity*(2*R)^p*‖kernelL2 (cubeMeasure d) h‖^(1-p)) := by
  apply upper_kernelL2_normBound kappa hk
  apply (hi.2 h).trans
  apply ENNReal.ofReal_le_ofReal
  rw [upper_kernelL2_norm kappa hk]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hh hp) hi.1.le)
    (Real.rpow_nonneg (by unfold kernelNorm populationNorm; positivity) _)

/-- For [a kernel bound κ](hyp:kappa), [a radius R](hyp:R) and [a bandwidth σ](hyp:sigma), assume [the covariate dimension is at least one](hyp:hd), [the RKHS is separable, its kernel is continuous, and κ is the nonnegative supremum of the square roots of its diagonal kernel values](hyp:hk), [R is positive](hyp:hR), and [σ is positive and the RKHS is isometrically identified with the Gaussian RKHS while preserving function values](hyp:hg). Then [there exists a positive D such that every RKHS function of norm at most 2R has essential supremum of its L² representation at most D times its L² norm times the Gaussian scale at R divided by that norm, raised to the covariate dimension](goal). -/
lemma upper_gaussian_supremum (hd : 1 ≤ d) (kappa R sigma : ℝ)
    (hk : assumption_rkhs_setup H kappa) (hR : 0 < R)
    (hg : assumption_lr_minimax_gaussian_case d sigma (H := H)) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : H, ‖h‖ ≤ 2*R →
      normBound (cubeMeasure d) ⊤ (kernelL2 (cubeMeasure d) h)
        (D*‖kernelL2 (cubeMeasure d) h‖*
          gauss_scale (R/‖kernelL2 (cubeMeasure d) h‖)^(d : ℝ)) := by
  obtain ⟨e,he⟩ := hg.2
  obtain ⟨C,hC,hinterp⟩ := gauss_interpolation d hd sigma hg.1
  refine ⟨C*2^d,by positivity,?_⟩
  intro h hh
  by_cases hz : h = 0
  · subst h
    have hz0 : kernelL2 (cubeMeasure d) (0 : H) = 0 :=
      ((kernelL2_linear H kappa hk).mk' _).map_zero
    rw [hz0]
    simp only [norm_zero, mul_zero, zero_mul]
    unfold normBound
    rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _)]
    simp
  have henorm : kernelNorm (cubeMeasure d) 2 (e h) =
      ‖kernelL2 (cubeMeasure d) h‖ := by
    rw [upper_kernelL2_norm kappa hk]
    unfold kernelNorm populationNorm
    congr 1
    apply eLpNorm_congr_ae
    exact Filter.Eventually.of_forall (fun x => he h x)
  have hb := hinterp (2*R) (by positivity) (e h)
    (fun hz' => hz (e.injective (by simpa using hz'))) (by simpa using hh)
  apply upper_kernelL2_normBound kappa hk
  have hcoe : (fun x => RKHS.coeCLM ℝ (e h) x) = (fun x => h x) := funext (he h)
  rw [hcoe, henorm] at hb
  apply hb.trans
  apply ENNReal.ofReal_le_ofReal
  have hscale := gauss_scale_double_le
    (div_nonneg hR.le (norm_nonneg (kernelL2 (cubeMeasure d) h)))
  rw [show 2*(R/‖kernelL2 (cubeMeasure d) h‖) =
    2*R/‖kernelL2 (cubeMeasure d) h‖ by ring] at hscale
  have hpow := pow_le_pow_left₀
    (gauss_scale_pos _ (by positivity)).le hscale d
  rw [mul_pow] at hpow
  simp only [Real.rpow_natCast]
  calc
    C*‖kernelL2 (cubeMeasure d) h‖*gauss_scale (2*R/‖kernelL2 (cubeMeasure d) h‖)^d
        ≤ C*‖kernelL2 (cubeMeasure d) h‖*(2^d*gauss_scale (R/‖kernelL2 (cubeMeasure d) h‖)^d) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- If [R is nonnegative](hyp:hR), [p is nonnegative](hyp:hp) and [at most one](hyp:hp1), [D is nonnegative](hyp:hD), [α is nonnegative](hyp:ha) and [at most one](hyp:ha1), and [t is nonnegative](hyp:ht), then [raising D(2R)^p t^(1 − p) to α and multiplying by t^(1 − α) gives D^α 2^(pα) R^(pα) t^(1 − pα)](goal). -/
lemma upper_polynomial_interpolation_algebra {R p D alpha t : ℝ}
    (hR : 0 ≤ R) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 ≤ D)
    (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1) (ht : 0 ≤ t) :
    (D*(2*R)^p*t^(1-p))^alpha*t^(1-alpha) =
      (D^alpha*2^(p*alpha))*R^(p*alpha)*t^(1-p*alpha) := by
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht _),
    Real.mul_rpow hD (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity : 0 ≤ 2*R), ← Real.rpow_mul ht,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) hR]
  have he : (1-p)*alpha+(1-alpha) = 1-p*alpha := by ring
  rw [show D^alpha*(2^(p*alpha)*R^(p*alpha))*t^((1-p)*alpha)*t^(1-alpha) =
    (D^alpha*2^(p*alpha))*R^(p*alpha)*(t^((1-p)*alpha)*t^(1-alpha)) by ring,
    ← Real.rpow_add_of_nonneg ht (mul_nonneg (by linarith) ha) (by linarith), he]

/-- For [any natural-number dimension d](hyp:d), if [D, t and ℓ are nonnegative](hyp:hD,ht,hl) and [α is nonnegative](hyp:ha) and [at most one](hyp:ha1), then [raising Dtℓ^d to α and multiplying by t^(1 − α) gives D^α tℓ^(dα)](goal). -/
lemma upper_gaussian_interpolation_algebra {D t ell alpha : ℝ} (d : ℕ)
    (hD : 0 ≤ D) (ht : 0 ≤ t) (hl : 0 ≤ ell) (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    (D*t*ell^(d : ℝ))^alpha*t^(1-alpha) =
      D^alpha*t*ell^((d : ℝ)*alpha) := by
  rw [Real.mul_rpow (mul_nonneg hD ht) (Real.rpow_nonneg hl _),
    Real.mul_rpow hD ht, ← Real.rpow_mul hl]
  rw [show D^alpha*t^alpha*ell^((d : ℝ)*alpha)*t^(1-alpha) =
    D^alpha*(t^alpha*t^(1-alpha))*ell^((d : ℝ)*alpha) by ring,
    ← Real.rpow_add_of_nonneg ht ha (by linarith), add_sub_cancel, Real.rpow_one]

end
end Papers.CateLrNov22.Prior
