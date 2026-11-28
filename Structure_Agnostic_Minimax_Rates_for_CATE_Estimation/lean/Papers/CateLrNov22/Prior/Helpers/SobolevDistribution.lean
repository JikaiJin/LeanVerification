module
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.EuclideanMeasureScaling
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-! Weighted Fourier membership and real distribution representatives.
Proofs adapted from the preserved Sobolev source, with the current Euclidean
measurable space and complex L2 carrier. No earlier-paper module is imported.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory FourierTransform
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ}

/-- If [a multiplier has temperate growth](hyp:hg) and [its product with an L2 function is square-integrable](hyp:hp), then [the distribution represented by that product equals the multiplier times the distribution represented by the original function](goal). -/
lemma sobolevProof_product_distribution (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hg : g.HasTemperateGrowth)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hp : MemLp (fun x => g x*f x) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp.toTemperedDistributionCLM ℂ volume 2 (hp.toLp _) =
      TemperedDistribution.smulLeftCLM ℂ g (Lp.toTemperedDistributionCLM ℂ volume 2 f) := by
  ext φ
  simp only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_apply,
    TemperedDistribution.smulLeftCLM_apply_apply]
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [hx,SchwartzMap.smulLeftCLM_apply_apply hg]
  simp only [smul_eq_mul]
  ring

/-- Suppose [a multiplier has temperate growth](hyp:hg), [an inverse multiplier also has temperate growth](hyp:hgi), [their pointwise product is one](hyp:hprod), and [the inverse is essentially bounded](hyp:hi). If [multiplying the distribution of an L2 function by the multiplier gives another L2 distribution](hyp:hY), then [the pointwise product of the multiplier and the original function is square-integrable](goal). -/
lemma sobolevProof_memLp_of_inverse_multiplier (g gi : EuclideanSpace ℝ (Fin d) → ℂ)
    (hg : g.HasTemperateGrowth) (hgi : gi.HasTemperateGrowth)
    (hprod : ∀ x, g x*gi x=1)
    (hi : MemLp gi ⊤ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f Y : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hY : (Y : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)=
      TemperedDistribution.smulLeftCLM ℂ g (f : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)) :
    MemLp (fun x => g x*f x) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hi.toLp gi • Y
  have hG : (G : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)=
      (f : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) := by
    dsimp only [G]
    rw [Lp.toTemperedDistribution_smul_eq hgi hi,hY,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg hgi]
    have he : g*gi=(fun _ => 1) := funext hprod
    simp [he]
  have hEq : G=f := by
    apply (LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F:=ℂ) (p:=2)))
    exact hG
  have ha : (f : EuclideanSpace ℝ (Fin d) → ℂ)=ᵐ[volume] (fun x => gi x*Y x) := by
    rw [← hEq]
    filter_upwards [Lp.coeFn_lpSMul (r:=2) (hi.toLp gi) Y,hi.coeFn_toLp] with x hx hy
    change G x=gi x*Y x
    dsimp only [G]
    rw [hx]
    change (hi.toLp gi) x*Y x=gi x*Y x
    rw [hy]
  apply (Lp.memLp Y).ae_eq
  filter_upwards [ha] with x hx
  change Y x=g x*f x
  rw [hx,← mul_assoc,hprod,one_mul]

/-- In [dimension d](hyp:d), the [Sobolev weight](goal) with [scale c](hyp:c) and [order s](hyp:s), evaluated at [a Euclidean point x](hyp:x), is the real number (1 + c times the squared norm of x) raised to s/2, regarded as a complex number. -/
def sobolevProof_weight (c s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((1+c*‖x‖^2)^(s/2) : ℝ)

/-- If [the scale c is nonnegative](hyp:hc), then [the Sobolev weight of any real order s is continuous](goal). -/
@[fun_prop] lemma sobolevProof_continuous_weight (c s : ℝ) (hc : 0 ≤ c) : Continuous (sobolevProof_weight (d:=d) c s) := by
  apply Complex.continuous_ofReal.comp
  exact (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).rpow_const
    (fun x => Or.inl (ne_of_gt (by positivity : 0 < 1+c*‖x‖^2)))

/-- If [the scale c is nonnegative](hyp:hc), then [the absolute value of the Sobolev weight at x equals (1 + c times the squared norm of x) raised to s/2](goal). -/
lemma sobolevProof_weight_norm (c s : ℝ) (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    ‖sobolevProof_weight c s x‖=(1+c*‖x‖^2)^(s/2) := by
  simp only [sobolevProof_weight,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+c*‖x‖^2) (s/2))]

/-- If [the scale c is at least one](hyp:hc) and [the order s is nonnegative](hyp:hs), then [the weight with scale c lies between the unit-scale weight and c raised to s/2 times that weight, at every point x](goal). -/
lemma sobolevProof_weight_comparison (c s : ℝ) (hc : 1 ≤ c) (hs : 0 ≤ s)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖sobolevProof_weight 1 s x‖≤‖sobolevProof_weight c s x‖ ∧
    ‖sobolevProof_weight c s x‖≤c^(s/2)*‖sobolevProof_weight 1 s x‖ := by
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  rw [sobolevProof_weight_norm 1 s (by norm_num),sobolevProof_weight_norm c s hc0]
  simp only [one_mul]
  constructor
  · apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    nlinarith [sq_nonneg ‖x‖]
  · calc
      (1+c*‖x‖^2)^(s/2) ≤ (c*(1+‖x‖^2))^(s/2) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        nlinarith
      _ = c^(s/2)*(1+‖x‖^2)^(s/2) := Real.mul_rpow hc0 (by positivity)

/-- If [c is at least one](hyp:hc) and [s is nonnegative](hyp:hs), then [multiplying an L2 function by the order-s weight with scale c is square-integrable exactly when multiplying it by the unit-scale weight is square-integrable](goal). -/
lemma sobolevProof_weighted_memLp_iff_standard (c s : ℝ) (hc : 1 ≤ c) (hs : 0 ≤ s)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun x => sobolevProof_weight c s x*f x) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↔
      MemLp (fun x => sobolevProof_weight 1 s x*f x) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  have hmc : AEStronglyMeasurable (fun x => sobolevProof_weight c s x*f x) volume :=
    (sobolevProof_continuous_weight c s hc0).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have hm1 : AEStronglyMeasurable (fun x => sobolevProof_weight 1 s x*f x) volume :=
    (sobolevProof_continuous_weight 1 s (by norm_num)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  constructor
  · intro hf
    apply hf.mono hm1
    exact ae_of_all _ (fun x => by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right (sobolevProof_weight_comparison c s hc hs x).1 (norm_nonneg _))
  · intro hf
    apply (hf.const_mul ((c^(s/2) : ℝ) : ℂ)).mono hmc
    apply ae_of_all
    intro x
    have hh := mul_le_mul_of_nonneg_right (sobolevProof_weight_comparison c s hc hs x).2 (norm_nonneg (f x))
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hc0 (s/2)),mul_assoc] using hh

/-- For [nonnegative order s](hyp:hs), [the unit-scale order-s weight times the Fourier transform of an L2 function is square-integrable exactly when the distribution represented by that function belongs to the order-s L2 Sobolev space](goal). -/
lemma sobolevProof_weighted_memLp_iff_sobolev (s : ℝ) (hs : 0 ≤ s)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun x => sobolevProof_weight 1 s x*(𝓕 f) x) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↔
      TemperedDistribution.MemSobolev s 2
        (f : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) := by
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  rw [Lp.fourier_toTemperedDistribution_eq f]
  have hweight : (fun x : EuclideanSpace ℝ (Fin d) =>
      (((1+‖x‖^2)^(s/2) : ℝ) : ℂ))=sobolevProof_weight 1 s := by
    funext x
    simp only [sobolevProof_weight,one_mul]
  rw [hweight]
  have hw : (sobolevProof_weight (d:=d) 1 s).HasTemperateGrowth := by
    unfold sobolevProof_weight
    simp only [one_mul]
    fun_prop
  have hwi : (sobolevProof_weight (d:=d) 1 (-s)).HasTemperateGrowth := by
    unfold sobolevProof_weight
    simp only [one_mul]
    fun_prop
  have hprod (x : EuclideanSpace ℝ (Fin d)) : sobolevProof_weight 1 s x*sobolevProof_weight 1 (-s) x=1 := by
    have hb : 0 < 1+‖x‖^2 := by positivity
    simp only [sobolevProof_weight,one_mul]
    rw [← Complex.ofReal_mul,← Real.rpow_add hb]
    have he : s/2+-s/2=0 := by ring
    rw [he,Real.rpow_zero,Complex.ofReal_one]
  have hi : MemLp (sobolevProof_weight (d:=d) 1 (-s)) ⊤ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    apply memLp_top_of_bound (sobolevProof_continuous_weight 1 (-s) (by norm_num)).aestronglyMeasurable 1
    apply ae_of_all
    intro x
    rw [sobolevProof_weight_norm 1 (-s) (by norm_num)]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · simp only [one_mul]
      nlinarith [sq_nonneg ‖x‖]
    · linarith
  constructor
  · intro hp
    refine ⟨hp.toLp _,?_⟩
    exact (sobolevProof_product_distribution (sobolevProof_weight 1 s) hw (𝓕 f) hp).symm
  · rintro ⟨Y,hY⟩
    apply sobolevProof_memLp_of_inverse_multiplier (sobolevProof_weight 1 s) (sobolevProof_weight 1 (-s)) hw hwi hprod hi (𝓕 f) Y
    exact hY.symm

/-- For [nonnegative order s](hyp:hs), [an L2 function belongs to the distributional order-s Sobolev space exactly when its Fourier transform, evaluated at frequency divided by 2π and multiplied in absolute value by (1 + squared frequency norm) raised to s/2, is square-integrable](goal). -/
lemma sobolev_angular_membership (d : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (u : Lp ℂ 2 (volume : Measure (Euclid d))) :
    MemLp (fun xi => (1+‖xi‖^2)^(s/2) *
      ‖(𝓕 u : Lp ℂ 2 (volume : Measure (Euclid d))) ((2*Real.pi)⁻¹ • xi)‖) 2 volume ↔
      TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution u) := by
  have ha : 0 < 2*Real.pi := by positivity
  have hc : 1 ≤ 4*Real.pi^2 := by nlinarith [Real.pi_gt_three]
  have hw (xi : Euclid d) :
      4*Real.pi^2*‖(2*Real.pi)⁻¹ • xi‖^2 = ‖xi‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_pow]
    field_simp
    ring
  have hm : AEStronglyMeasurable (fun xi : Euclid d =>
      (1+‖xi‖^2)^(s/2) * ‖(𝓕 u : Lp ℂ 2 (volume : Measure (Euclid d))) ((2*Real.pi)⁻¹ • xi)‖) volume := by
    fun_prop
  have hcomp : (fun xi : Euclid d =>
      ((1+‖xi‖^2)^(s/2) * ‖(𝓕 u : Lp ℂ 2 (volume : Measure (Euclid d))) ((2*Real.pi)⁻¹ • xi)‖)^2) =
      (fun xi : Euclid d => ((1+4*Real.pi^2*‖xi‖^2)^(s/2) * ‖(𝓕 u : Lp ℂ 2 (volume : Measure (Euclid d))) xi‖)^2) ∘
        (fun xi => (2*Real.pi)⁻¹ • xi) := by
    funext xi
    simp only [Function.comp_apply, hw]
  have hscaled : MemLp (fun xi : Euclid d =>
      (1+‖xi‖^2)^(s/2) * ‖(𝓕 u : Lp ℂ 2 (volume : Measure (Euclid d))) ((2*Real.pi)⁻¹ • xi)‖) 2 volume ↔
      MemLp (fun xi => sobolevProof_weight (4*Real.pi^2) s xi * (𝓕 u : Lp ℂ 2 (volume : Measure (Euclid d))) xi) 2 volume := by
    rw [memLp_two_iff_integrable_sq hm, hcomp]
    dsimp only [Function.comp_def]
    rw [integrable_comp_smul_iff volume
      (fun xi : Euclid d => ((1+4*Real.pi^2*‖xi‖^2)^(s/2) * ‖(𝓕 u : Lp ℂ 2 (volume : Measure (Euclid d))) xi‖)^2)
      (inv_ne_zero ha.ne')]
    rw [memLp_two_iff_integrable_sq_norm
      (f := fun xi : Euclid d => sobolevProof_weight (4*Real.pi^2) s xi *
        (𝓕 u : Lp ℂ 2 (volume : Measure (Euclid d))) xi)
      ((sobolevProof_continuous_weight (4*Real.pi^2) s (by positivity)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (𝓕 u)))]
    simp only [norm_mul, sobolevProof_weight_norm (4*Real.pi^2) s (by positivity)]
  exact hscaled.trans ((sobolevProof_weighted_memLp_iff_standard
    (4*Real.pi^2) s hc hs (𝓕 u)).trans (sobolevProof_weighted_memLp_iff_sobolev s hs u))

/-- If [the distribution represented by an L2 function takes real values on every real-valued Schwartz test function](hyp:hreal), then [the imaginary part of that L2 function vanishes almost everywhere](goal). -/
lemma sobolev_distribution_im_zero (z : Lp ℂ 2 (volume : Measure (Euclid d)))
    (hreal : ∀ phi : SchwartzMap (Euclid d) ℂ,
      (∀ x, (phi x).im = 0) → ((z : TemperedDistribution (Euclid d) ℂ) phi).im = 0) :
    ∀ᵐ x ∂(volume : Measure (Euclid d)), (z x).im = 0 := by
  let w : Lp ℝ 2 (volume : Measure (Euclid d)) := Complex.imCLM.compLp z
  have hwAE : (w : Euclid d → ℝ)=ᵐ[volume] (fun x => (z x).im) :=
    Complex.imCLM.coeFn_compLp z
  have hzero : ∀ᵐ x ∂(volume : Measure (Euclid d)), w x=0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp w).locallyIntegrable (by norm_num))
    intro g hg hsupp
    have hg1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hsupp.comp_left rfl
    have hg2 : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) :=
      Complex.ofRealCLM.contDiff.comp hg
    let φ : SchwartzMap (Euclid d) ℂ := hg1.toSchwartzMap hg2
    have hφreal : ∀ x, (φ x).im=0 := by intro x; change ((g x : ℝ) : ℂ).im=0; simp
    have hh := hreal φ hφreal
    have hIntegral : Integrable (fun x : Euclid d => φ x*z x) := by
      have hm : MemLp (fun x : Euclid d => φ x*z x) 1 volume :=
        (Lp.memLp z).mul (φ.memLp 2 volume)
      exact memLp_one_iff_integrable.mp hm
    have hh' : (∫ x : Euclid d, φ x*z x).im=0 := by
      simpa only [Lp.toTemperedDistribution_apply,smul_eq_mul] using hh
    calc
      (∫ x : Euclid d, g x • w x) = ∫ x : Euclid d, (φ x*z x).im := by
        apply integral_congr_ae
        filter_upwards [hwAE] with x hx
        rw [hx]
        change g x*(z x).im=(((g x : ℝ) : ℂ)*z x).im
        simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      _ = (∫ x : Euclid d, φ x*z x).im := Complex.imCLM.integral_comp_comm hIntegral
      _ = 0 := hh'
  filter_upwards [hwAE, hzero] with x hx hz
  exact hx.symm.trans hz

end
end Papers.CateLrNov22.Prior
