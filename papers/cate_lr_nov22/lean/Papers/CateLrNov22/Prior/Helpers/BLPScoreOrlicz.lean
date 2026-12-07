module
public import Papers.CateLrNov22.Prior.Helpers.Features
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import StatLean.ConcentrationInequalities.Orlicz.Product
public import StatLean.ConcentrationInequalities.Orlicz.Triangle
public import StatLean.ConcentrationInequalities.Orlicz.VectorNorm
public import StatLean.ConcentrationInequalities.Orlicz.Attainment
public import StatLean.ConcentrationInequalities.Orlicz.SubExponentialMGF

/-! Directional score Orlicz bounds for bounded responses and unbounded features. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.ConcentrationInequalities
open scoped ENNReal NNReal BigOperators InnerProductSpace
noncomputable section

/-- If [the vector sub-Gaussian norm of W is at most K](hyp:hNorm) and [u is a Euclidean
unit vector](hyp:hu), then [the inner product of W with u has sub-Gaussian Orlicz norm
at most K](goal). -/
lemma blp_unit_psi2_bound {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (W : Ω → EuclideanSpace ℝ (Fin q)) (μ : Measure Ω) (K : ℝ)
    (hNorm : subGaussianVecNorm W μ ≤ ENNReal.ofReal K)
    (u : EuclideanSpace ℝ (Fin q)) (hu : ‖u‖=1) :
    subGaussianNorm (fun x => ⟪W x,u⟫_ℝ) μ ≤ ENNReal.ofReal K :=
  (subGaussianNorm_inner_le_vecNorm hu).trans hNorm
/-- For [an almost everywhere measurable random variable X](hyp:hX) and
[an almost everywhere measurable random variable Y](hyp:hY), if [A is nonnegative](hyp:hA),
[B is nonnegative](hyp:hB), [X has sub-Gaussian norm at most A](hyp:hNX), and
[Y has sub-Gaussian norm at most B](hyp:hNY), then
[their product has sub-exponential norm at most A times B](goal). -/
lemma blp_raw_product_psi1_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hNX : subGaussianNorm X μ ≤ ENNReal.ofReal A) (hNY : subGaussianNorm Y μ ≤ ENNReal.ofReal B) :
    subExponentialNorm (fun x => X x*Y x) μ ≤ ENNReal.ofReal (A*B) := by
  have hxfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNX
  have hyfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNY
  calc
    _ ≤ subGaussianNorm X μ*subGaussianNorm Y μ := subExponentialNorm_mul_le hX hY hxfin hyfin
    _ ≤ ENNReal.ofReal A*ENNReal.ofReal B := mul_le_mul hNX hNY (by positivity) (by positivity)
    _ = _ := (ENNReal.ofReal_mul hA).symm

/-- Under a probability law, if [M is positive](hyp:hM) and [the absolute value of the
constant c is at most M](hyp:hc), then [the constant random variable c has sub-exponential
Orlicz norm at most M/log 2](goal). -/
lemma blp_constant_norm_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c M : ℝ) (hM : 0 < M) (hc : |c| ≤ M) :
    subExponentialNorm (fun _ : Ω => c) μ ≤ ENNReal.ofReal (M/Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ≥0 := ⟨M/Real.log 2, div_nonneg hM.le hlog.le⟩
  have hK : 0 < K := div_pos hM hlog
  have he : Real.exp (|c|/(K : ℝ)) ≤ 2 := by
    apply (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (by norm_num : (0:ℝ)<2))
    apply (div_le_iff₀ (show (0:ℝ)<(K:ℝ) from hK)).mpr
    change |c| ≤ Real.log 2*(M/Real.log 2)
    rw [mul_div_cancel₀ M (ne_of_gt hlog)]
    exact hc
  have hb := subExponentialNorm_le_of_lintegral_exp_abs_le_two (X := fun _ : Ω => c) (μ := μ) hK (by simpa using ENNReal.ofReal_le_ofReal he)
  change subExponentialNorm (fun _ : Ω => c) μ ≤ ENNReal.ofReal (K : ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  exact hb
/-- Under a probability law, suppose [X is almost everywhere measurable](hyp:hX), [A is nonnegative](hyp:hA), [M is positive](hyp:hM), [the sub-exponential norm of X is at most A](hyp:hNorm), and [the absolute value of c is at most M](hyp:hc). Then [the sub-exponential norm of X − c is at most A + M/log 2](goal). -/
lemma blp_shifted_norm_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : AEMeasurable X μ) (c A M : ℝ) (hA : 0 ≤ A) (hM : 0 < M)
    (hNorm : subExponentialNorm X μ ≤ ENNReal.ofReal A) (hc : |c| ≤ M) :
    subExponentialNorm (fun x => X x-c) μ ≤ ENNReal.ofReal (A+M/Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb := blp_constant_norm_bound μ (-c) M hM (by simpa only [abs_neg] using hc)
  have ha := subExponentialNorm_add_le hX (show AEMeasurable (fun _ : Ω => -c) μ from aemeasurable_const)
  calc
    _ ≤ subExponentialNorm X μ+subExponentialNorm (fun _ : Ω => -c) μ := by simpa only [sub_eq_add_neg] using ha
    _ ≤ ENNReal.ofReal A+ENNReal.ofReal (M/Real.log 2) := add_le_add hNorm hb
    _ = _ := (ENNReal.ofReal_add hA (div_nonneg hM.le hlog.le)).symm

/-- Under a probability law, if [X is measurable up to a null set](hyp:hX), [K is
positive](hyp:hK), and [X has sub-exponential Orlicz norm at most K](hyp:hNorm), then
[X is integrable and its population mean has absolute value at most 2K](goal). -/
lemma blp_integrable_and_mean_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : AEMeasurable X μ) (K : ℝ) (hK : 0<K)
    (hNorm : subExponentialNorm X μ ≤ ENNReal.ofReal K) :
    Integrable X μ ∧ |∫ x, X x ∂μ| ≤ 2*K := by
  let Kn : ℝ≥0 := NNReal.mk K hK.le
  have hKn : 0<Kn := hK
  have hn : subExponentialNorm X μ ≤ (Kn:ℝ≥0∞) := by
    simpa only [Kn,ENNReal.ofReal_eq_coe_nnreal hK.le] using hNorm
  have he := lintegral_exp_abs_le_two_of_subExponentialNorm_le hX hKn hn
  have hi := integrable_of_lintegral_exp_abs_le_two hX hKn he
  let Y : Ω → ℝ := fun x => Real.exp (|X x|/K)
  have hYm : AEStronglyMeasurable Y μ := (hX.norm.div_const K).exp.aestronglyMeasurable
  have hYi : Integrable Y μ := by
    refine ⟨hYm,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hpt : ∀ x, ‖Y x‖ₑ=ENNReal.ofReal (Real.exp (|X x|/K)) := fun x => Real.enorm_eq_ofReal (Real.exp_pos _).le
    simp_rw [hpt]
    exact lt_of_le_of_lt he (by norm_num)
  have hY : (∫ x, Y x ∂μ) ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x => (Real.exp_pos _).le)) hYm]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa [Kn] using he)
  have hp : ∀ x, ‖X x‖ ≤ K*Y x := by
    intro x
    rw [Real.norm_eq_abs]
    have h := Real.add_one_le_exp (|X x|/K)
    have hh : |X x|/K ≤ Real.exp (|X x|/K) := by linarith
    exact (div_le_iff₀ hK).mp hh |>.trans_eq (mul_comm _ _)
  refine ⟨hi,?_⟩
  calc
    _ = ‖∫ x, X x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖X x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, K*Y x ∂μ := integral_mono_ae hi.norm (hYi.const_mul K) (ae_of_all _ hp)
    _ = K*(∫ x, Y x ∂μ) := integral_const_mul K Y
    _ ≤ 2*K := by nlinarith
/-- For [a real random variable measurable up to a null set](hyp:hX), if
[K is positive](hyp:hK) and [its sub-exponential norm is at most K](hyp:hNorm), then
[subtracting its population mean gives a sub-exponential norm at most K plus twice
K divided by the natural logarithm of two](goal). -/
lemma blp_centered_norm_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : AEMeasurable X μ) (K : ℝ) (hK : 0<K)
    (hNorm : subExponentialNorm X μ ≤ ENNReal.ofReal K) :
    subExponentialNorm (fun x => X x-(∫ y, X y ∂μ)) μ ≤ ENNReal.ofReal (K+2*K/Real.log 2) := by
  exact blp_shifted_norm_bound μ X hX _ K (2*K) hK.le (by positivity) hNorm
    (blp_integrable_and_mean_bound μ X hX K hK hNorm).2
/-- Under a probability law, if [M is positive](hyp:hM) and [the absolute value of Y is
at most M almost surely](hyp:hBound), then [Y has sub-Gaussian Orlicz norm at most
M/√(log 2)](goal). -/
lemma blp_bounded_psi2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (M : ℝ) (hM : 0<M) (hBound : ∀ᵐ x ∂μ, |Y x|≤M) :
    subGaussianNorm Y μ ≤ ENNReal.ofReal (M/Real.sqrt (Real.log 2)) := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hs : 0<Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hl
  let Kn : ℝ≥0 := NNReal.mk (M/Real.sqrt (Real.log 2)) (by positivity)
  have hKn : 0<Kn := div_pos hM hs
  have hScale : Real.log 2*(Kn:ℝ)^2=M^2 := by
    change Real.log 2*(M/Real.sqrt (Real.log 2))^2=M^2
    rw [div_pow,Real.sq_sqrt hl.le,mul_div_cancel₀ _ (ne_of_gt hl)]
  have he : (∫⁻ x, ENNReal.ofReal (Real.exp ((Y x)^2/(Kn:ℝ)^2)) ∂μ) ≤ 2 := by
    calc
      _ ≤ ∫⁻ _x : Ω, (2:ℝ≥0∞) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hBound] with x hx
        have hy : (Y x)^2≤M^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (Y x)) hM.le).mpr hx
        have hd : (Y x)^2/(Kn:ℝ)^2≤Real.log 2 := (div_le_iff₀ (by positivity)).mpr (by rw [hScale];exact hy)
        have hxexp : Real.exp ((Y x)^2/(Kn:ℝ)^2)≤2 := (Real.exp_le_exp.mpr hd).trans_eq (Real.exp_log (by norm_num : (0:ℝ)<2))
        simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hxexp
      _ = _ := by simp
  have hn := subGaussianNorm_le_of_lintegral_exp_sq_le_two (X := Y) hKn (by simpa only [div_pow] using he)
  change subGaussianNorm Y μ ≤ ENNReal.ofReal (Kn:ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  exact hn
/-- If [K is nonnegative](hyp:hK) and [the vector sub-Gaussian norm of W is at most K](hyp:hNorm),
then [the sub-Gaussian Orlicz norm of the inner product of W with β is at most K times
the Euclidean norm of β](goal). -/
lemma blp_directional_psi2 {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (μ : Measure Ω) (W : Ω → EuclideanSpace ℝ (Fin q)) (K : ℝ) (hK : 0≤K)
    (hNorm : subGaussianVecNorm W μ ≤ ENNReal.ofReal K) (β : EuclideanSpace ℝ (Fin q)) :
    subGaussianNorm (fun x => ⟪W x,β⟫_ℝ) μ ≤ ENNReal.ofReal (K*‖β‖) := by
  by_cases hb : β=0
  · subst β
    simp only [inner_zero_right,norm_zero,mul_zero,ENNReal.ofReal_zero,subGaussianNorm_def]
    rw [orliczNorm_zero (by simp [psiTwo_apply])]
  have hbp : 0<‖β‖ := norm_pos_iff.mpr hb
  let u := ‖β‖⁻¹ • β
  have hu : ‖u‖=1 := by simp [u,norm_smul,abs_of_pos hbp,ne_of_gt hbp]
  have hβ : ‖β‖ • u=β := by simp [u,smul_smul,ne_of_gt hbp]
  have hfun : (fun x => ⟪W x,β⟫_ℝ)=(fun x => ‖β‖*⟪W x,u⟫_ℝ) := by
    funext x
    conv_lhs => rw [← hβ,real_inner_smul_right]
  rw [hfun,subGaussianNorm_const_mul (ne_of_gt hbp)]
  have hc : (‖(‖β‖:ℝ)‖₊:ℝ≥0∞)=ENNReal.ofReal ‖β‖ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ‖(‖β‖:ℝ)‖=ENNReal.ofReal ‖β‖
    rw [norm_norm]
  rw [hc]
  calc
    _ ≤ ENNReal.ofReal ‖β‖*ENNReal.ofReal K := by
      gcongr
      exact blp_unit_psi2_bound W μ K hNorm u hu
    _ = _ := by rw [← ENNReal.ofReal_mul (norm_nonneg β)];congr 1;ring
/-- Suppose [W is measurable](hyp:hW), [Y is measurable up to a null set](hyp:hY),
[K is nonnegative](hyp:hK), [M is positive](hyp:hM), [the absolute response is at most M
almost surely](hyp:hBound), [the vector sub-Gaussian norm of W is at most K](hyp:hNorm),
and [the coefficient vector has Euclidean norm at most R](hyp:hβ). Then [the sub-Gaussian
Orlicz norm of the response minus its linear prediction is at most
M/√(log 2) + KR](goal). -/
lemma blp_residual_psi2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ}
    (W : Ω → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : Ω → ℝ) (hY : AEMeasurable Y μ)
    (K M R : ℝ) (hK : 0≤K) (hM : 0<M) (hBound : ∀ᵐ x ∂μ, |Y x|≤M)
    (hNorm : subGaussianVecNorm W μ ≤ ENNReal.ofReal K) (β : EuclideanSpace ℝ (Fin q)) (hβ : ‖β‖≤R) :
    subGaussianNorm (fun x => Y x-⟪W x,β⟫_ℝ) μ ≤ ENNReal.ofReal (M/Real.sqrt (Real.log 2)+K*R) := by
  have hR : 0≤R := (norm_nonneg β).trans hβ
  have hl : 0<Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hD : subGaussianNorm (fun x => ⟪W x,β⟫_ℝ) μ ≤ ENNReal.ofReal (K*R) :=
    (blp_directional_psi2 μ W K hK hNorm β).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hβ hK))
  have ha := subGaussianNorm_add_le hY (hW.inner_const (c := β)).aemeasurable.neg
  calc
    _ ≤ subGaussianNorm Y μ+subGaussianNorm (fun x => -⟪W x,β⟫_ℝ) μ := by simpa only [sub_eq_add_neg,Pi.neg_def] using ha
    _ = subGaussianNorm Y μ+subGaussianNorm (fun x => ⟪W x,β⟫_ℝ) μ := by rw [subGaussianNorm_neg]
    _ ≤ ENNReal.ofReal (M/Real.sqrt (Real.log 2))+ENNReal.ofReal (K*R) := add_le_add (blp_bounded_psi2 μ Y M hM hBound) hD
    _ = _ := (ENNReal.ofReal_add (by positivity) (mul_nonneg hK hR)).symm
/-- Suppose [W is measurable](hyp:hW), [Y is measurable up to a null set](hyp:hY),
[K is nonnegative](hyp:hK), [M is positive](hyp:hM), [the absolute response is at most M
almost surely](hyp:hBound), [the vector sub-Gaussian norm of W is at most K](hyp:hNorm),
and [the coefficient vector has norm at most R](hyp:hβ). In [any unit direction u](hyp:hu),
[the sub-exponential Orlicz norm of the blp_score, formed by multiplying the features by the
linear prediction residual, is at most K(M/√(log 2) + KR)](goal). -/
lemma blp_raw_score_direction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ}
    (W : Ω → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : Ω → ℝ) (hY : AEMeasurable Y μ)
    (K M R : ℝ) (hK : 0≤K) (hM : 0<M) (hBound : ∀ᵐ x ∂μ, |Y x|≤M)
    (hNorm : subGaussianVecNorm W μ ≤ ENNReal.ofReal K) (β : EuclideanSpace ℝ (Fin q)) (hβ : ‖β‖≤R)
    (u : EuclideanSpace ℝ (Fin q)) (hu : ‖u‖=1) :
    subExponentialNorm (fun x => ⟪u,(Y x-⟪W x,β⟫_ℝ) • W x⟫_ℝ) μ ≤
      ENNReal.ofReal (K*(M/Real.sqrt (Real.log 2)+K*R)) := by
  have hR : 0≤R := (norm_nonneg β).trans hβ
  have hl : 0<Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hfun : (fun x => ⟪u,(Y x-⟪W x,β⟫_ℝ) • W x⟫_ℝ)=
      (fun x => ⟪W x,u⟫_ℝ*(Y x-⟪W x,β⟫_ℝ)) := by
    funext x
    rw [real_inner_smul_right,real_inner_comm (W x) u]
    ring
  rw [hfun]
  exact blp_raw_product_psi1_bound μ _ _ (hW.inner_const (c := u)).aemeasurable
    (hY.sub (hW.inner_const (c := β)).aemeasurable) K (M/Real.sqrt (Real.log 2)+K*R) hK (by positivity)
    (blp_unit_psi2_bound W μ K hNorm u hu)
    (blp_residual_psi2 μ W hW Y hY K M R hK hM hBound hNorm β hβ)
/-- Suppose [W is measurable](hyp:hW), [Y is measurable up to a null set](hyp:hY),
[K is positive](hyp:hK), [M is positive](hyp:hM), [the absolute response is at most M
almost surely](hyp:hBound), [the vector sub-Gaussian norm of W is at most K](hyp:hNorm),
and [the coefficient vector has norm at most R](hyp:hβ). In [any unit direction u](hyp:hu),
[the blp_score minus its population mean has sub-exponential Orlicz norm at most
A + 2A/log 2, where A = K(M/√(log 2) + KR)](goal). -/
lemma blp_centered_score_direction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ}
    (W : Ω → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : Ω → ℝ) (hY : AEMeasurable Y μ)
    (K M R : ℝ) (hK : 0<K) (hM : 0<M) (hBound : ∀ᵐ x ∂μ, |Y x|≤M)
    (hNorm : subGaussianVecNorm W μ ≤ ENNReal.ofReal K) (β : EuclideanSpace ℝ (Fin q)) (hβ : ‖β‖≤R)
    (u : EuclideanSpace ℝ (Fin q)) (hu : ‖u‖=1) :
    let A := K*(M/Real.sqrt (Real.log 2)+K*R)
    subExponentialNorm (fun x => ⟪u,(Y x-⟪W x,β⟫_ℝ) • W x⟫_ℝ-
      (∫ y, ⟪u,(Y y-⟪W y,β⟫_ℝ) • W y⟫_ℝ ∂μ)) μ ≤ ENNReal.ofReal (A+2*A/Real.log 2) := by
  have hR : 0≤R := (norm_nonneg β).trans hβ
  have hl : 0<Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  apply blp_centered_norm_bound μ _ (by fun_prop) _ (by positivity)
  exact blp_raw_score_direction μ W hW Y hY K M R hK.le hM hBound hNorm β hβ u hu
end
end Papers.CateLrNov22.Prior
