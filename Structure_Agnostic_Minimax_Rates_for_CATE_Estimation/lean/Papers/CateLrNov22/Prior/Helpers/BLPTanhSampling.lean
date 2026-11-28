module
public import Papers.CateLrNov22.Prior.Helpers.BLPTanhScalar
public import Papers.CateLrNov22.Prior.Helpers.CitedBernstein
public import StatLean.ConcentrationInequalities.Orlicz.SubGaussianMoments
public import Toolkit.Foundations.Analysis.SpecialFunctions.Hyperbolic

/-! Tanh target separation for the BLP sampling lower bound.

The scalar secant inequality integrates the derivative estimate in the source
roadmap. Fourth moments are derived from the actual directional Orlicz bound;
no finite-moment or target-separation hypothesis is added to the paper result.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.ConcentrationInequalities
open scoped ENNReal NNReal BigOperators InnerProductSpace
noncomputable section

/-- If [the features are measurable](hyp:heta), [their whitened unit-direction
indices have sub-Gaussian bound K2](hyp:htail), and [u has unit norm](hyp:hu),
then [the fourth power of the whitened index in direction u is integrable and
its expectation is at most four times K2 to the fourth power](goal). -/
lemma blp_whitened_unit_fourth_moment {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta) (K2 : ℝ)
    (htail : assumption_eta_tails_subgaussian PX eta K2)
    (u : Euclid k) (hu : ‖u‖ = 1) :
    Integrable (fun x => (inner ℝ u (whitenedFeature PX eta x))^4) PX ∧
      (∫ x, (inner ℝ u (whitenedFeature PX eta x))^4 ∂PX) ≤ 4*K2^4 := by
  have hK : 0 < K2 := lt_of_lt_of_le zero_lt_one htail.1
  let K : ℝ≥0 := NNReal.mk K2 hK.le
  have hZ : Measurable (fun x => inner ℝ u (whitenedFeature PX eta x)) := by
    unfold whitenedFeature
    fun_prop
  have hexp := lintegral_exp_sq_le_two_of_subGaussianNorm_le (μ := PX) hZ.aemeasurable
    (K := K) hK (by simpa only [K, ENNReal.ofReal_eq_coe_nnreal hK.le] using htail.2 u hu)
  have habs (z : ℝ) : |z|^4 = z^4 := by
    calc
      _ = (|z|^2)^2 := by ring
      _ = (z^2)^2 := by rw [sq_abs]
      _ = _ := by ring
  have hbound : (∫⁻ x, ENNReal.ofReal ((inner ℝ u (whitenedFeature PX eta x))^4) ∂PX) ≤
      ENNReal.ofReal (4*K2^4) := by
    simpa only [show 2*2 = 4 from rfl, habs, Nat.factorial_two, Nat.cast_ofNat,
      K, NNReal.coe_mk, show (2:ℝ)*2 = 4 from by norm_num] using
      lintegral_pow_le_of_lintegral_exp_sq_le_two hK hexp 2
  have hInt : Integrable (fun x => (inner ℝ u (whitenedFeature PX eta x))^4) PX := by
    refine ⟨(hZ.pow_const 4).aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖(inner ℝ u (whitenedFeature PX eta x))^4‖ₑ ∂PX) < ⊤
    simpa only [Real.enorm_eq_ofReal_abs, abs_pow, habs] using
      hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x => by positivity))
    (hZ.pow_const 4).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- If [the features are measurable](hyp:heta), [their whitened unit-direction
indices have sub-Gaussian bound K2](hyp:htail), [u has unit norm](hyp:hu), and
[v has unit norm](hyp:hv), then [the product of the squared whitened indices in
directions u and v is integrable and its expectation is at most four times K2
to the fourth power](goal). -/
lemma blp_whitened_unit_mixed_fourth_moment {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta) (K2 : ℝ)
    (htail : assumption_eta_tails_subgaussian PX eta K2)
    (u v : Euclid k) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Integrable (fun x => (inner ℝ u (whitenedFeature PX eta x))^2 *
      (inner ℝ v (whitenedFeature PX eta x))^2) PX ∧
    (∫ x, (inner ℝ u (whitenedFeature PX eta x))^2 *
      (inner ℝ v (whitenedFeature PX eta x))^2 ∂PX) ≤ 4*K2^4 := by
  obtain ⟨huInt, huBound⟩ := blp_whitened_unit_fourth_moment PX eta heta K2 htail u hu
  obtain ⟨hvInt, hvBound⟩ := blp_whitened_unit_fourth_moment PX eta heta K2 htail v hv
  have hDom : Integrable (fun x => (1/2 : ℝ)*
      ((inner ℝ u (whitenedFeature PX eta x))^4 +
        (inner ℝ v (whitenedFeature PX eta x))^4)) PX :=
    (huInt.add hvInt).const_mul (1/2 : ℝ)
  have hMeas : Measurable (fun x => (inner ℝ u (whitenedFeature PX eta x))^2 *
      (inner ℝ v (whitenedFeature PX eta x))^2) := by
    unfold whitenedFeature
    fun_prop
  have hYoung (x : X) : (inner ℝ u (whitenedFeature PX eta x))^2 *
      (inner ℝ v (whitenedFeature PX eta x))^2 ≤ (1/2 : ℝ)*
      ((inner ℝ u (whitenedFeature PX eta x))^4 +
        (inner ℝ v (whitenedFeature PX eta x))^4) := by
    nlinarith [sq_nonneg ((inner ℝ u (whitenedFeature PX eta x))^2 -
      (inner ℝ v (whitenedFeature PX eta x))^2)]
  have hInt := hDom.mono' hMeas.aestronglyMeasurable (ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hYoung x))
  refine ⟨hInt, ?_⟩
  have hMean := integral_mono hInt hDom hYoung
  rw [integral_const_mul, integral_add huInt hvInt] at hMean
  linarith

/-- If [the features are measurable](hyp:heta) and [their whitened unit-direction
indices have sub-Gaussian bound K2](hyp:htail), then [the product of the squared
whitened indices in any directions u and v is integrable and its expectation is
at most four times K2 to the fourth power times the squared norm of u times the
squared norm of v](goal). -/
lemma blp_whitened_mixed_fourth_moment {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta) (K2 : ℝ)
    (htail : assumption_eta_tails_subgaussian PX eta K2) (u v : Euclid k) :
    Integrable (fun x => (inner ℝ u (whitenedFeature PX eta x))^2 *
      (inner ℝ v (whitenedFeature PX eta x))^2) PX ∧
    (∫ x, (inner ℝ u (whitenedFeature PX eta x))^2 *
      (inner ℝ v (whitenedFeature PX eta x))^2 ∂PX) ≤ 4*K2^4*‖u‖^2*‖v‖^2 := by
  by_cases hu0 : u = 0
  · subst u
    simp
  by_cases hv0 : v = 0
  · subst v
    simp
  have huPos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hvPos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let U := ‖u‖⁻¹ • u
  let V := ‖v‖⁻¹ • v
  have hU : ‖U‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ huPos.ne']
  have hV : ‖V‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hvPos.ne']
  have hInnerU (x : X) : inner ℝ u (whitenedFeature PX eta x) =
      ‖u‖*inner ℝ U (whitenedFeature PX eta x) := by
    dsimp only [U]
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ huPos.ne', one_mul]
  have hInnerV (x : X) : inner ℝ v (whitenedFeature PX eta x) =
      ‖v‖*inner ℝ V (whitenedFeature PX eta x) := by
    dsimp only [V]
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hvPos.ne', one_mul]
  obtain ⟨hIntUnit, hBound⟩ :=
    blp_whitened_unit_mixed_fourth_moment PX eta heta K2 htail U V hU hV
  have hPoint (x : X) : (inner ℝ u (whitenedFeature PX eta x))^2 *
      (inner ℝ v (whitenedFeature PX eta x))^2 =
      (‖u‖^2*‖v‖^2)*((inner ℝ U (whitenedFeature PX eta x))^2 *
        (inner ℝ V (whitenedFeature PX eta x))^2) := by
    rw [hInnerU x, hInnerV x]
    ring
  refine ⟨(hIntUnit.const_mul (‖u‖^2*‖v‖^2)).congr
    (ae_of_all _ (fun x => (hPoint x).symm)), ?_⟩
  calc
    _ = (‖u‖^2*‖v‖^2) * (∫ x, (inner ℝ U (whitenedFeature PX eta x))^2 *
        (inner ℝ V (whitenedFeature PX eta x))^2 ∂PX) := by
      simp_rw [hPoint]
      exact integral_const_mul _ _
    _ ≤ (‖u‖^2*‖v‖^2)*(4*K2^4) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by ring

/-- If [the features are measurable](hyp:heta) and [the whitened features are
isotropic](hyp:hiso), then [each whitened coordinate is square-integrable under
the covariate probability law](goal). -/
lemma blp_whitened_coordinate_memLp {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta)
    (hiso : assumption_eta_tails_isotropy PX eta) (j : Fin k) :
    MemLp (fun x => whitenedFeature PX eta x j) 2 PX := by
  have hz : Measurable (whitenedFeature PX eta) := by
    unfold whitenedFeature
    fun_prop
  have hcov : featureCovariance PX (whitenedFeature PX eta) = 1 := by
    ext i j
    exact hiso i j
  have hpos : assumption_lr_blp_feature_covariance PX (whitenedFeature PX eta) := by
    unfold assumption_lr_blp_feature_covariance
    rw [hcov]
    exact Matrix.PosDef.one
  exact feature_memLp_of_posDef PX _ hz hpos j

/-- If [the features are measurable](hyp:heta) and [the whitened features are isotropic](hyp:hη),
then [the whitened feature vector multiplied by the hyperbolic tangent of its inner
product with any fixed coefficient vector is integrable under that law](goal). -/
lemma blp_whitened_tanh_integrable {X : Type*} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX] {q : ℕ}
    (η : X → Euclid q) (heta : Measurable η) (hη : assumption_eta_tails_isotropy PX η)
    (β : Euclid q) :
    Integrable (fun x => Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ • whitenedFeature PX η x) PX := by
  have hW := blp_whitened_coordinate_memLp PX η heta hη
  have hCoord (i : Fin q) : AEMeasurable (fun x => whitenedFeature PX η x i) PX :=
    (hW i).aestronglyMeasurable.aemeasurable
  have hInner : AEMeasurable (fun x => ⟪whitenedFeature PX η x,β⟫_ℝ) PX := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,star_trivial]
    fun_prop
  have hTheta := Toolkit.Foundations.Analysis.SpecialFunctions.lipschitzWith_tanh.continuous.measurable.comp_aemeasurable hInner
  have hf : MemLp (fun x => Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ) 2 PX :=
    MemLp.of_bound hTheta.aestronglyMeasurable 1 (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs]
      exact BLPTanhScalar.abs_tanh_le_one _))
  apply integrable_piLp_iff.mpr
  intro i
  simpa only [PiLp.smul_apply,smul_eq_mul,Pi.mul_def] using hf.integrable_mul (hW i)
/-- If [the features are measurable](hyp:heta) and [the whitened features are isotropic](hyp:hη),
then [the hyperbolic tangent of the whitened linear index at β, multiplied by the inner
product of u with the whitened features, is integrable; its integral equals the inner
product with u of the population mean of the tanh-weighted whitened feature vector](goal). -/
lemma blp_whitened_tanh_inner_integral {X : Type*} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX] {q : ℕ}
    (η : X → Euclid q) (heta : Measurable η) (hη : assumption_eta_tails_isotropy PX η)
    (β u : Euclid q) :
    Integrable (fun x => Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ * ⟪u,whitenedFeature PX η x⟫_ℝ) PX ∧
      ⟪∫ x, Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ • whitenedFeature PX η x ∂PX,u⟫_ℝ =
        ∫ x, Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ * ⟪u,whitenedFeature PX η x⟫_ℝ ∂PX := by
  have hJ := blp_whitened_tanh_integrable PX η heta hη β
  have hP : Integrable (fun x => ⟪u,Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ • whitenedFeature PX η x⟫_ℝ) PX := hJ.const_inner u
  refine ⟨?_,?_⟩
  · simpa only [real_inner_smul_right] using hP
  · calc
      _ = ⟪u,∫ x, Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ • whitenedFeature PX η x ∂PX⟫_ℝ := real_inner_comm _ _
      _ = ∫ x, ⟪u,Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ • whitenedFeature PX η x⟫_ℝ ∂PX := (integral_inner hJ u).symm
      _ = _ := by simp only [real_inner_smul_right]
/-- If [the features are measurable](hyp:heta) and [the whitened features are isotropic](hyp:hη),
then [the difference of the hyperbolic tangents of the whitened linear indices at β and β′,
multiplied by the inner product of u with the whitened features, is integrable; the inner
product with u of the difference between the two tanh-weighted feature means, each scaled
by ρ, equals ρ times the integral of that scalar product](goal). -/
lemma blp_whitened_tanh_inner_difference {X : Type*} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX] {q : ℕ}
    (η : X → Euclid q) (heta : Measurable η) (hη : assumption_eta_tails_isotropy PX η)
    (β β' u : Euclid q) (ρ : ℝ) :
    Integrable (fun x => (Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ - Real.tanh ⟪whitenedFeature PX η x,β'⟫_ℝ)*⟪u,whitenedFeature PX η x⟫_ℝ) PX ∧
      ⟪ρ • (∫ x, Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ • whitenedFeature PX η x ∂PX)-
          ρ • (∫ x, Real.tanh ⟪whitenedFeature PX η x,β'⟫_ℝ • whitenedFeature PX η x ∂PX),u⟫_ℝ =
        ρ*(∫ x, (Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ - Real.tanh ⟪whitenedFeature PX η x,β'⟫_ℝ)*⟪u,whitenedFeature PX η x⟫_ℝ ∂PX) := by
  obtain ⟨hP,hI⟩ := blp_whitened_tanh_inner_integral PX η heta hη β u
  obtain ⟨hP',hI'⟩ := blp_whitened_tanh_inner_integral PX η heta hη β' u
  refine ⟨(hP.sub hP').congr (ae_of_all _ (fun x => by simp only [Pi.sub_apply]; ring)),?_⟩
  calc
    _ = ρ*((∫ x, Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ * ⟪u,whitenedFeature PX η x⟫_ℝ ∂PX)-
        (∫ x, Real.tanh ⟪whitenedFeature PX η x,β'⟫_ℝ * ⟪u,whitenedFeature PX η x⟫_ℝ ∂PX)) := by
      rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,hI,hI']
      ring
    _ = ρ*(∫ x, Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ * ⟪u,whitenedFeature PX η x⟫_ℝ - 
        Real.tanh ⟪whitenedFeature PX η x,β'⟫_ℝ * ⟪u,whitenedFeature PX η x⟫_ℝ ∂PX) := by rw [integral_sub hP hP']
    _ = _ := by
      apply congrArg (fun z : ℝ => ρ*z)
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by simp only [Pi.sub_apply]; ring)

/-- If [k is nonnegative](hyp:hk), [the radius 1/(4 max(1, k)) is positive,
and any two nonnegative numbers x and y bounded by this radius satisfy
k(x² + y²) ≤ 1/2](goal). -/
lemma blp_tanh_radius_control (k : ℝ) (hk : 0 ≤ k) :
    0 < 1/(4*max 1 k) ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x ≤ 1/(4*max 1 k) → y ≤ 1/(4*max 1 k) → k*(x^2+y^2) ≤ (1/2 : ℝ) := by
  let m := max 1 k
  have hm : 1 ≤ m := le_max_left _ _
  have hmp : 0 < m := lt_of_lt_of_le (by norm_num) hm
  let r := 1/(4*m)
  have hr : 0 < r := by dsimp [r]; positivity
  have hmr : m*r=(1/4 : ℝ) := by dsimp [r]; field_simp [hmp.ne']
  have hr1 : r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hm hr.le
    nlinarith
  refine ⟨hr,?_⟩
  intro x y hx0 hy0 hx hy
  have hxs : x^2 ≤ x := by
    have h := mul_le_mul_of_nonneg_left (hx.trans hr1) hx0
    nlinarith
  have hys : y^2 ≤ y := by
    have h := mul_le_mul_of_nonneg_left (hy.trans hr1) hy0
    nlinarith
  have hxk : k*x^2 ≤ (1/4 : ℝ) := by
    calc
      _ ≤ m*x^2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      _ ≤ m*r := mul_le_mul_of_nonneg_left (hxs.trans hx) hmp.le
      _ = _ := hmr
  have hyk : k*y^2 ≤ (1/4 : ℝ) := by
    calc
      _ ≤ m*y^2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      _ ≤ m*r := mul_le_mul_of_nonneg_left (hys.trans hy) hmp.le
      _ = _ := hmr
  nlinarith

/-- [There is a positive radius depending only on K2 such that, for any measurable
features whose whitened features are isotropic and have sub-Gaussian bound K2,
any positive amplitude ρ and any two coefficient vectors within this radius
give an inner product between their difference and the difference of their
ρ-scaled tanh-weighted feature means at least ρ/2 times their squared Euclidean
distance](goal). -/
lemma blp_tanh_strong_monotonicity_uniform (K2 : ℝ) :
    ∃ b0 : ℝ, 0 < b0 ∧ ∀ (X : Type*) [MeasurableSpace X]
      (PX : Measure X) [IsProbabilityMeasure PX] (q : ℕ) (η : X → Euclid q),
      Measurable η → assumption_eta_tails_isotropy PX η →
      assumption_eta_tails_subgaussian PX η K2 →
      ∀ ρ : ℝ, 0 < ρ → ∀ β β' : Euclid q, ‖β‖ ≤ b0 → ‖β'‖ ≤ b0 →
        (ρ/2)*‖β-β'‖^2 ≤
          ⟪ρ • (∫ x, Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ • whitenedFeature PX η x ∂PX)-
            ρ • (∫ x, Real.tanh ⟪whitenedFeature PX η x,β'⟫_ℝ • whitenedFeature PX η x ∂PX),β-β'⟫_ℝ := by
  obtain ⟨hRadius,hBudget⟩ := blp_tanh_radius_control (4*K2^4) (by positivity)
  refine ⟨1/(4*max 1 (4*K2^4)),hRadius,?_⟩
  intro X instX PX instPX q η heta hiso htail ρ hρ β β' hβ hβ'
  by_cases hEq : β=β'
  · subst β'
    simp
  let W := whitenedFeature PX η
  let δ := β-β'
  change (ρ/2)*‖δ‖^2 ≤ ⟪ρ • (∫ x, Real.tanh ⟪W x,β⟫_ℝ • W x ∂PX)-
    ρ • (∫ x, Real.tanh ⟪W x,β'⟫_ℝ • W x ∂PX),δ⟫_ℝ
  have hδNe : δ ≠ 0 := sub_ne_zero.mpr hEq
  have hSecond : (∫ x, ⟪δ,W x⟫_ℝ^2 ∂PX)=‖δ‖^2 :=
    (whitened_projection_second_moment PX η heta hiso δ).2
  have hSecondInt : Integrable (fun x => ⟪δ,W x⟫_ℝ^2) PX :=
    Integrable.of_integral_ne_zero (by rw [hSecond]; exact pow_ne_zero 2 (norm_pos_iff.mpr hδNe).ne')
  obtain ⟨hCross,hBound⟩ := blp_whitened_mixed_fourth_moment PX η heta K2 htail δ β
  obtain ⟨hCross',hBound'⟩ := blp_whitened_mixed_fourth_moment PX η heta K2 htail δ β'
  obtain ⟨hRightInt,hPair⟩ := blp_whitened_tanh_inner_difference PX η heta hiso β β' δ ρ
  have hFirstInt : Integrable (fun x => ⟪δ,W x⟫_ℝ^2-⟪δ,W x⟫_ℝ^2*⟪β,W x⟫_ℝ^2) PX := by
    simpa only [Pi.sub_def,W] using hSecondInt.sub hCross
  have hLeftInt : Integrable (fun x => ⟪δ,W x⟫_ℝ^2-
      ⟪δ,W x⟫_ℝ^2*⟪β,W x⟫_ℝ^2-⟪δ,W x⟫_ℝ^2*⟪β',W x⟫_ℝ^2) PX := by
    simpa only [Pi.sub_def,W] using hFirstInt.sub hCross'
  have hPoint (x : X) : ⟪δ,W x⟫_ℝ^2-⟪δ,W x⟫_ℝ^2*⟪β,W x⟫_ℝ^2-⟪δ,W x⟫_ℝ^2*⟪β',W x⟫_ℝ^2 ≤
      (Real.tanh ⟪W x,β⟫_ℝ - Real.tanh ⟪W x,β'⟫_ℝ)*⟪δ,W x⟫_ℝ := by
    calc
      _ = (1-⟪β,W x⟫_ℝ^2-⟪β',W x⟫_ℝ^2)*(⟪β,W x⟫_ℝ - ⟪β',W x⟫_ℝ)^2 := by
        dsimp only [δ]
        rw [inner_sub_left]
        ring
      _ ≤ (Real.tanh ⟪β,W x⟫_ℝ - Real.tanh ⟪β',W x⟫_ℝ)*(⟪β,W x⟫_ℝ - ⟪β',W x⟫_ℝ) :=
        BLPTanhScalar.tanh_secant_lower _ _
      _ = _ := by
        rw [real_inner_comm β (W x),real_inner_comm β' (W x)]
        dsimp only [δ]
        rw [inner_sub_left]
  have hMono := integral_mono hLeftInt hRightInt hPoint
  rw [integral_sub hFirstInt hCross',integral_sub hSecondInt hCross,hSecond] at hMono
  have hSmall := hBudget ‖β‖ ‖β'‖ (norm_nonneg _) (norm_nonneg _) hβ hβ'
  have hTotal : (∫ x, ⟪δ,W x⟫_ℝ^2*⟪β,W x⟫_ℝ^2 ∂PX)+
      (∫ x, ⟪δ,W x⟫_ℝ^2*⟪β',W x⟫_ℝ^2 ∂PX) ≤ ‖δ‖^2/2 := by
    calc
      _ ≤ (4*K2^4)*‖δ‖^2*‖β‖^2+(4*K2^4)*‖δ‖^2*‖β'‖^2 := add_le_add hBound hBound'
      _ = ‖δ‖^2*((4*K2^4)*(‖β‖^2+‖β'‖^2)) := by ring
      _ ≤ ‖δ‖^2*(1/2) := mul_le_mul_of_nonneg_left hSmall (sq_nonneg _)
      _ = _ := by ring
  have hUnscaled : ‖δ‖^2/2 ≤ ∫ x, (Real.tanh ⟪W x,β⟫_ℝ - Real.tanh ⟪W x,β'⟫_ℝ)*⟪δ,W x⟫_ℝ ∂PX := by
    linarith
  rw [hPair]
  nlinarith [mul_le_mul_of_nonneg_left hUnscaled hρ.le]

/-- [There is a positive radius depending only on K2 such that, for any measurable
features whose whitened features are isotropic and have sub-Gaussian bound K2,
any positive amplitude ρ and any two coefficient vectors within this radius
give ρ-scaled tanh-weighted feature means whose Euclidean distance is at least
ρ/2 times the distance between the coefficient vectors](goal). -/
lemma blp_tanh_moment_separation_uniform (K2 : ℝ) :
    ∃ b0 : ℝ, 0 < b0 ∧ ∀ (X : Type*) [MeasurableSpace X]
      (PX : Measure X) [IsProbabilityMeasure PX] (q : ℕ) (η : X → Euclid q),
      Measurable η → assumption_eta_tails_isotropy PX η →
      assumption_eta_tails_subgaussian PX η K2 →
      ∀ ρ : ℝ, 0 < ρ → ∀ β β' : Euclid q, ‖β‖ ≤ b0 → ‖β'‖ ≤ b0 →
        (ρ/2)*‖β-β'‖ ≤
          ‖ρ • (∫ x, Real.tanh ⟪whitenedFeature PX η x,β⟫_ℝ • whitenedFeature PX η x ∂PX)-
            ρ • (∫ x, Real.tanh ⟪whitenedFeature PX η x,β'⟫_ℝ • whitenedFeature PX η x ∂PX)‖ := by
  obtain ⟨b0, hb0, hMono⟩ := blp_tanh_strong_monotonicity_uniform K2
  refine ⟨b0, hb0, ?_⟩
  intro X _ PX _ q η heta hiso htail ρ hρ β β' hβ hβ'
  by_cases hEq : β = β'
  · subst β'
    simp
  have hd : 0 < ‖β-β'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
  have hLow := hMono X PX q η heta hiso htail ρ hρ β β' hβ hβ'
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    _ = (ρ/2)*‖β-β'‖^2 := by ring
    _ ≤ _ := hLow
    _ ≤ |⟪_, β-β'⟫_ℝ| := le_abs_self _
    _ ≤ _ := abs_real_inner_le_norm _ _
    _ = _ := mul_comm _ _

end
end Papers.CateLrNov22.Prior
