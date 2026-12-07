module
public import Papers.CateLrNov22.Helpers.LinearWhitening
public import Papers.CateLrNov22.Prior.Helpers.BLPProductBounds
public import Papers.CateLrNov22.Prior.Helpers.BLPTanhModels
public import Papers.CateLrNov22.Prior.Helpers.UpperProductBounds

/-! Bounds for the interior BLP product functional, using the Prior moment estimates. -/

public section

set_option linter.unusedVariables false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory
open scoped ENNReal
noncomputable section

-- @node: blpProductInterior_upper_gt_two
/-- For [a population norm exponent](hyp:r), if [the norm exponent is strictly greater than two](hyp:hr), then [there exists
a positive constant, depending only on the exponent and directional sub-Gaussian
bound, that bounds the interior BLP product functional by that constant times the
two radii for every population probability distribution, measurable feature map
with finite coordinate second moments and a positive definite second-moment matrix
satisfying the sub-Gaussian feature-tail assumption, nonnegative radii, and overlap margin](goal). -/
lemma blpProductInterior_upper_gt_two (K2 : ℝ) (r : ℝ≥0∞) (hr : 2 < r) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {X : Type} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
        {k : ℕ} (eta : X → Euclid k), Measurable eta →
        ∀ hlinear : linearClass PX eta, Assumptions.etaTails PX eta K2 →
        ∀ eg em c : ℝ, 0 ≤ eg → 0 ≤ em →
          blpProductInterior PX eta r eg em c hlinear ≤ ENNReal.ofReal (b*eg*em) := by
  let q := if r = ⊤ then 1 else r/(r-2)
  have hq : q ≠ ⊤ := by
    dsimp [q]
    split_ifs with ht
    · norm_num
    · exact ENNReal.div_ne_top ht (ne_of_gt (tsub_pos_iff_lt.mpr hr))
  let p := max 1 q.toReal
  have hp : 1 ≤ p := le_max_left _ _
  have hqp : q ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_toReal hq]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  let b := 1 + |Real.sqrt 3*K2*Real.sqrt p|
  refine ⟨b, by dsimp [b]; positivity, ?_⟩
  intro X _ PX _ k eta heta hlinear htail eg em c heg hem
  have hdir : (⨆ a : {a : Euclid k // ‖a‖ = 1},
      eLpNorm (fun x => inner ℝ a.1 (Prior.whitenedFeature PX eta x)) q PX) ≤
      ENNReal.ofReal (Real.sqrt 3*K2*Real.sqrt p) := by
    apply iSup_le
    intro a
    have hb := Prior.blp_whitened_direction_normBound_finite PX eta heta K2 htail p hp a.1
    have hm : Measurable (fun x => inner ℝ a.1 (Prior.whitenedFeature PX eta x)) := by
      unfold Prior.whitenedFeature
      fun_prop
    have hmono := eLpNorm_le_eLpNorm_of_exponent_le (μ := PX) hqp hm.aestronglyMeasurable
    apply hmono.trans
    simpa only [Prior.normBound, real_inner_comm, a.2, mul_one] using hb
  have hholder := Prior.blp_product_holder PX eta heta hlinear.moments.2
    r hr (eg/2) (em/2) (c/4) (c/8) (by positivity)
  change Prior.blp_product PX eta r (em/2) (eg/2) (c/4) (c/8) ≤ _
  calc
    _ ≤ ENNReal.ofReal ((eg/2)*(em/2)) *
        ENNReal.ofReal (Real.sqrt 3*K2*Real.sqrt p) :=
      hholder.trans (mul_le_mul' le_rfl hdir)
    _ = ENNReal.ofReal (((eg/2)*(em/2))*(Real.sqrt 3*K2*Real.sqrt p)) :=
      (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hC : Real.sqrt 3*K2*Real.sqrt p ≤ 4*b := by
        dsimp [b]
        linarith [le_abs_self (Real.sqrt 3*K2*Real.sqrt p),
          abs_nonneg (Real.sqrt 3*K2*Real.sqrt p)]
      nlinarith [mul_nonneg heg hem, mul_nonneg (mul_nonneg heg hem)
        (sub_nonneg.mpr hC)]

-- @node: blp_truncated_direction
/-- [There exists a truncation bound at least one, depending only on the directional
sub-Gaussian bound, such that for every population probability distribution and
measurable feature map with finite coordinate second moments, a positive definite
second-moment matrix, and the sub-Gaussian feature-tail bound, each unit direction
admits a measurable scalar function bounded everywhere in absolute value by the
truncation bound whose product with the whitened directional projection is
integrable and has population mean at least one half](goal). -/
lemma blp_truncated_direction (K2 : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ {X : Type} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
        {k : ℕ} (eta : X → Euclid k), Measurable eta →
        ∀ hlinear : linearClass PX eta, Assumptions.etaTails PX eta K2 →
        ∀ u : Euclid k, ‖u‖ = 1 →
          ∃ psi : X → ℝ, Measurable psi ∧ (∀ x, |psi x| ≤ M) ∧
            Integrable (fun x => psi x * inner ℝ u (Prior.whitenedFeature PX eta x)) PX ∧
            1/2 ≤ ∫ x, psi x * inner ℝ u (Prior.whitenedFeature PX eta x) ∂PX := by
  let M := 4*(1+K2^2)
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [sq_nonneg K2]
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨M, hM, ?_⟩
  intro X _ PX _ k eta heta hlinear htail u hu
  let z := fun x => inner ℝ u (Prior.whitenedFeature PX eta x)
  have hz : Measurable z := by dsimp [z]; unfold Prior.whitenedFeature; fun_prop
  let psi := fun x => if |z x| ≤ M then z x else 0
  have hpsi : Measurable psi := by
    first | fun_prop
          | exact Measurable.ite (measurableSet_le hz.abs measurable_const) hz measurable_const
  have hbound (x : X) : |psi x| ≤ M := by
    dsimp [psi]
    split_ifs with h
    · exact h
    · simpa using hMpos.le
  have hprod (x : X) : |psi x*z x| ≤ M^2 := by
    dsimp [psi]
    split_ifs with h
    · rw [abs_mul]
      nlinarith [abs_nonneg (z x), sq_abs (z x)]
    · simp [sq_nonneg]
  have hi : Integrable (fun x => psi x*z x) PX :=
    Integrable.of_bound (hpsi.mul hz).aestronglyMeasurable (M^2)
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hprod x))
  obtain ⟨hfour, hfourBound⟩ := Prior.blp_whitened_unit_fourth_moment PX eta heta K2 htail u hu
  obtain ⟨htwo, htwoEq⟩ := Prior.whitened_projection_second_moment PX eta heta
    (linearClass_whitened_isotropy PX eta hlinear) u
  have htwo' : Integrable (fun x => z x^2) PX := by
    simpa only [z, real_inner_comm] using htwo
  have htwoEq' : (∫ x, z x^2 ∂PX) = 1 := by
    simpa only [z, real_inner_comm, hu, one_pow] using htwoEq
  have hfour' : Integrable (fun x => z x^4) PX := hfour
  have hpoint (x : X) : z x^2 ≤ psi x*z x + z x^4/M^2 := by
    dsimp only [psi]
    split_ifs with h
    · have : 0 ≤ z x^4/M^2 := by positivity
      nlinarith
    · have hlarge : M < |z x| := lt_of_not_ge h
      have hsq : M^2 ≤ z x^2 := by nlinarith [sq_abs (z x)]
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (z x))
      have : z x^2 ≤ z x^4/M^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hMpos)).mpr
        nlinarith
      simpa using this
  have hint := integral_mono htwo' (hi.add (hfour'.div_const (M^2))) hpoint
  simp only [Pi.add_apply] at hint
  rw [htwoEq', integral_add hi (hfour'.div_const (M^2)), integral_div] at hint
  have hsmall : (∫ x, z x^4 ∂PX)/M^2 ≤ 1/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hMpos)).mpr
    have hsize : 8*K2^4 ≤ M^2 := by dsimp [M]; nlinarith [sq_nonneg (K2^2)]
    linarith
  exact ⟨psi, hpsi, hbound, hi, by linarith⟩

-- @node: blpProductInterior_lower_truncated
/-- For [a population norm exponent](hyp:r), if [the feature map is measurable](hyp:heta) and [has finite coordinate second
moments and a positive definite second-moment matrix](hyp:hlinear), [the truncation
bound is positive](hyp:hM), [the scalar function is measurable](hyp:hpsi) and
[bounded everywhere in absolute value by that bound](hyp:hbound), [the direction
has unit norm](hyp:hu), and [the population mean of the scalar function times the
whitened directional projection is at least one half](hyp:hcorr), then, for
[nonnegative regression and propensity radii](hyp:heg,hem) [each at most one quarter
of the overlap margin](hyp:hegcap,hemcap), [the interior BLP product functional is
at least the product of the radii divided by the product of eight and the truncation bound](goal). -/
lemma blpProductInterior_lower_truncated {X : Type} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta) (hlinear : linearClass PX eta)
    (M : ℝ) (hM : 0 < M) (psi : X → ℝ) (hpsi : Measurable psi)
    (hbound : ∀ x, |psi x| ≤ M) (u : Euclid k) (hu : ‖u‖ = 1)
    (hcorr : 1/2 ≤ ∫ x, psi x * inner ℝ u (Prior.whitenedFeature PX eta x) ∂PX)
    (r : ℝ≥0∞) (eg em c : ℝ) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (hegcap : eg ≤ c/4) (hemcap : em ≤ c/4) :
    ENNReal.ofReal ((1/(8*M))*eg*em) ≤ blpProductInterior PX eta r eg em c hlinear := by
  let w := fun x => Real.sqrt (|psi x|/M)
  let v := fun x => if 0 ≤ psi x then w x else -w x
  have hw : Measurable w := by fun_prop
  have hv : Measurable v := by
    first | fun_prop
          | exact Measurable.ite (measurableSet_le measurable_const hpsi) hw hw.neg
  have hw0 (x : X) : 0 ≤ w x := Real.sqrt_nonneg _
  have hw1 (x : X) : w x ≤ 1 := by
    apply (Real.sqrt_le_one).mpr
    exact (div_le_one hM).mpr (hbound x)
  have hvabs (x : X) : |v x| = w x := by
    dsimp only [v]
    split_ifs <;> simp [abs_of_nonneg (hw0 x)]
  have hfactor (a : ℝ) (ha : 0 ≤ a) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1)
      (p : ℝ≥0∞) : Prior.normBound PX p (fun x => (a/2)*f x) (a/2) := by
    apply (show eLpNorm _ p PX ≤ _ from ?_)
    have he := eLpNorm_le_of_ae_bound (μ := PX) (p := p)
      (ae_of_all _ (fun x => show ‖(a/2)*f x‖ ≤ a/2 by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a/2)]
        exact mul_le_of_le_one_right (by positivity) (hf x)))
    simpa using he
  have hwabs (x : X) : |w x| ≤ 1 := by rw [abs_of_nonneg (hw0 x)]; exact hw1 x
  have hvbound (x : X) : |v x| ≤ 1 := (hvabs x).le.trans (hw1 x)
  have hprod (x : X) : ((em/2)*w x)*((eg/2)*v x) = (eg*em/(4*M))*psi x := by
    have hs := Real.sq_sqrt (div_nonneg (abs_nonneg (psi x)) hM.le)
    change w x^2 = |psi x|/M at hs
    dsimp only [v]
    split_ifs with h
    · rw [abs_of_nonneg h] at hs
      field_simp at hs ⊢
      linear_combination (em*eg*4)*hs
    · rw [abs_of_neg (lt_of_not_ge h)] at hs
      field_simp at hs ⊢
      linear_combination -(em*eg*4)*hs
  have hZ : MemLp (Prior.whitenedFeature PX eta) 2 PX :=
    memLp_piLp_iff.mpr (Prior.blp_whitened_coordinate_memLp PX eta heta
      (linearClass_whitened_isotropy PX eta hlinear))
  have hi : Integrable (fun x => psi x • Prior.whitenedFeature PX eta x) PX :=
    (hZ.integrable (by norm_num)).bdd_smul M hpsi.aestronglyMeasurable
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hbound x))
  have hinner : inner ℝ u (∫ x, psi x • Prior.whitenedFeature PX eta x ∂PX) =
      ∫ x, psi x * inner ℝ u (Prior.whitenedFeature PX eta x) ∂PX := by
    rw [← integral_inner hi u]
    simp only [inner_smul_right]
  have hnorm : 1/2 ≤ ‖∫ x, psi x • Prior.whitenedFeature PX eta x ∂PX‖ := by
    calc
      _ ≤ inner ℝ u (∫ x, psi x • Prior.whitenedFeature PX eta x ∂PX) := by
        rw [hinner]; exact hcorr
      _ ≤ ‖u‖ * ‖∫ x, psi x • Prior.whitenedFeature PX eta x ∂PX‖ := real_inner_le_norm _ _
      _ = _ := by rw [hu, one_mul]
  change _ ≤ Prior.blp_product PX eta r (em/2) (eg/2) (c/4) (c/8)
  unfold Prior.blp_product
  refine le_trans (b := ENNReal.ofReal ‖∫ x,
    (((em/2)*w x)*((eg/2)*v x)) • Prior.whitenedFeature PX eta x ∂PX‖) ?_ ?_
  swap
  · exact le_iSup_of_le (fun x => (em/2)*w x)
      (le_iSup_of_le (show Measurable (fun x => (em/2)*w x) ∧
        Prior.normBound PX r (fun x => (em/2)*w x) (em/2) ∧
        Prior.normBound PX ⊤ (fun x => (em/2)*w x) (c/4) from
        ⟨by fun_prop, hfactor em hem w hwabs r,
        (hfactor em hem w hwabs ⊤).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩)
      (le_iSup_of_le (fun x => (eg/2)*v x)
        (le_iSup_of_le (show Measurable (fun x => (eg/2)*v x) ∧
          Prior.normBound PX r (fun x => (eg/2)*v x) (eg/2) ∧
          Prior.normBound PX ⊤ (fun x => (eg/2)*v x) (c/8) from
        ⟨by fun_prop, hfactor eg heg v hvbound r,
          (hfactor eg heg v hvbound ⊤).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩) le_rfl)))
  simp_rw [hprod, mul_smul]
  rw [integral_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ eg*em/(4*M) by positivity)
  calc
    (1/(8*M))*eg*em = (eg*em/(4*M))*(1/2) := by ring
    _ ≤ _ := this

-- @node: blpProjectionNorm_le_leverage
/-- If [a scalar function is measurable](hyp:hf), [a first-moment bound is
nonnegative](hyp:ht), and [the population absolute first moment of the function
is at most that bound](hyp:hft), then [its BLP projection norm is at most that
bound times the uncapped BLP leverage](goal). -/
lemma blpProjectionNorm_le_leverage {X : Type} [MeasurableSpace X]
    (PX : Measure X) {k : ℕ} (eta : X → Euclid k)
    (f : X → ℝ) (hf : Measurable f) (t : ℝ) (ht : 0 ≤ t)
    (hft : Prior.normBound PX 1 f t) :
    ENNReal.ofReal (blpProjectionNorm PX eta f) ≤
      ENNReal.ofReal t * (blpLeverage PX eta 0).1 := by
  by_cases ht0 : t = 0
  · subst t
    have he : f =ᵐ[PX] 0 := (eLpNorm_eq_zero_iff (p := 1) hf.aestronglyMeasurable
      (by norm_num)).mp (le_antisymm (by simpa [Prior.normBound] using hft) bot_le)
    have hi : (∫ x, f x • Prior.whitenedFeature PX eta x ∂PX) = 0 := by
      calc
        _ = ∫ x, (0 : Euclid k) ∂PX := integral_congr_ae (he.mono fun x hx => by simp [hx])
        _ = 0 := integral_zero _ _
    simp [blpProjectionNorm, Prior.featureProductNorm, hi]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let g : X → ℝ := t⁻¹ • f
  have hg : Measurable g := by fun_prop
  have hgnorm : Prior.normBound PX 1 g 1 := by
    change eLpNorm (t⁻¹ • f) 1 PX ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr ht)]
    calc
      _ ≤ ENNReal.ofReal t⁻¹ * ENNReal.ofReal t := mul_le_mul' le_rfl hft
      _ = ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht), inv_mul_cancel₀ ht0]
  have hscale : blpProjectionNorm PX eta f = t * blpProjectionNorm PX eta g := by
    have heq : f = t • g := by simp [g, smul_smul, ht0]
    unfold blpProjectionNorm Prior.featureProductNorm
    conv_lhs => rw [heq]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [integral_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [hscale, ENNReal.ofReal_mul ht]
  apply mul_le_mul' le_rfl
  exact le_iSup_of_le (⟨g, hg, hgnorm⟩ : {g : X → ℝ //
    Measurable g ∧ Prior.normBound PX 1 g 1}) le_rfl

-- @node: blpProductInterior_upper_two
/-- If [the feature coordinates have finite second moments and a positive definite
second-moment matrix](hyp:hlinear), [the leverage constant is nonnegative](hyp:hLambda)
and [equals the uncapped BLP leverage](hyp:hleverage), and [the regression and
propensity radii are nonnegative](hyp:heg,hem), then [the exponent-two interior BLP
product functional is at most the product of the radii multiplied by the sum of one
and that constant](goal). -/
lemma blpProductInterior_upper_two {X : Type} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (hlinear : linearClass PX eta)
    (Lambda : ℝ) (hLambda : 0 ≤ Lambda)
    (hleverage : (blpLeverage PX eta 0).1 = ENNReal.ofReal Lambda)
    (eg em c : ℝ) (heg : 0 ≤ eg) (hem : 0 ≤ em) :
    blpProductInterior PX eta 2 eg em c hlinear ≤ ENNReal.ofReal ((1+Lambda)*eg*em) := by
  change Prior.blp_product PX eta 2 (em/2) (eg/2) (c/4) (c/8) ≤ _
  unfold Prior.blp_product
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun hv => ?_
  have huv : Prior.normBound PX 1 (fun x => u x*v x) ((em/2)*(eg/2)) := by
    change eLpNorm _ _ _ ≤ _
    calc
      _ ≤ eLpNorm u 2 PX * eLpNorm v 2 PX :=
        Prior.product_holder hu.1.aestronglyMeasurable hv.1.aestronglyMeasurable
      _ ≤ ENNReal.ofReal (em/2) * ENNReal.ofReal (eg/2) := mul_le_mul' hu.2.1 hv.2.1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have hb := blpProjectionNorm_le_leverage PX eta _ (hu.1.mul hv.1)
    ((em/2)*(eg/2)) (by positivity) huv
  rw [hleverage, ← ENNReal.ofReal_mul (by positivity)] at hb
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [mul_nonneg heg hem, mul_nonneg hLambda (mul_nonneg heg hem)]

end
end Papers.CateLrNov22
