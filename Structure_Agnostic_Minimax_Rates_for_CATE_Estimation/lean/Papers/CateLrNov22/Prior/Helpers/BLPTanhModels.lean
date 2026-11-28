module
public import Papers.CateLrNov22.Prior.Helpers.BLPTanhTargets
public import Papers.CateLrNov22.Prior.Helpers.HypercubeProbability
public import Toolkit.Foundations.Analysis.SpecialFunctions.Hyperbolic

/-! Actual tanh Bernoulli candidates and their population nuisance radii. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.ConcentrationInequalities
open scoped ENNReal NNReal BigOperators InnerProductSpace
noncomputable section

/-- For [a population norm of order r, including the essential supremum](hyp:r), if
[the amplitude rho is nonnegative](hyp:hrho), [the whitened linear index has norm at
most B](hyp:hB), and [rho times B is at most the regression radius eg](hyp:hbudget),
then [rho times the hyperbolic tangent of that index has norm at most eg](goal). -/
lemma blp_tanh_signal_normBound {X : Type*} [MeasurableSpace X]
    (PX : Measure X) {k : ℕ} (eta : X → Euclid k) (r : ℝ≥0∞)
    (rho B eg : ℝ) (hrho : 0 ≤ rho) (beta : Euclid k)
    (hB : normBound PX r (fun x => inner ℝ (whitenedFeature PX eta x) beta) B)
    (hbudget : rho*B ≤ eg) :
    normBound PX r (fun x => rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta)) eg := by
  have hc : eLpNorm (fun x => Real.tanh (inner ℝ (whitenedFeature PX eta x) beta)) r PX ≤
      eLpNorm (fun x => inner ℝ (whitenedFeature PX eta x) beta) r PX := by
    apply eLpNorm_mono_ae
    exact ae_of_all _ (fun x => BLPTanhScalar.abs_tanh_le_abs _)
  change eLpNorm _ _ _ ≤ _
  calc
    _ = ENNReal.ofReal rho *
        eLpNorm (fun x => Real.tanh (inner ℝ (whitenedFeature PX eta x) beta)) r PX := by
      change eLpNorm (rho • (fun x => Real.tanh (inner ℝ (whitenedFeature PX eta x) beta))) r PX = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hrho]
    _ ≤ ENNReal.ofReal rho * ENNReal.ofReal B := mul_le_mul' le_rfl (hc.trans hB)
    _ = ENNReal.ofReal (rho*B) := (ENNReal.ofReal_mul hrho).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbudget

/-- If [the features are measurable](hyp:heta), [their whitened unit-direction
indices satisfy the sub-Gaussian bound K2](hyp:htail), and [the finite moment order
p is at least one](hyp:hp), then [the population Lp norm of the whitened index in
direction beta is at most √3 times K2 times √p times the norm of beta](goal). -/
lemma blp_whitened_direction_normBound_finite {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta) (K2 : ℝ)
    (htail : assumption_eta_tails_subgaussian PX eta K2)
    (p : ℝ) (hp : 1 ≤ p) (beta : Euclid k) :
    normBound PX (ENNReal.ofReal p) (fun x => inner ℝ (whitenedFeature PX eta x) beta)
      (Real.sqrt 3*K2*Real.sqrt p*‖beta‖) := by
  by_cases hb : beta = 0
  · subst beta
    simp [normBound]
  have hn : 0 < ‖beta‖ := norm_pos_iff.mpr hb
  let u := ‖beta‖⁻¹ • beta
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have hK : 0 < K2 := lt_of_lt_of_le zero_lt_one htail.1
  let K : ℝ≥0 := NNReal.mk K2 hK.le
  have hm : Measurable (fun x => inner ℝ u (whitenedFeature PX eta x)) := by
    unfold whitenedFeature
    fun_prop
  have hmoment := eLpNorm_le_of_subGaussianNorm_le hm.aemeasurable (K := K) hK
    (by simpa only [K, ENNReal.ofReal_eq_coe_nnreal hK.le] using htail.2 u hu) hp
  have heq : (fun x => inner ℝ (whitenedFeature PX eta x) beta) =
      ‖beta‖ • (fun x => inner ℝ u (whitenedFeature PX eta x)) := by
    funext x
    dsimp only [u, Pi.smul_apply, smul_eq_mul]
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul,
      real_inner_comm]
  change eLpNorm _ _ _ ≤ _
  rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal (norm_nonneg beta)]
  calc
    _ ≤ ENNReal.ofReal ‖beta‖ * ENNReal.ofReal (Real.sqrt 3*K2*Real.sqrt p) :=
      mul_le_mul' le_rfl hmoment
    _ = _ := by
      rw [← ENNReal.ofReal_mul (norm_nonneg beta)]
      congr 1
      ring

/-- If [c is less than one quarter](hyp:hc), [rho is nonnegative](hyp:hrho), and
[rho is at most one half minus c](hyp:hcap), then [one half plus rho times the
hyperbolic tangent of any real t lies between c and one minus c](goal). -/
lemma blp_tanh_regression_margins (c rho : ℝ) (hc : c < 1/4)
    (hrho : 0 ≤ rho) (hcap : rho ≤ 1/2-c) (t : ℝ) :
    c ≤ 1/2+rho*Real.tanh t ∧ 1/2+rho*Real.tanh t ≤ 1-c := by
  have ha : |rho*Real.tanh t| ≤ rho := by
    rw [abs_mul, abs_of_nonneg hrho]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (BLPTanhScalar.abs_tanh_le_one t) hrho
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  constructor <;> linarith

/-- Given [features eta on the cube](hyp:eta) that [are measurable](hyp:heta),
[a norm order r](hyp:r) that [is positive](hyp:hr), [an overlap margin c](hyp:c)
that [is positive](hyp:hc) and [less than one quarter](hyp:hc1), [a regression
radius eg](hyp:eg) that [is nonnegative](hyp:heg), [a propensity radius em](hyp:em)
that [is nonnegative](hyp:hem), [an amplitude rho](hyp:rho) that [is
nonnegative](hyp:hrho) and [at most one half minus c](hyp:hcap), [a coefficient
vector beta](hyp:beta), and [an index bound B](hyp:B) such that [the whitened index
has Lr norm at most B](hyp:hB) and [rho times B is at most eg](hyp:hbudget),
define [the local nuisance candidate with propensity one half, control regression
one half, and treated regression one half plus rho times the hyperbolic tangent
of the whitened index](goal). -/
def blp_tanh_model {d k : ℕ} (eta : Cube d → Euclid k) (heta : Measurable eta)
    (r : ℝ≥0∞) (hr : 0 < r) (c eg em rho B : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (hrho : 0 ≤ rho) (hcap : rho ≤ 1/2-c) (beta : Euclid k)
    (hB : normBound (cubeMeasure d) r
      (fun x => inner ℝ (whitenedFeature (cubeMeasure d) eta x) beta) B)
    (hbudget : rho*B ≤ eg) : local_set_2 r c eg em (constantPair (Cube d)) := by
  let f := fun x => rho*Real.tanh (inner ℝ (whitenedFeature (cubeMeasure d) eta x) beta)
  have hf : Measurable f := by
    have ht := Toolkit.Foundations.Analysis.SpecialFunctions.lipschitzWith_tanh.continuous.measurable
    unfold f whitenedFeature
    fun_prop
  have hrad := blp_tanh_signal_normBound (cubeMeasure d) eta r rho B eg hrho beta hB hbudget
  refine ⟨⟨((fun _ => 1/2), (fun a x => if a then 1/2+f x else 1/2)),
    hr, hc, hc1, heg, hem, ⟨measurable_const, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro a
    cases a <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  · intro a
    cases a
    · simpa [normBound, constantPair] using (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal eg from bot_le)
    · simpa only [constantPair, if_true, add_sub_cancel_left] using hrad
  · simpa [normBound, constantPair] using (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal em from bot_le)
  · exact ae_of_all _ (fun x => by constructor <;> linarith)
  · intro a
    cases a
    · exact ae_of_all _ (fun x => by constructor <;> norm_num <;> linarith)
    · exact ae_of_all _ (fun x => blp_tanh_regression_margins c rho hc1 hrho hcap _)

/-- Suppose [the features are measurable](hyp:heta), [the norm order r](hyp:r)
[is positive](hyp:hr), [c is positive](hyp:hc) and [less than one quarter](hyp:hc1),
[eg is nonnegative](hyp:heg), [em is nonnegative](hyp:hem), [rho is
nonnegative](hyp:hrho) and [at most one half minus c](hyp:hcap), [the whitened index
has Lr norm at most B](hyp:hB), and [rho times B is at most eg](hyp:hbudget).
Then [the tanh candidate has propensity one half, control regression one half,
and treated regression one half plus rho times the hyperbolic tangent of the
whitened index in direction beta](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma blp_tanh_model_pair {d k : ℕ} (eta : Cube d → Euclid k) (heta : Measurable eta)
    (r : ℝ≥0∞) (hr : 0 < r) (c eg em rho B : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (hrho : 0 ≤ rho) (hcap : rho ≤ 1/2-c) (beta : Euclid k)
    (hB : normBound (cubeMeasure d) r
      (fun x => inner ℝ (whitenedFeature (cubeMeasure d) eta x) beta) B)
    (hbudget : rho*B ≤ eg) :
    (blp_tanh_model eta heta r hr c eg em rho B hc hc1 heg hem hrho hcap beta hB hbudget).pair.1 =
      ((fun _ => 1/2), (fun a x => if a then
        1/2+rho*Real.tanh (inner ℝ (whitenedFeature (cubeMeasure d) eta x) beta) else 1/2)) := rfl

/-- For [an amplitude a](hyp:a) and [a Boolean vector omega](hyp:omega), define
[the Euclidean coefficient vector whose j-th coordinate is a times the sign
encoded by omega at j](goal). -/
def blp_tanh_vertex {k : ℕ} (a : ℝ) (omega : Fin k → Bool) : Euclid k :=
  WithLp.toLp 2 (fun j => a*sign (omega j))

/-- [The Euclidean norm of the coefficient vertex with amplitude a and Boolean
sign vector omega equals the absolute value of a times the square root of the
number of coordinates](goal). -/
lemma blp_tanh_vertex_norm {k : ℕ} (a : ℝ) (omega : Fin k → Bool) :
    ‖blp_tanh_vertex a omega‖ = |a| * Real.sqrt k := by
  have hs : ‖blp_tanh_vertex a omega‖^2 = a^2*(k : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [blp_tanh_vertex, PiLp.toLp_apply, mul_pow]
    have he (j : Fin k) : sign (omega j)^2 = 1 := by
      cases omega j <;> norm_num [sign]
    simp [he, mul_comm]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [hs, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg k)]

/-- [The whitened linear index at x for the vertex with amplitude a and sign vector
omega equals a times the sum of the whitened coordinates weighted by those
signs](goal). -/
lemma blp_tanh_vertex_inner {X : Type*} [MeasurableSpace X]
    (PX : Measure X) {k : ℕ} (eta : X → Euclid k)
    (a : ℝ) (omega : Fin k → Bool) (x : X) :
    inner ℝ (whitenedFeature PX eta x) (blp_tanh_vertex a omega) =
      a * ∑ j, sign (omega j)*whitenedFeature PX eta x j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    blp_tanh_vertex, PiLp.toLp_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Suppose [the features are measurable](hyp:heta), [the norm order r](hyp:r)
[is at least two](hyp:hr), [the whitened features satisfy the isotropy,
sub-Gaussian and supremum sign-sum conditions with constants K2 and
Kbar](hyp:hscope), and [the vertex amplitude a is nonnegative](hyp:ha).
Then [the vertex index has Lr norm at most a times √k times Kbar for the
supremum norm, or a times √k times √3 K2 √r for finite r](goal). -/
lemma blp_tanh_vertex_normBound {d k : ℕ} (eta : Cube d → Euclid k)
    (heta : Measurable eta) (r : ℝ≥0∞) (hr : 2 ≤ r) (K2 Kbar : ℝ)
    (hscope : assumption_pin_3 (cubeMeasure d) eta r K2 Kbar)
    (a : ℝ) (ha : 0 ≤ a) (omega : Fin k → Bool) :
    normBound (cubeMeasure d) r
      (fun x => inner ℝ (whitenedFeature (cubeMeasure d) eta x) (blp_tanh_vertex a omega))
      (a*(if r = ⊤ then Kbar else Real.sqrt 3*K2*Real.sqrt r.toReal)*Real.sqrt k) := by
  by_cases ht : r = ⊤
  · subst r
    have hb := hscope.2.2.2 rfl omega
    change eLpNorm _ _ _ ≤ _
    simp only [blp_tanh_vertex_inner]
    change eLpNorm (a • (fun x => ∑ j, sign (omega j)*whitenedFeature (cubeMeasure d) eta x j)) ⊤ _ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal ha]
    calc
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal (Kbar*Real.sqrt k) := mul_le_mul' le_rfl hb
      _ = _ := by
        rw [← ENNReal.ofReal_mul ha]
        simp [mul_assoc]
  · have hp : 1 ≤ r.toReal := by
      have hh := ENNReal.toReal_mono ht hr
      norm_num at hh
      linarith
    have hb := blp_whitened_direction_normBound_finite (cubeMeasure d) eta heta K2
      hscope.2.2.1 r.toReal hp (blp_tanh_vertex a omega)
    rw [ENNReal.ofReal_toReal ht, blp_tanh_vertex_norm, abs_of_nonneg ha] at hb
    simpa only [if_neg ht, show Real.sqrt 3*K2*Real.sqrt r.toReal*(a*Real.sqrt k) =
      a*(Real.sqrt 3*K2*Real.sqrt r.toReal)*Real.sqrt k by ring] using hb

/-- Given [cube features eta](hyp:eta) that [are measurable](hyp:heta), [a norm
order r](hyp:r) that [is at least two](hyp:hr), [a sub-Gaussian constant K2](hyp:K2)
and [a supremum sign-sum constant Kbar](hyp:Kbar) such that [the whitened features
satisfy the isotropy and tail conditions for these constants](hyp:hscope),
[an overlap margin c](hyp:c) that [is positive](hyp:hc) and [less than one
quarter](hyp:hc1), [a regression radius eg](hyp:eg) that [is nonnegative](hyp:heg),
[a propensity radius em](hyp:em) that [is nonnegative](hyp:hem), [an amplitude
rho](hyp:rho) that [is nonnegative](hyp:hrho) and [at most one half minus c](hyp:hcap),
[a vertex amplitude a](hyp:a) that [is nonnegative](hyp:ha), and [a Boolean sign
vector omega](hyp:omega), with [rho times the vertex index bound at most
eg](hyp:hbudget), define [the corresponding tanh vertex candidate in the local
Lr nuisance class around the constant one-half pair](goal). -/
def blp_tanh_vertex_model {d k : ℕ} (eta : Cube d → Euclid k) (heta : Measurable eta)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (K2 Kbar : ℝ)
    (hscope : assumption_pin_3 (cubeMeasure d) eta r K2 Kbar)
    (c eg em rho a : ℝ) (hc : 0 < c) (hc1 : c < 1/4) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (hrho : 0 ≤ rho) (hcap : rho ≤ 1/2-c) (ha : 0 ≤ a)
    (hbudget : rho*(a*(if r = ⊤ then Kbar else Real.sqrt 3*K2*Real.sqrt r.toReal)*Real.sqrt k) ≤ eg)
    (omega : Fin k → Bool) : local_set_2 r c eg em (constantPair (Cube d)) :=
  blp_tanh_model eta heta r (lt_of_lt_of_le (by norm_num) hr) c eg em rho
    (a*(if r = ⊤ then Kbar else Real.sqrt 3*K2*Real.sqrt r.toReal)*Real.sqrt k)
    hc hc1 heg hem hrho hcap (blp_tanh_vertex a omega)
    (blp_tanh_vertex_normBound eta heta r hr K2 Kbar hscope a ha omega) hbudget

/-- If [the features are measurable](hyp:heta) and [the whitened features are
isotropic](hyp:hiso), then [the population mean squared difference between the
tanh signals with coefficients beta and beta′ and amplitude rho is at most
rho squared times the squared Euclidean distance between the coefficients](goal). -/
lemma blp_tanh_signal_difference_sq_integral {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta)
    (hiso : assumption_eta_tails_isotropy PX eta)
    (rho : ℝ) (beta beta' : Euclid k) :
    (∫ x, (rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta) -
      rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta'))^2 ∂PX) ≤
      rho^2*‖beta-beta'‖^2 := by
  have hf := blp_tanh_signal_memLp PX eta heta rho beta
  have hg := blp_tanh_signal_memLp PX eta heta rho beta'
  have hd := (hf.sub hg).integrable_sq
  obtain ⟨hi, he⟩ := whitened_projection_second_moment PX eta heta hiso (beta-beta')
  have hp (x : X) :
      (rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta) -
        rho*Real.tanh (inner ℝ (whitenedFeature PX eta x) beta'))^2 ≤
      rho^2*(inner ℝ (beta-beta') (whitenedFeature PX eta x))^2 := by
    have hl := Toolkit.Foundations.Analysis.SpecialFunctions.lipschitzWith_tanh.dist_le_mul
      (inner ℝ (whitenedFeature PX eta x) beta) (inner ℝ (whitenedFeature PX eta x) beta')
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hl
    have hs := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hl
    simp only [sq_abs] at hs
    have hv : inner ℝ (whitenedFeature PX eta x) beta -
        inner ℝ (whitenedFeature PX eta x) beta' =
        inner ℝ (beta-beta') (whitenedFeature PX eta x) := by
      rw [← inner_sub_right, real_inner_comm]
    rw [hv] at hs
    have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg rho)
    nlinarith only [hm]
  calc
    _ ≤ ∫ x, rho^2*(inner ℝ (beta-beta') (whitenedFeature PX eta x))^2 ∂PX :=
      integral_mono hd (hi.const_mul _) hp
    _ = rho^2*(∫ x, (inner ℝ (beta-beta') (whitenedFeature PX eta x))^2 ∂PX) :=
      integral_const_mul _ _
    _ = _ := by rw [he]

/-- If [the vertex amplitude a is nonnegative](hyp:ha), then [the Euclidean
distance between the vertices indexed by omega and omega′ equals twice a times
the square root of their Hamming distance](goal). -/
lemma blp_tanh_vertex_distance {k : ℕ} (a : ℝ) (ha : 0 ≤ a)
    (omega omega' : Fin k → Bool) :
    ‖blp_tanh_vertex a omega-blp_tanh_vertex a omega'‖ =
      2*a*Real.sqrt (hamming omega omega') := by
  classical
  have hs : ‖blp_tanh_vertex a omega-blp_tanh_vertex a omega'‖^2 =
      (2*a)^2*(hamming omega omega' : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, hamming_cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [blp_tanh_vertex, PiLp.sub_apply, PiLp.toLp_apply]
    cases omega j <;> cases omega' j <;> norm_num [sign] <;> ring
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*a*Real.sqrt (hamming omega omega'))).mp
  simp only [hs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- [There is a positive radius depending only on K2 such that, for measurable
cube features with positive definite feature covariance, isotropic whitened
features and sub-Gaussian constant K2, any positive rho and nonnegative a with
a√k within this radius yield projected tanh CATE targets separated by at least
rho times a times the square root of the Hamming distance between their Boolean
sign vectors](goal). -/
lemma blp_tanh_vertex_target_separation_uniform (K2 : ℝ) :
    ∃ b0 : ℝ, 0 < b0 ∧ ∀ (d k : ℕ) (eta : Cube d → Euclid k),
      Measurable eta → assumption_lr_blp_feature_covariance (cubeMeasure d) eta →
      assumption_eta_tails_isotropy (cubeMeasure d) eta →
      assumption_eta_tails_subgaussian (cubeMeasure d) eta K2 →
      ∀ rho a : ℝ, 0 < rho → 0 ≤ a → a*Real.sqrt k ≤ b0 →
      ∀ omega omega' : Fin k → Bool,
        rho*a*Real.sqrt (hamming omega omega') ≤
          ‖featureProjection (cubeMeasure d) eta
              (candidateTargetGeneral (cubeMeasure d) (fun t x => if t then
                1/2+rho*Real.tanh (inner ℝ (whitenedFeature (cubeMeasure d) eta x)
                  (blp_tanh_vertex a omega)) else 1/2)) -
            featureProjection (cubeMeasure d) eta
              (candidateTargetGeneral (cubeMeasure d) (fun t x => if t then
                1/2+rho*Real.tanh (inner ℝ (whitenedFeature (cubeMeasure d) eta x)
                  (blp_tanh_vertex a omega')) else 1/2))‖ := by
  obtain ⟨b0, hb0, hsep⟩ := blp_tanh_projected_separation_uniform K2
  refine ⟨b0, hb0, ?_⟩
  intro d k eta heta hcov hiso htail rho a hrho ha hab omega omega'
  have hv (w : Fin k → Bool) : ‖blp_tanh_vertex a w‖ ≤ b0 := by
    rw [blp_tanh_vertex_norm, abs_of_nonneg ha]
    exact hab
  have hs := hsep (Cube d) (cubeMeasure d) k eta heta hcov hiso htail rho hrho
    (blp_tanh_vertex a omega) (blp_tanh_vertex a omega') (hv omega) (hv omega')
  rw [blp_tanh_vertex_distance a ha] at hs
  convert hs using 1 <;> ring

end
end Papers.CateLrNov22.Prior
