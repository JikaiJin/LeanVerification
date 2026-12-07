module
public import Papers.CateLrNov22.Prior.Helpers.UpperEventBounds
public import Papers.CateLrNov22.Prior.Helpers.CriticalRadiusBounds

/-! Assembly of the actual cross-fitted upper event from interpolation and scalar absorption. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- For [a nuisance norm exponent r](hyp:r), suppose [the covariate dimension is at least one](hyp:hd), [the norm exponent r is
at least two](hyp:hr), [the RKHS radius R is positive](hyp:hR), [there is at least one
fold](hyp:hL), and [the RKHS satisfies the separability, continuity, and kernel diagonal
bound assumptions](hyp:hk). If [B is nonnegative on nonnegative arguments](hyp:hB),
[every RKHS function of norm at most twice R has essential supremum at most B of its
population L2 norm](hyp:hsup), [the sampling scale is nonnegative](hyp:hS), [the nuisance
scale is nonnegative at nonnegative error radii](hyp:hN), [every positive critical-radius
constant yields a uniform squared-radius bound by a constant times the squared sampling
scale plus the logarithmic confidence term divided by sample size](hyp:hrate), and
[for every nonnegative interaction constant, the common-cap and interpolated scalar
inequalities together bound the L2 error by a positive constant times the sum of the
sampling contribution and nuisance scale](hyp:habsorb), then [every balanced-fold doubly
robust RKHS loss minimizer satisfying the observation and nuisance conditions with uniform
cube covariates has L2 distance from the projected population CATE bounded by a uniform
positive constant times the sum of the sampling scale, square-root logarithmic confidence
term, and nuisance scale, with probability at least one minus the two failure
probabilities, for all sufficiently large positive sample sizes](goal). -/
lemma upperGuarantee_of_interpolation (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R kappa co MY : ℝ) (hR : 0 < R) (L : ℕ) (hL : 1 ≤ L)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (sc : Scales) (B : ℝ → ℝ) (hB : ∀ t, 0 ≤ t → 0 ≤ B t)
    (hsup : ∀ h : H, ‖h‖ ≤ 2*R → normBound (cubeMeasure d) ⊤
      (kernelL2 (cubeMeasure d) h) (B ‖kernelL2 (cubeMeasure d) h‖))
    (hS : ∀ n, 0 ≤ sc.1 n) (hN : ∀ eg em, 0 ≤ eg → 0 ≤ em → 0 ≤ sc.2 eg em)
    (hrate : ∀ C0, 0 < C0 → assumption_pin_10
      (fun n delta => (critical_radius eigen.1.1 R C0 L n delta).2)
      (fun n => sc.1 n^2) L)
    (habsorb : ∀ C, 0 ≤ C → ∃ K : ℝ, 0 < K ∧ ∀ t A eg em : ℝ,
      0 ≤ t → 0 ≤ A → 0 ≤ eg → 0 ≤ em →
      t^2 ≤ A^2+C*(min eg em*(max eg em)^(truncatedExponent r/2-1))*t →
      t^2 ≤ A^2+C*(eg*em)*(B t)^(4/truncatedExponent r-1)*t^(1-(4/truncatedExponent r-1)) →
      t ≤ K*(A+sc.2 eg em)) :
    upperGuarantee r R kappa co MY hR L hk sc := by
  classical
  obtain ⟨C0,C,hC0,hC,hmaster⟩ := master R kappa co MY hR L hL
  obtain ⟨K,hK,hKA,hKB,hKU,hKV⟩ := upper_interaction_constant r co MY
  obtain ⟨D,hD,n0,hrho⟩ := hrate C0 hC0
  obtain ⟨A,hA,habs⟩ := habsorb (C*K^2) (by positivity)
  let J := Real.sqrt (C*D)
  let J' := max 1 J
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hJ' : 0 < J' := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨A*J',mul_pos hA hJ',max n0 (2*L),?_⟩
  intro Ymin Ymax P S hPX n hn hn1 fold hfold input
  dsimp only
  intro T eg em delta deltaNuis E hcond
  rcases hcond with ⟨-, -, hG,hM,hcons,hind,hover,hrange,hnuis,hradii,hinput,hy,hpin,hdelt,hdelt1⟩
  let rawG := nuisanceRegression fold input
  let rawM := nuisancePropensity fold input
  have hnL : 2*L ≤ n := (le_max_right _ _).trans hn
  have hprob := hmaster Ymin Ymax d H hd hk eigen P S hPX hover hcons hind hpin hy
    n hnL fold hfold rawG rawM hG hM T delta hdelt hdelt1
  dsimp only [rawG,rawM] at hprob
  letI : IsProbabilityMeasure S.P_Z := (observation_loss_law S Ymin Ymax MY hy).1
  letI : IsProbabilityMeasure (sampleLaw S.P_Z n) := by unfold sampleLaw; infer_instance
  have hprobE := upper_probability_intersection (sampleLaw S.P_Z n) _ E hnuis.1
    hdelt1.le hnuis.2.2.1 hprob hnuis.2.2.2.1
  have hmem := Causalean.Mathlib.Analysis.convexProj_mem _
    (ballImage_nonempty H R hR) (ballImage_closed H kappa R hk hR)
    (ballImage_convex H kappa R hk hR) (candidateTarget (propensity S,outcomeRegression S))
  obtain ⟨center,hcenter,hproj⟩ := hmem
  have hcenterR : ‖center‖ ≤ R := hcenter
  have hproj' : kernelL2 (cubeMeasure d) center =
      ballProjection H kappa R hk hR (candidateTarget (propensity S,outcomeRegression S)) := hproj
  apply hprobE.trans (measure_mono ?_)
  intro s hs
  obtain ⟨hs,hsE⟩ := hs
  dsimp only [mercer_system] at hs
  simp only [Set.mem_setOf_eq] at hs ⊢
  rw [← hproj', ← upper_kernelL2_sub kappa hk] at hs ⊢
  let h := T.1 s-center
  let f := kernelL2 (cubeMeasure d) h
  let t := ‖f‖
  let rho := (critical_radius eigen.1.1 R C0 L n delta).2
  let Q := Real.log (8*(L : ℝ)/delta)/(n : ℝ)
  let a := J*(sc.1 n+Real.sqrt Q)
  let err := crossFittingErrorValues S fold rawG rawM co Ymin Ymax s
  let bias : Fin L → ℝ := fun k => ∫ dx,
    err.2.2 k dx.1 dx.2*err.2.1 k dx.1 dx.2*f dx.2 ∂treatmentDesignLaw S
  have hh : ‖h‖ ≤ 2*R := (norm_sub_le _ _).trans (by linarith [(T.2.2 s).1])
  have htop : normBound (cubeMeasure d) ⊤ f (B t) := hsup h hh
  have hf : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hF : normBound (treatmentDesignLaw S) 2 (fun dx : Bool × Cube d => f dx.2) t := by
    unfold normBound
    rw [eLpNorm_treatmentDesignLaw_snd S f hf 2, hPX, ← Lp.enorm_def, ← ofReal_norm]
  have hFtop : normBound (treatmentDesignLaw S) ⊤ (fun dx : Bool × Cube d => f dx.2) (B t) := by
    unfold normBound at *
    rwa [eLpNorm_treatmentDesignLaw_snd S f hf ⊤, hPX]
  have hfoldbounds (k : Fin L) :
      |bias k| ≤ K^2*(min eg em*(max eg em)^(truncatedExponent r/2-1))*t ∧
      |bias k| ≤ K^2*(eg*em)*(B t)^(4/truncatedExponent r-1)*t^(1-(4/truncatedExponent r-1)) := by
    obtain ⟨hUr,hVr,hUt,hVt⟩ := cross_fitting_common_bounds S r hr co Ymin Ymax MY K
      hK.le hKA hKB hKU hKV hover hy fold rawG rawM hG hM eg em deltaNuis E
      hradii hnuis s hsE k
    have hb := truncatedExponent_bounds r hr
    have hu := (cross_fitting_weight_error_measurable S fold rawM hM co s k).aestronglyMeasurable (μ := treatmentDesignLaw S)
    have hv := (cross_fitting_regression_error_measurable S fold rawG hG Ymin Ymax s k).aestronglyMeasurable (μ := treatmentDesignLaw S)
    have hfm : AEStronglyMeasurable (fun dx : Bool × Cube d => f dx.2) (treatmentDesignLaw S) :=
      (hf.comp measurable_snd).aestronglyMeasurable
    exact ⟨interaction_common_cap hb.1 hb.2.1 hK.le hradii.1 hradii.2 (norm_nonneg _)
      hu hv hfm hUr hVr hUt hVt hF,
      interaction_interpolation hb.1 hb.2.1 hK.le hradii.1 hradii.2 (hB t (norm_nonneg _))
        (norm_nonneg _) hu hv hfm hUr hVr hFtop hF⟩
  have hcap := upper_weighted_interaction_bound fold hfold hn1 bias _ (fun k => (hfoldbounds k).1)
  have hinterp := upper_weighted_interaction_bound fold hfold hn1 bias _ (fun k => (hfoldbounds k).2)
  have hQ : 0 ≤ Q := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    apply (le_div_iff₀ hdelt).mpr
    have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have ha : 0 ≤ a := mul_nonneg hJ (add_nonneg (hS n) (Real.sqrt_nonneg _))
  have hrhosq : C*rho^2 ≤ a^2 :=
    upper_squared_radius_absorption (norm_nonneg f) (hS n) hQ hC.le hD.le
      (hrho n ((le_max_left _ _).trans hn) hn1 delta hdelt hdelt1)
  change t^2 ≤ C*rho^2+C*∑ k, ((fold k).card : ℝ)/n*|bias k| at hs
  have hcap' : t^2 ≤ a^2+(C*K^2)*(min eg em*(max eg em)^(truncatedExponent r/2-1))*t := by
    have hh := add_le_add hrhosq (mul_le_mul_of_nonneg_left hcap hC.le)
    exact hs.trans (by simpa only [mul_assoc] using hh)
  have hinterp' : t^2 ≤ a^2+(C*K^2)*(eg*em)*(B t)^(4/truncatedExponent r-1)*t^(1-(4/truncatedExponent r-1)) := by
    have hh := add_le_add hrhosq (mul_le_mul_of_nonneg_left hinterp hC.le)
    exact hs.trans (by simpa only [mul_assoc] using hh)
  have htbound := habs t a eg em (norm_nonneg f) ha hradii.1 hradii.2 hcap' hinterp'
  have hfinal : A*(a+sc.2 eg em) ≤ (A*J')*(sc.1 n+Real.sqrt Q+sc.2 eg em) := by
    have h1 : J ≤ J' := le_max_right _ _
    have h2 : 1 ≤ J' := le_max_left _ _
    have hnuis0 := hN eg em hradii.1 hradii.2
    have hcoef := add_le_add (mul_le_mul_of_nonneg_right h1
      (add_nonneg (hS n) (Real.sqrt_nonneg Q)))
      (le_mul_of_one_le_left hnuis0 h2)
    apply (mul_le_mul_of_nonneg_left hcoef hA.le).trans_eq
    ring
  exact htbound.trans hfinal

end
end Papers.CateLrNov22.Prior
