module
public import Papers.CateLrNov22.Prior.Helpers.MatchingLowerSupport

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- In [positive dimension](hyp:hd), for [a population norm exponent](hyp:r)
[at least two](hyp:hr), assume [a positive RKHS radius](hyp:hR),
[positive overlap](hyp:hc) [below one quarter](hyp:hc1),
[a positive upper endpoint for confidence error](hyp:hg) [below one half](hyp:hg1),
[a positive sampling threshold constant](hyp:hc0), [the separable continuous-kernel
RKHS setup with bounded kernel diagonal](hyp:hk), and [the polynomial or Gaussian
minimax assumptions with their exact scale pair](hyp:hcase). Then [uniformly for
sufficiently large samples, small nonnegative nuisance radii, and positive confidence
errors at most the endpoint, the local minimax risk around the constant pair is
bounded below by a positive constant times the sum of the nuisance scale and the
smaller of the regression radius and the confidence-adjusted sampling scale; if
the regression radius exceeds the prescribed multiple of that sampling scale,
the risk also exceeds a constant times their full sum, multiplied by the smaller
of one and the threshold constant](goal). -/
lemma lr_rkhs_matching_lower_canonical (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) (R c gamma1 c0 kappa : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma1) (hg1 : gamma1 < 1/2) (hc0 : 0 < c0)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data}) (p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales)
    (hcase : canonicalMinimaxCase (mercer_system (cubeMeasure d) eigen) r R p cLambda CLambda CInfinity sigma sc) :
    ∃ c1 eps0 : ℝ, 0 < c1 ∧ 0 < eps0 ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
    ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma1 → ∀ eg em : ℝ,
      0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
      let risk := local_minimax_risk n gamma r c eg em (constantPair (Cube d)) (ballProjection H kappa R hk hR)
      let sampling := sc.1 n+Real.sqrt (Real.log (1/gamma)/n)
      ENNReal.ofReal (c1*(min eg sampling + sc.2 eg em)) ≤ risk ∧
      (c0*sampling ≤ eg → ENNReal.ofReal (c1*min 1 c0*(sampling+sc.2 eg em)) ≤ risk)  := by
  have hcases := matching_lower_cases r R p cLambda CLambda CInfinity sigma
    (mercer_system (cubeMeasure d) eigen) sc hcase
  obtain ⟨aN, eN, haN, heN, hN⟩ := lr_rkhs_lower hd r hr R c gamma1 kappa p sigma
    hR hc hc1 hg hg1 hk sc hcases.1
  obtain ⟨S, hsampling, hSR⟩ : ∃ S : ℝ → ℕ → ℝ,
      ((assumption_rkhs_sampling_polynomial_case (H := H) (cubeMeasure d)
        (mercer_system (cubeMeasure d) eigen).1 r p cLambda CLambda ∧
          S = fun (rho : ℝ) (n : ℕ) => rho^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p)))) ∨
      (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧
          S = fun (rho : ℝ) (n : ℕ) => (n : ℝ)^(-1/2 : ℝ)*gauss_scale ((n : ℝ)*rho^2)^((d : ℝ)/2))) ∧
      (∀ n, S R n = sc.1 n) := by
    rcases hcases.2 with hp | hgau
    · exact ⟨(fun (rho : ℝ) (n : ℕ) => rho^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p)))),
        Or.inl ⟨hp.1, rfl⟩, fun n => by
        simp only [hp.2, polynomialScales, polynomialSampling, lr_scales]
        congr 2 <;> ring⟩
    · exact ⟨(fun (rho : ℝ) (n : ℕ) => (n : ℝ)^(-1/2 : ℝ)*
          gauss_scale ((n : ℝ)*rho^2)^((d : ℝ)/2)),
        Or.inr ⟨hgau.1, rfl⟩, fun n => by
        simp only [hgau.2, gaussianScales, gaussianSampling, lr_scales]
        congr 2 <;> ring⟩
  obtain ⟨aS, haS, hsamp⟩ := rkhs_sampling_lb hd r hr R c gamma1 kappa
    hR hg hg1 hk eigen p cLambda CLambda sigma S hsampling
  obtain ⟨n0, hsamp⟩ := hsamp R hR le_rfl
  obtain ⟨h0, hdir⟩ := matching_lower_unit_direction r hr R p cLambda CLambda CInfinity
    sigma kappa (mercer_system (cubeMeasure d) eigen) sc hk hcase
  have hB := (confidence_direction_bounds r kappa hk h0 hdir).1
  have hh0 : 0 < ‖h0‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have := hdir.2.1
    simp [hz, kernelNorm, populationNorm, RKHS.coe_zero] at this
  obtain ⟨bS, hbS, hfloor⟩ := matching_lower_sampling_floor r R p cLambda CLambda
    CInfinity sigma hR (mercer_system (cubeMeasure d) eigen) sc hcase
  let D := Real.sqrt (Real.log 16)/bS
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let a := min aN aS
  have ha : 0 < a := lt_min haN haS
  let bSmall := 1/2*min (1/kernelNorm (cubeMeasure d) ⊤ h0) (Real.sqrt (1/8 : ℝ))
  have hbSmall : 0 < bSmall := by dsimp [bSmall]; positivity
  let b := min bSmall (a/(1+D))
  have hb : 0 < b := lt_min hbSmall (div_pos ha (by linarith))
  let c1 := min a b/3
  have hc1' : 0 < c1 := div_pos (lt_min ha hb) (by norm_num)
  let eps0 := min eN (min (c/2) (R*kernelNorm (cubeMeasure d) ⊤ h0/‖h0‖))
  have heps : 0 < eps0 := lt_min heN (lt_min (by positivity) (by positivity))
  refine ⟨c1, eps0, hc1', heps, n0, ?_⟩
  intro n hn hn1 gamma hgamma hgamma1 eg em heg hegE hem hemE
  dsimp only
  let risk := local_minimax_risk n gamma r c eg em (constantPair (Cube d))
    (ballProjection H kappa R hk hR)
  have hmono := local_minimax_risk_antitone_confidence n r c eg em
    (constantPair (Cube d)) (ballProjection H kappa R hk hR) hgamma1
  have hSN : 0 ≤ sc.1 n := (samplingScale_pos _ r R p cLambda CLambda CInfinity sigma
    hR sc (by
      rcases hcase with ⟨hp, rfl⟩ | ⟨hg, rfl⟩
      · exact Or.inl ⟨hp, scaleAgreement_refl _⟩
      · exact Or.inr ⟨hg, scaleAgreement_refl _⟩) n hn1).le
  have hNN : 0 ≤ sc.2 eg em := by
    rcases hcase with ⟨hp, rfl⟩ | ⟨hgau, rfl⟩
    · exact sourcePolynomialNuisance_nonneg r eg em hr heg hem R p hR hp.1.1 hp.1.2.1
    · exact sourceGaussianNuisance_nonneg r eg em hr heg hem R hR d
  have hNbound : ENNReal.ofReal (a*sc.2 eg em) ≤ risk := by
    by_cases hzero : eg = 0 ∨ em = 0
    · rw [matching_lower_nuisance_zero r R p cLambda CLambda CInfinity sigma
        _ sc hcase eg em hzero, mul_zero, ENNReal.ofReal_zero]
      exact bot_le
    · have hpositive := hN n hn1 eg em (lt_of_le_of_ne heg (Ne.symm (fun h => hzero (Or.inl h))))
        (hegE.trans (min_le_left _ _))
        (lt_of_le_of_ne hem (Ne.symm (fun h => hzero (Or.inr h))))
        (hemE.trans (min_le_left _ _))
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hNN)).trans
        (hpositive.trans hmono)
  have hSbound : ENNReal.ofReal (a*min eg (sc.1 n)) ≤ risk := by
    by_cases hzero : eg = 0
    · rw [hzero, min_eq_left hSN, mul_zero, ENNReal.ofReal_zero]
      exact bot_le
    · have hpositive := hsamp (constantPair (Cube d))
        ⟨by fun_prop, fun _ => by fun_prop⟩
        ⟨hc, hc1, Filter.Eventually.of_forall (fun _ => by dsimp [constantPair]; constructor <;> linarith),
          fun _ => Filter.Eventually.of_forall (fun _ => by dsimp [constantPair]; constructor <;> linarith)⟩
        ⟨hR, le_rfl, 0, by simp [constantPair, RKHS.coe_zero], by simp⟩
        n hn hn1 eg em (lt_of_le_of_ne heg (Ne.symm hzero)) hem
      rw [hSR] at hpositive
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (le_min heg hSN))).trans (hpositive.trans hmono)
  let t := Real.sqrt (Real.log (1/gamma)/(n : ℝ))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hCbound : ENNReal.ofReal (b*min eg t) ≤ risk := by
    by_cases hsmall : gamma ≤ 1/16
    · have hconf := confidence_two_point hd r R c kappa hR hc hc1 hk h0 hdir
        n hn1 gamma eg em hgamma hsmall hem heg
        (hegE.trans ((min_le_right _ _)))
      have heq : Real.sqrt (Real.log (1/gamma)/(8*n)) = Real.sqrt (1/8 : ℝ)*t := by
        rw [show Real.log (1/gamma)/(8*n) = (1/8 : ℝ)*(Real.log (1/gamma)/n) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1/8)]
      rw [heq] at hconf
      exact (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (min_le_left _ _)
        (le_min heg ht)).trans (matching_lower_confidence_small eg t _ heg ht hB))).trans hconf
    · have hlarge := matching_lower_confidence_large n hn1 gamma bS (sc.1 n)
        (lt_of_not_ge hsmall) hbS (hfloor n hn1)
      have hmin := matching_lower_scaled_min eg (sc.1 n) t D heg hSN hD hlarge
      have hba : b*(1+D) ≤ a := (le_div_iff₀ (by linarith : 0 < 1+D)).mp (min_le_right _ _)
      apply le_trans _ hSbound
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_left hmin hb.le
      have hh' := mul_le_mul_of_nonneg_right hba (le_min heg hSN)
      nlinarith
  have hfull := matching_lower_three_bounds a b eg (sc.1 n) t (sc.2 eg em) risk
    ha hb heg hSN ht hNN hNbound hSbound hCbound
  refine ⟨hfull, ?_⟩
  intro hcap
  apply le_trans _ hfull
  apply ENNReal.ofReal_le_ofReal
  have hq : 0 ≤ min 1 c0 := le_min zero_le_one hc0.le
  have hsum : 0 ≤ sc.1 n+t := add_nonneg hSN ht
  have hfirst : min 1 c0*(sc.1 n+t) ≤ min eg (sc.1 n+t) := le_min
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hsum).trans hcap)
    (by simpa using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) c0) hsum)
  have hsecond := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) c0) hNN
  have hh := mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hc1'.le
  simpa only [c1, t, mul_add, mul_assoc, one_mul] using hh


/-- In [positive dimension](hyp:hd), for [a population norm exponent](hyp:r)
[at least two](hyp:hr), assume [a positive RKHS radius](hyp:hR),
[positive overlap](hyp:hc) [below one quarter](hyp:hc1),
[a positive confidence-error endpoint](hyp:hg) [below one half](hyp:hg1),
[a positive sampling threshold constant](hyp:hc0), [the separable continuous-kernel
RKHS setup with bounded kernel diagonal](hyp:hk), and [the polynomial or Gaussian
minimax assumptions with scales agreeing with the respective formulas at nonnegative
radii](hyp:hcase). Then [for sufficiently large samples and small nonnegative
nuisance radii, uniformly over positive confidence errors up to the endpoint, the
local minimax risk around the constant pair is at least a positive constant times
the nuisance scale plus the smaller of the regression radius and the
confidence-adjusted sampling scale; when the regression radius exceeds the
prescribed multiple of the sampling scale, a corresponding lower bound holds for
the full sum, with the additional factor given by the smaller of one and the
threshold constant](goal). -/
theorem lr_rkhs_matching_lower (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) (R c gamma1 c0 kappa : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hg : 0 < gamma1) (hg1 : gamma1 < 1/2) (hc0 : 0 < c0)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data}) (p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales)
    (hcase : assumption_pin_2 (mercer_system (cubeMeasure d) eigen) r R p cLambda CLambda CInfinity sigma sc) :
    ∃ c1 eps0 : ℝ, 0 < c1 ∧ 0 < eps0 ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
    ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma1 → ∀ eg em : ℝ,
      0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
      let risk := local_minimax_risk n gamma r c eg em (constantPair (Cube d)) (ballProjection H kappa R hk hR)
      let sampling := sc.1 n+Real.sqrt (Real.log (1/gamma)/n)
      ENNReal.ofReal (c1*(min eg sampling + sc.2 eg em)) ≤ risk ∧
      (c0*sampling ≤ eg → ENNReal.ofReal (c1*min 1 c0*(sampling+sc.2 eg em)) ≤ risk) := by
  have hcanonical : ∃ canonical : Scales,
      canonicalMinimaxCase (mercer_system (cubeMeasure d) eigen)
        r R p cLambda CLambda CInfinity sigma canonical ∧ scaleAgreement sc canonical := by
    rcases hcase with ⟨hp,hs⟩ | ⟨hg,hs⟩
    · exact ⟨_, Or.inl ⟨hp,rfl⟩, hs⟩
    · exact ⟨_, Or.inr ⟨hg,rfl⟩, hs⟩
  obtain ⟨canonical,hcanonical,hs⟩ := hcanonical
  obtain ⟨c1,eps0,hc1,heps,n0,hbound⟩ := lr_rkhs_matching_lower_canonical hd r hr
    R c gamma1 c0 kappa hR hc hc1 hg hg1 hc0 hk eigen
    p cLambda CLambda CInfinity sigma canonical hcanonical
  refine ⟨c1,eps0,hc1,heps,n0,?_⟩
  intro n hn hn1 gamma hgamma hgamma1 eg em heg hegE hem hemE
  dsimp only
  rw [hs.1, hs.2 eg em heg hem]
  exact hbound n hn hn1 gamma hgamma hgamma1 eg em heg hegE hem hemE

end
end Papers.CateLrNov22.Prior
