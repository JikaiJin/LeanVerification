module
public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
open MeasureTheory
namespace Papers.GeneralFunctional.LodScoreComponents

-- keep: Currently unused saved-checkpoint/API compatibility endpoint logistic_pos in LodScoreComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The original logistic link is strictly positive at every real argument](goal). -/
lemma logistic_pos (a : ℝ) : 0 < logistic a := by
  exact inv_pos.mpr (by linarith [Real.exp_pos (-a)])

-- keep: Currently unused saved-checkpoint/API compatibility endpoint logistic_lt_one in LodScoreComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The original logistic link is strictly below one at every real argument](goal). -/
lemma logistic_lt_one (a : ℝ) : logistic a < 1 := by
  unfold logistic
  exact (inv_lt_one₀ (by linarith [Real.exp_pos (-a)])).mpr
    (by linarith [Real.exp_pos (-a)])

/-- [For a true binary response, the original normalized score equals one plus the negative exponential](goal). -/
lemma score_true {X : Type*} [MeasurableSpace X] (z : X × Bool) (a : ℝ) :
    lodScore (z,true) a = 1+Real.exp (-a) := by
  have hE := Real.exp_pos (-a)
  unfold lodScore logistic
  simp only [ite_true]
  field_simp

/-- [For a false binary response, the original normalized score equals minus one minus the positive exponential](goal). -/
lemma score_false {X : Type*} [MeasurableSpace X] (z : X × Bool) (a : ℝ) :
    lodScore (z,false) a = -(1+Real.exp a) := by
  have hE := Real.exp_ne_zero a
  unfold lodScore logistic
  simp only [Bool.false_eq_true,ite_false,zero_sub,Real.exp_neg]
  field_simp
  ring

/-- Assume [positivity `0 < g`](hyp:hg), and [the quantitative bound `g < 1`](hyp:hG). Then [Exponentiating the original log-odds gives the odds when the mean lies strictly between zero and one](goal).

The conclusion in notation is `Real.exp (logOdds g) = g / (1 - g)`. -/
lemma exp_logOdds {g : ℝ} (hg : 0 < g) (hG : g < 1) :
    Real.exp (logOdds g)=g/(1-g) := by
  exact Real.exp_log (div_pos hg (sub_pos.mpr hG))

/-- With [strict positivity of `g`](hyp:hg); [the strict bound `g < 1`](hyp:hG), [Exponentiating the negative original log-odds gives the reciprocal odds on the open unit interval](goal). -/
lemma exp_neg_logOdds {g : ℝ} (hg : 0 < g) (hG : g < 1) :
    Real.exp (-logOdds g)=(1-g)/g := by
  rw [Real.exp_neg,exp_logOdds hg hG,inv_div]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint logistic_logOdds in LodScoreComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`g` is positive](hyp:hg); [`g` is strictly less than `1`](hyp:hG). Then [The original logistic link inverts the original log-odds on the open unit interval](goal). -/
lemma logistic_logOdds {g : ℝ} (hg : 0 < g) (hG : g < 1) :
    logistic (logOdds g)=g := by
  unfold logistic
  rw [exp_neg_logOdds hg hG]
  field_simp [hg.ne']
  ring

/-- With [strict positivity of `g`](hyp:hg); [the strict bound `g < 1`](hyp:hG), [The binary conditional score expression vanishes at the log-odds of its mean](goal). -/
lemma mean_score_root {g : ℝ} (hg : 0 < g) (hG : g < 1) :
    g*(1+Real.exp (-logOdds g))-(1-g)*(1+Real.exp (logOdds g))=0 := by
  rw [exp_neg_logOdds hg hG,exp_logOdds hg hG]
  field_simp [hg.ne',(sub_pos.mpr hG).ne']
  ring

/-- [Differentiates the complete binary conditional score expression at any real argument](goal). -/
lemma mean_score_hasDerivAt (g a : ℝ) :
    HasDerivAt (fun t : ℝ => g*(1+Real.exp (-t))-(1-g)*(1+Real.exp t))
      (-g*Real.exp (-a)-(1-g)*Real.exp a) a := by
  have h := ((((Real.hasDerivAt_exp (-a)).comp a (hasDerivAt_id a).neg).const_add 1).const_mul g).sub
    (((Real.hasDerivAt_exp a).const_add 1).const_mul (1-g))
  convert! h using 1
  simp only [neg_mul,mul_neg,mul_one]

/-- [Differentiates the first derivative of the complete binary conditional score expression](goal). -/
lemma mean_score_first_hasDerivAt (g a : ℝ) :
    HasDerivAt (fun t : ℝ => -g*Real.exp (-t)-(1-g)*Real.exp t)
      (g*Real.exp (-a)-(1-g)*Real.exp a) a := by
  have h := (((Real.hasDerivAt_exp (-a)).comp a (hasDerivAt_id a).neg).const_mul (-g)).sub
    ((Real.hasDerivAt_exp a).const_mul (1-g))
  convert! h using 1
  simp only [neg_mul,mul_neg,mul_one,neg_neg]

/-- Assume [positivity `0 < g`](hyp:hg), and [the quantitative bound `g < 1`](hyp:hG). Then [The first derivative expression at the original log-odds root is minus one](goal).

The conclusion in notation is `-g * Real.exp (-logOdds g) - (1 - g) * Real.exp (logOdds g) = -1`. -/
lemma mean_score_first_root {g : ℝ} (hg : 0 < g) (hG : g < 1) :
    -g*Real.exp (-logOdds g)-(1-g)*Real.exp (logOdds g) = -1 := by
  rw [exp_neg_logOdds hg hG,exp_logOdds hg hG]
  field_simp [hg.ne',(sub_pos.mpr hG).ne']
  ring

/-- Assume [`g` is positive](hyp:hg); [`g` is strictly less than `1`](hyp:hG). Then [The second derivative expression at the original log-odds root is one minus twice the binary mean](goal). -/
lemma mean_score_second_root {g : ℝ} (hg : 0 < g) (hG : g < 1) :
    g*Real.exp (-logOdds g)-(1-g)*Real.exp (logOdds g) = 1-2*g := by
  rw [exp_neg_logOdds hg hG,exp_logOdds hg hG]
  field_simp [hg.ne',(sub_pos.mpr hG).ne']
  ring

/-- Assume [`p (z,false)+p (z,true)` differs from `0`](hyp:hm). Then [Computes the original conditional score mean from both literal binary density cells whenever their sum is nonzero](goal). -/
lemma conditional_mean_formula {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool) (a : ℝ)
    (hm : p (z,false)+p (z,true) ≠ 0) :
    conditionalScoreMean (Measure.count : Measure Bool) p lodScore z a =
      binaryMean p z*(1+Real.exp (-a))-(1-binaryMean p z)*(1+Real.exp a) := by
  have hm' : p (z,true)+p (z,false) ≠ 0 := by simpa only [add_comm] using hm
  simp only [conditionalScoreMean,marginalDensity,integral_count]
  norm_num [Fintype.univ_bool,score_true,score_false,binaryMean]
  field_simp [hm,hm']
  ring

/-- Assume [the identity `p (z,false)+p (z,true)=0`](hyp:hm). Then [The original conditional score mean is zero at a zero raw marginal, including signed raw cell versions](goal).

The conclusion in notation is `conditionalScoreMean Measure.count p lodScore z a = 0`. -/
lemma conditional_mean_zero_marginal {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool) (a : ℝ)
    (hm : p (z,false)+p (z,true)=0) :
    conditionalScoreMean (Measure.count : Measure Bool) p lodScore z a=0 := by
  have hM : marginalDensity (Measure.count : Measure Bool) p z=0 := by
    simpa [marginalDensity,integral_count,Fintype.univ_bool,add_comm] using hm
  simp [conditionalScoreMean,hM]

/-- Assume [nonvanishing `p (z, false) + p (z, true) ≠ 0`](hyp:hm); [positivity of `binaryMean p z`](hyp:hg); [the numerical bounds `binaryMean p z < 1`](hyp:hG). Then [The actual conditional score mean vanishes at the original log-odds root on a nonzero section with an interior mean](goal).

In notation: `conditionalScoreMean Measure.count p lodScore z (logOdds (binaryMean p z)) = 0`. -/
lemma conditional_mean_root {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool)
    (hm : p (z,false)+p (z,true) ≠ 0)
    (hg : 0 < binaryMean p z) (hG : binaryMean p z < 1) :
    conditionalScoreMean (Measure.count : Measure Bool) p lodScore z
      (logOdds (binaryMean p z))=0 := by
  rw [conditional_mean_formula p z _ hm]
  exact mean_score_root hg hG

/-- Assume [nonvanishing `p (z, false) + p (z, true) ≠ 0`](hyp:hm). Then [Computes the original first score derivative after conditional averaging and shifting by the supplied regression](goal).

In notation: `conditionalScoreDerivative Measure.count p lodScore γ z = -binaryMean p z * Real.exp (-γ z) - (1 - binaryMean p z) * Real.exp (γ z)`. -/
lemma conditional_first_formula {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool) (γ : X × Bool → ℝ)
    (hm : p (z,false)+p (z,true) ≠ 0) :
    conditionalScoreDerivative (Measure.count : Measure Bool) p lodScore γ z =
      -binaryMean p z*Real.exp (-γ z)-(1-binaryMean p z)*Real.exp (γ z) := by
  unfold conditionalScoreDerivative
  simp_rw [conditional_mean_formula p z _ hm]
  have h := (mean_score_hasDerivAt (binaryMean p z) (γ z+0)).comp 0
    ((hasDerivAt_id (0 : ℝ)).const_add (γ z))
  simpa only [add_zero,mul_one,Function.comp_def,id_eq] using h.deriv

/-- With [nonvanishing of `p (z, false) + p (z, true)`](hyp:hm), [Computes the original iterated score derivative after conditional averaging and shifting by the supplied regression](goal). -/
lemma conditional_second_formula {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool) (γ : X × Bool → ℝ)
    (hm : p (z,false)+p (z,true) ≠ 0) :
    conditionalScoreSecondDerivative (Measure.count : Measure Bool) p lodScore γ z =
      binaryMean p z*Real.exp (-γ z)-(1-binaryMean p z)*Real.exp (γ z) := by
  unfold conditionalScoreSecondDerivative
  simp_rw [conditional_mean_formula p z _ hm]
  have hFirst (a : ℝ) :
      deriv (fun t : ℝ => binaryMean p z*(1+Real.exp (-(γ z+t)))-
        (1-binaryMean p z)*(1+Real.exp (γ z+t))) a =
        -binaryMean p z*Real.exp (-(γ z+a))-(1-binaryMean p z)*Real.exp (γ z+a) := by
    have h := (mean_score_hasDerivAt (binaryMean p z) (γ z+a)).comp a
      ((hasDerivAt_id a).const_add (γ z))
    simpa only [mul_one,Function.comp_def,id_eq] using h.deriv
  simp_rw [hFirst]
  have h := (mean_score_first_hasDerivAt (binaryMean p z) (γ z+0)).comp 0
    ((hasDerivAt_id (0 : ℝ)).const_add (γ z))
  simpa only [add_zero,mul_one,Function.comp_def,id_eq] using h.deriv

/-- Assume [nonvanishing or inequality `p (z,false)+p (z,true) ≠ 0`](hyp:hm), and [positivity `0 < binaryMean p z`](hyp:hg), and [the quantitative bound `binaryMean p z < 1`](hyp:hG). Then [The original first conditional score derivative at the log-odds regression is minus one on an interior nonzero section](goal).

The conclusion in notation is `conditionalScoreDerivative Measure.count p lodScore (fun w => logOdds (binaryMean p w)) z = -1`. -/
lemma conditional_first_root {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool)
    (hm : p (z,false)+p (z,true) ≠ 0)
    (hg : 0 < binaryMean p z) (hG : binaryMean p z < 1) :
    conditionalScoreDerivative (Measure.count : Measure Bool) p lodScore
      (fun w => logOdds (binaryMean p w)) z = -1 := by
  rw [conditional_first_formula p z _ hm]
  exact mean_score_first_root hg hG

/-- Assume [`p (z,false)+p (z,true)` differs from `0`](hyp:hm); [`binaryMean p z` is positive](hyp:hg); [`binaryMean p z` is strictly less than `1`](hyp:hG). Then [The original second conditional score derivative at the log-odds regression is one minus twice the binary mean](goal). -/
lemma conditional_second_root {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool)
    (hm : p (z,false)+p (z,true) ≠ 0)
    (hg : 0 < binaryMean p z) (hG : binaryMean p z < 1) :
    conditionalScoreSecondDerivative (Measure.count : Measure Bool) p lodScore
      (fun w => logOdds (binaryMean p w)) z = 1-2*binaryMean p z := by
  rw [conditional_second_formula p z _ hm]
  exact mean_score_second_root hg hG

-- keep: Currently unused saved-checkpoint/API compatibility endpoint score_contDiff in LodScoreComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The original normalized score is smooth of every indicated order in its scalar argument for both binary responses](goal). -/
lemma score_contDiff {X : Type*} [MeasurableSpace X]
    (o : (X × Bool) × Bool) (n : WithTop ℕ∞) :
    ContDiff ℝ n (lodScore o) := by
  obtain ⟨z,y⟩ := o
  cases y
  · change ContDiff ℝ n (fun a => lodScore (z,false) a)
    simp_rw [score_false]
    fun_prop
  · change ContDiff ℝ n (fun a => lodScore (z,true) a)
    simp_rw [score_true]
    fun_prop

/-- Assume [positivity of `p (z, false)`](hyp:hf); [positivity of `p (z, true)`](hyp:ht). Then [Two strictly positive literal binary density cells give a mean strictly between zero and one](goal).

In notation: `0 < binaryMean p z ∧ binaryMean p z < 1`. -/
lemma mean_mem_Ioo {X : Type*} (p : (X × Bool) × Bool → ℝ) (z : X × Bool)
    (hf : 0 < p (z,false)) (ht : 0 < p (z,true)) :
    0 < binaryMean p z ∧ binaryMean p z < 1 := by
  have hm := add_pos hf ht
  change 0 < p (z,true)/(p (z,false)+p (z,true)) ∧
    p (z,true)/(p (z,false)+p (z,true)) < 1
  exact ⟨div_pos ht hm,(div_lt_one hm).mpr (by linarith)⟩

/-- [The original selected log-odds regression is pointwise the log-odds of the literal binary mean](goal). -/
lemma selected_gamma_eq {X : Type*} (p : (X × Bool) × Bool → ℝ) :
    Definitions.selectedGamma lodGammaSlice p=(fun z => logOdds (binaryMean p z)) := by
  rfl

/-- Assume [positivity `0 < p (z,false)`](hyp:hf), and [positivity `0 < p (z,true)`](hyp:ht). Then [The original selected log-odds regression solves the actual conditional score equation on a positive two-cell section](goal).

The conclusion in notation is `conditionalScoreMean Measure.count p lodScore z (Definitions.selectedGamma lodGammaSlice p z) = 0`. -/
lemma selected_score_root {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool)
    (hf : 0 < p (z,false)) (ht : 0 < p (z,true)) :
    conditionalScoreMean (Measure.count : Measure Bool) p lodScore z
      (Definitions.selectedGamma lodGammaSlice p z)=0 := by
  rw [selected_gamma_eq]
  exact conditional_mean_root p z (add_pos hf ht).ne' (mean_mem_Ioo p z hf ht).1
    (mean_mem_Ioo p z hf ht).2

/-- Assume [positivity of `p (z, false)`](hyp:hf); [positivity of `p (z, true)`](hyp:ht). Then [The original selected log-odds regression has first conditional score derivative minus one on a positive two-cell section](goal).

In notation: `conditionalScoreDerivative Measure.count p lodScore (Definitions.selectedGamma lodGammaSlice p) z = -1`. -/
lemma selected_first_root {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool)
    (hf : 0 < p (z,false)) (ht : 0 < p (z,true)) :
    conditionalScoreDerivative (Measure.count : Measure Bool) p lodScore
      (Definitions.selectedGamma lodGammaSlice p) z = -1 := by
  rw [selected_gamma_eq]
  exact conditional_first_root p z (add_pos hf ht).ne' (mean_mem_Ioo p z hf ht).1
    (mean_mem_Ioo p z hf ht).2

-- keep: Currently unused saved-checkpoint/API compatibility endpoint selected_second_root in LodScoreComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- With [strict positivity of `p (z, false)`](hyp:hf); [strict positivity of `p (z, true)`](hyp:ht), [The original selected log-odds regression has second conditional score derivative one minus twice the mean on a positive two-cell section](goal). -/
lemma selected_second_root {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool)
    (hf : 0 < p (z,false)) (ht : 0 < p (z,true)) :
    conditionalScoreSecondDerivative (Measure.count : Measure Bool) p lodScore
      (Definitions.selectedGamma lodGammaSlice p) z = 1-2*binaryMean p z := by
  rw [selected_gamma_eq]
  exact conditional_second_root p z (add_pos hf ht).ne' (mean_mem_Ioo p z hf ht).1
    (mean_mem_Ioo p z hf ht).2

/-- With [the equality `p (z, false) + p (z, true) = 0`](hyp:hm), [The original first conditional score derivative is zero at every zero raw marginal for any supplied regression](goal). -/
lemma conditional_first_zero_marginal {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool) (γ : X × Bool → ℝ)
    (hm : p (z,false)+p (z,true)=0) :
    conditionalScoreDerivative (Measure.count : Measure Bool) p lodScore γ z=0 := by
  unfold conditionalScoreDerivative
  simp_rw [conditional_mean_zero_marginal p z _ hm]
  exact deriv_const _ _

-- keep: Currently unused saved-checkpoint/API compatibility endpoint conditional_second_zero_marginal in LodScoreComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the equality `p (z, false) + p (z, true) = 0`](hyp:hm). Then [The original second conditional score derivative is zero at every zero raw marginal for any supplied regression](goal).

In notation: `conditionalScoreSecondDerivative Measure.count p lodScore γ z = 0`. -/
lemma conditional_second_zero_marginal {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool) (γ : X × Bool → ℝ)
    (hm : p (z,false)+p (z,true)=0) :
    conditionalScoreSecondDerivative (Measure.count : Measure Bool) p lodScore γ z=0 := by
  unfold conditionalScoreSecondDerivative
  simp_rw [conditional_mean_zero_marginal p z _ hm,deriv_const]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint conditional_mean_contDiff in LodScoreComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The actual conditionally averaged score is smooth of every indicated scalar order for all raw sections, including zero marginals](goal). -/
lemma conditional_mean_contDiff {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (z : X × Bool) (n : WithTop ℕ∞) :
    ContDiff ℝ n (conditionalScoreMean (Measure.count : Measure Bool) p lodScore z) := by
  change ContDiff ℝ n (fun a => conditionalScoreMean (Measure.count : Measure Bool) p lodScore z a)
  by_cases hm : p (z,false)+p (z,true)=0
  · simp_rw [conditional_mean_zero_marginal p z _ hm]
    exact contDiff_const
  · simp_rw [conditional_mean_formula p z _ hm]
    fun_prop

end Papers.GeneralFunctional.LodScoreComponents
