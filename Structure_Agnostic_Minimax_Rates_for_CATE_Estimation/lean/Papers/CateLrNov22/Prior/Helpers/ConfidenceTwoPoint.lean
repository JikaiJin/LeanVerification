module
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions
public import Papers.CateLrNov22.Prior.Helpers.ConfidenceDivergence

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
/-- For [sample size n](hyp:n) with [at least one observation](hyp:hn),
[tail probability gamma](hyp:gamma) that is [positive](hyp:hg) and [at most one
sixteenth](hyp:hg1), [outcome-regression radius eg](hyp:eg) that is
[nonnegative](hyp:heg), and [essential-supremum bound BInfinity](hyp:BInfinity)
that is [positive](hyp:hB), the [confidence perturbation amplitude](goal) is the
smaller of eg divided by BInfinity and one half the square root of the ratio
of log of the reciprocal of four times gamma times one minus gamma to n. -/
noncomputable def confidenceAmplitude (n : ℕ) (hn : 1 ≤ n) (gamma eg BInfinity : ℝ)
    (hg : 0 < gamma) (hg1 : gamma ≤ 1/16) (heg : 0 ≤ eg) (hB : 0 < BInfinity) : ℝ :=
  min (eg/BInfinity) (Real.sqrt (Real.log (1/(4*gamma*(1-gamma)))/n)/2)
/-- With [at least one observation](hyp:hn), [positive tail probability](hyp:hg)
[at most one sixteenth](hyp:hg1), [nonnegative outcome-regression radius](hyp:heg),
and [positive essential-supremum bound](hyp:hB), [the confidence perturbation
amplitude is nonnegative](goal). -/
lemma confidenceAmplitude_nonneg (n : ℕ) (hn : 1 ≤ n) (gamma eg BInfinity : ℝ)
    (hg : 0 < gamma) (hg1 : gamma ≤ 1/16) (heg : 0 ≤ eg) (hB : 0 < BInfinity) :
    0 ≤ confidenceAmplitude n hn gamma eg BInfinity hg hg1 heg hB := by
  exact le_min (div_nonneg heg hB.le) (div_nonneg (Real.sqrt_nonneg _) (by norm_num))

/-- If [gamma is positive](hyp:hg) and [at most one sixteenth](hyp:hg1),
[one half of log of the reciprocal of gamma is at most log of the reciprocal
of four times gamma times one minus gamma](goal). -/
lemma confidence_log_comparison (gamma : ℝ) (hg : 0 < gamma)
    (hg1 : gamma ≤ 1/16) :
    Real.log (1/gamma)/2 ≤ Real.log (1/(4*gamma*(1-gamma))) := by
  have hglt : gamma < 1 := by linarith
  have hfour : 0 < 4*gamma := by positivity
  have hsq : (4*gamma)^2 ≤ gamma := by
    nlinarith [mul_nonneg hg.le (show 0 ≤ 1-16*gamma by linarith)]
  have hlog := Real.log_le_log (sq_pos_of_pos hfour) hsq
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hhalf : Real.log (1/gamma)/2 ≤ Real.log (1/(4*gamma)) := by
    simp only [one_div, Real.log_inv]
    linarith
  apply hhalf.trans
  apply Real.log_le_log (by positivity)
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- With [at least one observation](hyp:hn), [positive tail probability](hyp:hg)
[at most one sixteenth](hyp:hg1), [nonnegative outcome-regression radius](hyp:heg),
and [positive essential-supremum bound](hyp:hB), [the confidence amplitude times
that bound is at most the outcome-regression radius](goal). -/
lemma confidenceAmplitude_radius (n : ℕ) (hn : 1 ≤ n) (gamma eg BInfinity : ℝ)
    (hg : 0 < gamma) (hg1 : gamma ≤ 1/16) (heg : 0 ≤ eg) (hB : 0 < BInfinity) :
    confidenceAmplitude n hn gamma eg BInfinity hg hg1 heg hB * BInfinity ≤ eg := by
  exact (le_div_iff₀ hB).mp (min_le_left _ _)

/-- With [at least one observation](hyp:hn), [positive tail probability gamma](hyp:hg)
[at most one sixteenth](hyp:hg1), [nonnegative outcome-regression radius](hyp:heg),
and [positive essential-supremum bound](hyp:hB), [twice the sample size times the
squared confidence amplitude is at most one half of log of the reciprocal of
four times gamma times one minus gamma](goal). -/
lemma confidenceAmplitude_kl_budget (n : ℕ) (hn : 1 ≤ n) (gamma eg BInfinity : ℝ)
    (hg : 0 < gamma) (hg1 : gamma ≤ 1/16) (heg : 0 ≤ eg) (hB : 0 < BInfinity) :
    2*(n : ℝ)*(confidenceAmplitude n hn gamma eg BInfinity hg hg1 heg hB)^2 ≤
      Real.log (1/(4*gamma*(1-gamma)))/2 := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hx : 0 < 4*gamma*(1-gamma) := by
    have : gamma < 1 := by linarith
    positivity
  have hx1 : 4*gamma*(1-gamma) < 1 := by nlinarith [sq_nonneg gamma]
  have hlog : 0 ≤ Real.log (1/(4*gamma*(1-gamma))) :=
    Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
  have hsq := Real.sq_sqrt (div_nonneg hlog hnpos.le)
  have hamp := confidenceAmplitude_nonneg n hn gamma eg BInfinity hg hg1 heg hB
  have hupper : confidenceAmplitude n hn gamma eg BInfinity hg hg1 heg hB ≤
      Real.sqrt (Real.log (1/(4*gamma*(1-gamma)))/n)/2 := min_le_right _ _
  have hsqamp : (confidenceAmplitude n hn gamma eg BInfinity hg hg1 heg hB)^2 ≤
      (Real.log (1/(4*gamma*(1-gamma)))/n)/4 := by
    nlinarith [Real.sqrt_nonneg (Real.log (1/(4*gamma*(1-gamma)))/n)]
  have hmul := mul_le_mul_of_nonneg_left hsqamp (show 0 ≤ 2*(n : ℝ) by positivity)
  calc
    _ ≤ 2*(n : ℝ)*((Real.log (1/(4*gamma*(1-gamma)))/n)/4) := hmul
    _ = _ := by
      field_simp [hnpos.ne']
      ring

/-- With [at least one observation](hyp:hn), [positive tail probability gamma](hyp:hg)
[at most one sixteenth](hyp:hg1), [nonnegative outcome-regression radius](hyp:heg),
and [positive essential-supremum bound](hyp:hB), [the confidence amplitude is at
least the smaller of the radius divided by that bound and the square root of
the ratio of log of the reciprocal of gamma to eight times the sample size](goal). -/
lemma confidenceAmplitude_lower_bound (n : ℕ) (hn : 1 ≤ n) (gamma eg BInfinity : ℝ)
    (hg : 0 < gamma) (hg1 : gamma ≤ 1/16) (heg : 0 ≤ eg) (hB : 0 < BInfinity) :
    min (eg/BInfinity) (Real.sqrt (Real.log (1/gamma)/(8*n))) ≤
      confidenceAmplitude n hn gamma eg BInfinity hg hg1 heg hB := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hlog := confidence_log_comparison gamma hg hg1
  have hdiv : Real.log (1/gamma)/(8*n) ≤
      (Real.log (1/(4*gamma*(1-gamma)))/n)/4 := by
    rw [div_div]
    apply (div_le_div_iff₀ (show 0 < 8*(n : ℝ) by positivity)
      (show 0 < (n : ℝ)*4 by positivity)).mpr
    nlinarith
  have hroot := Real.sqrt_le_sqrt hdiv
  have hrootdiv : Real.sqrt ((Real.log (1/(4*gamma*(1-gamma)))/n)/4) =
      Real.sqrt (Real.log (1/(4*gamma*(1-gamma)))/n)/2 := by
    rw [Real.sqrt_div (div_nonneg (by
      have hx : 0 < 4*gamma*(1-gamma) := by
        have : gamma < 1 := by linarith
        positivity
      apply Real.log_nonneg
      exact (le_div_iff₀ hx).mpr (by nlinarith [sq_nonneg gamma])) hnpos.le)]
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact min_le_min le_rfl (hroot.trans_eq hrootdiv)

/-- If [gamma is positive](hyp:hg) and [at most one sixteenth](hyp:hg1),
[K is at most one half of log of the reciprocal of four times gamma times one
minus gamma](hyp:hK), and [v is at most the square root of one minus the
exponential of negative K](hyp:hv), then [v is strictly less than one minus
twice gamma](goal). -/
lemma confidence_bh_strict (gamma K v : ℝ) (hg : 0 < gamma)
    (hg1 : gamma ≤ 1/16)
    (hK : K ≤ Real.log (1/(4*gamma*(1-gamma)))/2)
    (hv : v ≤ Real.sqrt (1-Real.exp (-K))) : v < 1-2*gamma := by
  let x := 4*gamma*(1-gamma)
  have hx : 0 < x := by
    dsimp [x]
    have : gamma < 1 := by linarith
    positivity
  have hx1 : x < 1 := by dsimp [x]; nlinarith [sq_nonneg gamma]
  have hlog : 0 < Real.log (1/x) :=
    Real.log_pos ((lt_div_iff₀ hx).mpr (by linarith))
  have hKlt : K < Real.log (1/x) := lt_of_le_of_lt hK (by linarith)
  have he : x < Real.exp (-K) := by
    rw [← Real.exp_log hx]
    apply Real.exp_lt_exp.mpr
    simpa only [one_div, Real.log_inv, neg_neg] using neg_lt_neg hKlt
  have hroot : Real.sqrt (1-Real.exp (-K)) < Real.sqrt (1-x) :=
    (Real.sqrt_lt_sqrt_iff_of_pos (by linarith : 0 < 1-x)).mpr (by linarith)
  have hid : Real.sqrt (1-x) = 1-2*gamma := by
    have heq : 1-x = (1-2*gamma)^2 := by dsimp [x]; ring
    rw [heq, Real.sqrt_sq (by linarith)]
  exact hv.trans_lt (hroot.trans_eq hid)

/-- For [population exponent r](hyp:r), assume [the RKHS is separable with a
continuous kernel whose square-root diagonal has nonnegative supremum kappa](hyp:hk),
and take [a direction h0 in that RKHS](hyp:h0) such that [r is at least two,
the direction has population L2 norm one, and its essential supremum is finite](hyp:hdir).
Then [its essential-supremum norm is positive and bounds its population Lq norm
for every exponent q, including infinity](goal). -/
lemma confidence_direction_bounds (r : ℝ≥0∞) (kappa : ℝ)
    (hk : assumption_rkhs_setup H kappa) (h0 : H)
    (hdir : assumption_confidence_two_point_direction (cubeMeasure d) r h0) :
    0 < kernelNorm (cubeMeasure d) ⊤ h0 ∧
      ∀ q : ℝ≥0∞, normBound (cubeMeasure d) q (fun x => h0 x)
        (kernelNorm (cubeMeasure d) ⊤ h0) := by
  have hm : AEStronglyMeasurable (fun x => h0 x) (cubeMeasure d) :=
    (kernel_measurable_memLp H kappa hk h0 ⊤).1.aestronglyMeasurable
  have hmono := eLpNorm_le_eLpNorm_of_exponent_le (p := 2) (q := ⊤) le_top hm
  have hle := ENNReal.toReal_mono hdir.2.2.ne hmono
  change kernelNorm (cubeMeasure d) 2 h0 ≤ kernelNorm (cubeMeasure d) ⊤ h0 at hle
  rw [hdir.2.1] at hle
  refine ⟨lt_of_lt_of_le zero_lt_one hle, fun q => ?_⟩
  unfold normBound kernelNorm populationNorm
  rw [ENNReal.ofReal_toReal hdir.2.2.ne]
  exact eLpNorm_le_eLpNorm_of_exponent_le le_top hm

/-- For [amplitude s](hyp:s) and [direction h0](hyp:h0) in [the RKHS H](hyp:H)
on [the d-dimensional cube](hyp:d), the [confidence alternative](goal) has
propensity and control outcome regression one half, and treated outcome regression
one half plus s times h0. -/
noncomputable def confidencePair (s : ℝ) (h0 : H) : Candidate (Cube d) :=
  (fun _ => 1/2, fun a x => if a then 1/2+s*h0 x else 1/2)

/-- For [population exponent r](hyp:r), assume [c is positive](hyp:hc) and
[less than one quarter](hyp:hc1), [the outcome-regression radius is nonnegative](hyp:heg),
[the propensity radius is nonnegative](hyp:hem), and [the RKHS is separable with a
continuous kernel whose square-root diagonal has nonnegative supremum kappa](hyp:hk).
For [a direction h0](hyp:h0) with [r at least two, population L2 norm one, and
finite essential supremum](hyp:hdir), if [the amplitude is nonnegative](hyp:hs),
[amplitude times the direction's essential-supremum norm is at most the
outcome-regression radius](hyp:hsB), and [that radius is at most c divided by
two](hyp:hegc), then [the confidence alternative is represented by a member of
the local nuisance class around the constant-one-half reference](goal). -/
lemma confidence_local_alternative (r : ℝ≥0∞) (c eg em kappa s : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (hk : assumption_rkhs_setup H kappa) (h0 : H)
    (hdir : assumption_confidence_two_point_direction (cubeMeasure d) r h0)
    (hs : 0 ≤ s) (hsB : s*kernelNorm (cubeMeasure d) ⊤ h0 ≤ eg)
    (hegc : eg ≤ c/2) :
    ∃ z : local_set_2 r c eg em (constantPair (Cube d)),
      z.pair.1 = confidencePair s h0 := by
  have hm := (kernel_measurable_memLp H kappa hk h0 ⊤).1
  have hbounds := (confidence_direction_bounds r kappa hk h0 hdir).2
  have hscaled (q : ℝ≥0∞) : normBound (cubeMeasure d) q (fun x => s*h0 x) eg := by
    unfold normBound
    calc
      eLpNorm (fun x => s*h0 x) q (cubeMeasure d) =
          ENNReal.ofReal s * eLpNorm (fun x => h0 x) q (cubeMeasure d) := by
        simpa only [Pi.smul_def, smul_eq_mul, Real.enorm_eq_ofReal_abs,
          abs_of_nonneg hs] using eLpNorm_const_smul s (fun x => h0 x) q (cubeMeasure d)
      _ ≤ ENNReal.ofReal s * ENNReal.ofReal (kernelNorm (cubeMeasure d) ⊤ h0) := by
        gcongr
        exact hbounds q
      _ = ENNReal.ofReal (s*kernelNorm (cubeMeasure d) ⊤ h0) :=
        (ENNReal.ofReal_mul hs).symm
      _ ≤ ENNReal.ofReal eg := ENNReal.ofReal_le_ofReal hsB
  have habs : ∀ᵐ x ∂cubeMeasure d, |s*h0 x| ≤ eg := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => s*h0 x) (μ := cubeMeasure d)] with x hx
    apply (ENNReal.ofReal_le_ofReal_iff heg).mp
    rw [← Real.enorm_eq_ofReal_abs]
    exact hx.trans (hscaled ⊤)
  refine ⟨⟨⟨confidencePair s h0,
    lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hdir.1,
    hc, hc1, heg, hem, ?_, ?_, ?_, ?_, ?_⟩⟩, rfl⟩
  · constructor
    · fun_prop
    · intro a
      cases a <;> simp only [confidencePair, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  · intro a
    cases a
    · simp [confidencePair, constantPair, normBound]
    · simpa [confidencePair, constantPair] using hscaled r
  · simp [confidencePair, constantPair, normBound]
  · exact Filter.Eventually.of_forall (fun x => by
      change c ≤ 1/2 ∧ 1/2 ≤ 1-c
      constructor <;> linarith)
  · intro a
    cases a
    · exact Filter.Eventually.of_forall (fun x => by
        change c ≤ 1/2 ∧ 1/2 ≤ 1-c
        constructor <;> linarith)
    · filter_upwards [habs] with x hx
      change c ≤ 1/2+s*h0 x ∧ 1/2+s*h0 x ≤ 1-c
      constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]

/-- For [an RKHS direction h0](hyp:h0), [the CATE of the confidence alternative
with amplitude s equals the population L2 image of s times that direction](goal). -/
lemma confidence_target (s : ℝ) (h0 : H) :
    candidateTarget (confidencePair s h0) = kernelL2 (cubeMeasure d) (s • h0) := by
  have heq : (fun x => (confidencePair s h0).2 true x - (confidencePair s h0).2 false x) =
      (fun x => (s • h0) x) := by
    funext x
    simp [confidencePair, RKHS.coe_smul]
  unfold candidateTarget candidateTargetGeneral
  rw [heq]
  rfl

/-- For [population exponent r](hyp:r), assume [the RKHS is separable with a
continuous kernel whose square-root diagonal has nonnegative supremum kappa](hyp:hk).
For [a direction h0](hyp:h0) with [r at least two, population L2 norm one, and
finite essential supremum](hyp:hdir), and [nonnegative amplitude s](hyp:hs),
[the confidence alternative's CATE has population L2 norm exactly s](goal). -/
lemma confidence_target_norm (r : ℝ≥0∞) (kappa s : ℝ)
    (hk : assumption_rkhs_setup H kappa) (h0 : H)
    (hdir : assumption_confidence_two_point_direction (cubeMeasure d) r h0)
    (hs : 0 ≤ s) : ‖candidateTarget (confidencePair s h0)‖ = s := by
  obtain ⟨hmeas, hfinite⟩ := kernel_measurable_memLp H kappa hk h0 2
  have hm : MemLp (fun x => h0 x) 2 (cubeMeasure d) :=
    ⟨hmeas.aestronglyMeasurable, hfinite⟩
  have hnorm : ‖kernelL2 (cubeMeasure d) h0‖ = 1 := by
    rw [kernelL2, dif_pos hm, Lp.norm_toLp]
    exact hdir.2.1
  rw [confidence_target, (kernelL2_linear H kappa hk).map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hs, hnorm, mul_one]

/-- For [population exponent r](hyp:r), assume [the RKHS is separable with a
continuous kernel whose square-root diagonal has nonnegative supremum kappa](hyp:hk).
For [a direction h0](hyp:h0) with [r at least two, population L2 norm one, and
finite essential supremum](hyp:hdir), if [s is nonnegative](hyp:hs),
[s times the direction's essential-supremum norm is at most eg](hyp:hsB), and
[eg is at most R times that essential-supremum norm divided by the direction's
Hilbert norm](hyp:hcap), then [s times the direction has Hilbert norm at most R](goal). -/
lemma confidence_hilbert_radius (r : ℝ≥0∞) (R eg kappa s : ℝ)
    (hk : assumption_rkhs_setup H kappa) (h0 : H)
    (hdir : assumption_confidence_two_point_direction (cubeMeasure d) r h0)
    (hs : 0 ≤ s) (hsB : s*kernelNorm (cubeMeasure d) ⊤ h0 ≤ eg)
    (hcap : eg ≤ R*kernelNorm (cubeMeasure d) ⊤ h0/‖h0‖) : ‖s • h0‖ ≤ R := by
  have hB := (confidence_direction_bounds r kappa hk h0 hdir).1
  have hzero : h0 ≠ 0 := by
    intro heq
    have hunit := hdir.2.1
    simp [heq, kernelNorm, populationNorm] at hunit
  have hnorm := norm_pos_iff.mpr hzero
  have hcap' := (le_div_iff₀ hnorm).mp hcap
  have hscaled := mul_le_mul_of_nonneg_right hsB hnorm.le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  apply (mul_le_mul_iff_left₀ hB).mp
  nlinarith

/-- For [a measurable real-valued loss](hyp:hW), if [gamma is less than one](hyp:hg)
and [the probability that the loss is at least a is strictly greater than gamma](hyp:htail),
then [the nonnegative quantile at probability one minus gamma is at least the
nonnegative part of a](goal). -/
lemma nonnegativeQuantile_lower_of_strict_tail {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (W : X → ℝ) (hW : Measurable W)
    (gamma a : ℝ) (hg : gamma < 1)
    (htail : gamma < P.real {x | a ≤ W x}) :
    ENNReal.ofReal a ≤ nonnegativeQuantile P (1-gamma) W := by
  change (a : EReal).toENNReal ≤ (quantile P (1-gamma) W).toENNReal
  apply EReal.toENNReal_le_toENNReal
  apply le_sInf
  rintro _ ⟨t, ht, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  by_contra hlt
  have hta : t < a := lt_of_not_ge hlt
  have hm : MeasurableSet {x | a ≤ W x} := measurableSet_le measurable_const hW
  have hsub : {x | W x ≤ t} ⊆ {x | a ≤ W x}ᶜ := by
    intro x hx
    exact not_le.mpr (hx.trans_lt hta)
  have hmono := measureReal_mono hsub (measure_ne_top P _)
  rw [probReal_compl_eq_one_sub hm] at hmono
  have hlevel := ENNReal.toReal_mono (measure_ne_top P _) ht
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1-gamma)] at hlevel
  change 1-gamma ≤ P.real {x | W x ≤ t} at hlevel
  linarith

/-- [Metric projection onto any nonempty closed convex subset of population
L2 is measurable](goal). -/
@[fun_prop] lemma metricProjection_measurable (proj : MetricProjection (cubeMeasure d)) :
    Measurable (fun f : L2 (cubeMeasure d) => proj f) := by
  exact Causalean.Mathlib.Analysis.measurable_convexProj
    proj.1 proj.2.1 proj.2.2.1 proj.2.2.2

/-- In the local nuisance class with [population exponent r](hyp:r), if
[gamma is less than one](hyp:hg), [two members' projected CATEs are separated
by at least twice a](hyp:hsep), and [their n-observation laws have total
variation distance strictly less than one minus twice gamma](hyp:htv), then
[the local minimax quantile risk at tail probability gamma is at least the
nonnegative part of a](goal). -/
lemma local_minimax_two_point_quantile (n : ℕ) (gamma : ℝ)
    (r : ℝ≥0∞) (c eg em a : ℝ) (ref : Candidate (Cube d))
    (proj : MetricProjection (cubeMeasure d))
    (z0 z1 : local_set_2 r c eg em ref) (hg : gamma < 1)
    (hsep : 2*a ≤ dist (proj (candidateTarget z0.pair.1))
      (proj (candidateTarget z1.pair.1)))
    (htv : total_variation
      (sampleLaw (observationLaw (cubeMeasure d) z0.pair.1) n)
      (sampleLaw (observationLaw (cubeMeasure d) z1.pair.1) n) < 1-2*gamma) :
    ENNReal.ofReal a ≤ local_minimax_risk n gamma r c eg em ref proj := by
  let P0 := sampleLaw (observationLaw (cubeMeasure d) z0.pair.1) n
  let P1 := sampleLaw (observationLaw (cubeMeasure d) z1.pair.1) n
  letI := observationLaw_probability (cubeMeasure d) z0.pair.1 z0.pair.2.2.2.2.2.2.1
  letI := observationLaw_probability (cubeMeasure d) z1.pair.1 z1.pair.2.2.2.2.2.2.1
  haveI : IsProbabilityMeasure P0 := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin n => observationLaw (cubeMeasure d) z0.pair.1))
  haveI : IsProbabilityMeasure P1 := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin n => observationLaw (cubeMeasure d) z1.pair.1))
  apply le_iInf
  intro T
  have hT := T.2
  have hmeas : Measurable (fun s => proj (T.1 s)) := by fun_prop
  have htest := Causalean.Stat.half_one_sub_tvDist_le_max_error
    (P₀ := P0) (P₁ := P1) hmeas hsep
  have hstrict : gamma < max
      (P0.real {s | a ≤ dist (proj (T.1 s)) (proj (candidateTarget z0.pair.1))})
      (P1.real {s | a ≤ dist (proj (T.1 s)) (proj (candidateTarget z1.pair.1))}) := by
    change Causalean.Stat.tvDist P0 P1 < 1-2*gamma at htv
    linarith
  rcases lt_max_iff.mp hstrict with h0 | h1
  · apply le_iSup_of_le z0
    apply nonnegativeQuantile_lower_of_strict_tail _ _ (by fun_prop) _ _ hg
    simpa only [dist_eq_norm] using h0
  · apply le_iSup_of_le z1
    apply nonnegativeQuantile_lower_of_strict_tail _ _ (by fun_prop) _ _ hg
    simpa only [dist_eq_norm] using h1

/-- If [the RKHS is separable with a continuous kernel whose square-root
diagonal has nonnegative supremum kappa](hyp:hk), [R is positive](hyp:hR), and
[f has Hilbert norm at most R](hyp:hf), then [projection onto the population
L2 image of the Hilbert ball of radius R fixes the population L2 image of f](goal). -/
lemma ballProjection_kernelL2 (kappa R : ℝ) (hk : assumption_rkhs_setup H kappa)
    (hR : 0 < R) (f : H) (hf : ‖f‖ ≤ R) :
    ballProjection H kappa R hk hR (kernelL2 (cubeMeasure d) f) =
      kernelL2 (cubeMeasure d) f := by
  exact Causalean.Mathlib.Analysis.convexProj_eq_self _ _ _ _ _ ⟨f, hf, rfl⟩

/-- For [any RKHS direction h0](hyp:h0), [the confidence alternative with zero
amplitude equals the constant-one-half reference candidate](goal). -/
lemma confidencePair_zero (h0 : H) : confidencePair (0 : ℝ) h0 = constantPair (Cube d) := by
  ext a x <;> simp [confidencePair, constantPair]

/-- [The constant-one-half reference candidate has zero CATE in population L2](goal). -/
lemma confidence_reference_target : candidateTarget (constantPair (Cube d)) = 0 := by
  simp [candidateTarget, candidateTargetGeneral, constantPair]

/-- For [population exponent r](hyp:r), assume [the RKHS is separable with a
continuous kernel whose square-root diagonal has nonnegative supremum kappa](hyp:hk)
and [R is positive](hyp:hR). For [a direction h0](hyp:h0) with [r at least two,
population L2 norm one, and finite essential supremum](hyp:hdir), if [s is
nonnegative](hyp:hs), [s times the direction's essential-supremum norm is at most
eg](hyp:hsB), and [eg is at most R times that essential-supremum norm divided
by the direction's Hilbert norm](hyp:hcap), then [the distance between the
reference and alternative CATEs after projection onto the population L2 image
of the Hilbert ball of radius R is exactly s](goal). -/
lemma confidence_projected_separation (r : ℝ≥0∞) (R eg kappa s : ℝ)
    (hk : assumption_rkhs_setup H kappa) (hR : 0 < R) (h0 : H)
    (hdir : assumption_confidence_two_point_direction (cubeMeasure d) r h0)
    (hs : 0 ≤ s) (hsB : s*kernelNorm (cubeMeasure d) ⊤ h0 ≤ eg)
    (hcap : eg ≤ R*kernelNorm (cubeMeasure d) ⊤ h0/‖h0‖) :
    dist (ballProjection H kappa R hk hR (candidateTarget (constantPair (Cube d))))
      (ballProjection H kappa R hk hR (candidateTarget (confidencePair s h0))) = s := by
  have hzero : kernelL2 (cubeMeasure d) (0 : H) = 0 := by
    simp [kernelL2, RKHS.coe_zero]
  have hfix0 : ballProjection H kappa R hk hR (0 : L2 (cubeMeasure d)) = 0 := by
    rw [← hzero, ballProjection_kernelL2 _ _ hk hR _ (by simpa using hR.le)]
  have hfix1 : ballProjection H kappa R hk hR (candidateTarget (confidencePair s h0)) =
      candidateTarget (confidencePair s h0) := by
    rw [confidence_target]
    exact ballProjection_kernelL2 _ _ hk hR _
      (confidence_hilbert_radius r R eg kappa s hk h0 hdir hs hsB hcap)
  rw [confidence_reference_target, hfix0, hfix1, dist_zero_left]
  exact confidence_target_norm r kappa s hk h0 hdir hs

/-- For [population exponent r](hyp:r), assume [the RKHS is separable with a
continuous kernel whose square-root diagonal has nonnegative supremum kappa](hyp:hk).
For [a direction h0](hyp:h0) with [r at least two, population L2 norm one, and
finite essential supremum](hyp:hdir), [the population integral of the squared
direction is one](goal). -/
lemma confidence_direction_square_integral (r : ℝ≥0∞) (kappa : ℝ)
    (hk : assumption_rkhs_setup H kappa) (h0 : H)
    (hdir : assumption_confidence_two_point_direction (cubeMeasure d) r h0) :
    (∫ x, (h0 x)^2 ∂cubeMeasure d) = 1 := by
  obtain ⟨hmeas, hfinite⟩ := kernel_measurable_memLp H kappa hk h0 2
  have hm : MemLp (fun x => h0 x) 2 (cubeMeasure d) :=
    ⟨hmeas.aestronglyMeasurable, hfinite⟩
  have hnorm : ‖hm.toLp (fun x => h0 x)‖ = 1 := by
    rw [Lp.norm_toLp]
    exact hdir.2.1
  have hinner := real_inner_self_eq_norm_sq (hm.toLp (fun x => h0 x))
  rw [L2.inner_def, hnorm] at hinner
  have hi : (∫ x, (hm.toLp (fun x => h0 x) x)^2 ∂cubeMeasure d) =
      ∫ x, (h0 x)^2 ∂cubeMeasure d :=
    integral_congr_ae (hm.coeFn_toLp.fun_comp (fun t : ℝ => t^2))
  simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, one_pow, hi]
    using hinner

/-- For [population exponent r](hyp:r), assume [c is less than one quarter](hyp:hc1),
[eg is nonnegative](hyp:heg), and [the RKHS is separable with a continuous kernel
whose square-root diagonal has nonnegative supremum kappa](hyp:hk). For [a
direction h0](hyp:h0) with [r at least two, population L2 norm one, and finite
essential supremum](hyp:hdir), if [s is nonnegative](hyp:hs), [s times the
direction's essential-supremum norm is at most eg](hyp:hsB), and [eg is at most
c divided by two](hyp:hegc), then [the n-observation confidence alternative law
is absolutely continuous with respect to the reference sample law, has finite
KL divergence from it, and has KL divergence at most twice n times s squared](goal). -/
lemma confidence_pair_sample_kl (r : ℝ≥0∞) (c eg kappa s : ℝ)
    (hc1 : c < 1/4) (heg : 0 ≤ eg) (hk : assumption_rkhs_setup H kappa) (h0 : H)
    (hdir : assumption_confidence_two_point_direction (cubeMeasure d) r h0)
    (hs : 0 ≤ s) (hsB : s*kernelNorm (cubeMeasure d) ⊤ h0 ≤ eg)
    (hegc : eg ≤ c/2) (n : ℕ) :
    let P := sampleLaw (observationLaw (cubeMeasure d) (confidencePair s h0)) n
    let Q := sampleLaw (observationLaw (cubeMeasure d) (constantPair (Cube d))) n
    P ≪ Q ∧ InformationTheory.klDiv P Q ≠ ⊤ ∧
      (InformationTheory.klDiv P Q).toReal ≤ 2*(n : ℝ)*s^2 := by
  have hm := (kernel_measurable_memLp H kappa hk h0 ⊤).1
  have hbound : ∀ᵐ x ∂cubeMeasure d, |s*h0 x| ≤ 1/4 := by
    have hscaled : eLpNorm (fun x => s*h0 x) ⊤ (cubeMeasure d) ≤
        ENNReal.ofReal eg := by
      calc
        _ = ENNReal.ofReal s * eLpNorm (fun x => h0 x) ⊤ (cubeMeasure d) := by
          simpa only [Pi.smul_def, smul_eq_mul, Real.enorm_eq_ofReal_abs,
            abs_of_nonneg hs] using eLpNorm_const_smul s (fun x => h0 x) ⊤ (cubeMeasure d)
        _ ≤ ENNReal.ofReal s * ENNReal.ofReal (kernelNorm (cubeMeasure d) ⊤ h0) := by
          gcongr
          exact (confidence_direction_bounds r kappa hk h0 hdir).2 ⊤
        _ = ENNReal.ofReal (s*kernelNorm (cubeMeasure d) ⊤ h0) :=
          (ENNReal.ofReal_mul hs).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hsB
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => s*h0 x) (μ := cubeMeasure d)] with x hx
    have hle : |s*h0 x| ≤ eg := by
      apply (ENNReal.ofReal_le_ofReal_iff heg).mp
      rw [← Real.enorm_eq_ofReal_abs]
      exact hx.trans hscaled
    linarith
  have hint : (∫ x, (s*h0 x)^2 ∂cubeMeasure d) = s^2 := by
    simp_rw [mul_pow]
    rw [integral_const_mul, confidence_direction_square_integral r kappa hk h0 hdir, mul_one]
  simpa only [confidencePair, hint] using
    confidence_sample_kl (cubeMeasure d) (fun x => s*h0 x) (by fun_prop) hbound n

/-- Assume [the covariate dimension is at least one](hyp:hd), take [population
exponent r](hyp:r), and suppose [the target Hilbert radius R is positive](hyp:hR),
[c is positive](hyp:hc) and [less than one quarter](hyp:hc1), and [the RKHS is
separable with a continuous kernel whose square-root diagonal has nonnegative
supremum kappa](hyp:hk). For [a direction h0](hyp:h0) with [r at least two,
population L2 norm one, and finite essential supremum](hyp:hdir), assume
[at least one observation](hyp:hn), [positive tail probability gamma](hyp:hg)
[at most one sixteenth](hyp:hg1), [nonnegative propensity radius em](hyp:hem),
[nonnegative outcome-regression radius eg](hyp:heg), and [eg at most both c
divided by two and R times the direction's essential-supremum norm divided by
its Hilbert norm](hyp:hcap). Then [the local minimax quantile risk around the
constant-one-half reference, with projection onto the population L2 image of
the Hilbert ball of radius R, is at least one half the smaller of eg divided
by the direction's essential-supremum norm and the square root of the ratio
of log of the reciprocal of gamma to eight times the sample size](goal). -/
lemma confidence_two_point (hd : 1 ≤ d) (r : ℝ≥0∞) (R c kappa : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4) (hk : assumption_rkhs_setup H kappa)
    (h0 : H) (hdir : assumption_confidence_two_point_direction (cubeMeasure d) r h0)
    (n : ℕ) (hn : 1 ≤ n) (gamma eg em : ℝ) (hg : 0 < gamma) (hg1 : gamma ≤ 1/16)
    (hem : 0 ≤ em) (heg : 0 ≤ eg)
    (hcap : eg ≤ min (c/2) (R*kernelNorm (cubeMeasure d) ⊤ h0/‖h0‖)) :
    ENNReal.ofReal (1/2*min (eg/kernelNorm (cubeMeasure d) ⊤ h0)
      (Real.sqrt (Real.log (1/gamma)/(8*n)))) ≤
    local_minimax_risk n gamma r c eg em (constantPair (Cube d)) (ballProjection H kappa R hk hR) := by
  by_cases hzero : eg = 0
  · subst eg
    simp only [zero_div, min_eq_left (Real.sqrt_nonneg _), mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  · have hB := (confidence_direction_bounds r kappa hk h0 hdir).1
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (confidenceAmplitude_lower_bound n hn gamma eg _ hg hg1 heg hB)
      (by norm_num : (0 : ℝ) ≤ 1/2))).trans ?_
    let s := confidenceAmplitude n hn gamma eg _ hg hg1 heg hB
    have hs : 0 ≤ s := confidenceAmplitude_nonneg n hn gamma eg _ hg hg1 heg hB
    have hsB : s*kernelNorm (cubeMeasure d) ⊤ h0 ≤ eg :=
      confidenceAmplitude_radius n hn gamma eg _ hg hg1 heg hB
    obtain ⟨z1, hz1⟩ := confidence_local_alternative r c eg em kappa s
      hc hc1 heg hem hk h0 hdir hs hsB (hcap.trans (min_le_left _ _))
    obtain ⟨z0, hz0⟩ := confidence_local_alternative r c eg em kappa 0
      hc hc1 heg hem hk h0 hdir le_rfl (by simpa using heg)
      (hcap.trans (min_le_left _ _))
    rw [confidencePair_zero] at hz0
    apply local_minimax_two_point_quantile n gamma r c eg em (1/2*s)
      (constantPair (Cube d)) (ballProjection H kappa R hk hR) z0 z1 (by linarith)
    · rw [hz0, hz1, confidence_projected_separation r R eg kappa s hk hR h0 hdir
        hs hsB (hcap.trans (min_le_right _ _))]
      linarith
    · rw [hz0, hz1]
      obtain ⟨hac, hfin, hKL⟩ := confidence_pair_sample_kl r c eg kappa s hc1 heg
        hk h0 hdir hs hsB (hcap.trans (min_le_left _ _)) n
      have hm := (kernel_measurable_memLp H kappa hk h0 ⊤).1
      let : IsProbabilityMeasure (observationLaw (cubeMeasure d) (confidencePair s h0)) :=
        observationLaw_probability _ _ ⟨by fun_prop, fun a => by
          cases a <;> simp only [confidencePair, Bool.false_eq_true, if_false, if_true] <;>
            fun_prop⟩
      let : IsProbabilityMeasure (observationLaw (cubeMeasure d) (constantPair (Cube d))) :=
        observationLaw_probability _ _ ⟨by fun_prop, fun _ => by fun_prop⟩
      have : IsProbabilityMeasure
          (sampleLaw (observationLaw (cubeMeasure d) (confidencePair s h0)) n) :=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi
          (fun _ : Fin n => observationLaw (cubeMeasure d) (confidencePair s h0))))
      have : IsProbabilityMeasure
          (sampleLaw (observationLaw (cubeMeasure d) (constantPair (Cube d))) n) :=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi
          (fun _ : Fin n => observationLaw (cubeMeasure d) (constantPair (Cube d)))))
      have hbudget := hKL.trans
        (confidenceAmplitude_kl_budget n hn gamma eg _ hg hg1 heg hB)
      have hBH := confidence_bretagnolle_huber _ _ hac hfin
      have hstrict := confidence_bh_strict gamma _ _ hg hg1 hbudget hBH
      change Causalean.Stat.tvDist _ _ < 1-2*gamma
      rw [Causalean.Stat.tvDist_symm]
      exact hstrict
end Papers.CateLrNov22.Prior
