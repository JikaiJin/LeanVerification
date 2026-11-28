module
public import Papers.CateLrNov22.Prior.T2
public import Papers.CateLrNov22.Prior.T3
public import Papers.CateLrNov22.Prior.Helpers.GaussianLogScale
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

open Filter Set


/-- If [r is positive](hyp:hr), [r is at most s](hyp:hrs), and
[the reference nuisance pair is measurable](hyp:href), then [the local minimax risk
under population Ls nuisance bounds is at most that under Lr bounds, for the same
sample size, confidence level, radii, overlap level, reference pair, and projection](goal). -/
lemma local_minimax_risk_antitone_exponent {d : ℕ} (n : ℕ) (gamma : ℝ)
    {r s : ℝ≥0∞} (hr : 0 < r) (hrs : r ≤ s) (c eg em : ℝ)
    (ref : Candidate (Cube d)) (href : measurablePair ref)
    (proj : MetricProjection (cubeMeasure d)) :
    local_minimax_risk n gamma s c eg em ref proj ≤
      local_minimax_risk n gamma r c eg em ref proj := by
  apply iInf_mono
  intro T
  apply iSup_le
  intro z
  rcases z with ⟨⟨z, hs, hc, hc1, heg, hem, hz, hg, hm, hpm, hpg⟩⟩
  have hgr : ∀ a, normBound (cubeMeasure d) r (fun x => z.2 a x-ref.2 a x) eg := by
    intro a
    exact (eLpNorm_le_eLpNorm_of_exponent_le hrs
      ((hz.2 a).sub (href.2 a)).aestronglyMeasurable).trans (hg a)
  have hmr : normBound (cubeMeasure d) r (fun x => z.1 x-ref.1 x) em :=
    (eLpNorm_le_eLpNorm_of_exponent_le hrs
      (hz.1.sub href.1).aestronglyMeasurable).trans hm
  exact le_iSup_of_le (⟨⟨z,hr,hc,hc1,heg,hem,hz,hgr,hmr,hpm,hpg⟩⟩ :
    local_set_2 r c eg em ref) le_rfl

/-- If [a is strictly less than two](hyp:ha), then [the a-th power of a positive
radius divided by its square tends to positive infinity as the radius decreases to zero](goal). -/
lemma squared_radius_rpow_tendsto {a : ℝ} (ha : a < 2) :
    Tendsto (fun eps : ℝ => eps^(-2 : ℤ)*eps^a) (𝓝[>] 0) atTop := by
  apply (tendsto_rpow_neg_nhdsGT_zero (show a-2 < 0 by linarith)).congr'
  filter_upwards [self_mem_nhdsWithin] with eps he
  have he : 0 < eps := he
  rw [← Real.rpow_intCast, ← Real.rpow_add he]
  congr 1
  norm_num
  ring

/-- [The Gaussian scale, one plus log(e + t) divided by log(e + log(e + t)),
tends to positive infinity as t tends to positive infinity](goal). -/
lemma gauss_scale_tendsto_atTop : Tendsto gauss_scale atTop atTop := by
  obtain ⟨U, hU, hs⟩ := GaussianLogScale.exists_log_sq_threshold
  have hu : Tendsto (fun t : ℝ => Real.log (Real.exp 1+t)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (Real.exp 1) tendsto_id)
  have hlower : Tendsto (fun t : ℝ =>
      Real.log (Real.exp 1+t)^(1/2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hu
  apply tendsto_atTop_mono' _ ?_ hlower
  filter_upwards [eventually_ge_atTop 0, hu.eventually (eventually_ge_atTop U)] with t ht htu
  let u := Real.log (Real.exp 1+t)
  let L := Real.log (Real.exp 1+u)
  have hu0 : 0 ≤ u := (GaussianLogScale.one_le_log_input ht).trans' zero_le_one
  have hL : 0 < L := GaussianLogScale.denominator_pos ht
  have hsq : L^2 ≤ u := hs u htu
  have hsqrt := Real.sq_sqrt hu0
  have hsqrt0 := Real.sqrt_nonneg u
  have hLs : L ≤ Real.sqrt u := by nlinarith
  have hm := GaussianLogScale.ell_mul_denominator ht
  change gauss_scale t*L = L+u at hm
  rw [← Real.sqrt_eq_rpow]
  change Real.sqrt u ≤ gauss_scale t
  nlinarith [mul_nonneg hsqrt0 (sub_nonneg.mpr hLs)]

/-- If [r is at least two](hyp:hr) and [strictly less than four](hyp:hr4), then
[its truncated exponent is positive and strictly less than four, and four divided
by that exponent minus one is positive](goal). -/
lemma ell4_exponent_parameters {r : ℝ≥0∞} (hr : 2 ≤ r) (hr4 : r < 4) :
    0 < truncatedExponent r ∧ truncatedExponent r < 4 ∧
      0 < 4/truncatedExponent r-1 := by
  have ht : r ≠ ⊤ := ne_of_lt (hr4.trans (by norm_num))
  have hlo : (2 : ℝ) ≤ r.toReal := by simpa using ENNReal.toReal_mono ht hr
  have hhi : r.toReal < 4 := by
    simpa using (ENNReal.toReal_lt_toReal ht (by norm_num)).2 hr4
  have heq : truncatedExponent r = r.toReal := by
    simp [truncatedExponent, ht, min_eq_left hhi.le]
  rw [heq]
  refine ⟨by linarith, hhi, ?_⟩
  have hdiv : 1 < 4/r.toReal := (lt_div_iff₀ (by linarith)).2 (by linarith)
  linarith

/-- If [f tends to positive infinity along a filter](hyp:hf) and
[g tends to positive infinity along the same filter](hyp:hg), then
[their pointwise minimum tends to positive infinity along that filter](goal). -/
lemma ell4_min_tendsto_atTop {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun x => min (f x) (g x)) l atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hf.eventually_ge_atTop b, hg.eventually_ge_atTop b] with x hx hy
  exact le_min hx hy

/-- If [r is at least two](hyp:hr) and [less than four](hyp:hr4),
[the RKHS radius is positive](hyp:hR), and [the polynomial spectral exponent is
positive](hyp:hp), then [the polynomial nuisance scale at two equal positive radii,
divided by their common squared radius, tends to positive infinity as that radius decreases to zero](goal). -/
lemma polynomial_squared_radius_tendsto {r : ℝ≥0∞} (hr : 2 ≤ r) (hr4 : r < 4)
    {R p : ℝ} (hR : 0 < R) (hp : 0 < p) :
    Tendsto (fun eps : ℝ => eps^(-2 : ℤ)*polynomialNuisance r eps eps R p)
      (𝓝[>] 0) atTop := by
  obtain ⟨hbr, hbr4, ha⟩ := ell4_exponent_parameters hr hr4
  let a := 4/truncatedExponent r-1
  let b := 1/(1+p*a)
  have hb : b < 1 := by
    dsimp [b]
    exact (div_lt_one (by positivity)).2 (by nlinarith)
  have hB : 0 < R^(p*a/(1+p*a)) := Real.rpow_pos_of_pos hR _
  have hfirst := squared_radius_rpow_tendsto (show truncatedExponent r/2 < 2 by linarith)
  have hsecond := (squared_radius_rpow_tendsto (show 2*b < 2 by linarith)).const_mul_atTop hB
  apply (ell4_min_tendsto_atTop hfirst hsecond).congr'
  filter_upwards [self_mem_nhdsWithin] with eps he
  have he : 0 < eps := he
  have hq : eps*eps ≠ 0 := mul_ne_zero he.ne' he.ne'
  simp only [polynomialNuisance, lr_scales, hq, if_false, min_self, max_self]
  have hcap : eps*eps^(truncatedExponent r/2-1) = eps^(truncatedExponent r/2) := by
    calc
      eps*eps^(truncatedExponent r/2-1) = eps^(1 : ℝ)*eps^(truncatedExponent r/2-1) := by
        rw [Real.rpow_one]
      _ = eps^(truncatedExponent r/2) := by
        rw [← Real.rpow_add he]
        congr 1
        ring
  rw [hcap, mul_min_of_nonneg _ _ (by positivity)]
  congr 1
  change R^(p*a/(1+p*a))*(eps^(-2 : ℤ)*eps^(2*b)) =
    eps^(-2 : ℤ)*(R^(p*a/(1+p*a))*(eps*eps)^b)
  have hpow : (eps*eps)^b = eps^(2*b) := by
    rw [Real.mul_rpow he.le he.le, ← Real.rpow_add he]
    congr 1
    ring
  rw [hpow]
  ring

/-- If [r is at least two](hyp:hr) and [less than four](hyp:hr4),
[the RKHS radius is positive](hyp:hR), and [the dimension is positive](hyp:hd), then
[the Gaussian nuisance scale at equal positive radii, divided by their common squared
radius, tends to positive infinity as that radius decreases to zero](goal). -/
lemma gaussian_squared_radius_tendsto {r : ℝ≥0∞} (hr : 2 ≤ r) (hr4 : r < 4)
    {R : ℝ} (hR : 0 < R) (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun eps : ℝ => eps^(-2 : ℤ)*gaussianNuisance r eps eps R d)
      (𝓝[>] 0) atTop := by
  obtain ⟨hbr, hbr4, ha⟩ := ell4_exponent_parameters hr hr4
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hin : Tendsto (fun eps : ℝ => R/(eps*eps)) (𝓝[>] 0) atTop := by
    have h := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-2 : ℝ) < 0)).const_mul_atTop hR
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with eps he
    have he : 0 < eps := he
    simp [div_eq_mul_inv, pow_two]
  have hsecond := (tendsto_rpow_atTop (mul_pos hdpos ha)).comp
    (gauss_scale_tendsto_atTop.comp hin)
  have hfirst := squared_radius_rpow_tendsto (show truncatedExponent r/2 < 2 by linarith)
  apply (ell4_min_tendsto_atTop hfirst hsecond).congr'
  filter_upwards [self_mem_nhdsWithin] with eps he
  have he : 0 < eps := he
  have hq : eps*eps ≠ 0 := mul_ne_zero he.ne' he.ne'
  simp only [gaussianNuisance, lr_scales, hq, if_false, min_self, max_self]
  have hcap : eps*eps^(truncatedExponent r/2-1) = eps^(truncatedExponent r/2) := by
    calc
      eps*eps^(truncatedExponent r/2-1) = eps^(1 : ℝ)*eps^(truncatedExponent r/2-1) := by
        rw [Real.rpow_one]
      _ = eps^(truncatedExponent r/2) := by
        rw [← Real.rpow_add he]
        congr 1
        ring
  rw [hcap, mul_min_of_nonneg _ _ (by positivity)]
  congr 1
  simp [zpow_neg, pow_two, he.ne', mul_assoc]

/-- In [positive dimension](hyp:hd), for [a population norm exponent r](hyp:r)
[at least two](hyp:hr) and [less than four](hyp:hr4), assume [a positive RKHS radius](hyp:hR),
[the separable continuous-kernel RKHS setup with bounded kernel diagonal](hyp:hk),
[a positive overlap level](hyp:hc) [below one quarter](hyp:hc1),
[a positive confidence error](hyp:hg) [below one half](hyp:hg1), and
[a sample size of at least one](hyp:hn). If [either polynomial localized packets
with admissible spectral exponent or the Gaussian kernel assumptions hold](hyp:hcase),
then [the local minimax risk around the constant reference pair, divided by the
common squared nuisance radius, tends to infinity as that positive radius decreases to zero](goal). -/
lemma ell4_risk_tendsto_two_four {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Cube d) ℝ]
    (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) (hr4 : r < 4)
    (R kappa c gamma p sigma : ℝ) (hR : 0 < R)
    (hk : assumption_rkhs_setup H kappa)
    (hc : 0 < c) (hc1 : c < 1 / 4) (hg : 0 < gamma) (hg1 : gamma < 1 / 2)
    (n : ℕ) (hn : 1 ≤ n)
    (hcase : (assumption_localized_packet_setting p ∧
      assumption_localized_packet (cubeMeasure d) H p) ∨
      assumption_lr_minimax_gaussian_case d sigma (H := H)) :
    Tendsto (fun eps : ℝ => ENNReal.ofReal (eps^(-2 : ℤ))*
      local_minimax_risk n gamma r c eps eps (constantPair (Cube d))
        (ballProjection H kappa R hk hR)) (𝓝[>] 0) (𝓝 ⊤) := by
  have htransfer (sc : Scales)
      (hsc : (assumption_localized_packet_setting p ∧
        assumption_localized_packet (cubeMeasure d) H p ∧ sc = polynomialScales r R p) ∨
        (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧
          sc = gaussianScales r R d))
      (hlim : Tendsto (fun eps : ℝ => eps^(-2 : ℤ)*sc.2 eps eps) (𝓝[>] 0) atTop) :
      Tendsto (fun eps : ℝ => ENNReal.ofReal (eps^(-2 : ℤ))*
        local_minimax_risk n gamma r c eps eps (constantPair (Cube d))
          (ballProjection H kappa R hk hR)) (𝓝[>] 0) (𝓝 ⊤) := by
    obtain ⟨cr, eps0, hcr, heps0, hbound⟩ :=
      lr_rkhs_lower hd r hr R c gamma kappa p sigma hR hc hc1 hg hg1 hk sc hsc
    have hlim' := ENNReal.tendsto_ofReal_nhds_top.2 (hlim.const_mul_atTop hcr)
    apply tendsto_nhds_top_mono hlim'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds heps0)] with eps he he0
    have he : 0 < eps := he
    have he0 : eps ≤ eps0 := le_of_lt he0
    have hrewrite : ENNReal.ofReal (cr*(eps^(-2 : ℤ)*sc.2 eps eps)) =
        ENNReal.ofReal (eps^(-2 : ℤ))*ENNReal.ofReal (cr*sc.2 eps eps) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ eps^(-2 : ℤ))]
      congr 1
      ring
    rw [hrewrite]
    exact mul_le_mul' le_rfl (hbound n hn eps eps he he0 he he0)
  rcases hcase with hp | hgauss
  · exact htransfer (polynomialScales r R p) (Or.inl ⟨hp.1,hp.2,rfl⟩)
      (polynomial_squared_radius_tendsto hr hr4 hR hp.1.1)
  · exact htransfer (gaussianScales r R d) (Or.inr ⟨hgauss,rfl⟩)
      (gaussian_squared_radius_tendsto hr hr4 hR d hd)


/-- For [a population norm exponent r](hyp:r) [at least four](hyp:hr), if
[the sampling and nuisance scales are exactly the polynomial scales under capacity
and sup-norm interpolation, or exactly the Gaussian scales under the Gaussian
kernel assumptions](hyp:hcase), then [replacing the nuisance scale by the product
of the two radii leaves the entire scale pair unchanged](goal). -/
lemma productScales_eq_canonical (r : ℝ≥0∞) (hr : 4 ≤ r)
    (R p CLambda CInfinity sigma : ℝ) (data : (ℕ → ℝ) × (ℕ → H)) (sc : Scales)
    (hcase : canonicalUpperCase data r R p CLambda CInfinity sigma sc) :
    (sc.1, fun eg em => eg*em) = sc := by
  rcases hcase with ⟨hcap, hi, rfl⟩ | ⟨hgauss, rfl⟩
  · refine Prod.ext (by rfl) ?_
    funext eg em
    exact (polynomialNuisance_of_four_le r hr eg em R p).symm
  · refine Prod.ext (by rfl) ?_
    funext eg em
    exact (gaussianNuisance_of_four_le r hr eg em R d).symm

/-- In [positive dimension](hyp:hd), assume [a positive RKHS radius](hyp:hR),
[the separable continuous-kernel RKHS setup with bounded kernel diagonal](hyp:hk),
[a positive overlap level](hyp:hc) [below one quarter](hyp:hc1), and
[a positive confidence error](hyp:hg) [below one half](hyp:hg1). Then [for every
population norm exponent from one up to but excluding four, under the corresponding
polynomial or Gaussian lower-bound assumptions, the local minimax risk divided by
the common squared nuisance radius diverges as the radius decreases to zero; for
every exponent at least four, the polynomial or Gaussian upper-bound assumptions
give the doubly robust RKHS probability bound with the product of nuisance radii
as the nuisance scale](goal). -/
theorem l4_weakest (hd : 1 ≤ d) (R kappa c gamma : ℝ) (hR : 0 < R)
    (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data}) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (p sigma CLambda CInfinity : ℝ) :
    (∀ r : ℝ≥0∞, 1 ≤ r → r < 4 →
      ∀ n : ℕ, 1 ≤ n →
      rkhsLowerScope (H := H) (if r < 2 then 2 else r) R c gamma kappa p sigma n →
      Filter.Tendsto (fun eps : ℝ => ENNReal.ofReal (eps^(-2 : ℤ)) *
        local_minimax_risk n gamma r c eps eps (constantPair (Cube d)) (ballProjection H kappa R hk hR))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ⊤)) ∧
    (∀ r : ℝ≥0∞, 4 ≤ r → ∀ co MY : ℝ, ∀ L : ℕ, 1 ≤ L → ∀ sc : Scales,
      assumption_pin_1 (mercer_system (cubeMeasure d) eigen) r R p CLambda CInfinity sigma sc →
      upperGuarantee r R kappa co MY hR L hk (sc.1,fun eg em => eg*em)) := by
  constructor
  · intro r hr hr4 n hn hscope
    by_cases hr2 : r < 2
    · simp only [if_pos hr2] at hscope
      rcases hscope with ⟨-, -, -, -, -, -, -, -, -, hcase⟩
      have hlimit := ell4_risk_tendsto_two_four hd 2 le_rfl (by norm_num)
        R kappa c gamma p sigma hR hk hc hc1 hg hg1 n hn hcase
      apply tendsto_nhds_top_mono' hlimit
      intro eps
      exact mul_le_mul' le_rfl (local_minimax_risk_antitone_exponent n gamma
        (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1) hr) hr2.le c eps eps
        (constantPair (Cube d)) (by constructor <;> fun_prop)
        (ballProjection H kappa R hk hR))
    · simp only [if_neg hr2] at hscope
      rcases hscope with ⟨-, -, -, -, -, -, -, -, -, hcase⟩
      exact ell4_risk_tendsto_two_four hd r (le_of_not_gt hr2) hr4
        R kappa c gamma p sigma hR hk hc hc1 hg hg1 n hn hcase
  · intro r hr co MY L hL sc hcase
    have hr2 : (2 : ℝ≥0∞) ≤ r := (by norm_num : (2 : ℝ≥0∞) ≤ 4).trans hr
    have heq : scaleAgreement (sc.1, fun eg em => eg*em) sc := by
      refine ⟨rfl, ?_⟩
      intro eg em heg hem
      rcases hcase with ⟨hcap, hi, hs⟩ | ⟨hgauss, hs⟩
      · rw [hs.2 eg em heg hem]
        simpa only using congrArg (fun scales : Scales => scales.2 eg em)
          (productScales_eq_canonical r hr R p CLambda CInfinity sigma
            (mercer_system (cubeMeasure d) eigen) _ (Or.inl ⟨hcap,hi,rfl⟩))
      · rw [hs.2 eg em heg hem]
        simpa only using congrArg (fun scales : Scales => scales.2 eg em)
          (productScales_eq_canonical r hr R p CLambda CInfinity sigma
            (mercer_system (cubeMeasure d) eigen) _ (Or.inr ⟨hgauss,rfl⟩))
    apply upperGuarantee_of_scaleAgreement r R kappa co MY hR L hk heq
    exact lr_rkhs_upper hd r hr2 R kappa co MY hR L hL hk eigen
      p CLambda CInfinity sigma sc hcase

end
end Papers.CateLrNov22.Prior
