module
public import Papers.CateLrNov22.Prior.Helpers.SamplingDivergence

/-! Sampling-family lower bounds transferred to the actual local CATE experiment. -/

public section

set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- Under [the RKHS setup assumptions with the specified kernel bound](hyp:hk),
[the population integral of the square of an RKHS function equals the square of its
population L2 norm](goal). -/
lemma sampling_kernel_square_integral (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (f : H) : (∫ x, (f x)^2 ∂cubeMeasure d) = kernelNorm (cubeMeasure d) 2 f ^ 2 := by
  have hm := packing_kernel_memLp (cubeMeasure d) kappa
    (fun f => (kernel_measurable_memLp H kappa hk f 2).1) hk.2.2.2.1 f
  have hi := real_inner_self_eq_norm_sq (hm.toLp (fun x => f x))
  rw [L2.inner_def, Lp.norm_toLp] at hi
  have heq : (∫ x, (hm.toLp (fun x => f x) x)^2 ∂cubeMeasure d) =
      ∫ x, (f x)^2 ∂cubeMeasure d :=
    integral_congr_ae (hm.coeFn_toLp.fun_comp (fun t : ℝ => t^2))
  simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, heq,
    kernelNorm, populationNorm] using hi

/-- For [a population norm exponent r](hyp:r), suppose [the norm exponent is at least two](hyp:hr), [the response nuisance radius
is nonnegative](hyp:heg), [the RKHS satisfies the setup assumptions with the specified
kernel bound](hyp:hk), [the reference candidate is measurable](hyp:href), and [its propensity
score and response probabilities satisfy the reference margin bounds](hyp:hmarg).
Then [the inverse of the margin times one minus the margin is positive, and for any two
perturbations with RKHS norm at most half the RKHS radius, population norm at most the
response nuisance radius, and essential supremum norm at most half the margin, the KL
divergence between their sample laws is at most sample size times their squared population
L2 distance divided by the margin times one minus the margin](goal). -/
lemma samplingPair_packing_kl (r : ℝ≥0∞) (hr : 2 ≤ r)
    (c eg rhoH kappa : ℝ) (heg : 0 ≤ eg) (hk : assumption_rkhs_setup H kappa)
    (ref : Candidate (Cube d)) (href : measurablePair ref)
    (hmarg : assumption_estimator_bounded (cubeMeasure d) c ref) (n : ℕ) :
    assumption_localized_rkhs_packing_kl (cubeMeasure d) r (rhoH/2) (c/2) eg
      (1/(c*(1-c))) n (fun f : H => observationLaw (cubeMeasure d) (samplingPair ref f)) := by
  have hc1 : 0 < 1-c := by linarith [hmarg.2.1]
  have hc := hmarg.1
  refine ⟨by positivity, ?_⟩
  intro f hf g hg
  obtain ⟨zf, hzf⟩ := samplingPair_local r hr c eg 0 rhoH kappa heg le_rfl hk ref href hmarg f hf
  obtain ⟨zg, hzg⟩ := samplingPair_local r hr c eg 0 rhoH kappa heg le_rfl hk ref href hmarg g hg
  have hfm := zf.pair.2.2.2.2.2.2.1
  have hgm := zg.pair.2.2.2.2.2.2.1
  have hfc := zf.pair.2.2.2.2.2.2.2.2.2.2 true
  have hgc := zg.pair.2.2.2.2.2.2.2.2.2.2 true
  have hem : ∀ᵐ x ∂cubeMeasure d, ref.1 x ∈ Set.Icc c (1-c) := by
    filter_upwards [hmarg.2.2.1] with x hx
    constructor <;> linarith [hmarg.1]
  have hcontrol : ∀ᵐ x ∂cubeMeasure d, ref.2 false x ∈ Set.Icc c (1-c) := by
    filter_upwards [hmarg.2.2.2 false] with x hx
    constructor <;> linarith [hmarg.1]
  have htrue := href.2 true
  have hmf := (kernel_measurable_memLp H kappa hk f 2).1
  have hmg := (kernel_measurable_memLp H kappa hk g 2).1
  have hKL := sampling_treated_sample_kl (cubeMeasure d) c hmarg.1 (by linarith [hmarg.2.1])
    ref.1 (ref.2 false) (fun x => ref.2 true x+f x) (fun x => ref.2 true x+g x)
    href.1 (href.2 false) (by fun_prop) (by fun_prop) hem hcontrol
    (by simpa only [hzf, samplingPair, if_true, Set.mem_Icc] using hfc)
    (by simpa only [hzg, samplingPair, if_true, Set.mem_Icc] using hgc) n
  have hpair (f : H) :
      (ref.1, fun a x => if a then ref.2 true x+f x else ref.2 false x) = samplingPair ref f := by
    congr 1
    funext a x
    cases a <;> simp [samplingPair]
  have hs : (∫ x, ((ref.2 true x+f x)-(ref.2 true x+g x))^2 ∂cubeMeasure d) =
      kernelNorm (cubeMeasure d) 2 (f-g)^2 := by
    rw [← sampling_kernel_square_integral kappa hk (f-g)]
    congr 1
    funext x
    simp only [RKHS.coe_sub]
    dsimp
    ring
  dsimp only at hKL
  rw [hpair f, hpair g, hs] at hKL
  apply (ENNReal.le_ofReal_iff_toReal_le hKL.2.1 (by positivity)).2
  exact hKL.2.2.trans_eq (by ring)

/-- For [a population norm exponent r](hyp:r), suppose [the norm exponent is at least two](hyp:hr), [the projection radius is positive](hyp:hR),
[the margin is positive and less than one quarter](hyp:hc,hc1), [the error probability is
positive and less than one half](hyp:hg,hg1), [the RKHS satisfies the setup assumptions with
the specified kernel bound](hyp:hk), and [both packing comparison constants are positive](hyp:hcR,hCR).
Then [there exists a positive constant giving the following uniform lower bound: for any
positive interior radius, measurable reference candidate satisfying the margin and projection
nondegeneracy assumptions, positive sample size and response nuisance radius, nonnegative
propensity nuisance radius, and localized packing family at the minimum of half the interior
radius and half the margin divided by one plus the kernel bound, the projected local minimax
risk is at least that constant times the minimum of the response nuisance radius divided by
the packing norm constant and the square root of packing dimension over sample size](goal). -/
lemma sampling_lower_from_family (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R c gamma kappa cR CR : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (hk : assumption_rkhs_setup H kappa)
    (hcR : 0 < cR) (hCR : 0 < CR) :
    ∃ cg : ℝ, 0 < cg ∧ ∀ rhoH : ℝ, 0 < rhoH →
      ∀ (ref : Candidate (Cube d)), measurablePair ref →
      assumption_estimator_bounded (cubeMeasure d) c ref →
      assumption_projection_nondegenerate (H := H) (cubeMeasure d) R rhoH ref.2 →
      ∀ n : ℕ, 1 ≤ n → ∀ eg em : ℝ, 0 < eg → 0 ≤ em →
      ∀ (J : ℕ) (psi : Fin J → H) (Gamma Lambda : ℝ),
        assumption_localized_rkhs_packing_family (cubeMeasure d) r n J psi cR CR Gamma Lambda
          (min (rhoH/2) ((c/2)/(1+kappa))) →
        ENNReal.ofReal (cg*min (eg/Gamma) (Real.sqrt (J/(n : ℝ)))) ≤
          local_minimax_risk n gamma r c eg em ref (ballProjection H kappa R hk hR) := by
  have hCKL : 0 < 1/(c*(1-c)) := by
    have : 0 < 1-c := by linarith
    positivity
  obtain ⟨cg, hcg, hp⟩ := localized_rkhs_packing gamma (1/(c*(1-c))) cR CR
    hg hg1 hCKL hcR hCR
  refine ⟨cg, hcg, ?_⟩
  intro rhoH hrho ref href hmarg hproj n hn eg em heg hem J psi Gamma Lambda hfamily
  obtain ⟨_, _, h, heq, hh⟩ := hproj
  have hb := hp (Cube d) H (Observation (Cube d)) (cubeMeasure d)
    (fun f : H => observationLaw (cubeMeasure d) (samplingPair ref f)) r (rhoH/2) (c/2)
    kappa eg n J psi Gamma Lambda hr (by linarith) (by linarith) hk.2.2.1 heg hn
    (fun f => (kernel_measurable_memLp H kappa hk f 2).1) hk.2.2.2.1
    (fun f hf => observationLaw_probability _ _
      (samplingPair_measurable ref href f (kernel_measurable_memLp H kappa hk f 2).1))
    (samplingPair_packing_kl r hr c eg rhoH kappa heg.le hk ref href hmarg n) hfamily
  exact hb.trans (sampling_minimax_transfer r hr R rhoH c eg em gamma kappa hR hrho.le
    heg.le hem hk ref href hmarg h heq hh n)

end
end Papers.CateLrNov22.Prior
