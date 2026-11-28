module
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions
public import Papers.CateLrNov22.Prior.Helpers.HypercubeProbability
public import Papers.CateLrNov22.Prior.Helpers.FlatHypercubeGeometry
public import Papers.CateLrNov22.Prior.Helpers.ConfidenceTwoPoint
public import Causalean.Stat.Minimax.Pinsker

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
/-- If [γ is less than one half](hyp:hg), [the KL constant CKL is positive](hyp:hC),
and [the upper Riesz constant CR is positive](hyp:hR), then [there is an ε strictly
above zero and at most one such that 2 CKL CR ε² ≤ ((1−2γ)/4)²](goal). -/
lemma packing_pinsker_scale (gamma CKL CR : ℝ) (hg : gamma < 1/2)
    (hC : 0 < CKL) (hR : 0 < CR) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
      2*CKL*CR*eps^2 ≤ ((1-2*gamma)/4)^2 := by
  let e := (1-2*gamma)/4
  have he : 0 < e := by dsimp [e]; linarith
  let q := Real.sqrt (2*CKL*CR)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2 = 2*CKL*CR := Real.sq_sqrt (by positivity)
  let eps := min 1 (e/(q+1))
  have heps : 0 < eps := lt_min zero_lt_one (div_pos he (by linarith))
  have hb : eps*(q+1) ≤ e :=
    (le_div_iff₀ (by linarith : 0 < q+1)).mp (min_le_right _ _)
  have hp : eps*q ≤ e := by nlinarith
  have hs := mul_self_le_mul_self (mul_nonneg heps.le hq) hp
  refine ⟨eps, heps, min_le_left _ _, ?_⟩
  have hh : (eps*q)^2 ≤ e^2 := by nlinarith only [hs]
  rw [mul_pow, hq2] at hh
  change 2*CKL*CR*eps^2 ≤ e^2
  nlinarith only [hh]

/-- If [γ is positive](hyp:hgamma) and [less than one half](hyp:hgamma1),
[the KL constant CKL is positive](hyp:hCKL), [the lower Riesz constant cR is positive](hyp:hcR),
and [the upper Riesz constant CR is positive](hyp:hCR), then [there is a positive
constant cΓ such that the minimax (1−γ)-quantile of population L² estimation error
is at least cΓ min(t/Γ, √(J/n)) whenever r ≥ 2, the radii R₀, c∞ and t are positive,
κ is nonnegative, n ≥ 1, all RKHS functions are measurable, the kernel diagonal
square root is bounded by κ, the observation laws on the constrained class are
probability measures, their n-sample KL divergences are bounded by CKL n times
squared population L² distance, and a nonempty flat family with positive constants
cR, CR, Γ and Λ satisfies JΛ ≤ n min(R₀, c∞/(1+κ))²](goal). -/
lemma localized_rkhs_packing (gamma CKL cR CR : ℝ) (hgamma : 0 < gamma) (hgamma1 : gamma < 1/2)
    (hCKL : 0 < CKL) (hcR : 0 < cR) (hCR : 0 < CR) :
    ∃ cGamma : ℝ, 0 < cGamma ∧
    ∀ (X H Z : Type*) [MeasurableSpace X] [MeasurableSpace Z]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
      (PX : Measure X) [IsProbabilityMeasure PX] (P : H → Measure Z)
      (r : ℝ≥0∞) (R0 cInfinity kappa t : ℝ) (n J : ℕ) (psi : Fin J → H) (Gamma Lambda : ℝ),
      2 ≤ r → 0 < R0 → 0 < cInfinity → 0 ≤ kappa → 0 < t → 1 ≤ n →
      (∀ f : H, Measurable (fun x => f x)) →
      (∀ x, Real.sqrt (StatLean.NonparametricStatistics.scalarKernel H x x) ≤ kappa) →
      (∀ f ∈ auxiliaryClass PX r R0 cInfinity t, IsProbabilityMeasure (P f)) →
      assumption_localized_rkhs_packing_kl PX r R0 cInfinity t CKL n P →
      assumption_localized_rkhs_packing_family PX r n J psi cR CR Gamma Lambda
        (min R0 (cInfinity/(1+kappa))) →
      ENNReal.ofReal (cGamma*min (t/Gamma) (Real.sqrt (J/(n : ℝ)))) ≤
        ⨅ T : {T : (Fin n → Z) → L2 PX // Measurable T},
          ⨆ f ∈ auxiliaryClass PX r R0 cInfinity t,
            nonnegativeQuantile (sampleLaw (P f) n) (1-gamma) (fun s => ‖T.1 s-kernelL2 PX f‖)  := by
  classical
  obtain ⟨eps, heps, heps1, hepsKL⟩ := packing_pinsker_scale gamma CKL CR hgamma1 hCKL hCR
  let ag := (1-2*gamma)/8
  have hag : 0 < ag := by dsimp [ag]; linarith
  let cGamma := eps * Real.sqrt (cR*ag)
  refine ⟨cGamma, mul_pos heps (Real.sqrt_pos.2 (mul_pos hcR hag)), ?_⟩
  intro X H Z _ _ _ _ _ _ PX _ P r R0 cInfinity kappa t n J psi Gamma Lambda
    hr hR hc hk0 ht hn hm hk hprob hKL hfamily
  obtain ⟨hJ, _, _, hG, hLambda, hflat, hbudget⟩ := hfamily
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hJ' : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  let a := eps * min (1/Real.sqrt n) (t/(Gamma*Real.sqrt J))
  obtain ⟨ha, han, hat, hscale⟩ :=
    packing_amplitude_bounds n J Gamma t eps hn' hJ' hG ht heps heps1
  change 0 < a at ha
  change a^2*(n : ℝ) ≤ eps^2 at han
  change a*(Gamma*Real.sqrt J) ≤ t at hat
  change a*Real.sqrt J = eps*min (t/Gamma) (Real.sqrt (J/(n : ℝ))) at hscale
  have ha1 : a^2*(n : ℝ) ≤ 1 := han.trans (by nlinarith [sq_nonneg eps])
  let f : (Fin J → Bool) → H := fun omega => a • ∑ j, sign (omega j) • psi j
  have hf (omega) : f omega ∈ auxiliaryClass PX r R0 cInfinity t :=
    packing_signed_mem PX kappa R0 cInfinity t hk0 hR hc hk psi r cR CR Gamma Lambda
      a ha.le ha1 hat hflat hbudget omega
  let Q := fun omega => sampleLaw (P (f omega)) n
  let target := fun omega => kernelL2 PX (f omega)
  letI (omega : Fin J → Bool) : IsProbabilityMeasure (P (f omega)) := hprob _ (hf omega)
  letI (omega : Fin J → Bool) : IsProbabilityMeasure (Q omega) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => P (f omega)))
  have hsep : assumption_hypercube_prob_separation target (2*a*Real.sqrt cR) := by
    refine ⟨by positivity, ?_⟩
    intro omega omega'
    have hb := (packing_signed_dist_sq PX kappa hm hk psi r cR CR Gamma Lambda a
      hflat omega omega').1
    have heq : (2*a*Real.sqrt cR*Real.sqrt (hamming omega omega'))^2 =
        4*cR*a^2*(hamming omega omega' : ℝ) := by
      simp only [mul_pow, Real.sq_sqrt hcR.le, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
    exact heq ▸ hb
  have hneighbor : assumption_hypercube_prob_neighbors Q gamma := by
    refine ⟨hJ, hgamma, hgamma1, ?_⟩
    intro omega omega' hham
    have hb := (packing_signed_dist_sq PX kappa hm hk psi r cR CR Gamma Lambda a
      hflat omega omega').2
    rw [hham, Nat.cast_one, mul_one] at hb
    have hkl := hKL.2 _ (hf omega) _ (hf omega')
    have hkl' : InformationTheory.klDiv (Q omega) (Q omega') ≤
        ENNReal.ofReal (4*CKL*CR*eps^2) := by
      apply hkl.trans
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg hCKL.le hn'.le)
      have hn'' := mul_le_mul_of_nonneg_left han (by positivity : 0 ≤ 4*CKL*CR)
      nlinarith only [hh, hn'']
    have hfin : InformationTheory.klDiv (Q omega) (Q omega') ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl'
    have hpinsker := Causalean.Stat.pinskerBound_of_ac_of_ne_top (Q omega) (Q omega')
      (InformationTheory.klDiv_ne_top_iff.mp hfin).1 hfin
    apply hpinsker.trans
    apply (Real.sqrt_le_iff).2
    refine ⟨by linarith, ?_⟩
    have hrkl := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ 4*CKL*CR*eps^2) hkl'
    nlinarith only [hrkl, hepsKL]
  have hcube := hypercube_prob Q target (2*a*Real.sqrt cR) gamma hsep hneighbor
    (fun omega omega' => ⟨inferInstance, inferInstance⟩)
  apply le_iInf
  intro T
  have htprob := hcube.2 T.1 T.2
  let pg := ((1-(1-2*gamma)/4)/2-ag)/(1-ag)
  have hpg : gamma < pg := hcube.1
  have htail : ENNReal.ofReal gamma < ⨆ omega, Q omega {s |
      (2*a*Real.sqrt cR)/2*Real.sqrt (ag*J) ≤ dist (T.1 s) (target omega)} := by
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < pg)).2 hpg |>.trans_le htprob
  obtain ⟨omega, homega⟩ := lt_iSup_iff.mp htail
  have hreal : gamma < (Q omega).real {s |
      (2*a*Real.sqrt cR)/2*Real.sqrt (ag*J) ≤ dist (T.1 s) (target omega)} := by
    exact (ENNReal.ofReal_lt_iff_lt_toReal hgamma.le (measure_ne_top _ _)).mp homega
  have hq := nonnegativeQuantile_lower_of_strict_tail (Q omega)
    (fun s => ‖T.1 s-target omega‖) (by
      first | fun_prop | exact (T.2.sub_const _).norm) gamma
    ((2*a*Real.sqrt cR)/2*Real.sqrt (ag*J)) (by linarith) (by
      simpa only [dist_eq_norm] using hreal)
  have hthreshold : (2*a*Real.sqrt cR)/2*Real.sqrt (ag*J) =
      cGamma*min (t/Gamma) (Real.sqrt (J/(n : ℝ))) := by
    change (2*a*Real.sqrt cR)/2*Real.sqrt (ag*J) =
      (eps*Real.sqrt (cR*ag))*min (t/Gamma) (Real.sqrt (J/(n : ℝ)))
    rw [Real.sqrt_mul hag.le, Real.sqrt_mul hcR.le]
    calc
      _ = Real.sqrt cR * Real.sqrt ag * (a*Real.sqrt J) := by ring
      _ = _ := by rw [hscale]; ring
  apply le_trans _ (le_iSup_of_le (f omega) (le_iSup_of_le (hf omega) hq))
  exact le_of_eq (congrArg ENNReal.ofReal hthreshold.symm)
end Papers.CateLrNov22.Prior
