module
public import Papers.CateLrNov22.Prior.Helpers.Features
public import Papers.CateLrNov22.Prior.Helpers.ObservationBias

/-! Actual Lr-feasible factors for the BLP population bias, including infinity. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- If [co is positive](hyp:hco) and [m is at least co](hyp:hm),
[the absolute value of e divided by m is at most the absolute value of e divided by co](goal). -/
lemma blp_bias_norm_div_le (e m co : ℝ) (hco : 0 < co) (hm : co ≤ m) : ‖e/m‖ ≤ (1/co)*‖e‖ := by
  have hi := one_div_le_one_div_of_le hco hm
  calc
    _ = ‖e‖*(1/m) := by rw [norm_div,Real.norm_of_nonneg (hco.trans_le hm).le];ring
    _ ≤ ‖e‖*(1/co) := mul_le_mul_of_nonneg_left hi (norm_nonneg e)
    _ = _ := mul_comm _ _
/-- For [a nonnegative, possibly infinite exponent p](hyp:p), if [co is positive](hyp:hco) and [the denominator is at least co everywhere](hyp:hm),
[the Lp seminorm of the divided error is at most the error's Lp seminorm times the reciprocal of co](goal). -/
lemma blp_bias_eLpNorm_div_le {X : Type*} [MeasurableSpace X] (PX : Measure X) (e m : X → ℝ)
    (co : ℝ) (hco : 0 < co) (hm : ∀ x, co ≤ m x) (p : ℝ≥0∞) :
    eLpNorm (fun x => e x/m x) p PX ≤ ENNReal.ofReal (1/co)*eLpNorm e p PX := by
  have hInv : (0:ℝ) ≤ 1/co := by positivity
  have hp : eLpNorm (fun x => e x/m x) p PX ≤ eLpNorm ((1/co) • e) p PX := by
    apply eLpNorm_mono_ae
    exact ae_of_all _ (fun x => by
      simpa only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hInv] using blp_bias_norm_div_le (e x) (m x) co hco (hm x))
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal hInv] at hp
  exact hp
/-- For [exponent r](hyp:r) [at least one](hyp:hr), suppose [co is positive](hyp:hco),
[L is at most U](hyp:hLU), [rg is nonnegative](hyp:hrg), [both propensity functions are measurable](hyp:hm,hm0),
and [both arm-regression functions are measurable in each arm](hyp:hg,hg0).
If [m lies between co and 1 − co everywhere](hyp:hmb), [m0 does so almost surely](hyp:hm0b),
[g lies between L and U everywhere in each arm](hyp:hgb), [g0 does so almost surely](hyp:hg0b),
[the propensity error has Lr seminorm at most rm](hyp:hmr), and [each regression error has Lr seminorm at most rg](hyp:hgr),
then [the propensity error and the sum of the two inverse-propensity-weighted regression errors are measurable,
with Lr bounds rm and 2rg/co and essential-supremum bounds 1 and 2(U − L)/co, respectively](goal). -/
lemma blp_bias_factors_feasible {X : Type*} [MeasurableSpace X] (PX : Measure X)
    (r : ℝ≥0∞) (hr : 1 ≤ r) (co L U rm rg : ℝ) (hco : 0 < co) (hLU : L ≤ U) (hrg : 0 ≤ rg)
    (m m0 : X → ℝ) (hm : Measurable m) (hm0 : Measurable m0)
    (g g0 : Bool → X → ℝ) (hg : ∀ a, Measurable (g a)) (hg0 : ∀ a, Measurable (g0 a))
    (hmb : ∀ x, m x∈Set.Icc co (1-co)) (hm0b : ∀ᵐ x ∂PX, m0 x∈Set.Icc co (1-co))
    (hgb : ∀ a x, g a x∈Set.Icc L U) (hg0b : ∀ a, ∀ᵐ x ∂PX, g0 a x∈Set.Icc L U)
    (hmr : eLpNorm (fun x => m x-m0 x) r PX ≤ ENNReal.ofReal rm)
    (hgr : ∀ a, eLpNorm (fun x => g a x-g0 a x) r PX ≤ ENNReal.ofReal rg) :
    (Measurable (fun x => m x-m0 x) ∧
      normBound PX r (fun x => m x-m0 x) rm ∧
      normBound PX ⊤ (fun x => m x-m0 x) 1) ∧
    (Measurable (fun x => (g true x-g0 true x)/m x+(g false x-g0 false x)/(1-m x)) ∧
      normBound PX r (fun x => (g true x-g0 true x)/m x+(g false x-g0 false x)/(1-m x)) (2*rg/co) ∧
      normBound PX ⊤ (fun x => (g true x-g0 true x)/m x+(g false x-g0 false x)/(1-m x)) (2*(U-L)/co)) := by
  have hWidth : 0 ≤ U-L := sub_nonneg.mpr hLU
  have hu : Measurable (fun x => m x-m0 x) := by fun_prop
  have he (a : Bool) : Measurable (fun x => g a x-g0 a x) := by fun_prop
  have hden : Measurable (fun x => 1-m x) := by fun_prop
  have hv : Measurable (fun x => (g true x-g0 true x)/m x+(g false x-g0 false x)/(1-m x)) := by fun_prop
  have huTop : eLpNorm (fun x => m x-m0 x) ⊤ PX ≤ ENNReal.ofReal 1 := by
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hm0b] with x hx
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(hmb x).1,(hmb x).2,hx.1,hx.2]
  have hq (a : Bool) (d : X → ℝ) (hd : ∀ x, co ≤ d x) :
      eLpNorm (fun x => (g a x-g0 a x)/d x) r PX ≤ ENNReal.ofReal (rg/co) := by
    calc
      _ ≤ ENNReal.ofReal (1/co)*eLpNorm (fun x => g a x-g0 a x) r PX := blp_bias_eLpNorm_div_le PX _ d co hco hd r
      _ ≤ ENNReal.ofReal (1/co)*ENNReal.ofReal rg := by gcongr;exact hgr a
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1/co)];congr 1;ring
  have hDen0 : ∀ x, co ≤ 1-m x := fun x => by linarith [(hmb x).2]
  have hq1 := hq true m (fun x => (hmb x).1)
  have hq0 := hq false (fun x => 1-m x) hDen0
  have hv2 : eLpNorm (fun x => (g true x-g0 true x)/m x+(g false x-g0 false x)/(1-m x)) r PX ≤ ENNReal.ofReal (2*rg/co) := by
    calc
      _ ≤ eLpNorm (fun x => (g true x-g0 true x)/m x) r PX+
        eLpNorm (fun x => (g false x-g0 false x)/(1-m x)) r PX := by
          simpa only [Pi.add_def,Pi.div_def] using eLpNorm_add_le ((he true).div hm).aestronglyMeasurable
            ((he false).div hden).aestronglyMeasurable hr
      _ ≤ ENNReal.ofReal (rg/co)+ENNReal.ofReal (rg/co) := add_le_add hq1 hq0
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity : 0 ≤ rg/co) (by positivity : 0 ≤ rg/co)];congr 1;ring
  have hvTop : eLpNorm (fun x => (g true x-g0 true x)/m x+(g false x-g0 false x)/(1-m x)) ⊤ PX ≤ ENNReal.ofReal (2*(U-L)/co) := by
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hg0b true,hg0b false] with x ht hf
    have h1 : ‖g true x-g0 true x‖ ≤ U-L := by
      simpa only [Real.norm_eq_abs] using (show |g true x-g0 true x| ≤ U-L from abs_le.mpr ⟨by linarith [(hgb true x).1, ht.2], by linarith [(hgb true x).2, ht.1]⟩)
    have h0 : ‖g false x-g0 false x‖ ≤ U-L := by
      simpa only [Real.norm_eq_abs] using (show |g false x-g0 false x| ≤ U-L from abs_le.mpr ⟨by linarith [(hgb false x).1, hf.2], by linarith [(hgb false x).2, hf.1]⟩)
    calc
      _ ≤ ‖(g true x-g0 true x)/m x‖+‖(g false x-g0 false x)/(1-m x)‖ := norm_add_le _ _
      _ ≤ (1/co)*‖g true x-g0 true x‖+(1/co)*‖g false x-g0 false x‖ := add_le_add
        (blp_bias_norm_div_le _ _ co hco (hmb x).1) (blp_bias_norm_div_le _ _ co hco (hDen0 x))
      _ ≤ (1/co)*(U-L)+(1/co)*(U-L) := add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_le_mul_of_nonneg_left h0 (by positivity))
      _ = _ := by ring
  exact ⟨⟨hu,hmr,huTop⟩,⟨hv,hv2,hvTop⟩⟩


/-- For [exponent r](hyp:r) [at least one](hyp:hr), assume [co is positive](hyp:hco),
[L is at most U](hyp:hLU), [rg is nonnegative](hyp:hrg), [m and m0 are measurable](hyp:hm,hm0),
and [g and g0 are measurable in each arm](hyp:hg,hg0).
If [m lies between co and 1 − co everywhere](hyp:hmb), [m0 does so almost surely](hyp:hm0b),
[g lies between L and U everywhere](hyp:hgb), [g0 does so almost surely in each arm](hyp:hg0b),
[the propensity error has Lr bound rm](hyp:hmr), and [each regression error has Lr bound rg](hyp:hgr),
then [the norm of the population whitened-feature-weighted product of these errors is bounded by the BLP product modulus
with Lr radii rm and 2rg/co and caps 1 and 2(U − L)/co](goal). -/
lemma blp_bias_population_bound {X : Type*} [MeasurableSpace X] (PX : Measure X)
    {k : ℕ} (eta : X → Euclid k) (r : ℝ≥0∞) (hr : 1 ≤ r)
    (co L U rm rg : ℝ) (hco : 0 < co) (hLU : L ≤ U) (hrg : 0 ≤ rg)
    (m m0 : X → ℝ) (hm : Measurable m) (hm0 : Measurable m0)
    (g g0 : Bool → X → ℝ) (hg : ∀ a, Measurable (g a)) (hg0 : ∀ a, Measurable (g0 a))
    (hmb : ∀ x, m x ∈ Set.Icc co (1-co))
    (hm0b : ∀ᵐ x ∂PX, m0 x ∈ Set.Icc co (1-co))
    (hgb : ∀ a x, g a x ∈ Set.Icc L U) (hg0b : ∀ a, ∀ᵐ x ∂PX, g0 a x ∈ Set.Icc L U)
    (hmr : normBound PX r (fun x => m x-m0 x) rm)
    (hgr : ∀ a, normBound PX r (fun x => g a x-g0 a x) rg) :
    ENNReal.ofReal ‖∫ x, ((m x-m0 x)*
        ((g true x-g0 true x)/m x+(g false x-g0 false x)/(1-m x))) •
      whitenedFeature PX eta x ∂PX‖ ≤ blp_product PX eta r rm (2*rg/co) 1 (2*(U-L)/co) := by
  obtain ⟨hu,hv⟩ := blp_bias_factors_feasible PX r hr co L U rm rg hco hLU hrg
    m m0 hm hm0 g g0 hg hg0 hmb hm0b hgb hg0b hmr hgr
  exact le_iSup_of_le (fun x => m x-m0 x) (le_iSup_of_le hu
    (le_iSup_of_le (fun x => (g true x-g0 true x)/m x+(g false x-g0 false x)/(1-m x))
      (le_iSup_of_le hv le_rfl)))

/-- For [exponent r](hyp:r) [at least one](hyp:hr), assume [the fixed nuisance functions are measurable,
with propensity between co and 1 − co and arm regressions between Ymin and Ymax everywhere](hyp:hfixed),
[overlap holds at co](hyp:ho), [outcomes lie between Ymin and Ymax with interval length MY](hyp:hy),
[consistency of observed and realized potential outcomes](hyp:hc), [conditional independence of treatment and potential outcomes given covariates](hyp:hi),
and [the same consistency condition as required by equation 7](hyp:hpin).
If [eg is nonnegative](hyp:heg), [the propensity error has Lr bound em](hyp:hmr), and
[each regression error has Lr bound eg](hyp:hgr), then [the conditional pseudo-outcome bias equals both the negative conditional mean
of the product of regression and inverse-weight errors and the propensity error times the sum of inverse-propensity-weighted regression errors, almost surely,
and the population whitened bias is bounded by the BLP product modulus with radii em and 2eg/co and caps 1 and 2MY/co](goal). -/
lemma blp_fixed_bias_bound {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : ObservationSystem (P := P) (X := X)) {k : ℕ} (eta : X → Euclid k)
    (r : ℝ≥0∞) (hr : 1 ≤ r) (co Ymin Ymax MY eg em : ℝ)
    (g : Bool → X → ℝ) (m : X → ℝ)
    (hfixed : assumption_mixed_bias_fixed g m co Ymin Ymax)
    (ho : overlapAt S co) (hy : intervalOutcome S Ymin Ymax MY)
    (hc : assumption_unconfoundedness_consistency S)
    (hi : assumption_unconfoundedness_independence S) (hpin : assumption_pin_7 S)
    (heg : 0 ≤ eg)
    (hmr : normBound (designLaw S) r (fun x => m x-propensity S x) em)
    (hgr : ∀ a, normBound (designLaw S) r (fun x => g a x-outcomeRegression S a x) eg) :
    assumption_pin_25 S g m ∧
    ENNReal.ofReal ‖∫ x, ((m x-propensity S x)*
        ((g true x-outcomeRegression S true x)/m x+
          (g false x-outcomeRegression S false x)/(1-m x))) •
      whitenedFeature (designLaw S) eta x ∂designLaw S‖ ≤
        blp_product (designLaw S) eta r em (2*eg/co) 1 (2*MY/co) := by
  have hy' : intervalOutcome S Ymin Ymax (Ymax-Ymin) := by rwa [← hy.2.1]
  have hX : Measurable (observedX S) := by fun_prop [observedX]
  have hq (a : Bool) : ∀ᵐ x ∂designLaw S,
      outcomeRegression S a x ∈ Set.Icc Ymin Ymax := by
    apply (ae_map_iff hX.aemeasurable
      (measurableSet_Icc.preimage (S.2.1 a))).mpr
    exact observation_regression_range S co Ymin Ymax ho hy' a
  refine ⟨mixed_bias S g m co Ymin Ymax hfixed ho hc hi hpin hy', ?_⟩
  rw [hy.2.1]
  exact blp_bias_population_bound (designLaw S) eta r hr co Ymin Ymax em eg ho.1 hy.1 heg
    m (propensity S) hfixed.2.1 S.2.2.1 g (outcomeRegression S) hfixed.1 S.2.1
    hfixed.2.2.1 ho.2.2 hfixed.2.2.2 hq hmr hgr

/-- For [exponent r](hyp:r), under [the observation upper-bound assumptions, including the nuisance event E and its Lr error bounds](hyp:hcond),
[every sample in E and every fold have conditional pseudo-outcome bias equal both to the negative conditional mean of the product
of regression and inverse-weight errors and to the propensity error times the sum of inverse-propensity-weighted regression errors, almost surely,
and their population whitened bias is bounded by the BLP product modulus with radii em and 2eg/co and caps 1 and 2MY/co](goal). -/
lemma blp_fold_bias_bound {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
    (S : ObservationSystem (P := P) (X := X)) {k n L : ℕ} (eta : X → Euclid k)
    (r : ℝ≥0∞) (fold : Fin L → Finset (Fin n)) (input : NuisanceInput (X := X) fold)
    (co Ymin Ymax MY eg em delta deltaNuis : ℝ) (E : Set (Sample X n))
    (hcond : upperObservationConditions S r fold input co Ymin Ymax MY eg em delta deltaNuis E) :
    ∀ sample ∈ E, ∀ j : Fin L,
      let g := clippedRegression fold (nuisanceRegression fold input) Ymin Ymax sample j
      let m := clippedPropensity fold (nuisancePropensity fold input) co sample j
      assumption_pin_25 S g m ∧
      ENNReal.ofReal ‖∫ x, ((m x-propensity S x)*
          ((g true x-outcomeRegression S true x)/m x+
            (g false x-outcomeRegression S false x)/(1-m x))) •
        whitenedFeature (designLaw S) eta x ∂designLaw S‖ ≤
          blp_product (designLaw S) eta r em (2*eg/co) 1 (2*MY/co) := by
  rcases hcond with ⟨hr, hfold, hreg, hprop, hc, hi, ho, hr1, hnuis, hradii,
    hinput, hy, hpin, hd, hd1⟩
  intro sample hsample j
  let g := clippedRegression fold (nuisanceRegression fold input) Ymin Ymax sample j
  let m := clippedPropensity fold (nuisancePropensity fold input) co sample j
  have hgm (a : Bool) : Measurable (g a) := by
    change Measurable (fun x => min (max
      (nuisanceRegression fold input j ((fun i => sample i.1), (a,x))) Ymin) Ymax)
    fun_prop
  have hmm : Measurable m := by
    change Measurable (fun x => min (max
      (nuisancePropensity fold input j ((fun i => sample i.1), x)) co) (1-co))
    fun_prop
  have hmb (x : X) : co ≤ m x ∧ m x ≤ 1-co :=
    ⟨le_min (le_max_right _ _) (by linarith [ho.2.1]), min_le_right _ _⟩
  have hgb (a : Bool) (x : X) : Ymin ≤ g a x ∧ g a x ≤ Ymax :=
    ⟨le_min (le_max_right _ _) hy.1, min_le_right _ _⟩
  exact blp_fixed_bias_bound S eta r hr1 co Ymin Ymax MY eg em g m
    ⟨hgm,hmm,hmb,hgb⟩ ho hy hc hi hpin hradii.1
    ((hnuis.2.2.2.2 sample hsample).2 j)
    ((hnuis.2.2.2.2 sample hsample).1 j)

end
end Papers.CateLrNov22.Prior
