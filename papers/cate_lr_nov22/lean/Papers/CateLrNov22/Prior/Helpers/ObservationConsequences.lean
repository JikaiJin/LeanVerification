module
public import Papers.CateLrNov22.Prior.Helpers.ObservationMoments
public import Papers.CateLrNov22.Prior.Helpers.Representatives
public import Papers.CateLrNov22.Prior.Helpers.FoldWeights
public import Papers.CateLrNov22.Prior.Helpers.ObservationBiasMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {P : Causalean.PO.POSystem} {X : Type*} [MeasurableSpace X]
/-- [The observed outcome equals its regression for the observed treatment and
covariates plus the outcome residual, and the treatment indicator equals the
propensity at observed covariates plus the treatment residual, at every sample point](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma observation_regressions_decomposition (S : ObservationSystem (P := P) (X := X)) :
    (∀ w, observedY S w = outcomeRegression S (observedD S w) (observedX S w) + (observation_regressions S).1 w) ∧
    (∀ w, (if observedD S w then (1 : ℝ) else 0) =
      propensity S (observedX S w)+(observation_regressions S).2 w) := by
  constructor <;> intro w <;> dsimp [observation_regressions] <;> ring
/-- [The outcome residual has conditional mean zero given treatment and covariates,
and the treatment residual has conditional mean zero given covariates, almost surely](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma observation_regressions_centered (S : ObservationSystem (P := P) (X := X)) :
    (P.μ[(observation_regressions S).1 |
      MeasurableSpace.comap (fun w => (observedD S w,observedX S w)) inferInstance] =ᵐ[P.μ] 0) ∧
    (P.μ[(observation_regressions S).2 | S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ] 0) := by
  constructor
  · exact conditional_residual_centered S.factualY_integrable S.2.2.2.2.1
      (show Measurable (fun w => (observedD S w, observedX S w)) by
        fun_prop [observedD, observedX]).comap_le
  · have hD : Measurable (observedD S) := by fun_prop [observedD]
    have hI : Integrable (fun w => if observedD S w then (1 : ℝ) else 0) P.μ := by
      have heq : (fun w => if observedD S w then (1 : ℝ) else 0) =
          (observedD S ⁻¹' {true}).indicator (fun _ => (1 : ℝ)) := by
        funext w
        cases h : observedD S w <;> simp [h]
      rw [heq]
      exact (integrable_const (1 : ℝ) (μ := P.μ)).indicator (hD (measurableSet_singleton true))
    exact conditional_residual_centered hI S.2.2.2.2.2.1 S.toPOBackdoorSystem.sigmaX_le
/-- For [a norm exponent p, possibly infinity](hyp:p), if [b is nonnegative](hyp:hb), [p is at least one](hyp:hp),
[both arm-specific functions are measurable](hyp:hf), and
[each has Lp norm at most b](hyp:hbound), then [selecting a function using any
binary treatment yields Lp norm at most $2^{1/p}b$ for finite p and at most b
for the essential supremum norm](goal). -/
lemma binary_selection_norm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : Ω → Bool) (f : Bool → Ω → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hf : ∀ a, Measurable (f a)) (hbound : ∀ a, normBound μ p (f a) b) :
    normBound μ p (fun w => f (D w) w)
      ((if p = ⊤ then 1 else (2 : ℝ)^(1/p.toReal))*b) := by
  by_cases htop : p = ⊤
  · subst p
    have hcap (a : Bool) : ∀ᵐ w ∂μ, ‖f a w‖ ≤ b := by
      filter_upwards [ae_le_eLpNormEssSup (f := f a) (μ := μ)] with w hw
      apply (ENNReal.ofReal_le_ofReal_iff hb).mp
      simpa only [← Real.enorm_eq_ofReal_abs, Real.norm_eq_abs] using hw.trans (hbound a)
    unfold normBound
    simp only [ite_true, one_mul]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hcap false, hcap true] with w h0 h1
    cases D w <;> assumption
  · have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 htop
    have hid (a : Bool) :
        (∫⁻ w, ‖f a w‖ₑ ^ p.toReal ∂μ) ≤ (ENNReal.ofReal b)^p.toReal := by
      rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hpr, ← eLpNorm_eq_eLpNorm' hp0 htop]
      exact ENNReal.rpow_le_rpow (hbound a) hpr.le
    unfold normBound
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 htop]
    simp only [if_neg htop]
    calc
      _ ≤ ((ENNReal.ofReal b)^p.toReal + (ENNReal.ofReal b)^p.toReal)^(1/p.toReal) := by
        apply ENNReal.rpow_le_rpow _ (by positivity)
        calc
          _ ≤ ∫⁻ w, ‖f false w‖ₑ ^ p.toReal + ‖f true w‖ₑ ^ p.toReal ∂μ := by
            apply lintegral_mono
            intro w
            cases hD : D w <;> simp only [hD]
            · exact le_add_right le_rfl
            · exact le_add_left le_rfl
          _ = _ := lintegral_add_left ((hf false).enorm.pow_const _ ) _
          _ ≤ _ := add_le_add (hid false) (hid true)
      _ = ENNReal.ofReal ((2:ℝ)^(1/p.toReal)*b) := by
        rw [← two_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one,
          ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
          ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
        norm_num

/-- If [c is positive](hyp:hc), [u is at least c](hyp:hu), and
[v is at least c](hyp:hv), then [the absolute difference of their reciprocals is
at most both $c^{-2}|u-v|$ and one divided by c](goal). -/
lemma inverse_interval_difference (c u v : ℝ) (hc : 0 < c) (hu : c ≤ u) (hv : c ≤ v) :
    |1/u-1/v| ≤ c^(-2:ℤ)*|u-v| ∧ |1/u-1/v| ≤ 1/c := by
  have hu0 := hc.trans_le hu
  have hv0 := hc.trans_le hv
  have hiu : 1/u ≤ 1/c := one_div_le_one_div_of_le hc hu
  have hiv : 1/v ≤ 1/c := one_div_le_one_div_of_le hc hv
  constructor
  · have heq : 1/u-1/v = (v-u)/(u*v) := by field_simp
    rw [heq, abs_div, abs_of_pos (mul_pos hu0 hv0), abs_sub_comm]
    have hden : c*c ≤ u*v := mul_le_mul hu hv hc.le hu0.le
    have h := div_le_div_of_nonneg_left (abs_nonneg (u-v)) (mul_pos hc hc) hden
    simpa [zpow_neg, pow_two, div_eq_mul_inv, mul_comm] using h
  · apply abs_sub_le_iff.mpr
    constructor <;> linarith [one_div_pos.mpr hu0, one_div_pos.mpr hv0]
/-- If [c is positive](hyp:hc), [m at x lies between c and one minus c](hyp:hm),
and [p at x lies in the same interval](hyp:hp), then [the absolute difference
between their induced weights for either arm at x is at most both
$c^{-2}|m(x)-p(x)|$ and one divided by c](goal). -/
lemma inducedWeight_difference_bounds {X : Type*} (m p : X → ℝ) (c : ℝ)
    (hc : 0 < c) (x : X) (hm : c ≤ m x ∧ m x ≤ 1-c)
    (hp : c ≤ p x ∧ p x ≤ 1-c) (a : Bool) :
    |inducedWeight m a x-inducedWeight p a x| ≤ c^(-2:ℤ)*|m x-p x| ∧
    |inducedWeight m a x-inducedWeight p a x| ≤ 1/c := by
  cases a
  · have h := inverse_interval_difference c (1-m x) (1-p x) hc
      (by linarith [hm.2]) (by linarith [hp.2])
    simpa [inducedWeight, neg_add_eq_sub, abs_sub_comm, sub_sub_sub_cancel_left] using h
  · simpa [inducedWeight] using inverse_interval_difference c (m x) (p x) hc hm.1 hp.1

/-- Assume [overlap with constant co](hyp:hoverlap), [outcomes in the interval
from Ymin to Ymax of width MY](hyp:houtcome), [measurable fold-specific regression
procedures](hyp:hreg), [measurable fold-specific propensity procedures](hyp:hprop),
[a nuisance exponent r](hyp:r) [at least one](hyp:hr),
[nonnegative error radii eg and em](hyp:hradii), and
[simultaneous Lr error control for the clipped nuisances on the nuisance event E
with failure bound deltaNuis](hyp:hnuis). Then [for every sample in E, every fold,
and every exponent s between one and r, the weight error has Ls norm at most
$co^{-2}em$ and essential supremum at most $1/co$, while the regression error
selected by treatment has Ls norm at most $2^{1/s}eg$ for finite s or eg for
infinite s, and essential supremum at most MY, under the joint treatment and covariate law](goal). -/
lemma cross_fitting_norms (S : ObservationSystem (P := P) (X := X)) {n L : ℕ}
    (fold : Fin L → Finset (Fin n)) (rawG : FoldRegression (X := X) fold)
    (rawM : FoldPropensity (X := X) fold) (co Ymin Ymax MY : ℝ)
    (hoverlap : overlapAt S co)
    (houtcome : intervalOutcome S Ymin Ymax MY) (r : ℝ≥0∞)
    (eg em deltaNuis : ℝ) (E : Set (Sample X n))
    (hreg : ∀ k, Measurable (rawG k)) (hprop : ∀ k, Measurable (rawM k))
    (hr : assumption_nuisance_error_1 r) (hradii : assumption_nuisance_error_3 eg em)
    (hnuis : assumption_nuisance_error_2 S r (clippedRegression fold rawG Ymin Ymax)
      (clippedPropensity fold rawM co) eg em deltaNuis E) :
    ∀ sample ∈ E, ∀ k : Fin L, ∀ s : ℝ≥0∞, 1 ≤ s → s ≤ r →
      let err := crossFittingErrorValues S fold rawG rawM co Ymin Ymax sample
      normBound (treatmentDesignLaw S) s (fun dx => err.2.2 k dx.1 dx.2) (co^(-2 : ℤ)*em) ∧
      normBound (treatmentDesignLaw S) s (fun dx => err.2.1 k dx.1 dx.2)
        ((if s = ⊤ then 1 else (2 : ℝ)^(1/s.toReal))*eg) ∧
      normBound (treatmentDesignLaw S) ⊤ (fun dx => err.2.2 k dx.1 dx.2) (1/co) ∧
      normBound (treatmentDesignLaw S) ⊤ (fun dx => err.2.1 k dx.1 dx.2) MY := by
  intro sample hsample k s hs hsr
  dsimp only [crossFittingErrorValues]
  let m := clippedPropensity fold rawM co sample k
  let g := clippedRegression fold rawG Ymin Ymax sample k
  have hc := hoverlap.1
  have hm (x : X) : co ≤ m x ∧ m x ≤ 1-co :=
    ⟨le_min (le_max_right _ _) (by linarith [hoverlap.2.1]), min_le_right _ _⟩
  have hg (a : Bool) (x : X) : Ymin ≤ g a x ∧ g a x ≤ Ymax :=
    ⟨le_min (le_max_right _ _) houtcome.1, min_le_right _ _⟩
  have hMm : Measurable m := by
    change Measurable (fun x => min (max (rawM k ((fun i => sample i.1), x)) co) (1-co))
    fun_prop
  have hGm (a : Bool) : Measurable (g a) := by
    change Measurable (fun x => min (max (rawG k ((fun i => sample i.1), (a,x))) Ymin) Ymax)
    fun_prop
  have hX : Measurable (observedX S) := by fun_prop [observedX]
  have hD : Measurable (observedD S) := by fun_prop [observedD]
  have hDX : Measurable (fun w => (observedD S w, observedX S w)) := by fun_prop
  let : IsProbabilityMeasure (designLaw S) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have hpm : Measurable (propensity S) := S.2.2.1
  have hqm (a : Bool) : Measurable (outcomeRegression S a) := S.2.1 a
  have herrM : Measurable (fun x => m x-propensity S x) := by fun_prop
  have herrG (a : Bool) : Measurable (fun x => g a x-outcomeRegression S a x) := by fun_prop
  have hM (t : ℝ≥0∞) (ht : t ≤ r) :
      normBound P.μ t (fun w => m (observedX S w)-propensity S (observedX S w)) em := by
    have h := (eLpNorm_le_eLpNorm_of_exponent_le ht herrM.aestronglyMeasurable).trans
      ((hnuis.2.2.2.2 sample hsample).2 k)
    change eLpNorm (fun x => m x-propensity S x) t (P.μ.map (observedX S)) ≤ ENNReal.ofReal em at h
    rw [eLpNorm_map_measure (μ := P.μ) (p := t) herrM.aestronglyMeasurable hX.aemeasurable] at h
    exact h
  have hG (a : Bool) :
      normBound P.μ s (fun w => g a (observedX S w)-outcomeRegression S a (observedX S w)) eg := by
    have h := (eLpNorm_le_eLpNorm_of_exponent_le hsr (herrG a).aestronglyMeasurable).trans
      ((hnuis.2.2.2.2 sample hsample).1 k a)
    change eLpNorm (fun x => g a x-outcomeRegression S a x) s (P.μ.map (observedX S)) ≤ ENNReal.ofReal eg at h
    rw [eLpNorm_map_measure (μ := P.μ) (p := s) (herrG a).aestronglyMeasurable hX.aemeasurable] at h
    exact h
  have hpRange : ∀ᵐ w ∂P.μ, co ≤ propensity S (observedX S w) ∧
      propensity S (observedX S w) ≤ 1-co := ae_of_ae_map hX.aemeasurable hoverlap.2.2
  have hb := binary_selection_norm P.μ (observedD S)
    (fun a w => g a (observedX S w)-outcomeRegression S a (observedX S w)) eg hradii.1 s hs
    (fun a => (herrG a).comp hX) hG
  have hqRange (a : Bool) : ∀ᵐ w ∂P.μ, Ymin ≤ outcomeRegression S a (observedX S w) ∧
      outcomeRegression S a (observedX S w) ≤ Ymax :=
    observation_regression_range S co Ymin Ymax hoverlap (by rwa [← houtcome.2.1]) a
  have hA : Measurable (fun dx : Bool × X => inducedWeight m dx.1 dx.2-trueWeight S dx.1 dx.2) := by
    apply measurable_from_prod_countable_right
    intro a
    cases a <;> simp only [inducedWeight, trueWeight, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have hQ : Measurable (fun dx : Bool × X => g dx.1 dx.2-outcomeRegression S dx.1 dx.2) := by
    exact measurable_from_prod_countable_right (fun a => herrG a)
  have hAnorm : normBound P.μ s
      (fun w => inducedWeight m (observedD S w) (observedX S w)-trueWeight S (observedD S w) (observedX S w))
      (co^(-2:ℤ)*em) := by
    have hh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (f := fun w => inducedWeight m (observedD S w) (observedX S w)-trueWeight S (observedD S w) (observedX S w))
      (g := fun w => m (observedX S w)-propensity S (observedX S w))
      (c := co^(-2:ℤ)) (by
      filter_upwards [hpRange] with w hw
      simpa only [Real.norm_eq_abs, trueWeight] using
        (inducedWeight_difference_bounds m (propensity S) co hc (observedX S w)
          (hm _) hw (observedD S w)).1) s
    exact hh.trans (by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right (hM s hsr) _)
  have hAcap : normBound P.μ ⊤
      (fun w => inducedWeight m (observedD S w) (observedX S w)-trueWeight S (observedD S w) (observedX S w)) (1/co) := by
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hpRange] with w hw
    exact (inducedWeight_difference_bounds m (propensity S) co hc (observedX S w)
      (hm _) hw (observedD S w)).2
  have hGcap : normBound P.μ ⊤
      (fun w => g (observedD S w) (observedX S w)-outcomeRegression S (observedD S w) (observedX S w)) MY := by
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hqRange false, hqRange true] with w h0 h1
    have hq : Ymin ≤ outcomeRegression S (observedD S w) (observedX S w) ∧
        outcomeRegression S (observedD S w) (observedX S w) ≤ Ymax := by
      cases observedD S w <;> assumption
    rw [Real.norm_eq_abs, houtcome.2.1, abs_le]
    constructor <;> linarith [(hg (observedD S w) (observedX S w)).1, (hg (observedD S w) (observedX S w)).2]
  change normBound (treatmentDesignLaw S) s (fun dx => inducedWeight m dx.1 dx.2-trueWeight S dx.1 dx.2) _ ∧
    normBound (treatmentDesignLaw S) s (fun dx => g dx.1 dx.2-outcomeRegression S dx.1 dx.2) _ ∧
    normBound (treatmentDesignLaw S) ⊤ (fun dx => inducedWeight m dx.1 dx.2-trueWeight S dx.1 dx.2) _ ∧
    normBound (treatmentDesignLaw S) ⊤ (fun dx => g dx.1 dx.2-outcomeRegression S dx.1 dx.2) _
  unfold normBound treatmentDesignLaw
  rw [eLpNorm_map_measure hA.aestronglyMeasurable hDX.aemeasurable,
    eLpNorm_map_measure hQ.aestronglyMeasurable hDX.aemeasurable,
    eLpNorm_map_measure hA.aestronglyMeasurable hDX.aemeasurable,
    eLpNorm_map_measure hQ.aestronglyMeasurable hDX.aemeasurable]
  exact ⟨hAnorm, hb, hAcap, hGcap⟩

/-- For [an observation system](hyp:S), [evaluation folds](hyp:fold)
[that are balanced](hyp:hfold), [regression procedures trained outside each fold](hyp:rawG)
and [propensity procedures trained outside each fold](hyp:rawM) that are
[measurable for each fold](hyp:hreg,hprop), [an overlap clipping constant co](hyp:co)
[strictly between zero and one half](hyp:hco), [outcome clipping endpoints
Ymin and Ymax](hyp:Ymin,Ymax) [in increasing order](hyp:hinterval), and
[a training sample](hyp:sample), the [cross-fitting errors and conditional biases](goal)
come with certificates identifying the fold weights and errors, identifying the
conditional biases, bounding each fold's size below by n divided by twice the
number of folds when n is at least twice that number, and establishing the four
population error bounds on every nuisance event satisfying the overlap, outcome,
exponent, and error-radius assumptions. -/
def cross_fitting_errors (S : ObservationSystem (P := P) (X := X)) {n L : ℕ}
    (fold : Fin L → Finset (Fin n)) (hfold : balancedFolds fold)
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (hreg : ∀ k, Measurable (rawG k)) (hprop : ∀ k, Measurable (rawM k))
    (co Ymin Ymax : ℝ) (hco : 0 < co ∧ co < 1/2) (hinterval : Ymin ≤ Ymax)
    (sample : Sample X n) :
    {data : ((Fin L → ℝ) × (Fin L → Bool → X → ℝ) × (Fin L → Bool → X → ℝ)) ×
        (Fin L → P.Ω → ℝ) //
      data.1 = crossFittingErrorValues S fold rawG rawM co Ymin Ymax sample ∧
      data.2 = (fun k => cross_fitting_bias S fold hfold rawG rawM hreg hprop
        co Ymin Ymax hco hinterval sample k) ∧
      (∀ hn : 2*L ≤ n, ∀ k : Fin L, (n : ℝ)/(2*L) ≤ (fold k).card) ∧
      (∀ (MY : ℝ) (r : ℝ≥0∞) (eg em deltaNuis : ℝ) (E : Set (Sample X n)),
        overlapAt S co → intervalOutcome S Ymin Ymax MY →
        assumption_nuisance_error_1 r → assumption_nuisance_error_3 eg em →
        assumption_nuisance_error_2 S r (clippedRegression fold rawG Ymin Ymax)
          (clippedPropensity fold rawM co) eg em deltaNuis E →
        sample ∈ E → ∀ k : Fin L, ∀ t : ℝ≥0∞, 1 ≤ t → t ≤ r →
        normBound (treatmentDesignLaw S) t (fun dx => data.1.2.2 k dx.1 dx.2) (co^(-2 : ℤ)*em) ∧
        normBound (treatmentDesignLaw S) t (fun dx => data.1.2.1 k dx.1 dx.2)
          ((if t = ⊤ then 1 else (2 : ℝ)^(1/t.toReal))*eg) ∧
        normBound (treatmentDesignLaw S) ⊤ (fun dx => data.1.2.2 k dx.1 dx.2) (1/co) ∧
        normBound (treatmentDesignLaw S) ⊤ (fun dx => data.1.2.1 k dx.1 dx.2) MY)} := by
  refine ⟨(crossFittingErrorValues S fold rawG rawM co Ymin Ymax sample,
    fun k => cross_fitting_bias S fold hfold rawG rawM hreg hprop
      co Ymin Ymax hco hinterval sample k), rfl, rfl, ?_, ?_⟩
  · intro hn k
    exact balancedFolds_card_lower fold hfold hn k
  · intro MY r eg em deltaNuis E ho hy hr hradii hnuis hs k t ht htr
    exact cross_fitting_norms S fold rawG rawM co Ymin Ymax MY ho hy r
      eg em deltaNuis E hreg hprop hr hradii hnuis sample hs k t ht htr

/-- Assume [balanced evaluation folds](hyp:hfold), [overlap with constant co](hyp:hoverlap),
[outcomes between Ymin and Ymax with width MY](hyp:houtcome),
[a nuisance exponent r](hyp:r) [at least one](hyp:hr),
[measurable fold-specific regression procedures](hyp:hreg),
[measurable fold-specific propensity procedures](hyp:hprop),
[nonnegative error radii eg and em](hyp:hradii), and
[simultaneous Lr control of the clipped nuisance errors on E with failure bound
deltaNuis](hyp:hnuis). Then [for every sample in E, every fold, and every exponent
s between one and r, the public weight error has Ls norm at most $co^{-2}em$
and essential supremum at most $1/co$, and the public regression error selected
by treatment has Ls norm at most $2^{1/s}eg$ for finite s or eg for infinite s,
and essential supremum at most MY, under the joint treatment and covariate law](goal). -/
-- keep: Retain the checked public nuisance-norm consequence for callers of the complete cross-fitting interface; its proof projects the bundled certificate.
lemma cross_fitting_errors_norms (S : ObservationSystem (P := P) (X := X)) {n L : ℕ}
    (fold : Fin L → Finset (Fin n)) (hfold : balancedFolds fold)
    (rawG : FoldRegression (X := X) fold) (rawM : FoldPropensity (X := X) fold)
    (co Ymin Ymax MY : ℝ) (hoverlap : overlapAt S co)
    (houtcome : intervalOutcome S Ymin Ymax MY) (r : ℝ≥0∞)
    (eg em deltaNuis : ℝ) (E : Set (Sample X n))
    (hreg : ∀ k, Measurable (rawG k)) (hprop : ∀ k, Measurable (rawM k))
    (hr : assumption_nuisance_error_1 r) (hradii : assumption_nuisance_error_3 eg em)
    (hnuis : assumption_nuisance_error_2 S r (clippedRegression fold rawG Ymin Ymax)
      (clippedPropensity fold rawM co) eg em deltaNuis E) :
    ∀ sample ∈ E, ∀ k : Fin L, ∀ s : ℝ≥0∞, 1 ≤ s → s ≤ r →
      let err := (cross_fitting_errors S fold hfold rawG rawM hreg hprop
        co Ymin Ymax ⟨hoverlap.1, hoverlap.2.1⟩ houtcome.1 sample).1.1
      normBound (treatmentDesignLaw S) s (fun dx => err.2.2 k dx.1 dx.2) (co^(-2 : ℤ)*em) ∧
      normBound (treatmentDesignLaw S) s (fun dx => err.2.1 k dx.1 dx.2)
        ((if s = ⊤ then 1 else (2 : ℝ)^(1/s.toReal))*eg) ∧
      normBound (treatmentDesignLaw S) ⊤ (fun dx => err.2.2 k dx.1 dx.2) (1/co) ∧
      normBound (treatmentDesignLaw S) ⊤ (fun dx => err.2.1 k dx.1 dx.2) MY := by
  intro sample hs k t ht htr
  exact (cross_fitting_errors S fold hfold rawG rawM hreg hprop
    co Ymin Ymax ⟨hoverlap.1, hoverlap.2.1⟩ houtcome.1 sample).2.2.2.2
      MY r eg em deltaNuis E hoverlap houtcome hr hradii hnuis hs k t ht htr

end
end Papers.CateLrNov22.Prior
