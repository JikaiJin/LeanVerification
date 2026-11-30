module
public import Papers.GeneralFunctional.Case1RiskComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.MainRateComponents

/-- [Increasing both nuisance-error radii enlarges the fitted uncertainty class](goal). Fix [a law-pair model](hyp:model), [the regression and auxiliary families](hyp:γ,α), [their fitted functions](hyp:γhat,αhat), and [the smaller and larger radii](hyp:g,a,G,A), with [the two radius comparisons](hyp:hg,ha). -/
lemma fitted_class_mono {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (γhat αhat : Z → ℝ) (g a G A : ℝ≥0) (hg : g ≤ G) (ha : a ≤ A) :
    fittedUncertaintyClass model γ α γhat αhat g a ⊆ fittedUncertaintyClass model γ α γhat αhat G A := by
  intro PQ hPQ
  exact ⟨hPQ.1,hPQ.2.1,hPQ.2.2.1,hPQ.2.2.2.1,hPQ.2.2.2.2.1,
    hPQ.2.2.2.2.2.1.trans (by exact_mod_cast hg),hPQ.2.2.2.2.2.2.trans (by exact_mod_cast ha)⟩

/-- [The actual independent two-sample minimax quantile risk cannot decrease when the candidate law class grows](goal). Use [a target functional](hyp:χ), [a positive sample count](hyp:N,hN), [a quantile level between zero and one](hyp:ξ,hξ), and [the two candidate classes with their inclusion](hyp:small,large,hsub). -/
lemma cs_minimax_mono_class {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (small large : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) (hsub : small ⊆ large) :
    Definitions.CsMinimaxRisk χ N hN ξ hξ small ≤ Definitions.CsMinimaxRisk χ N hN ξ hξ large := by
  unfold Definitions.CsMinimaxRisk Causalean.Stat.minimaxValueENNRealOfReal
    Causalean.Stat.minimaxValueENNReal Causalean.Stat.worstCaseRiskENNReal
  refine iInf_mono fun f => ?_
  refine iSup_le fun PQ => ?_
  exact le_iSup_of_le ⟨PQ.val,hsub PQ.property⟩ le_rfl

/-- [The full rate g*a+g^2+w, multiplied by min(A,B)/4, is bounded by the larger of the two displayed case rates](goal). Use [nonnegative rate constants](hyp:A,B,hA,hB), [nonnegative nuisance radii](hyp:g,a,hg,ha), and [a nonnegative sampling term](hyp:w,hw). -/
lemma merge_clipped_rates (A B g a w : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hw : 0 ≤ w) :
    (min A B/4)*(g*a+g^2+w) ≤ max (A*(min g a*a+w)) (B*(g^2+w)) := by
  have hmin : 0 ≤ min g a := le_min hg ha
  have hprod : g*a ≤ min g a*a+g^2 := by
    by_cases hga : g ≤ a
    · rw [min_eq_left hga]
      nlinarith [sq_nonneg g]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hga))]
      nlinarith [sq_nonneg (g-a),mul_nonneg hg ha]
  have hu : 0 ≤ min g a*a := mul_nonneg hmin ha
  have hnum : g*a+g^2+w ≤ 2*((min g a*a+w)+(g^2+w)) := by nlinarith [sq_nonneg g]
  have hc : 0 ≤ min A B/4 := div_nonneg (le_min hA hB) (by norm_num)
  calc
    _ ≤ (min A B/4)*(2*((min g a*a+w)+(g^2+w))) := mul_le_mul_of_nonneg_left hnum hc
    _ = (min A B/2)*((min g a*a+w)+(g^2+w)) := by ring
    _ ≤ _ := Case1RiskComponents.combine_product_and_rootn A B _ _ (add_nonneg hu hw) (add_nonneg (sq_nonneg g) hw)

end Papers.GeneralFunctional.MainRateComponents

namespace Papers.GeneralFunctional.MainRateComponents

/-- [Replacing the regression radius by the minimum of both radii preserves the floor regime and gives the first-case ordering at every index](goal). Use [the fixed floor coefficient](hyp:cmin), [the two nonnegative radius sequences](hyp:g,a), [their vanishing limits](hyp:hV), and [their common eventual parametric lower floor](hyp:hF). -/
lemma clipped_case1_regime (cmin : ℝ) (g a : ℕ → ℝ≥0)
    (hV : Assumptions.TolerancesVanish (fun N => (g N : ℝ)) (fun N => (a N : ℝ)))
    (hF : Assumptions.MainToleranceFloor cmin (fun N => (g N : ℝ)) (fun N => (a N : ℝ))) :
    Assumptions.ExampleRadiusRegime cmin (fun N => min (g N) (a N)) a ∧
      Assumptions.Case1RadiusOrder (fun N => min (g N) (a N)) a := by
  have hg : Tendsto (fun N => ((min (g N) (a N) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_min,min_self] using hV.1.min hV.2
  obtain ⟨hc,N₀,hN₀⟩ := hF
  refine ⟨⟨hc,hg,hV.2,N₀,?_⟩,fun N => min_le_right _ _⟩
  intro N hNN _hN
  obtain ⟨hG,hA⟩ := hN₀ N hNN
  rw [NNReal.coe_min]
  exact ⟨le_min hG hA,hA⟩

/-- [One pair of radius sequences has strict second-case ordering everywhere and retains a parametric floor with coefficient cmin/2](goal). After one fixed threshold, its regression radius equals the original and its auxiliary radius is no larger than the original. Use [the floor coefficient](hyp:cmin), [the original sequences](hyp:g,a), [their vanishing limits](hyp:hV), and [their common eventual lower floor](hyp:hF). -/
lemma strict_case2_regime (cmin : ℝ) (g a : ℕ → ℝ≥0)
    (hV : Assumptions.TolerancesVanish (fun N => (g N : ℝ)) (fun N => (a N : ℝ)))
    (hF : Assumptions.MainToleranceFloor cmin (fun N => (g N : ℝ)) (fun N => (a N : ℝ))) :
    ∃ cut : ℕ, ∃ g₂ a₂ : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime (cmin/2) g₂ a₂ ∧
      Assumptions.Case2RadiusOrder g₂ a₂ ∧
      ∀ N ≥ cut, g₂ N=g N ∧ a₂ N ≤ a N := by
  classical
  obtain ⟨hc,N₀,hN₀⟩ := hF
  let cut := max N₀ 1
  let g₂ := fun N => if cut ≤ N then g N else 1
  let a₂ := fun N => if cut ≤ N then min (a N) (g N/2) else 0
  have hge : (fun N => (g N : ℝ)) =ᶠ[atTop] (fun N => (g₂ N : ℝ)) := by
    filter_upwards [eventually_ge_atTop cut] with N hNN
    simp only [g₂,if_pos hNN]
  have hae : (fun N => min (a N : ℝ) ((g N : ℝ)/2)) =ᶠ[atTop] (fun N => (a₂ N : ℝ)) := by
    filter_upwards [eventually_ge_atTop cut] with N hNN
    simp only [a₂,if_pos hNN,NNReal.coe_min,NNReal.coe_div,NNReal.coe_ofNat]
  have hgV : Tendsto (fun N => (g₂ N : ℝ)) atTop (𝓝 0) := Filter.Tendsto.congr' hge hV.1
  have hhalf : Tendsto (fun N => (g N : ℝ)/2) atTop (𝓝 0) := by
    simpa only [zero_div] using hV.1.div_const 2
  have haV : Tendsto (fun N => (a₂ N : ℝ)) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' hae
    simpa only [min_self] using hV.2.min hhalf
  have hGN (N : ℕ) (hNN : cut ≤ N) : 0 < g N := by
    have hN : 0 < N := lt_of_lt_of_le (by norm_num : 0 < 1) ((le_max_right N₀ 1).trans hNN)
    have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    have hh := (div_pos hc hs).trans_le (hN₀ N ((le_max_left N₀ 1).trans hNN)).1
    exact_mod_cast hh
  refine ⟨cut,g₂,a₂,⟨half_pos hc,hgV,haV,cut,?_⟩,?_,?_⟩
  · intro N hNN _hN
    have hf := hN₀ N ((le_max_left N₀ 1).trans hNN)
    have hzero : 0 ≤ cmin/Real.sqrt (N : ℝ) := div_nonneg hc.le (Real.sqrt_nonneg _)
    have heq : (cmin/2)/Real.sqrt (N : ℝ)=(cmin/Real.sqrt (N : ℝ))/2 := by ring
    simp only [g₂,a₂,if_pos hNN,NNReal.coe_min,NNReal.coe_div,NNReal.coe_ofNat]
    rw [heq]
    exact ⟨by linarith [hf.1],le_min (by linarith [hf.2]) (by linarith [hf.1])⟩
  · intro N
    by_cases hNN : cut ≤ N
    · change (if cut ≤ N then min (a N) (g N/2) else 0) < (if cut ≤ N then g N else 1)
      rw [if_pos hNN,if_pos hNN]
      exact (min_le_right _ _).trans_lt (div_lt_self (hGN N hNN) (by norm_num))
    · change (if cut ≤ N then min (a N) (g N/2) else 0) < (if cut ≤ N then g N else 1)
      rw [if_neg hNN,if_neg hNN]
      norm_num
  · intro N hNN
    simp only [g₂,a₂,if_pos hNN]
    exact ⟨trivial,min_le_left _ _⟩

end Papers.GeneralFunctional.MainRateComponents

namespace Papers.GeneralFunctional.MainRateComponents
variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (r small large : ℝ)

/-- [A path admitted under a smaller time cap remains admitted under a larger cap](goal). For the fixed references, model, anchor densities, direction norms and locality radius, use [the cap comparison](hyp:hct), [the training and target laws](hyp:P,Q), [their raw density functions](hyp:p,q), [a raw direction](hyp:d), [the path radius and parameter](hyp:a,t), and [admission at the smaller cap](hyp:h). -/
lemma path_domain_mono_ct (hct : small ≤ large)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a t : ℝ)
    (h : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat normG normK r small P Q p q d a t) :
    Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat normG normK r large P Q p q d a t :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans hct⟩

/-- [Nuisance Taylor-remainder bounds on the larger time cap also hold on the smaller cap](goal). For the fixed references, model, anchor densities, direction norms and locality radius, use [the training anchor](hyp:Phat), [the regression and auxiliary value maps](hyp:valueγ,valueα), [the remainder coefficient](hyp:L₂), [the cap comparison](hyp:hct), and [the remainder bounds on the larger cap](hyp:h). -/
lemma nuisance_taylor_shrink_ct
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (L₂ : ℝ) (hct : small ≤ large)
    (h : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat phat qhat normG normK r large valueγ valueα L₂) :
    Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat phat qhat normG normK r small valueγ valueα L₂ := by
  intro P Q p q hBase d a t hDom
  exact h P Q p q hBase d a t (path_domain_mono_ct μ₁ μ₂ μW M model phat qhat normG normK r small large hct P Q p q d a t hDom)

/-- [The first-derivative variation bound on the larger time cap also holds on the smaller cap](goal). For the fixed references, model, anchor densities, direction norms and locality radius, use [the training anchor](hyp:Phat), [the two nuisance value maps](hyp:valueγ,valueα), [the variation coefficient](hyp:L₁), [the cap comparison](hyp:hct), and [the bound on the larger cap](hyp:h). -/
lemma first_change_shrink_ct
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (L₁ : ℝ) (hct : small ≤ large)
    (h : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat phat qhat normG normK r large valueγ valueα L₁) :
    Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat phat qhat normG normK r small valueγ valueα L₁ := by
  intro P Q p q hBase d e a t hDom hLocal hEnd
  exact h P Q p q hBase d e a t (path_domain_mono_ct μ₁ μ₂ μW M model phat qhat normG normK r small large hct P Q p q d a t hDom) hLocal hEnd

/-- [Both target Hessian estimates remain valid when the time cap shrinks](goal). For the fixed references, model, anchor densities, direction norms and locality radius, use [the target functional](hyp:χ), [the two Hessian-bound constants](hyp:L₂,L₃), [the cap comparison](hyp:hct), and [the estimates on the larger cap](hyp:h). -/
lemma target_hessian_shrink_ct
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (L₂ L₃ : ℝ) (hct : small ≤ large)
    (h : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK χ r large L₂ L₃) :
    Assumptions.TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK χ r small L₂ L₃ := by
  intro P Q p q hBase
  refine ⟨(h P Q p q hBase).1,?_⟩
  intro d d₀ d₁ a t hDom h₀ h₁ hRect
  dsimp only
  intro hEndRect
  exact (h P Q p q hBase).2 d d₀ d₁ a t
    (path_domain_mono_ct μ₁ μ₂ μW M model phat qhat normG normK r small large hct P Q p q d a t hDom)
    h₀ h₁ hRect hEndRect

end Papers.GeneralFunctional.MainRateComponents
