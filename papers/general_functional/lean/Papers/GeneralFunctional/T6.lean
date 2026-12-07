module

public import Papers.GeneralFunctional.MainRateComponents
public import Papers.GeneralFunctional.AffineRateComponents
public import Papers.GeneralFunctional.Helpers.Case1Risk
public import Papers.GeneralFunctional.AffineCase2RateComponents
public import Papers.GeneralFunctional.Helpers.GeneralReadings
public import Papers.GeneralFunctional.Helpers.PartitionModel

/-!
# The affine-score lower bound

Source: `sections/main/main-result-general.tex`. Constants precede every
admissible radius sequence. The target, candidate class and independent
experiment are the actual constructions in MeasureModel and Risk.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.GeneralFunctional
open MainRateComponents

-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- With [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μ₁.prod μ₂).prod μW)`](hyp:h_normG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μ₁.prod μ₂)`](hyp:h_normK); [every integrable training signed density obeying the norm-modulation inequality: multiplication by a measurable first-coordinate function bounded by C gives size at most ofReal C times its original size](hyp:h_normModG); [every integrable target signed density obeying the norm-modulation inequality: multiplication by a measurable first-coordinate function bounded by C gives size at most ofReal C times its original size](hyp:h_normModK); [density representations for both anchor laws with one common positive lower bound and finite upper bound almost everywhere](hyp:h_density); [a bounded measurable order-ten family whose nonzero linear combinations have null zero sets for `μ₁`](hyp:h_nontrivial); [the raw slice class is convex and every member is integrable under the product reference (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex); [selected raw slice values representing the fixed fibre L2 maps and agreeing with the global nuisance-class restrictions almost everywhere for `μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`](hyp:h_slice); [a dense linear L2 domain containing the true regression, moment linearity, a measurable nonzero score derivative, the almost-everywhere auxiliary quotient, and an L2 representer of one continuous extension agreeing with domain moments for `μW model p γ α νm νρ m₁ ρ domain`](hyp:h_riesz); [absolute integrability of domain moments, their training Riesz products, true scores and every ordered cross-law auxiliary times score difference for `model γ α νm m₁ ρ domain`](hyp:h_integrable); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation); [admitted finite-norm rectangles have local integrable envelopes for the slice integrand and its genuine first and mixed derivatives (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated); [strict positivity of the density radius, path radius and four derivative-control constants for `r ct L₁ L₂ Lχ₂ Lχ₃`](hyp:h_neighborhood); [L2 membership and genuine first and mixed second L2 path derivatives of both nuisances at every regular base, with linear first derivatives and separate linearity of second derivatives on admitted direction pairs](hyp:h_nuisanceC2); [bounds on the sums of both first-derivative essential norms by the first coefficient times direction size and both second-derivative essential norms by the second coefficient times the two direction sizes, under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`](hyp:h_nuisanceBounds); [a bound on the sum of both L2 Taylor remainders by the quadratic coefficient times squared time and squared direction size under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`](hyp:h_remainder); [an essential-norm bound on both nuisance first-derivative changes by the variation coefficient times absolute time and both direction sizes under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`](hyp:h_change); [actual first signed-law path derivatives on local directions and iterated mixed derivatives on admitted regular rectangles at every regular base for `μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`](hyp:h_targetC2); [a bilinear direction-size bound for the target Hessian and a path-change bound proportional to time and all three direction sizes for `μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`](hyp:h_hessian); [one jointly selected direction tuple satisfying finite feasible paths, pointwise regression and auxiliary invariance, common two-step rectangles, nonzero mixed and parametric derivatives and centered modulation closure; the quadratic-curvature flag is false here](hyp:h_directions); [selected versions of the global and fibre L2 nuisance classes at every admissible raw presentation and measurability at statistical density choices for `μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`](hyp:h_owner); [`1 / 2` is strictly less than `ξ` and `ξ` is strictly less than `1`](hyp:h_quantile); [`cmin` is positive](hyp:h_floorConstant); [the score `ρ` is affine in its real nuisance argument](hyp:h_affine); [zero conditional expectation of the score at the population nuisance, given covariates, almost everywhere under every training law in the model](hyp:h_score), [Positive δ and C can be chosen before the tolerance sequences. For every pair tending to zero with the stated eventual root-sample lower floor, all sufficiently large positive sample counts have full two-population minimax quantile risk at least C times the product of the radii plus the inverse square root of sample count, over the original fitted uncertainty class](goal).

The full eventual lower rate on the anchored law class. New proof
obligations are explicit; no testing or separation premise is introduced. -/
theorem MainMixedBias
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : Assumptions.MainDirectionsWith μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα true false)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  obtain ⟨b₀,b₁,hD⟩ := h_density
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct',hct,hDir,hInv,hRect,hCurv,hParam,hMod,hPure⟩ :=
    Assumptions.main_directions_bounded_radius μ₁ μ₂ μW M model Phat Qhat p q (p Phat) (q Qhat)
      normG normK χ valueγ valueα true false h_directions ct h_neighborhood.2.1
  have hNeighborhood : Assumptions.RegularityNeighborhood r ct' L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hDir.1,h_neighborhood.2.2⟩
  have hTaylor := nuisance_taylor_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    Phat valueγ valueα L₂ hct h_remainder
  have hChange := first_change_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    Phat valueγ valueα L₁ hct h_change
  have hHessian := target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    χ Lχ₂ Lχ₃ hct h_hessian
  obtain ⟨C₁,hC₁,hRate₁⟩ := Case1AsymptoticSeparation
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := hD)
    (h_neighborhood := hNeighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := hTaylor)
    (h_change := hChange)
    (h_targetC2 := h_targetC2)
    (h_hessian := hHessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := hDir)
    (h_invariant := hInv)
    (h_rectangle := hRect)
    (h_mixed := hCurv)
    (h_parametric := hParam)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := hMod rfl)
  obtain ⟨C₂,hC₂,hRate₂⟩ := AffineCase2RateComponents.case2_affine_product_rate (cmin := cmin/2)
    (h_affine := h_affine) (h_score := h_score)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := hD)
    (h_neighborhood := hNeighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := hTaylor)
    (h_change := hChange)
    (h_targetC2 := h_targetC2)
    (h_hessian := hHessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := hDir)
    (h_invariant := hInv)
    (h_rectangle := hRect)
    (h_mixed := hCurv)
    (h_parametric := hParam)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := half_pos h_floorConstant)
    (h_modulation := hMod rfl)
  let C := min C₁ C₂/4
  have hC : 0 < C := div_pos (lt_min hC₁ hC₂) (by norm_num)
  refine ⟨ct',hDir.1,C,hC,?_⟩
  intro εγ εα hV hF
  obtain ⟨hReg₁,hOrder₁⟩ := clipped_case1_regime cmin εγ εα hV hF
  obtain ⟨N₁,hN₁⟩ := hRate₁ (fun N => min (εγ N) (εα N)) εα hReg₁ hOrder₁
  obtain ⟨cut,g₂,a₂,hReg₂,hOrder₂,hMatch⟩ := AffineRateComponents.strict_case2_product_regime cmin εγ εα hV hF
  obtain ⟨N₂,hN₂⟩ := hRate₂ g₂ a₂ hReg₂ hOrder₂
  refine ⟨max N₁ (max N₂ cut),?_⟩
  intro N hNN hN
  have hNB : N₁ ≤ N ∧ N₂ ≤ N ∧ cut ≤ N := by simpa only [max_le_iff] using hNN
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hSub₁ := fitted_class_mono model γ α (γ Phat) (α Phat Qhat)
    (min (εγ N) (εα N)) (εα N) (εγ N) (εα N) (min_le_left _ _) le_rfl
  have hRisk₁ := (hN₁ N hNB.1 hN).trans (cs_minimax_mono_class χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ classN hSub₁)
  have hMatchN := hMatch N hNB.2.2
  have hSub₂ := fitted_class_mono model γ α (γ Phat) (α Phat Qhat)
    (g₂ N) (a₂ N) (εγ N) (εα N) (le_of_eq hMatchN.1) (hMatchN.2.le.trans (min_le_left _ _))
  have hRisk₂ := (hN₂ N hNB.2.1 hN).trans (cs_minimax_mono_class χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ classN hSub₂)
  rw [hMatchN.1,hMatchN.2] at hRisk₂
  let w := (Real.sqrt (N : ℝ))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hMerge := AffineRateComponents.merge_affine_product_rates C₁ C₂ (εγ N : ℝ) (εα N : ℝ) w hC₁.le hC₂.le
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hw
  have hSup : max (ENNReal.ofReal (C₁*(min (εγ N : ℝ) (εα N : ℝ)*(εα N : ℝ)+w)))
      (ENNReal.ofReal (C₂*((εγ N : ℝ)*min (εα N : ℝ) ((εγ N : ℝ)/2)+w))) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [NNReal.coe_min,w] using hRisk₁) (by simpa only [w,NNReal.coe_min,NNReal.coe_div,NNReal.coe_ofNat] using hRisk₂)
  change ENNReal.ofReal (C*((εγ N : ℝ)*(εα N : ℝ)+w)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hMerge).trans
  rw [ENNReal.ofReal_max]
  exact hSup

end Papers.GeneralFunctional
